'''Checks of the stochastic rule, the asymmetry, and the bounds of Theorem 3 and Corollary 4.'''

from fractions import Fraction
from itertools import product

import numpy as np
import pytest

from kaleidoscopes.lattice import square_trajectory
from kaleidoscopes.stochastic import (
  adoption_probability,
  asymmetry,
  asymmetry_changes,
  ball,
  closed_neighborhood,
  corollary4_bound,
  delta,
  deviation_means,
  lifetime,
  stochastic_step,
  stochastic_trajectory,
  theorem3_bound,
)

B1, B2 = Fraction(19, 10), Fraction(23, 10)


def window(states, T):
  '''The states of square_trajectory on the window [-(T + 2), T + 2]^2 of stochastic_trajectory.'''
  c, m = T + 3, T + 2
  return [S[c - m : c + m + 1, c - m : c + m + 1] for S in states]


def orbits(t):
  '''The orbits of the eight symmetries of the square in [-t, t]^2, as lists of array indices of ball(C, t).'''
  seen, out = set(), []
  for y, x in product(range(-t, t + 1), repeat=2):
    if (y, x) not in seen:
      O = {(sy * p, sx * q) for p, q in ((y, x), (x, y)) for sy in (1, -1) for sx in (1, -1)}
      seen |= O
      out.append([(t + p, t + q) for p, q in O])
  return out


def expected_changes(q, t):
  '''Expected sum over the orbits O of R_t of min(kappa_O, |O| - kappa_O).

  Individual x of R_t is a cooperator with probability q[x], independently. The distribution of kappa_O is the
  convolution of the distributions of the individuals of O.
  '''
  total = 0.0
  for O in orbits(t):
    dist = np.ones(1)
    for i in O:
      dist = np.convolve(dist, [1 - q[i], q[i]])
    k = np.arange(len(O) + 1)
    total += float((dist * np.minimum(k, len(O) - k)).sum())
  return total


def exact_mean_asymmetry(b, beta):
  '''The mean asymmetry of the states s_1 and s_2 of the stochastic rule, by exact enumeration of s_1.

  Only the individuals of R_1 can be defectors in s_1, so s_1 is one of 2^9 states.
  '''
  s0 = np.ones((9, 9), bool)
  s0[4, 4] = False
  q0 = adoption_probability(*closed_neighborhood(s0, b), True, beta)
  mean1 = expected_changes(ball(q0, 1), 1) / 9
  mean2 = 0.0
  for bits in product((False, True), repeat=9):
    s1 = np.ones_like(s0)
    ball(s1, 1)[:] = np.reshape(bits, (3, 3))
    p = np.prod(np.where(ball(s1, 1), ball(q0, 1), 1 - ball(q0, 1)))
    q1 = adoption_probability(*closed_neighborhood(s1, b), True, beta)
    mean2 += p * expected_changes(ball(q1, 2), 2) / 25
  return mean1, mean2


@pytest.mark.parametrize('b', [B1, B2])
def test_large_selection_strength_is_the_deterministic_rule(b):
  T = 16
  det = window(square_trajectory([(0, 0)], b, T), T)
  for t, C in enumerate(stochastic_trajectory(b, 10**6, T, np.random.default_rng(1))):
    assert (C == det[t]).all()


def test_choice_frequencies_equal_the_adoption_probabilities():
  '''Frequencies of C over 4000 generations from one random state, within 5 standard errors of q_s(x, C).'''
  rng = np.random.default_rng(3)
  C = rng.random((9, 9)) < 0.5
  beta, n = 1.0, 4000
  q = adoption_probability(*closed_neighborhood(C, B1), True, beta)
  freq = np.mean([stochastic_step(C, B1, beta, rng.gumbel(size=(9, 9, 9))) for _ in range(n)], 0)
  assert (0 < q).all() and (q < 1).all()
  assert (np.abs(freq - q) <= 5 * np.sqrt(q * (1 - q) / n)).all()


def test_asymmetry_of_symmetric_states_is_zero():
  rng = np.random.default_rng(2)
  for n in (1, 2, 5, 8, 9):
    D = rng.random((n, n)) < 0.2
    S = ~np.any([np.rot90(A, k) for A in (D, D.T) for k in range(4)], 0)
    assert asymmetry_changes(S) == 0
  for t, C in enumerate(square_trajectory([(0, 0)], B1, 12)):
    assert asymmetry(C, t) == 0


def test_asymmetry_counts_changes_per_orbit():
  s3 = ball(square_trajectory([(0, 0)], B1, 3)[3], 3)
  example = s3.copy()
  for x, y in [(0, -3), (1, 1), (-3, 2)]:
    example[3 + y, 3 + x] = ~example[3 + y, 3 + x]
  assert Fraction(asymmetry_changes(example), 49) == Fraction(3, 49)
  for O in orbits(3):
    changed = s3.copy()
    for i in O:
      changed[i] = ~changed[i]
    assert asymmetry_changes(changed) == 0
    changed[O[0]] = ~changed[O[0]]
    assert asymmetry_changes(changed) == min(1, len(O) - 1)


@pytest.mark.parametrize('b', [B1, B2])
def test_theorem3_by_exact_enumeration(b):
  '''The exact mean asymmetry of s_1 and s_2 is at most the bound of Theorem 3, and the bound of Theorem 3 is at
  most the bound of Corollary 4.'''
  betas = (1, 3, 10, 30)
  mu = deviation_means(b, betas, 2)
  for beta in betas:
    bound = theorem3_bound(mu[beta])
    assert (bound <= corollary4_bound(b, beta, 2) * (1 + 1e-12)).all()
    for t, mean in enumerate(exact_mean_asymmetry(b, beta), 1):
      assert mean <= bound[t] * (1 + 1e-12), (beta, t, mean, bound[t])


def test_delta_and_lifetime():
  assert delta(B1) == Fraction(1, 10) and delta(B2) == Fraction(1, 10)
  assert lifetime([0, 0.01, 0.06, 0.02], 0.05) == 2
  assert lifetime([0, 0.05], 0.05) is None
