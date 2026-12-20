'''The stochastic rule on the square lattice Z^2 with eight neighbors, the asymmetry, and the bounds of Theorem 3
and Corollary 4.

A cooperator with k cooperating neighbors earns w + k. A defector with k cooperating neighbors earns b k. In one
generation of the stochastic rule with selection strength beta, every individual x independently chooses one
member y of the closed neighborhood of x with probability proportional to exp(beta pi(y)) and adopts the strategy
of y. We sample the choice by the Gumbel-max method. Individual x chooses the member y with the largest value of
beta pi(y) + g, where g = -log(-log(1 - U)) is a standard Gumbel variable from a uniform variable U in [0, 1)
drawn for the pair (x, y).

A state is a boolean array with True for a cooperator. A trajectory of T generations has one defector at
the origin in generation 0. The window of the trajectory is the square [-(T + 2), T + 2]^2 with the origin at the center. In every
generation, we draw the uniform variables of the whole window. In generation t, every defector of the previous
state is in R_{t-1} = [-(t - 1), t - 1]^2. An individual outside R_t has only cooperators in the closed
neighborhood and adopts C. The choice of an individual of R_t depends only on the strategies of R_{t+2}. We
therefore compute generation t on the square R_{t+2} as a torus. The trajectory equals the trajectory on Z^2.
'''

from fractions import Fraction

import numpy as np

from kaleidoscopes.lattice import square_trajectory

SHIFTS = [(dy, dx) for dy in (-1, 0, 1) for dx in (-1, 0, 1)]  # order of the members of a closed neighborhood
DELTA = 8  # number of neighbors of an individual


def V(r):
  '''Number of individuals at graph distance at most r from one individual of the square lattice.'''
  return (2 * r + 1) ** 2


def gumbel(U):
  '''Standard Gumbel variables -log(-log(1 - U)) from uniform variables U in [0, 1).'''
  return -np.log(-np.log(1 - U))


def payoffs(C, b, w=1):
  '''Payoff of every individual of the state C on a torus window, in floating point.'''
  k = sum(np.roll(C, s, (0, 1)).astype(np.int64) for s in SHIFTS if s != (0, 0))
  return np.where(C, w + k, float(b) * k)


def closed_neighborhood(C, b, w=1):
  '''Payoffs P and strategies N of the closed neighborhoods of a state C on a torus window.

  P[k] and N[k] belong to the member x - SHIFTS[k] of the closed neighborhood of individual x.
  '''
  pay = payoffs(C, b, w)
  P = np.stack([np.roll(pay, s, (0, 1)) for s in SHIFTS])
  N = np.stack([np.roll(C, s, (0, 1)) for s in SHIFTS])
  return P, N


def stochastic_step(C, b, beta, g, w=1):
  '''One generation of the stochastic rule from the state C with the Gumbel draws g of shape (9,) + C.shape.

  Draw g[k] belongs to the member x - SHIFTS[k] of the closed neighborhood of individual x.
  '''
  P, N = closed_neighborhood(C, b, w)
  return np.take_along_axis(N, (beta * P + g).argmax(0)[None], 0)[0]


def stochastic_trajectory(b, beta, T, rng, w=1):
  '''The states of generations 0 to T of one trajectory from one defector at the origin, one state at a time.

  The window has 2 T + 5 rows and 2 T + 5 columns, with the origin at index T + 2. In every generation, the
  uniform variables of the whole window are one array of shape (9, 2 T + 5, 2 T + 5) from the generator rng.
  '''
  m = T + 2
  C = np.ones((2 * m + 1, 2 * m + 1), bool)
  C[m, m] = False
  yield C
  for t in range(1, T + 1):
    U = rng.random((9,) + C.shape)
    R = slice(m - t - 2, m + t + 3)
    C = C.copy()
    C[R, R] = stochastic_step(C[R, R], b, beta, gumbel(U[:, R, R]), w)
    assert np.count_nonzero(~C) == np.count_nonzero(~ball(C, t))
    yield C


def ball(C, t):
  '''The individuals of R_t = [-t, t]^2 in a state C on a window with the origin at the center.'''
  m = C.shape[0] // 2
  return C[m - t : m + t + 1, m - t : m + t + 1]


def asymmetry_changes(S):
  '''Sum over the orbits O of min(kappa_O, |O| - kappa_O) for a square array S with the origin at the center.

  The orbits are the orbits of the group I_2(4) of the eight symmetries of the square. The sum is the smallest
  number of individuals of S who must change strategy to reach a symmetric state. An individual of an orbit O
  appears 8 / |O| times among the eight images of S under the group. Hence the sum over the individuals of
  min(defectors, cooperators) among the eight images is 8 times the sum over the orbits.
  '''
  D = ~S
  n = np.zeros(S.shape, np.int8)
  for A in (D, D.T):
    for k in range(4):
      n += np.rot90(A, k)
  total = int(np.minimum(n, 8 - n).sum())
  assert total % 8 == 0
  return total // 8


def asymmetry(C, t):
  '''The asymmetry alpha of a state C of generation t, as a Fraction.'''
  S = ball(C, t)
  return Fraction(asymmetry_changes(S), S.size)


def adoption_probability(P, N, S, beta):
  '''Probability q_s(x, S(x)) of the adoption of the strategy S(x) by individual x, for every individual x.

  P and N are the arrays of closed_neighborhood for the state s. The exponentials are taken relative to the
  highest payoff of the closed neighborhood.
  '''
  E = np.exp(beta * (P - P.max(0)))
  return (E * (N == S)).sum(0) / E.sum(0)


def deviation_means(b, betas, T, w=1):
  '''The numbers mu_0, ..., mu_{T-1} for every beta of betas.

  The deterministic trajectory s_0, s_1, ... has one defector at the origin in s_0. mu_u is the expected number
  of individuals with a new strategy other than the strategy in s_{u+1}, after one generation of the stochastic
  rule from s_u.
  '''
  states = square_trajectory([(0, 0)], b, T, w)
  c, m = T + 3, T + 2
  s = [S[c - m : c + m + 1, c - m : c + m + 1] for S in states]
  mu = {beta: np.zeros(T) for beta in betas}
  for u in range(T):
    P, N = closed_neighborhood(s[u], b, w)
    for beta in betas:
      mu[beta][u] = adoption_probability(P, N, ~s[u + 1], beta).sum()
  return mu


def theorem3_bound(mu):
  '''Right side of Theorem 3 on the square lattice for t = 0, ..., T, from mu_0, ..., mu_{T-1}.

  The value for t >= 1 is (1 / |R_t|) sum_{u < t} mu_u V(2 (t - 1 - u)) with |R_t| = V(t). The value for t = 0
  is 0.
  '''
  B = np.zeros(len(mu) + 1)
  for t in range(1, len(mu) + 1):
    u = np.arange(t)
    B[t] = float((mu[:t] * V(2 * (t - 1 - u))).sum()) / V(t)
  return B


def delta(b, w=1):
  '''The smallest value delta of |w + i - b j| over the integers 0 <= i <= DELTA and 0 <= j <= DELTA.'''
  b, w = Fraction(b), Fraction(w)
  return min(abs(w + i - b * j) for i in range(DELTA + 1) for j in range(DELTA + 1))


def corollary4_bound(b, beta, T, w=1):
  '''Right side of Corollary 4 on the square lattice for t = 0, ..., T, DELTA exp(-beta delta) sum_{u<t} V(2u).'''
  S = np.cumsum([0] + [V(2 * u) for u in range(T)])
  return DELTA * np.exp(-beta * float(delta(b, w))) * S


def lifetime(curve, eps):
  '''The eps-lifetime, the first generation t with curve[t] > eps, or None when curve[t] <= eps for every t.'''
  hit = np.nonzero(np.asarray(curve) > eps)[0]
  return int(hit[0]) if len(hit) else None
