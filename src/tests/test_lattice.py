'''Checks of the deterministic rule on Z^2 and on Z^d, and of the expanding front P_t.'''

from fractions import Fraction
from itertools import product

import numpy as np
import pytest

from kaleidoscopes import graphs as G
from kaleidoscopes.front import blocks, front, front_power, front_row, theorem_interval
from kaleidoscopes.lattice import (
  comparison_values,
  defector_count,
  orthant_trajectory,
  square_trajectory,
  triangular_trajectory,
  unfold,
)
from kaleidoscopes.tilings import triangular12_neighbors


def test_front_small_t():
  '''P_1, P_2, P_3, and P_4 written out, and the blocks of P_8.'''
  assert front(1) == {-1, 0, 1}
  assert front(2) == set(range(-2, 3))
  assert front(3) == {-3, -2, -1, 1, 2, 3}
  assert front(4) == set(range(-4, 5))
  assert blocks(8) == [(-6, 2), (-2, 2), (2, 2), (6, 2)]


def test_no_ties_on_the_square_lattice():
  '''No comparison value lies strictly between 1.8 and 2. The endpoints 1.8 and 2 are comparison values.'''
  values = comparison_values(1, 8)
  lo, hi = theorem_interval(2, 1)
  assert (lo, hi) == (Fraction(9, 5), Fraction(2))
  assert lo in values and hi in values
  assert not any(lo < v < hi for v in values)


def test_tie_raises():
  '''At b = 9/5 a cooperator and a defector of one closed neighborhood earn 9 in generation 1.'''
  with pytest.raises(ValueError):
    square_trajectory([(0, 0)], Fraction(9, 5), 2)


@pytest.mark.parametrize('b', [Fraction(181, 100), Fraction(19, 10), Fraction(199, 100)])
def test_front_theorem_on_the_square_lattice(b):
  '''For t <= 64, the rows y = t and y = t - 1 of generation t equal P_t, and no defector lies above y = t.'''
  T = 64
  c = T + 3
  for t, C in enumerate(square_trajectory([(0, 0)], b, T)[1:], 1):
    P = front_row(t, c)
    assert np.array_equal(~C[c + t, : 2 * c + 1], P)
    assert np.array_equal(~C[c + t - 1, : 2 * c + 1], P)
    assert C[c + t + 1 :].all()


def test_orthant_engine_on_the_square_lattice():
  '''The Z^d engine at d = 2 equals the Z^2 engine, for t <= 40.'''
  T, b = 40, Fraction(19, 10)
  c = T + 3
  square = square_trajectory([(0, 0)], b, T)
  for t, C in orthant_trajectory(2, b, T):
    n = t + 1
    assert np.array_equal(unfold(C), square[t][c - n : c + n + 1, c - n : c + n + 1])
    assert defector_count(C) == (~square[t]).sum()


def brute_step(D, b, w, d):
  '''The defectors of the next generation on Z^d from the finite set D of defectors, by a loop over points.'''
  box = list(product((-1, 0, 1), repeat=d))

  def nbhd(x):
    return [tuple(p + e for p, e in zip(x, o)) for o in box]

  def payoff(x):
    k = sum(y not in D for y in nbhd(x) if y != x)
    return b * k if x in D else w + k

  new = set()
  for x in {y for z in D for y in nbhd(z)}:
    best = {True: -1, False: -1}
    for y in nbhd(x):
      best[y in D] = max(best[y in D], payoff(y))
    assert best[True] != best[False]
    if best[True] > best[False]:
      new.add(x)
  return new


@pytest.mark.parametrize('b', [Fraction(271, 170), Fraction(51, 29)])
def test_orthant_engine_against_brute_force_on_the_cube(b):
  '''The Z^d engine at d = 3 equals a direct loop over the points of Z^3, for t <= 6.'''
  D = {(0, 0, 0)}
  for t, C in orthant_trajectory(3, b, 6):
    if t:
      D = brute_step(D, b, 1, 3)
    U = unfold(~C)
    assert D == {tuple(int(v) - t - 1 for v in x) for x in np.argwhere(U)}
    assert defector_count(C) == len(D)


def test_level_t_on_the_cube():
  '''On Z^3 at w = 1 and 27/17 < b < 8/5, the level t of generation t equals P_t^2, for t <= 32.'''
  for t, C in orthant_trajectory(3, Fraction(271, 170), 32):
    if t:
      assert np.array_equal(unfold(~C[..., t]), front_power(t, t + 1, 2))


def test_triangular_lattice_against_the_graph_rule():
  '''The array rule on the triangular lattice with twelve neighbors equals the rule on the graph of the lattice.

  The initial defectors are the three corners of one triangle, as in Fig. S1b. The graph has a margin of four
  points around the window of the array, so every individual within two points of a defector has twelve neighbors.
  Every state is invariant under the reflection (i, j) -> (j, i) and the rotation (i, j) -> (1 - i - j, i).
  '''
  b, w, T = Fraction(181, 84), 3, 12
  traj = triangular_trajectory([(0, 0), (1, 0), (0, 1)], b, T, w)
  c = (traj[0].shape[0] - 1) // 2
  m = c + 4
  pts = [(i, j) for i in range(-m, m + 1) for j in range(-m, m + 1)]
  idx = {p: k for k, p in enumerate(pts)}
  g = G.from_sets([{idx[q] for q in triangular12_neighbors(p) if q in idx} for p in pts])
  inner = (slice(4, 4 + 2 * c + 1), slice(4, 4 + 2 * c + 1))
  C = np.pad(traj[0], 4, constant_values=True).ravel()
  for t in range(1, T + 1):
    C = G.step(C, g, b, w)
    A = C.reshape(2 * m + 1, 2 * m + 1)
    assert np.array_equal(A[inner], traj[t]) and A.sum() - A[inner].sum() == A.size - A[inner].size
    assert np.array_equal(traj[t], traj[t].T)
    i, j = np.nonzero(~traj[t])
    assert (~traj[t][c + 1 - (i - c) - (j - c), i]).all()

