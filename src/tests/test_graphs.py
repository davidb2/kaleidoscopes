'''The rule on a graph in compressed sparse rows equals the rule on the square lattice, and ties raise an error.'''

from fractions import Fraction
from itertools import pairwise

import numpy as np
import pytest

from kaleidoscopes import graphs as G
from kaleidoscopes import lattice
from kaleidoscopes import tilings as TL


def window_graph(H, W):
  '''The H x W window of Z^2 with eight neighbors. Individual r * W + c sits at row r and column c.'''
  nb = []
  for r in range(H):
    for c in range(W):
      nb.append([(r + a) * W + c + e for a in (-1, 0, 1) for e in (-1, 0, 1)
                 if (a or e) and 0 <= r + a < H and 0 <= c + e < W])
  return G.from_sets(nb)


def midpoints(w, Delta, lo, hi):
  '''The midpoints of the intervals between consecutive comparison values inside lo < b < hi.'''
  vals = [v for v in G.comparison_values(w, Delta) if lo <= v <= hi]
  return [(x + y) / 2 for x, y in pairwise(vals)]


@pytest.mark.parametrize('w', [Fraction(1), Fraction(3, 2)])
@pytest.mark.parametrize('defectors', [[(0, 0)], [(0, 0), (1, 0)], [(0, 0), (1, 1), (-1, 2)]])
def test_graph_rule_equals_lattice_rule(w, defectors):
  '''On a window of Z^2 with a margin of two cooperators on every side, both rules have the same states.'''
  T = 8
  for b in midpoints(w, 8, Fraction(1), Fraction(3)):
    traj = lattice.square_trajectory(defectors, b, T, w)
    H, W = traj[0].shape
    g = window_graph(H + 4, W + 4)
    C = np.pad(traj[0], 2, constant_values=True).reshape(-1)
    for t in range(1, T + 1):
      C = G.step(C, g, b, w)
      assert np.array_equal(C.reshape(H + 4, W + 4)[2:-2, 2:-2], traj[t]), (b, t)


def test_tie_raises():
  '''At b = 9/8 and w = 1, a single defector and a cooperator with eight cooperating neighbors both earn 9.'''
  g = TL.square_board(9)
  C = np.ones(81, bool)
  C[40] = False
  with pytest.raises(ValueError, match='tie'):
    G.step(C, g, Fraction(9, 8), 1)


def test_interval_and_midpoint():
  assert G.interval(1, 8, Fraction(19, 10)) == (Fraction(9, 5), Fraction(2))
  assert G.midpoint(5, 15, Fraction(9, 4), Fraction(16, 7)) == Fraction(127, 56)
  with pytest.raises(AssertionError):
    G.midpoint(1, 8, Fraction(9, 5), Fraction(3))


def test_weighted_rule_counts_repetitions():
  '''A vertex with the neighbor y of weight 3 counts y three times in the number of cooperating neighbors.'''
  g = G.from_counts([{1: 3}, {0: 1}])
  C = np.array([False, True])
  assert np.array_equal(G.step(C, g, Fraction(1, 2), 1), [False, False])
  assert np.array_equal(G.step(C, g, Fraction(1, 4), 1), [True, True])


def test_ball_layers():
  '''The tiling by squares and octagons has 8 r tiles at graph distance r >= 1 from an octagon. The triangular
  lattice with 12 neighbors has 18 r - 6 vertices at graph distance r >= 1 from a vertex.'''
  for nbr, size in ((TL.squares_octagons_neighbors, lambda r: 8 * r), (TL.triangular12_neighbors, lambda r: 18 * r - 6)):
    _, dist, g = G.ball(nbr, [(0, 0)], 12)
    assert G.is_undirected(g)
    assert [int((dist == r).sum()) for r in range(1, 12)] == [size(r) for r in range(1, 12)]
