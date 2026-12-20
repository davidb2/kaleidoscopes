'''The orbit engine equals a direct computation on every vertex of the graph.

In the direct computation, we store every point of a ball of radius T + 2 about the initial defectors, compare
the payoffs of the best cooperator and the best defector of every closed neighborhood, and use no group. A
neighbor beyond the ball is left out. Up to generation T, no state depends on a neighbor beyond the ball.
'''

from fractions import Fraction
from math import lcm

import numpy as np
import pytest

from kaleidoscopes import orbits as O
from kaleidoscopes import rootlattices as R


def ball(lattice, seed, radius):
  '''The points within distance radius of seed, the distances, and the neighbor table with -1 beyond the
  ball.'''
  dist = {tuple(p): 0 for p in seed}
  frontier = [tuple(p) for p in seed]
  for t in range(1, radius + 1):
    found = []
    for q in map(tuple, lattice.neighbors(np.array(frontier)).reshape(-1, lattice.dim).tolist()):
      if q not in dist:
        dist[q] = t
        found.append(q)
    frontier = found
  index = {p: i for i, p in enumerate(dist)}
  points = np.array(list(dist), np.int64)
  table = [[index.get(q, -1) for q in map(tuple, nb)] for nb in lattice.neighbors(points).tolist()]
  return points, np.array(list(dist.values())), np.array(table)


def direct(table, initial, b, T, w=1):
  '''Every state of the deterministic rule on the graph of the neighbor table, and the compared values.'''
  b, w = Fraction(b), Fraction(w)
  L = lcm(b.denominator, w.denominator)
  n = len(table)
  closed = np.concatenate([np.arange(n)[:, None], table], 1)
  real = closed >= 0
  closed = np.where(real, closed, 0)
  D = np.zeros(n, bool)
  D[initial] = True
  states, values = [D], set()
  for _ in range(T):
    k = (real[:, 1:] & ~D[closed[:, 1:]]).sum(1)
    pay = np.where(D, int(b * L) * k, int(w * L) + L * k)
    best_c = np.where(real & ~D[closed], pay[closed], -1).max(1)
    best_d = np.where(real & D[closed], pay[closed], -1).max(1)
    mixed = (best_c >= 0) & (best_d >= 0)
    assert (best_c[mixed] != best_d[mixed]).all()
    pairs = zip(best_c[mixed].tolist(), best_d[mixed].tolist())
    values |= {Fraction(c, L) / Fraction(d, int(b * L)) for c, d in pairs}
    D = (best_c < 0) | (mixed & (best_d > best_c))
    states.append(D)
  return states, values


def interval(values, b):
  '''The open interval between the nearest values below and above b.'''
  return max((x for x in values if x < b), default=None), min((x for x in values if x > b), default=None)


CASES = [
  ('diamond', R.diamond(), 'D3', [(0, 0, 0)], 12, Fraction(11, 6)),
  ('A4', R.root_lattice('A4'), 'A4', [(0,) * 5], 8, Fraction(287, 176)),
  ('Z4 80', R.cubic4(80), 'B4', [(0,) * 4], 4, Fraction(2107, 1612)),
  ('Z4 8', R.cubic4(8), 'D4', R.HALF_EVEN, 8, Fraction(55, 42)),
  ('D4', R.root_lattice('D4'), 'F4', [(0,) * 4], 5, Fraction(265, 154)),
  ('E6', R.root_lattice('E6'), 'E6', [(0,) * 8], 2, Fraction(3181, 2220)),
]


@pytest.mark.parametrize('name, lattice, group, seed, T, b', CASES, ids=[c[0] for c in CASES])
def test_lattice_quotient_equals_direct(name, lattice, group, seed, T, b):
  '''Every state up to generation T and the interval of b on the lattices of Fig. S4.'''
  Q = O.lattice_quotient(lattice, R.simple_roots(group), seed, T)
  D, (lo, hi) = O.trajectory(Q, b, T, keep=range(T + 1))
  points, dist, table = ball(lattice, seed, T + 2)
  states, values = direct(table, np.flatnonzero(dist == 0), b, T)
  inside = dist <= T
  orbit = Q.orbit_of(points[inside])
  assert (orbit >= 0).all() and (Q.orbit_of(points[dist == T + 1]) < 0).all()
  for t in range(T + 1):
    assert (D[t][orbit] == states[t][inside]).all()
  assert (lo, hi) == interval(values, b)


def test_sphere_quotient_equals_direct():
  '''Every state up to generation 40 and the interval of b on the sphere with nu = 4 and the group H_3.'''
  X, edges, corners = R.sphere(4)
  sigma = R.mirrors(X, edges, corners)
  assert len(X) == 162 and len(sigma) == 15 and R.group_order(sigma, corners) == 120
  Q = O.graph_quotient(len(X), edges, sigma, corners)
  table = np.full((len(X), 6), -1)
  for v in range(len(X)):
    nb = np.concatenate([edges[edges[:, 0] == v, 1], edges[edges[:, 1] == v, 0]])
    table[v, : len(nb)] = nb
  orbit = Q.orbit_of(np.arange(len(X)))
  for b in (Fraction(29, 12), Fraction(19, 10), Fraction(13, 10), Fraction(31, 10)):
    D, iv = O.trajectory(Q, b, 40, keep=range(41))
    states, values = direct(table, corners, b, 40)
    assert all((D[t][orbit] == states[t]).all() for t in range(41))
    assert iv == interval(values, b)


def test_roots_and_representatives():
  '''The number of roots, and one representative in the chamber for the points of an orbit.'''
  sizes = {'D3': 12, 'A4': 20, 'B4': 32, 'D4': 24, 'F4': 48, 'E6': 72, 'E7': 126, 'E8': 240}
  rng = np.random.default_rng(1)
  for name, size in sizes.items():
    S = R.simple_roots(name)
    assert len(R.roots(S)) == size
    x = rng.integers(-5, 6, (200, len(S))) @ S
    y = O.dominant(x, S)
    assert (O.labels(y, S) >= 0).all() and ((x * x).sum(1) == (y * y).sum(1)).all()
    for a in S:
      assert (O.dominant(R.reflect(x, a), S) == y).all()


def test_tie_raises():
  '''A value of b equal to a compared value (w + i)/j.'''
  Q = O.lattice_quotient(R.root_lattice('A4'), R.simple_roots('A4'), [(0,) * 5], 8)
  with pytest.raises(ValueError):
    O.trajectory(Q, Fraction(21, 20), 8)
