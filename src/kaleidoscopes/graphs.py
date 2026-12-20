'''Graphs as compressed sparse rows, and the deterministic rule on a graph in exact integer arithmetic.

A graph with n vertices has two integer arrays indptr and indices. The neighbors of vertex x are
indices[indptr[x]:indptr[x + 1]]. A weighted graph also has one positive integer weight per entry of indices.
A neighbor of weight m is counted m times.

A cooperator with k cooperating neighbors earns w + k. A defector with k cooperating neighbors earns b k. In every
generation, every individual adopts the strategy of the highest earner in the closed neighborhood. The closed
neighborhood of an individual consists of the individual and the neighbors. The payoffs are multiplied by the
common denominator of b and w, so every comparison is a comparison of integers. A ValueError is raised for a tie
between the best cooperator and the best defector of a closed neighborhood.
'''

from collections import deque
from fractions import Fraction
from math import lcm
from typing import NamedTuple

import numpy as np


class Graph(NamedTuple):
  '''A graph in compressed sparse rows, with optional integer weights of the entries.'''

  indptr: np.ndarray
  indices: np.ndarray
  weights: np.ndarray | None = None

  @property
  def n(self):
    return len(self.indptr) - 1

  def degrees(self):
    '''The number of neighbors of every vertex, with repetition for a weighted graph.'''
    if self.weights is None:
      return np.diff(self.indptr)
    return _row_sums(self.weights, self.indptr)

  def neighbors(self, x):
    return self.indices[self.indptr[x] : self.indptr[x + 1]]


def from_sets(nbrs):
  '''The graph whose vertex x has the neighbors nbrs[x], an iterable of vertices, sorted in every row.'''
  rows = [sorted(set(s)) for s in nbrs]
  indptr = np.zeros(len(rows) + 1, np.int64)
  indptr[1:] = np.cumsum([len(r) for r in rows])
  indices = np.array([v for r in rows for v in r], np.int64)
  g = Graph(indptr, indices)
  assert all(x not in r for x, r in enumerate(rows)), 'a vertex is a neighbor of itself'
  assert is_undirected(g)
  return g


def from_counts(counts):
  '''The weighted graph whose vertex x has the neighbor y with the weight counts[x][y].'''
  rows = [sorted(c.items()) for c in counts]
  indptr = np.zeros(len(rows) + 1, np.int64)
  indptr[1:] = np.cumsum([len(r) for r in rows])
  indices = np.array([y for r in rows for y, _ in r], np.int64)
  weights = np.array([c for r in rows for _, c in r], np.int64)
  return Graph(indptr, indices, weights)


def is_undirected(g):
  '''True when y is a neighbor of x exactly when x is a neighbor of y.'''
  rows = np.repeat(np.arange(g.n), np.diff(g.indptr))
  pairs = set(zip(rows.tolist(), g.indices.tolist()))
  return all((y, x) in pairs for x, y in pairs)


def subgraph(g, keep):
  '''The graph induced on the vertices x with keep[x], numbered in increasing order of x.'''
  keep = np.asarray(keep, bool)
  new = np.full(g.n, -1, np.int64)
  new[keep] = np.arange(keep.sum())
  return from_sets([[new[y] for y in g.neighbors(x) if keep[y]] for x in np.flatnonzero(keep)])


def _row_sums(v, indptr):
  '''The sum of v over every row.'''
  c = np.concatenate([[0], np.cumsum(v)])
  return c[indptr[1:]] - c[indptr[:-1]]


def _row_maxima(v, indptr, empty):
  '''The maximum of v over every row, and the value empty for a row without entries.'''
  out = np.full(len(indptr) - 1, empty, v.dtype)
  full = np.diff(indptr) > 0
  if full.any():
    out[full] = np.maximum.reduceat(v, indptr[:-1][full])
  return out


def comparison_values(w, Delta):
  '''The comparison values (w + i)/j of b for 0 <= i <= Delta and 1 <= j <= Delta, sorted.'''
  w = Fraction(w)
  return sorted({(w + i) / j for i in range(Delta + 1) for j in range(1, Delta + 1)})


def interval(w, Delta, b):
  '''The consecutive comparison values lo < b < hi on a graph whose largest number of neighbors is Delta.

  Every state is without ties for every b with lo < b < hi, and the trajectory is the same for every such b.
  '''
  b = Fraction(b)
  vals = comparison_values(w, Delta)
  assert b not in vals, f'b = {b} is a comparison value'
  return max(v for v in vals if v < b), min(v for v in vals if v > b)


def midpoint(w, Delta, lo, hi):
  '''The midpoint of lo < b < hi, for consecutive comparison values lo and hi (asserted).'''
  lo, hi = Fraction(lo), Fraction(hi)
  b = (lo + hi) / 2
  assert interval(w, Delta, b) == (lo, hi), (w, Delta, lo, hi)
  return b


def step(C, g, b, w=1):
  '''One generation of the deterministic rule on the graph g from the state C.

  C is a boolean array with True for a cooperator. The value is the next state. A ValueError is raised when the
  best cooperator and the best defector of a closed neighborhood earn the same payoff.
  '''
  b, w = Fraction(b), Fraction(w)
  L = lcm(b.denominator, w.denominator)
  bL, wL = int(b * L), int(w * L)
  c = C[g.indices].astype(np.int64)
  k = _row_sums(c if g.weights is None else c * g.weights, g.indptr)
  pay = np.where(C, wL + L * k, bL * k)
  pay_c = np.where(C, pay, -1)
  pay_d = np.where(C, -1, pay)
  best_c = np.maximum(pay_c, _row_maxima(pay_c[g.indices], g.indptr, -1))
  best_d = np.maximum(pay_d, _row_maxima(pay_d[g.indices], g.indptr, -1))
  if (best_c == best_d).any():
    raise ValueError(f'tie between a cooperator and a defector at b = {b}, w = {w}')
  return best_c > best_d


def generations(C, g, b, w=1):
  '''The states of generations 0, 1, 2, ... of the deterministic rule on g from the state C, without end.'''
  C = np.asarray(C, bool)
  while True:
    yield C
    C = step(C, g, b, w)


def last_two(C, g, b, T, w=1):
  '''The states of generations T - 1 and T of the deterministic rule on g from the state C, for T >= 1.'''
  prev = C
  for t, cur in enumerate(generations(C, g, b, w)):
    if t == T:
      return prev, cur
    prev = cur


def distances(g, sources):
  '''The graph distance of every vertex from the set sources, and -1 for a vertex in another component.'''
  d = np.full(g.n, -1, np.int64)
  q = deque(int(s) for s in sources)
  d[list(q)] = 0
  while q:
    x = q.popleft()
    for y in g.neighbors(x):
      if d[y] < 0:
        d[y] = d[x] + 1
        q.append(y)
  return d


def ball(nbr, seeds, R):
  '''The ball of graph radius R about the seeds in the graph of the neighbor function nbr.

  nbr(v) is the list of the neighbors of the point v. The values are the points in breadth-first order, the
  graph distance of every point from the seeds, and the graph induced on the points.
  '''
  index = {v: i for i, v in enumerate(seeds)}
  points, dist = list(seeds), [0] * len(seeds)
  q = deque(seeds)
  while q:
    v = q.popleft()
    if dist[index[v]] == R:
      continue
    for u in nbr(v):
      if u not in index:
        index[u] = len(points)
        points.append(u)
        dist.append(dist[index[v]] + 1)
        q.append(u)
  g = from_sets([[index[u] for u in nbr(v) if u in index] for v in points])
  return points, np.array(dist), g
