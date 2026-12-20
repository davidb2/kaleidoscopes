'''The deterministic rule on a graph with a finite group of automorphisms, computed on one vertex per orbit.

A cooperator with k cooperating neighbors earns w + k. A defector with k cooperating neighbors earns b k. In
every generation, every individual adopts the strategy of the highest earner in the closed neighborhood. A
state constant on every orbit of the group is constant on every orbit in every later generation. We
therefore store the state of one representative per orbit. The payoff of a representative is computed from
every neighbor, in the state of the orbit of the neighbor.

On a lattice with a reflection group given by integer simple roots S, the representative of an orbit is the
point x of the orbit with <x, a> >= 0 for every simple root a, the point in the closed fundamental chamber. On
a finite graph with a group of vertex permutations, the representative of an orbit is the smallest vertex.

Every comparison of payoffs is a comparison of integers. A comparison of a cooperator who earns w + i with a
defector who earns b j is a comparison of b with the value (w + i)/j.
'''

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

import numpy as np
from numba import njit, prange

from kaleidoscopes.rootlattices import reflect


@njit(parallel=True, cache=True)
def _dominant(P, S, norm2, exact):
  '''Every row x of P reflected in the simple roots S until <x, a> >= 0 for every simple root a, in place.'''
  for p in prange(P.shape[0]):
    moved = True
    while moved and exact[p]:
      moved = False
      for i in range(S.shape[0]):
        ip = 0
        for k in range(P.shape[1]):
          ip += P[p, k] * S[i, k]
        if ip < 0:
          if (2 * ip) % norm2[i] != 0:
            exact[p] = False
            break
          c = (2 * ip) // norm2[i]
          for k in range(P.shape[1]):
            P[p, k] -= c * S[i, k]
          moved = True


def dominant(P, S):
  '''The representatives in the closed fundamental chamber of the orbits of the rows of P.'''
  P = np.array(P, np.int64, ndmin=2)
  S = np.ascontiguousarray(S, np.int64)
  exact = np.ones(len(P), bool)
  _dominant(P, S, (S * S).sum(1), exact)
  assert exact.all(), 'a reflection is not integral'
  return P


def labels(P, S):
  '''The integers 2 <x, a> / <a, a> for every point x of P and every simple root a of S, asserted exact.'''
  L2 = 2 * (np.asarray(P, np.int64) @ S.T)
  norm2 = (S * S).sum(1)
  assert not (L2 % norm2).any()
  return L2 // norm2


def _find(x, K):
  '''The positions of the values x in the sorted array K, with -1 for a value not in K.'''
  if len(K) == 0:
    return np.full(len(x), -1, np.int64)
  p = np.minimum(np.searchsorted(K, x), len(K) - 1)
  return np.where(K[p] == x, p, -1)


def _same_set(A, B):
  '''True when the rows of A and the rows of B are the same set.'''
  return {tuple(r) for r in np.asarray(A).tolist()} == {tuple(r) for r in np.asarray(B).tolist()}


@dataclass
class Quotient:
  '''A graph modulo a group of automorphisms, on the orbits within distance R of the initial defectors.

  Orbit i is the orbit of the vertex reps[i]. The orbits are sorted by the distance from the initial
  defectors. The orbits start[t] to start[t + 1] - 1 have distance t. The initial defectors are the
  orbits of distance 0. Row i of indptr, indices, weights holds the orbits of the neighbors of reps[i] and the
  number of neighbors in each orbit. degree[i] is the number of neighbors of reps[i]. On a lattice, the extra
  orbit number len(reps) is the union of the orbits beyond distance R. We treat the individuals beyond
  distance R as cooperators with only cooperating neighbors. The trajectory is then exact up to generation R.
  orbit_of(P) is the array of the orbit numbers of the vertices or points P, with -1 beyond distance R.
  '''

  reps: np.ndarray
  start: np.ndarray
  indptr: np.ndarray
  indices: np.ndarray
  weights: np.ndarray
  degree: np.ndarray
  R: int
  finite: bool
  orbit_of: Callable


def lattice_quotient(lattice, S, seed, R, chunk=3_000_000):
  '''The quotient of a lattice graph by the reflection group with the simple roots S, on the orbits within
  distance R of the initial defectors seed.

  We assert the invariance of the neighbor offsets and of the initial defectors under every simple reflection.
  Every element of the group is then an automorphism of the graph. The initial state is then constant on every
  orbit. The orbits of distance t + 1 are found among the neighbors of the representatives of distance t.
  '''
  seed, S = np.array(seed, np.int64, ndmin=2), np.asarray(S, np.int64)
  assert lattice.contains(seed).all()
  for a in S:
    assert _same_set(reflect(lattice.offsets, a), lattice.offsets) and _same_set(reflect(seed, a), seed)
  d, dim = lattice.degree, lattice.dim
  assert d < 256
  # A point x within distance R + 1 has |x| <= |seed| + (R + 1) |offset|. A label 2 <x, a> / <a, a> of a
  # point in the chamber is at most 2 |x| / |a|, below base.
  radius = np.linalg.norm(seed, axis=1).max() + (R + 1) * np.linalg.norm(lattice.offsets, axis=1).max()
  base = int(2 * radius / np.sqrt((S * S).sum(1).min())) + 1
  assert base ** len(S) < 2**62
  powers = base ** np.arange(len(S), dtype=np.int64)

  def key(X):
    lab = labels(X, S)
    assert lab.min() >= 0 and lab.max() < base
    return lab @ powers

  X0 = dominant(seed, S)
  K0, first = np.unique(key(X0), return_index=True)
  shells, keys, start = [X0[first]], [K0], [0, len(K0)]
  row_len, targets, counts = [], [], []
  rows = max(1, chunk // d)
  for t in range(R + 1):
    X, K = shells[t], keys[t]
    Kp = keys[t - 1] if t else K[:0]
    fresh_keys, fresh_points, row_keys = [], [], []
    for s in range(0, len(X), rows):
      Y = dominant(lattice.neighbors(X[s : s + rows]).reshape(-1, dim), S)
      k = key(Y)
      if t < R:
        u, i = np.unique(k, return_index=True)
        new = (_find(u, K) < 0) & (_find(u, Kp) < 0)
        fresh_keys.append(u[new])
        fresh_points.append(Y[i[new]])
      k = np.sort(k.reshape(-1, d), axis=1)
      distinct = np.ones(k.shape, bool)
      distinct[:, 1:] = k[:, 1:] != k[:, :-1]
      at = np.flatnonzero(distinct)
      row_keys.append(k.ravel()[at])
      counts.append(np.diff(np.append(at, k.size)).astype(np.uint8))
      row_len.append(distinct.sum(1))
    Kn = K[:0]
    if t < R:
      Kn, i = np.unique(np.concatenate(fresh_keys), return_index=True)
      shells.append(np.concatenate(fresh_points)[i])
      keys.append(Kn)
      start.append(start[-1] + len(Kn))
    row_keys = np.concatenate(row_keys)
    target = np.full(len(row_keys), -1, np.int64)
    for Ks, s0 in ((Kp, start[max(t - 1, 0)]), (K, start[t]), (Kn, start[t + 1])):
      p = _find(row_keys, Ks)
      target[p >= 0] = s0 + p[p >= 0]
    assert t == R or (target >= 0).all()
    targets.append(target)
  n = start[-1]
  indices = np.concatenate(targets)
  indices[indices < 0] = n
  weights = np.concatenate(counts)
  indptr = np.concatenate([[0], np.cumsum(np.concatenate(row_len))]).astype(np.int64)
  assert (np.add.reduceat(weights.astype(np.int64), indptr[:-1]) == d).all()
  all_keys = np.concatenate(keys)
  order = np.argsort(all_keys)
  sorted_keys = all_keys[order]

  def orbit_of(P):
    P = np.array(P, np.int64, ndmin=2)
    out = np.full(len(P), -1, np.int64)
    inside = np.flatnonzero(lattice.contains(P))
    lab = labels(dominant(P[inside], S), S)
    small = (lab < base).all(1)
    p = _find(lab[small] @ powers, sorted_keys)
    out[inside[small]] = np.where(p >= 0, order[p], -1)
    return out

  reps = np.concatenate(shells)
  degree = np.full(n + 1, d, np.int64)
  indices = indices.astype(np.int32)
  return Quotient(reps, np.array(start), indptr, indices, weights, degree, R, False, orbit_of)


def graph_quotient(n, edges, perms, seed):
  '''The quotient of the graph with the vertices 0 to n - 1 and the given edges by the group generated by the
  vertex permutations perms, with the initial defectors seed.

  The representative of an orbit is the smallest vertex of the orbit. With perms = [] the quotient is the
  graph.
  '''
  smallest = np.arange(n)
  while True:
    smaller = smallest.copy()
    for sigma in perms:
      np.minimum(smaller, smaller[sigma], out=smaller)
    if (smaller == smallest).all():
      break
    smallest = smaller
  reps, orbit = np.unique(smallest, return_inverse=True)
  assert (np.isin(np.arange(n), seed) == np.isin(orbit, orbit[seed])).all(), 'seed is not a union of orbits'
  neighbors = [[] for _ in range(n)]
  for x, y in edges:
    neighbors[x].append(y)
    neighbors[y].append(x)
  rows = [np.unique(orbit[neighbors[r]], return_counts=True) for r in reps]
  dist = np.full(len(reps), -1)
  dist[orbit[seed]] = 0
  frontier, t = np.unique(orbit[seed]), 0
  while len(frontier):
    t += 1
    nxt = np.unique(np.concatenate([rows[i][0] for i in frontier]))
    frontier = nxt[dist[nxt] < 0]
    dist[frontier] = t
  assert (dist >= 0).all(), 'the graph is not connected'
  order = np.argsort(dist, kind='stable')
  rank = np.empty_like(order)
  rank[order] = np.arange(len(order))
  rows = [rows[i] for i in order]
  R = int(dist.max())
  return Quotient(
    reps[order],
    np.searchsorted(dist[order], np.arange(R + 2)),
    np.concatenate([[0], np.cumsum([len(nb) for nb, _ in rows])]).astype(np.int64),
    np.concatenate([rank[nb] for nb, _ in rows]).astype(np.int32),
    np.concatenate([c for _, c in rows]).astype(np.uint8),
    np.array([len(neighbors[r]) for r in reps[order]] + [0], np.int64),
    R,
    True,
    lambda v: rank[orbit[v]],
  )


@njit(parallel=True, cache=True)
def _best(m, indptr, indices, weights, D, k, best):
  '''The number k[x] of cooperating neighbors of every orbit x < m, and in best[x] the largest k of a
  cooperator and the largest k of a defector in the closed neighborhood of x, with -1 for none.'''
  for x in prange(m):
    s = 0
    for e in range(indptr[x], indptr[x + 1]):
      if not D[indices[e]]:
        s += weights[e]
    k[x] = s
  for x in prange(m):
    kc, kd = -1, -1
    if D[x]:
      kd = k[x]
    else:
      kc = k[x]
    for e in range(indptr[x], indptr[x + 1]):
      y = indices[e]
      if D[y]:
        kd = max(kd, k[y])
      else:
        kc = max(kc, k[y])
    best[x, 0] = kc
    best[x, 1] = kd


def trajectory(Q, b, T, w=1, keep=()):
  '''The trajectory of the deterministic rule on the quotient Q up to generation T.

  The result is (D, (lo, hi)). D[t] is the boolean array of the defecting orbits at generation t, for every t
  in keep. lo < b < hi is the open interval between the nearest values (w + i)/j of the comparisons of the
  trajectory, with None for a missing bound. Every b in the interval has the same trajectory up to generation
  T. A ValueError is raised when the best cooperator and the best defector of a closed neighborhood earn the
  same payoff.
  '''
  b, w = Fraction(b), Fraction(w)
  assert Q.finite or T <= Q.R
  L = lcm(b.denominator, w.denominator)
  bL, wL = int(b * L), int(w * L)
  n = len(Q.reps)
  D = np.zeros(n + 1, bool)
  D[: Q.start[1]] = True
  k = Q.degree.copy()
  best = np.empty((n, 2), np.int64)
  dmax = int(Q.degree.max())
  compared = np.zeros((dmax + 1, dmax + 1), bool)
  out = {0: D[:n].copy()} if 0 in keep else {}
  for t in range(T):
    # The defectors of generation t are within distance t. We update only the orbits within distance t + 1.
    m = int(Q.start[min(t + 2, len(Q.start) - 1)])
    _best(m, Q.indptr, Q.indices, Q.weights, D, k, best)
    kc, kd = best[:m, 0], best[:m, 1]
    mixed = (kc >= 0) & (kd >= 0)
    compared[kc[mixed], kd[mixed]] = True
    pay_c, pay_d = wL + L * kc[mixed], bL * kd[mixed]
    if (pay_c == pay_d).any():
      raise ValueError(f'tie between a cooperator and a defector at b = {b}, w = {w}')
    new = kc < 0
    new[mixed] = pay_d > pay_c
    D[:m] = new
    if t + 1 in keep:
      out[t + 1] = D[:n].copy()
  values = {(w + int(i)) / int(j) for i, j in zip(*np.nonzero(compared))}
  lo = max((x for x in values if x < b), default=None)
  hi = min((x for x in values if x > b), default=None)
  return out, (lo, hi)


def plane(Q, u, v, m):
  '''The orbit numbers of the points A u + C v of a lattice for -m <= A, C <= m, as an array with the entry
  [A + m, C + m] for the point A u + C v.

  The entry is -1 for a point outside the lattice or beyond distance R.
  '''
  A = np.arange(-m, m + 1)
  P = A[:, None, None] * np.asarray(u) + A[None, :, None] * np.asarray(v)
  return Q.orbit_of(P.reshape(-1, P.shape[-1])).reshape(len(A), len(A))


def plane_pixels(index, px=900):
  '''A picture of px by px pixels of the points of a plane with square cells.

  index[A + m, C + m] is the value of the point at (A, C), with A to the right and C up. The value 4 is the
  value of a point without an individual. Every pixel has the value of the nearest point. The points are
  turned by pi/4 when the turned points fit into a smaller square.
  '''
  m = (len(index) - 1) // 2
  A, C = np.nonzero(index < 4)
  A, C = A - m, C - m
  best = None
  for rot in (0.0, np.pi / 4):
    x, y = A * np.cos(rot) - C * np.sin(rot), A * np.sin(rot) + C * np.cos(rot)
    half = max(np.abs(x).max(), np.abs(y).max()) + 0.75
    if best is None or half < best[0] - 1e-9:
      best = (half, rot)
  half, rot = best
  g = ((np.arange(px) + 0.5) / px * 2 - 1) * half
  x, y = np.meshgrid(g, -g)
  a, c = x * np.cos(rot) + y * np.sin(rot), -x * np.sin(rot) + y * np.cos(rot)
  A, C = np.ceil(a - 0.5).astype(np.int64), np.ceil(c - 0.5).astype(np.int64)
  inside = (np.abs(A) <= m) & (np.abs(C) <= m)
  out = np.full(x.shape, 4, np.uint8)
  out[inside] = index[A[inside] + m, C[inside] + m]
  return out
