'''The deterministic rule on the square lattice Z^2, on the lattice Z^d, and on the triangular lattice, in exact
integer arithmetic.

A cooperator with k cooperating neighbors earns w + k. A defector with k cooperating neighbors earns b k. In
every generation, every individual adopts the strategy of the highest earner in the closed neighborhood. The
closed neighborhood of an individual consists of the individual and the neighbors. On Z^2, an individual has eight neighbors. On Z^d, two individuals at
distinct points are neighbors if every coordinate differs by at most one, so an individual has 3^d - 1
neighbors. The payoffs are multiplied by the common denominator of b and w, so every comparison is a
comparison of integers.
'''

from fractions import Fraction
from math import lcm

import numpy as np

SHIFTS = [(dy, dx) for dy in (-1, 0, 1) for dx in (-1, 0, 1)]


def _shifted(P, H, W):
  '''The nine arrays P[y + dy, x + dx] of a padded array P, for every shift (dy, dx) of SHIFTS.'''
  return [P[1 + dy : 1 + dy + H, 1 + dx : 1 + dx + W] for dy, dx in SHIFTS]


def step(C, b, w=1):
  '''One generation of the rule on a window of Z^2 surrounded by cooperators.

  C is a boolean array with True for a cooperator. The value is the next array. A ValueError is raised when the
  best cooperator and the best defector of a closed neighborhood earn the same payoff.
  '''
  b, w = Fraction(b), Fraction(w)
  L = lcm(b.denominator, w.denominator)
  bL, wL = int(b * L), int(w * L)
  H, W = C.shape
  P = np.pad(C, 1, constant_values=True).astype(np.int64)
  k = sum(_shifted(P, H, W)) - P[1:-1, 1:-1]
  pay = np.where(C, wL + L * k, bL * k)
  best_c = np.max(_shifted(np.pad(np.where(C, pay, -1), 1, constant_values=wL + 8 * L), H, W), 0)
  best_d = np.max(_shifted(np.pad(np.where(C, -1, pay), 1, constant_values=-1), H, W), 0)
  if (best_c == best_d).any():
    raise ValueError(f'tie between a cooperator and a defector at b = {b}, w = {w}')
  return best_c > best_d


def square_trajectory(defectors, b, T, w=1):
  '''The deterministic trajectory on Z^2 from the initial defectors at the points (x, y) of defectors.

  The value is the list of the boolean cooperator arrays of generations 0 to T. Array entry [c + y, c + x] is the
  individual at (x, y), for -c <= y <= c and -c <= x <= c + 1 with c = T + 3. The window is large enough when
  no defector reaches the edge of the window. The condition on the edge is asserted.
  '''
  c = T + 3
  C = np.ones((2 * c + 1, 2 * c + 2), bool)
  for x, y in defectors:
    C[c + y, c + x] = False
  out = [C]
  for _ in range(T):
    C = step(C, b, w)
    assert C[0].all() and C[-1].all() and C[:, 0].all() and C[:, -1].all()
    out.append(C)
  return out


TRIANGULAR12 = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1))


def triangular_step(C, b, w=1, offsets=TRIANGULAR12):
  '''One generation of the rule on a window of the triangular lattice surrounded by cooperators.

  Array entry [c + i, c + j] is the individual at the point i + j e^{i pi/3}. The neighbors of the point (i, j)
  are the points (i + a, j + e) for the offsets (a, e). The default offsets are the 12 nearest points. A
  ValueError is raised when the best cooperator and the best defector of a closed neighborhood earn the same
  payoff.
  '''
  b, w = Fraction(b), Fraction(w)
  L = lcm(b.denominator, w.denominator)
  bL, wL = int(b * L), int(w * L)
  r = max(max(abs(a), abs(e)) for a, e in offsets)
  H, W = C.shape
  shifts = [(0, 0)] + list(offsets)

  def shifted(P):
    return [P[r + a : r + a + H, r + e : r + e + W] for a, e in shifts]

  k = sum(shifted(np.pad(C, r, constant_values=True).astype(np.int64))[1:])
  pay = np.where(C, wL + L * k, bL * k)
  best_c = np.max(shifted(np.pad(np.where(C, pay, -1), r, constant_values=wL + len(offsets) * L)), 0)
  best_d = np.max(shifted(np.pad(np.where(C, -1, pay), r, constant_values=-1)), 0)
  if (best_c == best_d).any():
    raise ValueError(f'tie between a cooperator and a defector at b = {b}, w = {w}')
  return best_c > best_d


def triangular_trajectory(defectors, b, T, w=1, offsets=TRIANGULAR12):
  '''The deterministic trajectory on the triangular lattice from the initial defectors at the points (i, j).

  The value is the list of the boolean cooperator arrays of generations 0 to T. Array entry [c + i, c + j] is the
  individual at i + j e^{i pi/3}, for |i| <= c and |j| <= c with c = r T + 3. The number r is the largest
  coordinate of an offset in absolute value. The window is large enough when no defector comes within r of the
  edge of the window. The condition on the edge is asserted.
  '''
  r = max(max(abs(a), abs(e)) for a, e in offsets)
  c = r * T + 3
  C = np.ones((2 * c + 1, 2 * c + 1), bool)
  for i, j in defectors:
    C[c + i, c + j] = False
  out = [C]
  for _ in range(T):
    C = triangular_step(C, b, w, offsets)
    assert C[:r].all() and C[-r:].all() and C[:, :r].all() and C[:, -r:].all()
    out.append(C)
  return out


def comparison_values(w, n):
  '''The comparison values (w + i) / j for 0 <= i <= n and 1 <= j <= n, as a sorted list of Fractions.

  A cooperator and a defector with at most n neighbors can earn the same payoff only when b is a comparison
  value.
  '''
  w = Fraction(w)
  return sorted({(w + i) / j for i in range(n + 1) for j in range(1, n + 1)})


def _axis(ax, s):
  '''The index of the entries s along axis ax, with every entry along the other axes.'''
  return (slice(None),) * ax + (s,)


def _box(A, op, outside):
  '''op (np.add or np.maximum) of an orthant array A over the box {-1, 0, 1}^d around every entry.

  Entry A[x_1, ..., x_d] belongs to the point (x_1, ..., x_d) with every x_i >= 0. Before the first entry of
  an axis, the value at coordinate -1 equals the value at coordinate 1, by the symmetry under the change of
  sign of the coordinate. After the last entry of an axis, the value is outside.
  '''
  P = np.pad(A, 1, constant_values=outside)
  for ax in range(A.ndim):
    P[_axis(ax, 0)] = P[_axis(ax, 2)]
  for ax in range(A.ndim):
    P = op(op(P[_axis(ax, slice(0, -2))], P[_axis(ax, slice(1, -1))]), P[_axis(ax, slice(2, None))])
  return P


def orthant_step(C, b, w=1):
  '''One generation of the rule on Z^d, for a state without change under every change of sign of a coordinate.

  C is a boolean d-dimensional array with True for a cooperator. Entry C[x_1, ..., x_d] with 0 <= x_i < n is
  the strategy of the individuals at the points (+-x_1, ..., +-x_d). Every individual with a coordinate of
  absolute value n - 1 or more is a cooperator. The value is the array of the next generation. A ValueError is
  raised when the best cooperator and the best defector of a closed neighborhood earn the same payoff.
  '''
  d = C.ndim
  b, w = Fraction(b), Fraction(w)
  L = lcm(b.denominator, w.denominator)
  bL, wL = int(b * L), int(w * L)
  k = _box(C.astype(np.int64), np.add, 1) - C
  pay = np.where(C, wL + L * k, bL * k)
  best_c = _box(np.where(C, pay, -1), np.maximum, wL + L * (3**d - 1))
  best_d = _box(np.where(C, -1, pay), np.maximum, -1)
  if (best_c == best_d).any():
    raise ValueError(f'tie between a cooperator and a defector at b = {b}, w = {w}, d = {d}')
  return best_c > best_d


def orthant_trajectory(d, b, T, w=1):
  '''The deterministic trajectory on Z^d from one defector at the origin, for generations t = 0 to T.

  The pairs (t, C) are yielded in the order of t. C is the orthant array of orthant_step with n = t + 2. The
  initial state and the rule are without change under every change of sign of a coordinate, so every state of
  the trajectory is without change as well. Every individual with a coordinate of absolute value t + 1 or more
  is a cooperator, as asserted.
  '''
  C = np.ones((2,) * d, bool)
  C[(0,) * d] = False
  yield 0, C
  for t in range(1, T + 1):
    C = orthant_step(np.pad(C, (0, 1), constant_values=True), b, w)
    assert all(C[_axis(ax, -1)].all() for ax in range(d))
    yield t, C


def unfold(A):
  '''The array on [-(n - 1), n - 1]^d of the orthant array A on [0, n - 1]^d, by the changes of sign.'''
  for ax in range(A.ndim):
    A = np.concatenate([np.flip(A, ax)[_axis(ax, slice(0, -1))], A], axis=ax)
  return A


def defector_count(C):
  '''The number of defectors on Z^d in the state of the orthant array C.

  An entry with k positive coordinates stands for 2^k individuals.
  '''
  n = ~C
  while n.ndim:
    n = n[..., 0].astype(np.int64) + 2 * n[..., 1:].sum(-1, dtype=np.int64)
  return int(n)
