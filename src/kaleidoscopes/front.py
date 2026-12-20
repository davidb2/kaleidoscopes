'''The expanding front P_t of the Letter, built from Pascal's triangle modulo two, and the interval of b of
the front theorem on Z^d.

For a generation t >= 1, let m = floor((t - 1) / 2), r_t = 1 for odd t, and r_t = 2 for even t. Let S_m be the
set of positions j of the odd entries binom(m, j) of row m of Pascal's triangle. The expanding front P_t is
the union of the blocks of the integers x with |x - 2(2j - m)| <= r_t, over j in S_m.
'''

from fractions import Fraction
from math import comb

import numpy as np

from . import style as S

# Intervals of b of the exact computations at w = 1 on Z^3 and on Z^4, keyed by the dimension d.
INTERVALS_W1 = {3: (Fraction(27, 17), Fraction(8, 5)), 4: (Fraction(81, 62), Fraction(17, 13))}


def odd_entries(m):
  '''The set S_m as a sorted list.'''
  return [j for j in range(m + 1) if comb(m, j) % 2]


def blocks(t):
  '''The blocks of P_t as pairs (center 2(2j - m), half-width r_t), for j in S_m.'''
  m, r = (t - 1) // 2, 1 if t % 2 else 2
  return [(2 * (2 * j - m), r) for j in odd_entries(m)]


def front(t):
  '''The expanding front P_t as a set of integers.'''
  return {x for c, r in blocks(t) for x in range(c - r, c + r + 1)}


def front_row(t, n):
  '''Boolean array over x = -n, ..., n with True for x in P_t.'''
  P = front(t)
  return np.array([x in P for x in range(-n, n + 1)])


def front_power(t, n, k):
  '''Boolean k-dimensional array over [-n, n]^k with True for the points of P_t^k.'''
  row = front_row(t, n)
  A = row
  for _ in range(k - 1):
    A = np.multiply.outer(A, row)
  return A


def edge_row(C, t):
  '''The edge (x, t, ..., t) for x = -t, ..., t of an orthant array C of generation t.

  C is an orthant array of kaleidoscopes.lattice.orthant_trajectory. True is a defector in the edge.
  '''
  e = ~C[(slice(0, t + 1),) + (t,) * (C.ndim - 1)]
  return np.concatenate([e[:0:-1], e])


def theorem_interval(d, w):
  '''The interval lo < b < hi of the front theorem on Z^d with weight w, as a pair of Fractions.

  The conditions are (3^d - 2^d) b > w + 3^d - 1 and (3^d - 3 2^(d-1)) b < w + 3^d - 1 - 3 2^(d-2). The
  interval is empty when lo >= hi.
  '''
  lam = Fraction(w) + 3**d - 1
  return lam / (3**d - 2**d), (lam - 3 * 2 ** (d - 2)) / (3**d - 3 * 2 ** (d - 1))


def rows_picture(rows):
  '''RGB image of the rows of a front, with 1 (defector) in red, 0 (cooperator) in blue, and -1 in white.'''
  img = np.ones(rows.shape + (3,))
  img[rows == 1] = S.RED
  img[rows == 0] = S.BLUE
  return img
