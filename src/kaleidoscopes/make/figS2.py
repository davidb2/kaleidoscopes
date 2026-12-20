'''Data of Fig. S2, the expanding front on the cube Z^3 and on the hypercube Z^4 at w = 1.

We compute the trajectory from one defector at the origin for t <= 128 in integer arithmetic, on Z^3 for
27/17 < b < 8/5 and on Z^4 for 81/62 < b < 17/13, at the midpoint of each interval. Each interval lies between
two consecutive comparison values, so every b of the interval has the same trajectory (checked in
kaleidoscopes.make.text.fronts_zd). Each edge equals the expanding front P_t, as asserted.

Run from src/ on a cluster node as python -m kaleidoscopes.make.figS2 (about 4 min on one core, 20 GB memory).
'''

# ruff: noqa: N999

import numpy as np

from .. import data
from ..decimals import dec_interval
from ..front import INTERVALS_W1, edge_row, front_row
from ..lattice import orthant_trajectory, unfold

T = 128
TA = 92  # generation of the cube in panel a


def edges(d):
  '''The edge (x, t, ..., t) of Z^d over x = -T, ..., T for t = 0, ..., T, and the states of TA - 1 and TA.

  An entry of the int8 rows is 1 for a defector, 0 for a cooperator, and -1 outside the cube [-t, t]^d. The
  states are orthant arrays.
  '''
  lo, hi = INTERVALS_W1[d]
  rows = np.full((T + 1, 2 * T + 1), -1, np.int8)
  states = {}
  for t, C in orthant_trajectory(d, (lo + hi) / 2, T):
    e = edge_row(C, t)
    assert t == 0 or np.array_equal(e, front_row(t, t))
    rows[t, T - t : T + t + 1] = e
    if t in (TA - 1, TA):
      states[t] = C
  return rows, states


def cube(C, t):
  '''The cube [-t, t]^3 of the orthant array C, with True for a cooperator.'''
  c = C.shape[0] - 1
  return unfold(C)[(slice(c - t, c + t + 1),) * 3]


def faces(prev, cur, t):
  '''Palette indices 2 prev + cur of the faces x = t, y = t, and z = t of the cube [-t, t]^3.

  Entry [i, j] of a face is the individual whose two other coordinates are i - t and j - t, in the order x, y, z.
  '''
  F = 2 * cube(prev, t).astype(np.uint8) + cube(cur, t)
  return np.stack([F[-1, :, :], F[:, -1, :], F[:, :, -1]])


def main():
  rows3, states = edges(3)
  rows4, _ = edges(4)
  lo, hi, _ = dec_interval(*INTERVALS_W1[3])
  data.write_npz(data.panel('figS2', 'a') / 'data.npz', faces=faces(states[TA - 1], states[TA], TA))
  data.write_json(data.panel('figS2', 'a') / 'data.json', {'t': TA, 'neighbors': 26, 'b': [lo, hi]})
  for p, rows in (('b', rows3), ('c', rows4)):
    data.write_npz(data.panel('figS2', p) / 'data.npz', rows=rows)
    data.write_json(data.panel('figS2', p) / 'data.json', {'T': T})


if __name__ == '__main__':
  main()
