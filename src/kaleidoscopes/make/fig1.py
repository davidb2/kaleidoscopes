'''Data of Fig. 1, the pattern grown from one defector on Z^2 and the outer row y = t of the square [-t, t]^2.

No comparison value lies in the interval 1.8 < b < 2 of the front theorem at w = 1, so every b of the interval
has the same trajectory. We compute the trajectory at b = 19/10 for t <= 256.

Run from src/ as python -m kaleidoscopes.make.fig1 (about 2 s on one core).
'''

from fractions import Fraction

import numpy as np

from .. import data
from ..decimals import dec_interval
from ..front import blocks, front_row
from ..lattice import comparison_values, square_trajectory

W = 1
LO, HI = Fraction(9, 5), Fraction(2)
B = (LO + HI) / 2
T = 256
TA = 128  # generation of panel a
M = 130  # panel a is the square [-M, M]^2
K = 12  # each inset is the top right corner of K by K individuals
TC = 8  # panel c has the generations t <= TC


def outer_rows(traj):
  '''The outer row y = t over x = -T, ..., T for t = 0, ..., T, as int8 rows.

  An entry is 1 for a defector, 0 for a cooperator, and -1 outside the square [-t, t]^2.
  '''
  c = T + 3
  rows = np.full((T + 1, 2 * T + 1), -1, np.int8)
  for t, C in enumerate(traj):
    rows[t, T - t : T + t + 1] = ~C[c + t, c - t : c + t + 1]
  return rows


def check_front(traj):
  '''Assertions of the statement of the front theorem for 1 <= t <= T.

  The rows y = t and y = t - 1 of generation t equal P_t. No individual above the row y = t is a defector.
  '''
  c = T + 3
  for t, C in enumerate(traj[1:], 1):
    P = front_row(t, c)
    assert np.array_equal(~C[c + t, : 2 * c + 1], P) and np.array_equal(~C[c + t - 1, : 2 * c + 1], P)
    assert C[c + t + 1 :].all()


def square(C):
  '''The square [-M, M]^2 of a cooperator array of square_trajectory, with the row y = M on top.'''
  c = T + 3
  return C[c + M : c - M - 1 : -1, c - M : c + M + 1]


def main():
  assert not any(LO < v < HI for v in comparison_values(W, 8))
  traj = square_trajectory([(0, 0)], B, T, W)
  check_front(traj)
  assert int((~traj[TA]).sum()) == 50389  # Table 2 of Nowak and May (1993)
  rows = outer_rows(traj)
  complete = [t for t in range(T + 1) if (rows[t, T - t : T + t + 1] == 1).all()]  # every individual is D
  assert complete == [0] + [2**k for k in range(9)]
  lo, hi, _ = dec_interval(LO, HI)

  insets = [TA - 1, TA, TA + 1]
  data.write_npz(
    data.panel('fig1', 'a') / 'data.npz',
    prev=square(traj[TA - 1]),
    cur=square(traj[TA]),
    corner=np.stack([square(traj[t])[:K, -K:] for t in [TA - 2] + insets]),
  )
  data.write_json(
    data.panel('fig1', 'a') / 'data.json',
    {'t': TA, 'insets': insets, 'M': M, 'K': K, 'w': W, 'b': [lo, hi]},
  )
  data.write_npz(data.panel('fig1', 'b') / 'data.npz', rows=rows)
  data.write_json(data.panel('fig1', 'b') / 'data.json', {'T': T})
  data.write_json(
    data.panel('fig1', 'c') / 'data.json',
    {
      'T': TC,
      'rows': rows[1 : TC + 1, T - TC : T + TC + 1].tolist(),
      'blocks': [[t, c, r] for t in range(1, TC + 1) for c, r in blocks(t)],
    },
  )


if __name__ == '__main__':
  main()
