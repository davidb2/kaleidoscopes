'''Data of Fig. S4, the kaleidoscopes of eight reflection groups on a plane through the origin (w = 1).

For every panel we compute the trajectory up to generation T on the orbits of the group within distance T of
the initial defectors. We write the states of the generations T - 1 and T on the plane of the points
A u + C v, for two orthogonal vectors u and v of equal length, and the interval of b with the same trajectory.

  cd src && python -m kaleidoscopes.make.figS4 [panel letters]

The wall time is 8 to 14 minutes on 48 cores with 14 GB of memory, mostly for the panels f, g, and h.
'''

import sys
import time
from collections import namedtuple
from fractions import Fraction

import numpy as np

from kaleidoscopes import data, decimals
from kaleidoscopes import orbits as O
from kaleidoscopes import rootlattices as R

Panel = namedtuple('Panel', 'group roots graph lattice seed plane T b')
E_PLANE = ((2, 2, 0, 0, 0, 0, 0, 0), (2, -2, 0, 0, 0, 0, 0, 0))
# The root system D_3 equals A_3. Every element of the group of D_3 is an automorphism of the diamond graph.
PANELS = {
  'a': Panel(
    '$A_3$', 'D3', 'diamond graph', R.diamond(), [(0, 0, 0)], ((2, 2, 0), (2, -2, 0)), 64, Fraction(11, 6)
  ),
  'b': Panel(
    '$A_4$', 'A4', '$A_4$ lattice', R.root_lattice('A4'), [(0,) * 5], ((1, -1, 0, 0, 0), (0, 0, 1, -1, 0)),
    96, Fraction(287, 176),
  ),
  'c': Panel(
    '$B_4$', 'B4', r'$\mathbb{Z}^4$', R.cubic4(80), [(0,) * 4], ((1, 0, 0, 0), (0, 1, 0, 0)), 64,
    Fraction(2107, 1612),
  ),
  'd': Panel(
    '$D_4$', 'D4', r'$\mathbb{Z}^4$', R.cubic4(8), R.HALF_EVEN, ((1, 0, 0, 0), (0, 1, 0, 0)), 128,
    Fraction(55, 42),
  ),
  'e': Panel(
    '$F_4$', 'F4', '$D_4$ lattice', R.root_lattice('D4'), [(0,) * 4], ((2, 2, 0, 0), (2, -2, 0, 0)), 128,
    Fraction(265, 154),
  ),
  'f': Panel(
    '$E_6$', 'E6', '$E_6$ lattice', R.root_lattice('E6'), [(0,) * 8], E_PLANE, 64, Fraction(3181, 2220)
  ),
  'g': Panel(
    '$E_7$', 'E7', '$E_7$ lattice', R.root_lattice('E7'), [(0,) * 8], E_PLANE, 48, Fraction(14737, 10556)
  ),
  'h': Panel(
    '$E_8$', 'E8', '$E_8$ lattice', R.root_lattice('E8'), [(0,) * 8], E_PLANE, 48, Fraction(53133, 37720)
  ),
}


def plane_index(Q, D_prev, D_cur, u, v, m):
  '''The palette index 2 [cooperator at T - 1] + [cooperator at T] of the points A u + C v with |A|, |C| <= m,
  cropped to the points within distance T, and 4 for a point without an individual within distance T.'''
  orbit = O.plane(Q, u, v, m)
  assert not (orbit[[0, -1]] >= 0).any() and not (orbit[:, [0, -1]] >= 0).any()
  A, C = np.nonzero(orbit >= 0)
  e = max(np.abs(A - m).max(), np.abs(C - m).max())
  orbit = orbit[m - e : m + e + 1, m - e : m + e + 1]
  at = np.maximum(orbit, 0)
  return np.where(orbit >= 0, 2 * ~D_prev[at] + ~D_cur[at], 4).astype(np.uint8)


def compute(p):
  '''We compute and write the data of panel p.'''
  g = PANELS[p]
  S, T, b, seed = R.simple_roots(g.roots), g.T, g.b, np.array(g.seed)
  u, v = (np.array(x) for x in g.plane)
  assert u @ v == 0 and u @ u == v @ v
  t0 = time.time()
  Q = O.lattice_quotient(g.lattice, S, seed, T)
  t1 = time.time()
  D, (lo, hi) = O.trajectory(Q, b, T, keep=(T - 1, T))
  assert lo < b < hi
  t2 = time.time()
  # A point A u + C v within distance T has |A u + C v| <= |seed| + T |offset|.
  reach = np.linalg.norm(seed, axis=1).max() + T * np.linalg.norm(g.lattice.offsets, axis=1).max()
  index = plane_index(Q, D[T - 1], D[T], u, v, int(reach / np.linalg.norm(u)) + 2)
  lo_tex, hi_tex, _ = decimals.dec_interval(lo, hi)
  folder = data.panel('figS4', p)
  data.write_npz(folder / 'data.npz', index=index)
  data.write_json(
    folder / 'data.json',
    {
      'group': g.group, 'graph': g.graph, 'neighbors': g.lattice.degree, 't': T, 'b': str(b),
      'interval': [str(lo), str(hi)], 'interval_tex': [lo_tex, hi_tex], 'u': u.tolist(), 'v': v.tolist(),
      'representatives': len(Q.reps),
    },
  )
  print(
    f'{p}: {g.roots} T={T} b={b}: {len(Q.reps)} representatives, {len(Q.indices)} weighted edges, '
    f'{lo} < b < {hi} (${lo_tex}<b<{hi_tex}$), plane {index.shape}, '
    f'quotient {t1 - t0:.1f} s, trajectory {t2 - t1:.1f} s, plane {time.time() - t2:.1f} s',
    flush=True,
  )


def main():
  '''We compute the data of the panels named on the command line, or of every panel.'''
  for p in sys.argv[1:] or PANELS:
    compute(p)


if __name__ == '__main__':
  main()
