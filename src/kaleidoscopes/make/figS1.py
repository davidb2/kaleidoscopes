'''Data of Fig. S1, one kaleidoscope for each group I_2(p), p = 2, ..., 8.

Panel a has two neighboring initial defectors on the square lattice Z^2 with eight neighbors. The state has the
mirrors y = 0 and x = 1/2 and no diagonal mirror. Panels b to g have a patch of a plane tiling or a disc of a
hyperbolic tiling, with the central tile or the vertices of the central hexagon as the initial defectors. Each b
is the midpoint of an interval between consecutive comparison values, so every b of the interval has the same
trajectory. The pictures of panels b to g are stored as palette indices, 2 prev + cur for an individual and 4 for
no individual. A tile of a hyperbolic disc is drawn with geodesic edges. An individual of a Euclidean patch is
drawn as the set of the points nearest the position of the individual.

Run from src/ as python -m kaleidoscopes.make.figS1 (about 60 s on one core).
'''

# ruff: noqa: N999

import time
from fractions import Fraction as F

import numpy as np

from .. import chamber as CH
from .. import data
from .. import graphs as G
from .. import tilings as TL
from ..lattice import square_trajectory

PX = 800
ZOOM = 0.8  # fraction of the radius of a Euclidean patch in the picture

# panel, p, tiling, graph kind, w, lo < b < hi, t
PANELS = [
  ('b', 3, (3, 7, 8), 'face_edge', F(3, 2), F(9, 4), F(5, 2), 60),
  ('c', 4, 'squares_octagons', 'face_edge', 1, F(9, 5), F(2), 44),
  ('d', 5, (5, 4, 6), 'face_vertex', 1, F(5, 3), F(7, 4), 60),
  ('e', 6, 'kagome', 'vert_edge', 1, F(5, 2), F(3), 60),
  ('f', 7, (7, 3, 8), 'face_edge', 3, F(8, 3), F(3), 82),
  ('g', 8, (8, 4, 4), 'face_edge', F(3, 2), F(11, 8), F(17, 12), 17),
]


def panel_a(t=44, lo=F(9, 5), hi=F(2)):
  '''The I_2(2) kaleidoscope on Z^2 from the defectors at (0, 0) and (1, 0), on the window of the picture.'''
  b = G.midpoint(1, 8, lo, hi)
  traj = square_trajectory([(0, 0), (1, 0)], b, t)
  for C in traj:
    assert np.array_equal(C, C[::-1]) and np.array_equal(C, C[:, ::-1])
  D = ~traj[t]
  assert not np.array_equal(D[:, :-1], D[:, :-1].T) and not np.array_equal(D[:, 1:], D[:, 1:].T)
  c, r = t + 3, t + 1
  win = (slice(c - r, c + r + 1), slice(c - r, c + r + 2))
  info = {'p': 2, 'w': 1, 'lo': str(lo), 'hi': str(hi), 'b': str(b), 't': t, 'initial_defectors': 2}
  return info, {'prev': traj[t - 1][win], 'cur': traj[t][win]}


def panel(p, tiling, kind, w, lo, hi, t):
  '''The kaleidoscope of I_2(p) on the given tiling and graph kind, as palette indices of the picture.'''
  if isinstance(tiling, tuple):
    til = TL.hyperbolic_disc(*tiling)
  else:
    til = TL.patch(getattr(TL, tiling))
  g, pos = til.graph(kind)
  Delta = int(g.degrees().max())
  b = G.midpoint(w, Delta, lo, hi)
  initial = TL.central(pos)
  prev, cur = G.last_two(~initial, g, b, t, w)
  gens, _ = CH.dihedral(g, pos, p, 1e-9)
  assert len(CH.group(gens)) == 2 * p
  for s in gens:
    assert np.array_equal(prev[s], prev) and np.array_equal(cur[s], cur)
  if isinstance(tiling, tuple):
    lab = TL.label_tiles_disc(til, PX)
  else:
    lab = TL.label_nearest(pos, PX, np.abs(pos).max() * 0.71 * ZOOM, 1.5 * TL.median_spacing(g, pos))
  info = {
    'p': p,
    'N': g.n,
    'Delta': Delta,
    'w': float(w),
    'lo': str(lo),
    'hi': str(hi),
    'b': str(b),
    't': t,
    'initial_defectors': int(initial.sum()),
  }
  return info, {'img': TL.frame(lab, prev, cur)}


def main():
  t0 = time.time()
  info, arrays = panel_a()
  data.write_json(data.panel('figS1', 'a') / 'data.json', info)
  data.write_npz(data.panel('figS1', 'a') / 'data.npz', **arrays)
  for name, *spec in PANELS:
    info, arrays = panel(*spec)
    data.write_json(data.panel('figS1', name) / 'data.json', info)
    data.write_npz(data.panel('figS1', name) / 'data.npz', **arrays)
    print(f'panel {name}: {info}, {time.time() - t0:.1f} s', flush=True)


if __name__ == '__main__':
  main()
