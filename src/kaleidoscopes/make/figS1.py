'''Data of Fig. S1, one kaleidoscope for each group I_2(p), p = 2, ..., 8.

Panel a has two neighboring initial defectors on the square lattice Z^2 with eight neighbors. The state has the
mirrors y = 0 and x = 1/2 and no diagonal mirror. Panel b has the three corners of one triangle of the triangular
lattice with twelve neighbors as the initial defectors. Every state of panel b is invariant under the rotation by
2 pi/3 about the center of the triangle and under one reflection. Panels c to g have a patch of a plane tiling or
a disc of a hyperbolic tiling, with the central tile or the vertices of the central hexagon as the initial
defectors. Each b is the midpoint of an interval between consecutive comparison values, so every b of the interval
has the same trajectory. The pictures of panels b to g are stored as palette indices, 2 prev + cur for an
individual and 4 for no individual. A tile of a hyperbolic disc is drawn with geodesic edges. An individual of a
lattice or of a Euclidean patch is drawn as the set of the points nearest the position of the individual.

Run from src/ as python -m kaleidoscopes.make.figS1 (about 30 s on one core).
'''


import time
from fractions import Fraction as F

import numpy as np

from .. import chamber as CH
from .. import data
from .. import graphs as G
from .. import tilings as TL
from ..lattice import square_trajectory, triangular_trajectory

PX = 800
ZOOM = 0.8  # fraction of the radius of a Euclidean patch in the picture

# panel, p, tiling, graph kind, w, lo < b < hi, t
PANELS = [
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


def panel_b(t=30, w=3, lo=F(15, 7), hi=F(13, 6)):
  '''The I_2(3) kaleidoscope on the triangular lattice with twelve neighbors from the three corners of one triangle.

  The point (i, j) is at i + j e^{i pi/3}. The initial defectors are (0, 0), (1, 0), and (0, 1). The picture is
  the square about the center of the triangle with the defectors of generations t - 1 and t inside.
  '''
  b = G.midpoint(w, 12, lo, hi)
  traj = triangular_trajectory([(0, 0), (1, 0), (0, 1)], b, t, w)
  c = (traj[0].shape[0] - 1) // 2
  for C in traj:
    assert np.array_equal(C, C.T)  # the reflection (i, j) -> (j, i)
    i, j = np.nonzero(~C)
    i, j = i - c, j - c
    assert (~C[c + 1 - i - j, c + i]).all()  # the rotation (i, j) -> (1 - i - j, i) by 2 pi/3
  prev, cur = traj[t - 1], traj[t]
  assert (~cur).any()

  def positions(c):
    ii, jj = np.meshgrid(np.arange(-c, c + 1), np.arange(-c, c + 1), indexing='ij')
    return (ii + jj * np.exp(1j * np.pi / 3) - complex(0.5, np.sqrt(3) / 6)).ravel()

  pos = positions(c)
  d = ~(prev & cur).ravel()  # the defectors of generation t - 1 or t
  half = float(max(np.abs(pos[d].real).max(), np.abs(pos[d].imag).max())) + 1.5
  # the cooperators outside the window of the trajectory, up to the corners of the picture
  m = max(0, int(np.ceil(half * (1 + 1 / np.sqrt(3)))) + 2 - c)
  prev, cur = (np.pad(A, m, constant_values=True) for A in (prev, cur))
  pos = positions(c + m)
  lab = TL.label_nearest(pos, PX, half, 1.0)
  assert (lab >= 0).all()
  info = {'p': 3, 'Delta': 12, 'w': w, 'lo': str(lo), 'hi': str(hi), 'b': str(b), 't': t, 'initial_defectors': 3,
          'half_width': round(half, 3)}
  return info, {'img': TL.frame(lab, prev.ravel(), cur.ravel())}


def panel(p, tiling, kind, w, lo, hi, t):
  '''The kaleidoscope of I_2(p) on one row of PANELS, as palette indices of the picture.'''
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
  info, arrays = panel_b()
  data.write_json(data.panel('figS1', 'b') / 'data.json', info)
  data.write_npz(data.panel('figS1', 'b') / 'data.npz', **arrays)
  print(f'panel b: {info}, {time.time() - t0:.1f} s', flush=True)
  for name, *spec in PANELS:
    info, arrays = panel(*spec)
    data.write_json(data.panel('figS1', name) / 'data.json', info)
    data.write_npz(data.panel('figS1', name) / 'data.npz', **arrays)
    print(f'panel {name}: {info}, {time.time() - t0:.1f} s', flush=True)


if __name__ == '__main__':
  main()
