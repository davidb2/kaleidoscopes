'''Data of Fig. 2, kaleidoscopes of the groups I_2(4), I_2(5), and I_2(7) and the chamber game of I_2(4).

Panel a has the orbits of I_2(4) on the 7 x 7 board. Panels b and c have the state of the 99 x 99 board and the
state of the chamber game at t = 217, for w = 1 and b = 1.85. We compute the board and the chamber game side by
side, and we assert the equality of the board state and the lift of the chamber state at every generation
(Proposition 2).
Panel d has the Penrose patch with tiles sharing an edge as neighbors, and panel e has the disc of the hyperbolic
tiling by heptagons with vertices of a common tile as neighbors. Each b of panels d and e is the midpoint of an
interval between consecutive comparison values, so every b of the interval has the same trajectory. The pictures
of panels d and e are stored as palette indices, 2 prev + cur for an individual and 4 for no individual.

Run from src/ as python -m kaleidoscopes.make.fig2 (about 10 s on one core).
'''

import time
from fractions import Fraction

import numpy as np

from .. import chamber as CH
from .. import data
from .. import graphs as G
from .. import tilings as TL

BOARD = {'n': 99, 'w': 1, 'b': Fraction(37, 20), 't': 217}
PENROSE = {'p': 5, 'w': 3, 'lo': Fraction(7, 2), 'hi': Fraction(4), 't': 60, 'radius': 5, 'px': 900}
DISC = {'p': 7, 'q': 3, 'layers': 8, 'w': 5, 'lo': Fraction(9, 4), 'hi': Fraction(16, 7), 't': 120, 'px': 900}


def panel_a(n=7):
  '''The orbits of I_2(4) on the n x n board drawn in panel a, as lists of [column, row].'''
  m = n // 2
  orb = CH.orbits(CH.board_symmetries(n), n * n)
  in_chamber = CH.board_chamber(n)

  def orbit(row, col):
    members = np.flatnonzero(orb == orb[row * n + col])
    assert in_chamber[members].sum() == 1
    return sorted([int(x % n), int(x // n)] for x in members)

  out = {
    'n': n,
    'orbits': int(orb.max() + 1),
    'orbit8': orbit(m + 3, m + 1),
    'orbit4': orbit(m + 2, m + 2),
    'center': orbit(m, m),
  }
  assert out['orbits'] == (n + 1) * (n + 3) // 8
  assert (len(out['orbit8']), len(out['orbit4']), len(out['center'])) == (8, 4, 1)
  return out


def panels_bc():
  '''The board and the chamber game of I_2(4) at generations t - 1 and t, computed side by side.'''
  n, w, b, T = BOARD['n'], BOARD['w'], BOARD['b'], BOARD['t']
  m = n // 2
  assert G.interval(w, 8, b) == (Fraction(9, 5), Fraction(2))
  g = TL.square_board(n)
  gens = CH.board_symmetries(n)
  assert all(CH.is_symmetry(s, g) for s in gens) and len(CH.group(gens)) == 8
  game, members, rho = CH.chamber_game(g, CH.orbits(gens, n * n), CH.board_chamber(n))
  assert game.n == (n + 1) * (n + 3) // 8
  C = np.ones(n * n, bool)
  C[m * n + m] = False
  q = C[members]
  for _ in range(T):
    prevC, prevq = C, q
    C, q = G.step(C, g, b, w), G.step(q, game, b, w)
    assert np.array_equal(C, q[rho])
  i, j = np.tril_indices(m + 1)
  tri = np.zeros((2, m + 1, m + 1), bool)
  for k, s in enumerate((prevq, q)):
    tri[k, i, j] = s[rho[(m + i) * n + m + j]]
  b_data = {'n': n, 'N': n * n, 'w': w, 'b': str(b), 't': T}
  c_data = {'N': game.n, 'w': w, 'b': str(b), 't': T}
  return b_data, {'prev': prevC.reshape(n, n), 'cur': C.reshape(n, n)}, c_data, {'prev': tri[0], 'cur': tri[1]}


def kaleidoscope(g, pos, p, w, lo, hi, T, initial, tol):
  '''The states at generations T - 1 and T from the initial defectors, and the group I_2(p) of the patch.

  We assert the order 2 p of the group and the I_2(p) symmetry of the two states.
  '''
  b = G.midpoint(w, int(g.degrees().max()), lo, hi)
  prev, cur = G.last_two(~initial, g, b, T, w)
  gens, k = CH.dihedral(g, pos, p, tol)
  assert len(CH.group(gens)) == 2 * p
  for s in gens:
    assert np.array_equal(prev[s], prev) and np.array_equal(cur[s], cur)
  info = {
    'p': p,
    'N': g.n,
    'orbits': int(CH.orbits(gens, g.n).max() + 1),
    'mirror': k,
    'w': w,
    'lo': str(lo),
    'hi': str(hi),
    'b': str(b),
    't': T,
    'initial_defectors': int(initial.sum()),
  }
  return prev, cur, info


def panel_d():
  '''The kaleidoscope of I_2(5) on the Penrose patch, tiles sharing an edge as neighbors.'''
  P = PENROSE
  tiling = TL.patch(TL.penrose)
  g, pos = tiling.graph('face_edge')
  initial = TL.central(pos, P['radius'] * TL.median_spacing(g, pos))
  prev, cur, info = kaleidoscope(g, pos, P['p'], P['w'], P['lo'], P['hi'], P['t'], initial, 1e-6)
  lab = TL.label_tiles(tiling, P['px'], np.abs(pos).max() * 0.71)
  return info, {'img': TL.frame(lab, prev, cur)}


def panel_e():
  '''The kaleidoscope of I_2(7) on the disc of the tiling by heptagons, vertices of a common tile as neighbors.'''
  P = DISC
  g, pos = TL.hyperbolic_disc(P['p'], P['q'], P['layers']).graph('vert_face')
  prev, cur, info = kaleidoscope(g, pos, P['p'], P['w'], P['lo'], P['hi'], P['t'], TL.central(pos), 1e-9)
  return info, {'img': TL.frame(TL.label_nearest_disc(pos, P['px']), prev, cur)}


def main():
  t0 = time.time()
  data.write_json(data.panel('fig2', 'a') / 'data.json', panel_a())
  b_json, b_npz, c_json, c_npz = panels_bc()
  for name, js, npz in (('b', b_json, b_npz), ('c', c_json, c_npz)):
    data.write_json(data.panel('fig2', name) / 'data.json', js)
    data.write_npz(data.panel('fig2', name) / 'data.npz', **npz)
  print(f'panels a to c: {time.time() - t0:.1f} s', flush=True)
  for name, make in (('d', panel_d), ('e', panel_e)):
    js, npz = make()
    data.write_json(data.panel('fig2', name) / 'data.json', js)
    data.write_npz(data.panel('fig2', name) / 'data.npz', **npz)
    print(f'panel {name}: {js}, {time.time() - t0:.1f} s', flush=True)


if __name__ == '__main__':
  main()
