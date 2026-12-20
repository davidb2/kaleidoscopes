'''Proposition 2 of the Letter on small cases, and the orders of the symmetry groups of small patches.

For a symmetric initial state, the state of the chamber game equals the restriction of the state of the graph to
the chamber at every generation, and the state of the graph stays symmetric.
'''

from fractions import Fraction
from itertools import pairwise

import numpy as np
import pytest

from kaleidoscopes import chamber as CH
from kaleidoscopes import graphs as G
from kaleidoscopes import tilings as TL


def midpoints(w, Delta, lo, hi):
  '''The midpoints of the intervals between consecutive comparison values inside lo < b < hi.'''
  vals = [v for v in G.comparison_values(w, Delta) if lo <= v <= hi]
  return [(x + y) / 2 for x, y in pairwise(vals)]


def check_chamber_game(g, gens, in_chamber, w, bs, T=15, trials=4):
  '''The chamber game and the rule on g agree on random symmetric initial states for every b of bs.'''
  game, members, rho = CH.chamber_game(g, CH.orbits(gens, g.n), in_chamber)
  rng = np.random.default_rng(1)
  for b in bs:
    for _ in range(trials):
      q = rng.random(game.n) < 0.8
      C = q[rho]
      for _ in range(T):
        C, q = G.step(C, g, b, w), G.step(q, game, b, w)
        assert np.array_equal(C, q[rho])
        assert all(np.array_equal(C[s], C) for s in gens)
        assert np.array_equal(C[members], q)


@pytest.mark.parametrize('n', [7, 9, 15])
def test_board_group_and_orbits(n):
  '''The group I_2(4) of the n x n board has order 8 and (n + 1)(n + 3)/8 orbits.'''
  g = TL.square_board(n)
  gens = CH.board_symmetries(n)
  assert all(CH.is_symmetry(s, g) for s in gens)
  assert len(CH.group(gens)) == 8
  assert CH.orbits(gens, n * n).max() + 1 == (n + 1) * (n + 3) // 8


def test_chamber_game_on_the_board():
  n = 15
  g = TL.square_board(n)
  check_chamber_game(g, CH.board_symmetries(n), CH.board_chamber(n), 1, midpoints(1, 8, Fraction(1), Fraction(3)))


def test_chamber_game_on_a_hyperbolic_disc():
  '''The vertices of two layers of the tiling by heptagons, with vertices of a common tile as neighbors.'''
  g, pos = TL.hyperbolic_disc(7, 3, 2).graph('vert_face')
  gens, k = CH.dihedral(g, pos, 7, 1e-9)
  wedge = CH.in_wedge(pos, np.pi * k / 14, 7)
  check_chamber_game(g, gens, wedge, 5, midpoints(5, 15, Fraction(2), Fraction(3)))


@pytest.mark.parametrize(
  'name, p',
  [('penrose', 5), ('kagome', 6), ('squares_octagons', 4), ((7, 3, 2), 7), ((8, 4, 1), 8), ((3, 7, 3), 3)],
)
def test_group_order_of_small_patches(name, p):
  '''The rotation by 2 pi/p and one reflection generate a group of order 2 p, with one individual of every orbit
  in the closed wedge between two mirrors at the angle pi/p.'''
  til = TL.hyperbolic_disc(*name) if isinstance(name, tuple) else getattr(TL, name)(8)
  g, pos = til.graph('face_edge')
  gens, k = CH.dihedral(g, pos, p, 1e-9)
  assert len(CH.group(gens)) == 2 * p
  CH.chamber_game(g, CH.orbits(gens, g.n), CH.in_wedge(pos, np.pi * k / (2 * p), p))
