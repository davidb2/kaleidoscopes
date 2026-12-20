'''The constants of Corollary 4 on the square lattice with eight neighbors (SI Sec. S4), in exact arithmetic.

We check Delta = 8, V(r) = (2 r + 1)^2 for r <= 20, and the identity
sum_{u=0}^{t-1} (4 u + 1)^2 = (16 t^3 - 12 t^2 - t) / 3 <= 16 t^3 / 3 for every t >= 0. Hence the right side of
Corollary 4 is at most (128 / 3) t^3 exp(-beta delta). We also check delta = min{2 - b, 5 b - 9} for w = 1 and
every b with 1.8 < b < 2, and delta = 1/10 for b = 1.9. The results are written to numbers/corollary4_square.json.
'''

from fractions import Fraction
from itertools import combinations, pairwise

from kaleidoscopes import data
from kaleidoscopes.stochastic import DELTA, SHIFTS, V, delta

LO, HI = Fraction(9, 5), Fraction(2)
R_MAX = 20


def ball_sizes(r_max):
  '''Number of individuals at graph distance at most r from the origin for r = 0, ..., r_max, by breadth-first
  search on the square lattice with eight neighbors.'''
  seen, front, sizes = {(0, 0)}, {(0, 0)}, [1]
  for _ in range(r_max):
    front = {(y + dy, x + dx) for y, x in front for dy, dx in SHIFTS} - seen
    seen |= front
    sizes.append(len(seen))
  return sizes


def breakpoints(lo, hi, w=1):
  '''Every b in [lo, hi] with w + i - b j = 0 or with two equal values |w + i - b j|, for 0 <= i, j <= DELTA.

  Between two consecutive points, delta is one linear function of b.
  '''
  lines = [(w + i, j) for i in range(DELTA + 1) for j in range(DELTA + 1)]
  pts = {lo, hi} | {Fraction(a, j) for a, j in lines if j}
  for (a1, j1), (a2, j2) in combinations(lines, 2):
    if j1 != j2:
      pts.add(Fraction(a1 - a2, j1 - j2))
    if j1 + j2:
      pts.add(Fraction(a1 + a2, j1 + j2))
  return sorted(p for p in pts if lo <= p <= hi)


def main():
  assert len(SHIFTS) - 1 == DELTA
  assert ball_sizes(R_MAX) == [V(r) for r in range(R_MAX + 1)]
  # Two polynomials of degree 3 in t with equal values at t = 0, 1, 2, 3 are equal.
  for t in range(4):
    assert sum(V(2 * u) for u in range(t)) == Fraction(16 * t**3 - 12 * t**2 - t, 3)
  assert all(16 * t**3 - 12 * t**2 - t <= 16 * t**3 for t in range(10**4))
  assert DELTA * Fraction(16, 3) == Fraction(128, 3)
  # The point 11/6 with 2 - b = 5 b - 9 is a breakpoint, so min{2 - b, 5 b - 9} is linear between two breakpoints.
  # Two linear functions with equal values at the two ends of a segment are equal on the segment. We check the
  # middle of every segment as well.
  pts = breakpoints(LO, HI)
  assert Fraction(11, 6) in pts
  tests = pts + [(p + q) / 2 for p, q in pairwise(pts)]
  assert all(delta(b) == min(2 - b, 5 * b - 9) for b in tests)
  assert all(delta(b) > 0 for b in tests if LO < b < HI)
  assert delta(Fraction(19, 10)) == Fraction(1, 10)
  data.write_json(
    data.NUMBERS / 'corollary4_square.json',
    {
      'Delta': DELTA,
      'V(r)': '(2r+1)^2, checked for r <= 20',
      'sum_{u<t} V(2u)': '(16t^3-12t^2-t)/3 <= 16t^3/3',
      'Delta * 16/3': '128/3',
      'delta for w = 1 and 1.8 < b < 2': 'min{2-b, 5b-9}',
      'values of b checked in [1.8, 2]': len(tests),
      'delta for b = 1.9': str(delta(Fraction(19, 10))),
    },
  )


if __name__ == '__main__':
  main()
