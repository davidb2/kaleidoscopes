'''The self-similar fronts on two plane graphs at w = 1 (SI Sec. S2).

The graphs are the tiling by squares and octagons with tiles sharing an edge as neighbors, for 1.8 < b < 2 and
2.25 < b < 3, and the triangular lattice with the 12 nearest vertices as neighbors, for
2.1\\overline{6} < b < 2.6. We compute the trajectory from one defector for t <= 256, once for every interval
between consecutive comparison values inside a stated range, at the midpoint of the interval. The front of
generation t is the set of defectors at graph distance t from the initial defector. For every k and
1 <= u <= 2^k with 2^k + u <= 256, we check whether the front of generation 2^k + u equals the part at graph
distance 2^k + u of the union of the translates of the front of generation u by the corner vectors of 2^k. The corner vectors of r are the vectors from the initial defector to
the individuals at graph distance r with the largest Euclidean distance from the initial defector.

The individuals are points with integer coordinates, and the squared Euclidean distances are integers. The
payoffs are compared in integer arithmetic. We also compute the trajectory at every comparison value inside a
stated range and record the first generation with a tie, if any.

Run from src/ on a cluster node as python -m kaleidoscopes.make.text.plane_graphs (about 5 min on one core,
2 GB of memory). The results are written to src/numbers/plane_graphs.json.
'''

import time
from fractions import Fraction as F
from itertools import pairwise

import numpy as np

from ... import data
from ... import graphs as G
from ... import tilings as TL
from ...decimals import dec_interval

T = 256
W = 1
GRAPHS = {
  'squares_octagons': (TL.squares_octagons_neighbors, TL.squares_octagons_norm2, [(F(9, 5), F(2)), (F(9, 4), F(3))]),
  'triangular12': (TL.triangular12_neighbors, TL.triangular_norm2, [(F(13, 6), F(13, 5))]),
}


def intervals(Delta, lo, hi):
  '''The intervals between consecutive comparison values from lo to hi, for comparison values lo and hi.'''
  vals = G.comparison_values(W, Delta)
  assert lo in vals and hi in vals
  inside = [v for v in vals if lo <= v <= hi]
  return list(pairwise(inside))


def fronts(points, dist, g, b):
  '''The fronts of generations 0 to T as sets of points, or the first generation with a tie.'''
  layer = [np.flatnonzero(dist == t) for t in range(T + 1)]
  C = dist > 0
  out = [{points[i] for i in layer[0]}]
  for t in range(1, T + 1):
    try:
      C = G.step(C, g, b, W)
    except ValueError:
      return out, t
    assert C[dist > t].all(), 'a defector beyond graph distance t'
    out.append({points[i] for i in layer[t] if not C[i]})
  return out, None


def check_translates(front, layers, corners):
  '''The number of pairs (2^k, u) with 1 <= u <= 2^k and 2^k + u <= T, and the list of the failures.

  A pair (2^k, u) is a failure when the front of generation 2^k + u differs from the part at graph distance
  2^k + u of the union of the translates of the front of generation u by the corner vectors of 2^k.
  '''
  failures, tested = [], 0
  k = 0
  while 2**k + 1 <= T:
    r = 2**k
    for u in range(1, min(r, T - r) + 1):
      union = {(p[0] + v[0], p[1] + v[1]) for p in front[u] for v in corners[r]}
      tested += 1
      if union & layers[r + u] != front[r + u]:
        failures.append((r, u))
    k += 1
  return tested, failures


def check_graph(name):
  '''Every check of the module on one graph.'''
  nbr, norm2, ranges = GRAPHS[name]
  points, dist, g = G.ball(nbr, [(0, 0)], T + 2)
  Delta = len(nbr((0, 0)))
  layers = [set() for _ in range(T + 1)]
  for p, d in zip(points, dist):
    if d <= T:
      layers[d].add(p)
  corners = {}
  for r in (2**k for k in range(T.bit_length())):
    far = max(norm2(p) for p in layers[r])
    corners[r] = sorted(p for p in layers[r] if norm2(p) == far)
  out = {'graph': name, 'Delta': Delta, 'individuals': g.n, 'ball_radius': T + 2, 'ranges': []}
  for lo, hi in ranges:
    a, c, _ = dec_interval(lo, hi)
    rng = {'lo': str(lo), 'hi': str(hi), 'tex': f'{a}<b<{c}', 'intervals': [], 'comparison_values': []}
    cells = intervals(Delta, lo, hi)
    for x, y in cells:
      b = (x + y) / 2
      front, tie = fronts(points, dist, g, b)
      assert tie is None, (name, b, tie)
      tested, failures = check_translates(front, layers, corners)
      rng['intervals'].append({'lo': str(x), 'hi': str(y), 'b': str(b), 'tested': tested, 'failures': failures})
      print(f'{name} {x} < b < {y}: {tested} pairs (2^k, u) tested, failures {failures}', flush=True)
    for v in [y for _, y in cells[:-1]]:
      front, tie = fronts(points, dist, g, v)
      failures = None if tie else check_translates(front, layers, corners)[1]
      rng['comparison_values'].append({'b': str(v), 'first_tie': tie, 'failures': failures})
      print(f'{name} b = {v}: first tie at generation {tie}, failures {failures}', flush=True)
    rng['holds'] = all(not c['failures'] for c in rng['intervals'])
    out['ranges'].append(rng)
  out['corner_vectors'] = {str(r): len(v) for r, v in corners.items()}
  return out


def main():
  t0 = time.time()
  res = {'T': T, 'w': W, 'graphs': []}
  for name in GRAPHS:
    res['graphs'].append(check_graph(name))
    print(f'{name} done, {time.time() - t0:.0f} s', flush=True)
  res['holds'] = all(r['holds'] for gr in res['graphs'] for r in gr['ranges'])
  data.NUMBERS.mkdir(exist_ok=True)
  data.write_json(data.NUMBERS / 'plane_graphs.json', res)
  print('holds' if res['holds'] else 'FAILS', f'{time.time() - t0:.0f} s', flush=True)


if __name__ == '__main__':
  main()
