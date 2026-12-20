'''The exact computations on Z^3 and Z^4 at w = 1 of SI Sec. S2, and the interval of the front theorem at w = 1.

We compute the trajectory from one defector at the origin in integer arithmetic, on Z^3 for 27/17 < b < 8/5 and
t <= 128, and on Z^4 for 81/62 < b < 17/13 and t <= 129, at the midpoint of each interval. We check six facts.
Each interval lies between two consecutive comparison values, so every b of the interval has the same
trajectory. No state of the trajectory has a tie. A ValueError is raised at a tie. In every generation t >= 1,
s_t(u, t) = D exactly when u is in P_t^(d-1). Level t - 1 has more defectors than level t at every odd t with
3 <= t <= 19 on Z^3 and with 3 <= t <= 9 on Z^4. At w = 1, the interval of the front theorem is empty for
3 <= d <= 12. For 2 <= d <= 8 and a grid of weights w, the interval is nonempty exactly when
2w > 3^d - 3 2^d + 2.

The results are written to numbers/fronts_zd.json. Run from src/ on a cluster node as
python -m kaleidoscopes.make.text.fronts_zd (about 4 min on one core, 20 GB memory).
'''

from fractions import Fraction

from ... import data
from ...decimals import dec_interval
from ...front import INTERVALS_W1, front_power, theorem_interval
from ...lattice import comparison_values, defector_count, orthant_trajectory, unfold

W = 1
CASES = {3: (128, (3, 19)), 4: (129, (3, 9))}  # T and the stated range of odd t for each dimension d


def consecutive(lo, hi, values):
  '''Whether lo and hi are comparison values with no comparison value strictly between lo and hi.'''
  return lo in values and hi in values and not any(lo < v < hi for v in values)


def computation(d):
  '''Results of the trajectory on Z^d at w = 1 from one defector at the origin, as a dict for the JSON file.'''
  T, (t0, t1) = CASES[d]
  lo, hi = INTERVALS_W1[d]
  b = (lo + hi) / 2
  equal, defectors, level, below = [], [], [], []
  for t, C in orthant_trajectory(d, b, T, W):
    defectors.append(defector_count(C))
    if t >= 1:
      equal.append(bool((unfold(~C[..., t]) == front_power(t, t + 1, d - 1)).all()))
      level.append(defector_count(C[..., t]))
      below.append(defector_count(C[..., t - 1]))
  larger = [t for t in range(3, T + 1, 2) if below[t - 1] > level[t - 1]]
  return {
    'd': d,
    'neighbors': 3**d - 1,
    'w': W,
    'T': T,
    'interval': [str(lo), str(hi)],
    'interval_decimal': list(dec_interval(lo, hi)[:2]),
    'b': str(b),
    'interval_between_consecutive_comparison_values': consecutive(lo, hi, comparison_values(W, 3**d - 1)),
    'without_ties': True,
    'level_t_equals_P_t_power_for_every_t': all(equal),
    'stated_range_of_odd_t': [t0, t1],
    'level_t_minus_1_larger_in_stated_range': all(t in larger for t in range(t0, t1 + 1, 2)),
    'odd_t_with_level_t_minus_1_larger': larger,
    'defectors': defectors,
    'defectors_on_level_t': level,
    'defectors_on_level_t_minus_1': below,
  }


def theorem_interval_w1():
  '''The interval of the front theorem at w = 1 for 2 <= d <= 12, and whether the interval is empty.'''
  out = {}
  for d in range(2, 13):
    lo, hi = theorem_interval(d, W)
    out[str(d)] = {'interval': [str(lo), str(hi)], 'empty': lo >= hi}
  return out


def weights_condition():
  '''Whether the interval is nonempty exactly under the weight condition 2w > 3^d - 3 2^d + 2.

  We check every 2 <= d <= 8 and every w > 0 of a grid. The grid has w = 1 and the 17 values
  (3^d - 3 2^d + 2) / 2 + k / 4 with -8 <= k <= 8.
  '''
  for d in range(2, 9):
    threshold = Fraction(3**d - 3 * 2**d + 2, 2)
    for w in [Fraction(1)] + [threshold + Fraction(k, 4) for k in range(-8, 9)]:
      lo, hi = theorem_interval(d, w)
      if w > 0 and (lo < hi) != (2 * w > 3**d - 3 * 2**d + 2):
        return False
  return True


def main():
  res = {f'Z{d}': computation(d) for d in CASES}
  res['theorem_interval_at_w_1'] = theorem_interval_w1()
  res['interval_nonempty_exactly_under_the_weight_condition'] = weights_condition()
  data.write_json(data.NUMBERS / 'fronts_zd.json', res)
  for d in CASES:
    r = res[f'Z{d}']
    assert r['interval_between_consecutive_comparison_values']
    assert r['level_t_equals_P_t_power_for_every_t'] and r['level_t_minus_1_larger_in_stated_range']
  w1 = res['theorem_interval_at_w_1']
  assert not w1['2']['empty'] and all(w1[str(d)]['empty'] for d in range(3, 13))
  assert res['interval_nonempty_exactly_under_the_weight_condition']


if __name__ == '__main__':
  main()
