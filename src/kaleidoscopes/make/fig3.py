'''Data of Fig. 3, kaleidoscopes with stochasticity on the square lattice for w = 1 and one defector at the origin.

Panel a has the state s_3 of the deterministic trajectory for b = 1.9 on R_3 and the three individuals with a
changed strategy in the example. Panel b has four trajectories of the stochastic rule at t = 64, each with the
seed 0. Panels c and d have the mean asymmetry of 200 trajectories for t <= 512. Panel e has the lifetime of the
0.05-approximate kaleidoscope for b = 1.9, from the simulated mean asymmetry and from the bound of Theorem 3.
Trajectory r for the values b and beta has the seed [numerator of b, denominator of b, beta, r].

The claims of the caption and of the text about the simulations are written to numbers/fig3_claims.json. The
computation of the 3000 trajectories requires about 100 core-hours, 2 h 6 min on 48 cores. We compute the
trajectories in parallel on every available core.
'''

import os
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import numpy as np

from kaleidoscopes import data
from kaleidoscopes.decimals import dec_tex
from kaleidoscopes.lattice import square_trajectory
from kaleidoscopes.stochastic import (
  asymmetry_changes,
  ball,
  corollary4_bound,
  deviation_means,
  lifetime,
  stochastic_trajectory,
  theorem3_bound,
)

B1, B2 = Fraction(19, 10), Fraction(23, 10)
EXAMPLE = [(0, -3), (1, 1), (-3, 2)]  # points (x, y) of R_3 with a changed strategy in panel a
SNAPSHOTS = [(B1, 50), (B1, 30), (B1, 10), (B2, 30)]  # (b, beta) of panel b
T_SNAPSHOT = 64
TRAJECTORIES = 200
CURVES = {B1: (10, 20, 30, 40, 50, 60), B2: (10, 20, 30, 40, 50)}  # values of beta of panels c and d
T_CURVES = 512
LIFETIME_BETAS = (10, 15, 20, 25, 30, 35, 40, 45, 50, 60)  # panel e, b = 1.9
T_LIFETIME = 128  # horizon for the values of beta of panel e without a curve in panel c
T_BOUND = 192  # horizon of the bound of Theorem 3
EPS = 0.05


def workers():
  '''Number of cores available to the current process.'''
  return len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()


def panel_a():
  '''The symmetric state s_3 on R_3, and the example with three changed strategies and the asymmetry 3/49.'''
  c = 6  # index of the origin in the window of square_trajectory for T = 3
  s3 = square_trajectory([(0, 0)], B1, 3)[3][c - 3 : c + 4, c - 3 : c + 4]
  example = s3.copy()
  for x, y in EXAMPLE:
    example[3 + y, 3 + x] = ~example[3 + y, 3 + x]
  assert asymmetry_changes(s3) == 0 and np.count_nonzero(~s3) == 41
  assert Fraction(asymmetry_changes(example), example.size) == Fraction(3, 49)
  data.write_npz(data.panel('fig3', 'a') / 'data.npz', state=s3)
  data.write_json(data.panel('fig3', 'a') / 'data.json', {'b': dec_tex(B1, 'lo'), 't': 3, 'changed': EXAMPLE})


def panel_b():
  '''The states of generations 63 and 64 on [-65, 65]^2 of the four trajectories with the seed 0.'''
  prev, cur = [], []
  for b, beta in SNAPSHOTS:
    *_, p, c = stochastic_trajectory(b, beta, T_SNAPSHOT, np.random.default_rng(0))
    prev.append(ball(p, T_SNAPSHOT + 1))
    cur.append(ball(c, T_SNAPSHOT + 1))
  data.write_npz(data.panel('fig3', 'b') / 'data.npz', prev=np.array(prev), cur=np.array(cur))
  data.write_json(
    data.panel('fig3', 'b') / 'data.json',
    {'t': T_SNAPSHOT, 'seed': 0, 'b': [dec_tex(b, 'lo') for b, _ in SNAPSHOTS], 'beta': [s for _, s in SNAPSHOTS]},
  )


def series(b, beta, T, r):
  '''Asymmetry and fraction of defectors of R_t for t = 0, ..., T in trajectory r of the stochastic rule.'''
  rng = np.random.default_rng([b.numerator, b.denominator, beta, r])
  out = np.zeros((2, T + 1))
  for t, C in enumerate(stochastic_trajectory(b, beta, T, rng)):
    S = ball(C, t)
    out[:, t] = asymmetry_changes(S) / S.size, np.count_nonzero(~S) / S.size
  return out


def simulate(cases):
  '''Mean asymmetry, standard error of the mean asymmetry, and mean fraction of defectors, for every (b, beta).

  cases is a list of triples (b, beta, T). Each case has TRAJECTORIES trajectories of T generations.
  '''
  tasks = [(b, beta, T, r) for b, beta, T in cases for r in range(TRAJECTORIES)]
  with ProcessPoolExecutor(workers()) as ex:
    out = list(ex.map(series, *zip(*tasks)))
  res = {}
  for i, (b, beta, _) in enumerate(cases):
    X = np.array(out[i * TRAJECTORIES : (i + 1) * TRAJECTORIES])
    res[b, beta] = X[:, 0].mean(0), X[:, 0].std(0, ddof=1) / np.sqrt(TRAJECTORIES), X[:, 1].mean(0)
  return res


def panels_cd(res):
  '''The mean asymmetry against the generation, for b = 1.9 (panel c) and b = 2.3 (panel d).'''
  for b, p in zip(CURVES, 'cd'):
    data.write_json(
      data.panel('fig3', p) / 'data.json',
      {
        'b': dec_tex(b, 'lo'),
        'trajectories': TRAJECTORIES,
        'eps': EPS,
        'beta': list(CURVES[b]),
        'mean_asymmetry': [res[b, beta][0].tolist() for beta in CURVES[b]],
      },
    )


def panel_e(res):
  '''The lifetime from the simulated mean asymmetry and from the bound of Theorem 3, for b = 1.9.

  For t <= T_BOUND, the bound of Theorem 3 is at most the bound of Corollary 4 and at least the simulated mean
  minus four standard errors (asserted).
  '''
  mu = deviation_means(B1, LIFETIME_BETAS, T_BOUND)
  simulated, bounded = [], []
  for beta in LIFETIME_BETAS:
    mean, sem, _ = res[B1, beta]
    bound = theorem3_bound(mu[beta])
    n = min(len(mean), T_BOUND + 1)
    assert (bound <= corollary4_bound(B1, beta, T_BOUND) + 1e-12).all()
    assert (mean[:n] <= bound[:n] + 4 * sem[:n]).all(), beta
    simulated.append(lifetime(mean, EPS))
    bounded.append(lifetime(bound, EPS))
  assert None not in simulated + bounded
  data.write_json(
    data.panel('fig3', 'e') / 'data.json',
    {
      'b': dec_tex(B1, 'lo'),
      'eps': EPS,
      'beta': list(LIFETIME_BETAS),
      'lifetime_simulated': simulated,
      'lifetime_theorem3': bounded,
    },
  )
  return simulated, bounded


def claims(res, simulated, bounded):
  '''Values behind four claims about the simulations, with an assertion for each claim.

  In panel c, the mean asymmetry for b = 1.9 in the last 128 generations is between 0.22 and 0.30. In panel d,
  the mean asymmetry for b = 2.3 remains below 0.11. For b = 2.3, defectors occupy most of R_t. The simulated
  lifetime and the lifetime from Theorem 3 are of the same order of magnitude.
  '''
  late = slice(T_CURVES - 127, T_CURVES + 1)
  out = {
    'panel_c_late_mean_asymmetry': [
      min(float(res[B1, s][0][late].min()) for s in CURVES[B1]),
      max(float(res[B1, s][0][late].max()) for s in CURVES[B1]),
    ],
    'panel_d_largest_mean_asymmetry': max(float(res[B2, s][0].max()) for s in CURVES[B2]),
    'b2_smallest_mean_defector_fraction': min(float(res[B2, s][2][1:].min()) for s in CURVES[B2]),
    'largest_standard_error': {dec_tex(b, 'lo'): max(float(res[b, s][1].max()) for s in CURVES[b]) for b in CURVES},
    'lifetime_ratio_simulated_to_theorem3': [a / c for a, c in zip(simulated, bounded)],
  }
  data.write_json(data.NUMBERS / 'fig3_claims.json', out)
  lo, hi = out['panel_c_late_mean_asymmetry']
  assert 0.22 <= lo and hi <= 0.30, out
  assert out['panel_d_largest_mean_asymmetry'] < 0.11, out
  assert out['b2_smallest_mean_defector_fraction'] > 0.5, out
  assert all(0.1 <= r <= 10 for r in out['lifetime_ratio_simulated_to_theorem3']), out


def main():
  t0 = time.time()
  panel_a()
  panel_b()
  cases = [(b, beta, T_CURVES) for b in CURVES for beta in CURVES[b]]
  cases += [(B1, beta, T_LIFETIME) for beta in LIFETIME_BETAS if beta not in CURVES[B1]]
  res = simulate(cases)
  panels_cd(res)
  simulated, bounded = panel_e(res)
  claims(res, simulated, bounded)
  print(f'fig3: {time.time() - t0:.0f} s with {workers()} processes', flush=True)


if __name__ == '__main__':
  main()
