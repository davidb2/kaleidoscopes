# Fractals and mirrors in evolutionary kaleidoscopes

![Figure 1](src/figs/fig1/fig1.png)

The repository has the code for the paper *Fractals and mirrors in evolutionary kaleidoscopes* by David Brewster
and Martin A. Nowak. The simulations and exact computations are written in Python 3. The proofs are written in
Lean 4 with the Mathlib library.

## Layout

```
src/
  kaleidoscopes/   Python package: the deterministic rule, the stochastic rule, the graphs, the orbit engine,
                   and the figure style
    make/          one module per figure, with the computation of the data of every panel
      text/        the computations behind the claims of the text without a figure
  figs/
    fig1/          one folder per figure, with the figure notebook fig1.ipynb and the image fig1.png
      a/           one folder per panel, with the panel notebook a.ipynb, the data, and a.png
    ...
  numbers/         the results of the modules in make/text and of the claims about the simulations
  tests/           checks of the rules and of the engines on small cases
lean/              Lean 4 proofs of the formal results of the paper (see lean/README.md)
```

We draw each panel in the panel notebook from the data of the panel folder. The panel is saved as PNG (600 dpi)
and as PDF. Numbers and short lists are stored in `data.json`. States of many individuals are stored in
`data.npz`. In each figure notebook, the panels are placed at the final positions. The panel letters are added
in the figure notebook.

## Figures

| Figure | Folder | Data | Computation time | Content |
|---|---|---|---|---|
| 1 | `src/figs/fig1` | `python -m kaleidoscopes.make.fig1` | 2 s on one core | The expanding front on the square lattice (Theorem 1) |
| 2 | `src/figs/fig2` | `python -m kaleidoscopes.make.fig2` | 10 s on one core | Mirrors and the chamber game of the groups $I_2(p)$ (Proposition 2) |
| 3 | `src/figs/fig3` | `python -m kaleidoscopes.make.fig3` | 2 h 6 min on 48 cores | Kaleidoscopes under the stochastic rule (Theorem 3 and Corollary 4) |
| S1 | `src/figs/figS1` | `python -m kaleidoscopes.make.figS1` | 30 s on one core | One kaleidoscope for each group $I_2(p)$ with $p = 2, \dots, 8$ |
| S2 | `src/figs/figS2` | `python -m kaleidoscopes.make.figS2` | 14 min on one core, 17 GB of memory | Expanding fronts on the cube and on the hypercube |
| S3 | `src/figs/figS3` | `python -m kaleidoscopes.make.figS3` | 2 s on one core | The group $H_3$ on the icosahedron |
| S4 | `src/figs/figS4` | `python -m kaleidoscopes.make.figS4` | 8 to 14 min on 48 cores, 14 GB of memory | Planes through kaleidoscopes of lattices in three and four dimensions |

The data of Figs. 3, S2, and S4 were computed on a node of a computing cluster. The curves of Fig. 3c to 3e are
means over 200 trajectories of the stochastic rule. Trajectory r for the values b and β has the random seed
[numerator of b, denominator of b, β, r].

## Running

```
pip install -e src
cd src/figs/fig1/a
jupyter nbconvert --to notebook --execute --inplace a.ipynb
```

We recompute the data of a figure with the module of the figure from the folder `src/`, for example
`python -m kaleidoscopes.make.fig1`. The data files in every panel folder of the figure are overwritten. The
computations of the claims without a figure are in `kaleidoscopes.make.text`. The checks are executed with
`python -m pytest src/tests`. The Lean proofs are built as described in `lean/README.md`.

## Model

Each individual of a graph is a cooperator (C) or a defector (D). A cooperator with k cooperating neighbors
earns w + k. A defector with k cooperating neighbors earns bk. In the deterministic rule, all individuals update
at once. Each individual adopts the strategy of the highest earner in the closed neighborhood. The closed
neighborhood of an individual consists of the individual and the neighbors. In the stochastic rule, individual
y adopts the strategy of a member x of the closed neighborhood of y with probability proportional to exp(βπ_x).
The payoff of x is π_x. The selection strength is β.

The payoffs of the deterministic rule are compared in exact integer arithmetic. At a tie between the best
cooperator and the best defector of a closed neighborhood, the computation is stopped with a `ValueError`. Let Δ
be the largest number of neighbors of an individual. A comparison value is a number (w + i)/j with integers
0 ≤ i ≤ Δ and 1 ≤ j ≤ Δ. For the deterministic rule, the trajectory is the same for every b between two
consecutive comparison values. Each b of a figure lies strictly between two consecutive comparison values.

## Claims

The table has one row for each claim of the paper with a computation. Each claim is checked by an `assert`
statement or by a `ValueError` in the module of the last column.

| Claim | Paper | Module |
|---|---|---|
| No state of a computed trajectory of the deterministic rule has a tie. | Lemma S1 | `lattice.step`, `graphs.step`, `orbits.trajectory` |
| For 1.8 < b < 2 and 1 ≤ t ≤ 256 on $\mathbb{Z}^2$, the rows y = t and y = t − 1 of generation t equal $P_t$. No defector lies above the row y = t. | Theorem 1 | `make/fig1.py` |
| For t ≤ 256, the row y = t of generation t has only defectors exactly at t = 0 and at t = $2^k$ with 0 ≤ k ≤ 8. | Fig. 1a, Corollary S8 | `make/fig1.py` |
| Generation 128 has 50,389 defectors, the number in Table 2 of Nowak and May, Int. J. Bifurcation Chaos 3, 35 (1993). | check of the code | `make/fig1.py` |
| On $\mathbb{Z}^3$ for 1 ≤ t ≤ 128 and on $\mathbb{Z}^4$ for 1 ≤ t ≤ 129, the outer level t of generation t equals $P_t^{d-1}$. | Theorem 1 for d = 3, 4, Fig. S2 | `make/figS2.py`, `make/text/fronts_zd.py` |
| Level t − 1 has more defectors than level t at every odd t with 3 ≤ t ≤ 19 on $\mathbb{Z}^3$ and 3 ≤ t ≤ 9 on $\mathbb{Z}^4$. The inequality holds at every odd t up to 127 on $\mathbb{Z}^3$ and up to 129 on $\mathbb{Z}^4$. | SI Sec. S2 | `make/text/fronts_zd.py` |
| At w = 1, the interval of Theorem 1 is empty for 3 ≤ d ≤ 12. For 2 ≤ d ≤ 8 and a grid of weights w, the interval is nonempty exactly when 2w > $3^d - 3 \cdot 2^d + 2$. | Corollary S7 | `make/text/fronts_zd.py` |
| On the 99 × 99 board for b = 1.85 and t ≤ 217, the board state equals the lift of the state of the chamber game in every generation. The chamber has 1275 individuals. | Proposition 2, Fig. 2b, 2c | `make/fig2.py` |
| Each state of Figs. 2 and S1 is symmetric under the group $I_2(p)$ of order 2p. | Figs. 2 and S1 | `make/fig2.py`, `make/figS1.py` |
| The graphs are the tiling by squares and octagons and the triangular lattice with 12 neighbors. For every interval between consecutive comparison values inside the stated ranges of b, for 1 ≤ u ≤ $2^k$, and for $2^k + u$ ≤ 256, the front of generation $2^k + u$ equals the part at graph distance $2^k + u$ of the union of the translates of the front of generation u by the corner vectors of $2^k$. The corner vectors of r are the vectors from the initial defector to the individuals at graph distance r with the largest Euclidean distance. | SI Sec. S2 | `make/text/plane_graphs.py` |
| The sphere of Fig. S3 has 10,242 vertices and 15 mirrors. The group of the mirrors has order 120. The trajectory on the orbits equals the trajectory on all vertices for t ≤ 29. The state has period 6 from generation 23. | Fig. S3, Proposition S11 | `make/figS3.py` |
| The state $s_3$ for b = 1.9 has 41 defectors and asymmetry 0. The example of Fig. 3a has asymmetry α = 3/49. | Fig. 3a | `make/fig3.py` |
| For b = 1.9, every β of Fig. 3e, and t ≤ 192, the bound of Theorem 3 is at most the bound of Corollary 4. The simulated mean asymmetry is at most the bound of Theorem 3 plus 4 standard errors. | Theorem 3, Corollary 4 | `make/fig3.py` |
| On the square lattice, Δ = 8 and V(r) = $(2r+1)^2$. The right side of Corollary 4 is at most $(128/3)\,t^3 e^{-\beta\delta}$. For w = 1 and 1.8 < b < 2, δ = min{2 − b, 5b − 9}, with δ = 1/10 at b = 1.9. | Corollary 4, Lemma S15 | `make/text/corollary4_square.py` |
| In Fig. 3c, the mean asymmetry in the last 128 generations is between 0.22 and 0.30. In Fig. 3d, the mean asymmetry remains below 0.11. In Fig. 3e, each simulated 0.05-lifetime is between 0.1 and 10 times the 0.05-lifetime from the bound of Theorem 3. | Fig. 3 | `make/fig3.py` |

The results of the modules in `make/text` and of the claims of Fig. 3 are stored in `src/numbers`. The first ties
of the deterministic rule at the comparison values inside the stated ranges of the plane graphs are stored in
`src/numbers/plane_graphs.json`.

## Notation

| Paper | Code | Meaning |
|---|---|---|
| $b$ | `b` | payoff of a defector per cooperating neighbor |
| $w$ | `w` | payoff of a cooperator in addition to the number of cooperating neighbors |
| $t$, $T$ | `t`, `T` | generation, last generation |
| $s_t$ | `C` | state in generation $t$, an array with `True` for a cooperator |
| $M$ | `lattice.step`, `lattice.orthant_step`, `graphs.step` | update map of the deterministic rule |
| $(w+i)/j$ | `lattice.comparison_values`, `graphs.comparison_values` | comparison values |
| $S_m$ | `front.odd_entries` | odd positions in row $m$ of Pascal's triangle |
| $P_t$ | `front.front`, `front.front_row` | expanding front of generation $t$ |
| $P_t^{d-1}$ | `front.front_power` | product of $d - 1$ copies of $P_t$ |
| interval of Theorem 1 | `front.theorem_interval` | interval of $b$ for $\mathbb{Z}^d$ and $w$ |
| $\Gamma$, $I_2(p)$ | `chamber.group`, `chamber.dihedral` | group of symmetries, dihedral group of order $2p$ |
| $\mathcal{C}$ | `chamber.board_chamber`, `chamber.in_wedge` | chamber |
| $M_{\mathcal{C}}$ | `chamber.chamber_game` | update map of the chamber game |
| simple roots, dominant point | `rootlattices.simple_roots`, `orbits.dominant` | root system of a reflection group, representative of an orbit |
| orbit game | `orbits.Quotient`, `orbits.trajectory` | game on the orbits of a reflection group |
| $\beta$ | `beta` | selection strength of the stochastic rule |
| $R_t$ | `stochastic.ball` | individuals at graph distance at most $t$ from the initial defector |
| $\kappa_O$, $\alpha(s)$ | `stochastic.asymmetry_changes`, `stochastic.asymmetry` | number of cooperators of an orbit $O$, asymmetry |
| $q_s(x, \chi)$ | `stochastic.adoption_probability` | probability of the adoption of strategy $\chi$ by individual $x$ in state $s$ |
| $\mu_u$ | `stochastic.deviation_means` | expected number of individuals with a strategy other than the strategy in $s_{u+1}$, after one generation of the stochastic rule from $s_u$ |
| $\Delta$, $V(r)$ | `stochastic.DELTA`, `stochastic.V` | largest number of neighbors, number of individuals within distance $r$ |
| $\delta$ | `stochastic.delta` | smallest value of $\lvert w + i - bj \rvert$ |
| $\varepsilon$ | `EPS` in `make/fig3.py` | threshold of the mean asymmetry, 0.05 |
| $\varepsilon$-lifetime | `stochastic.lifetime` | first generation with a mean asymmetry above $\varepsilon$ |

## License

The code is released under the MIT license (`LICENSE`).
