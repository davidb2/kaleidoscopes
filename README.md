# Fractals and mirrors in evolutionary kaleidoscopes

![Figure 1](src/figs/fig1/fig1.png)

Code for the paper *Fractals and mirrors in evolutionary kaleidoscopes* by David Brewster and Martin A. Nowak.
The simulations and exact computations are written in Python 3. The proofs are written in Lean 4 with the
Mathlib library.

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
  numbers/         the results of the modules in make/text
  tests/           checks of the rules and of the engines on small cases
lean/              Lean 4 proofs of the formal results of the paper (see lean/README.md)
```

Each panel notebook reads the data in the panel folder and saves the panel as PNG (600 dpi) and PDF.
Numbers and short lists are stored in `data.json`. States of many individuals are stored in `data.npz`.
Each figure notebook places the panels at the final positions and adds the panel letters.

## Figures

| Figure | Folder | Data | Content |
|---|---|---|---|
| 1 | `src/figs/fig1` | `python -m kaleidoscopes.make.fig1` | The expanding front on the square lattice (Theorem 1) |
| 2 | `src/figs/fig2` | `python -m kaleidoscopes.make.fig2` | Mirrors and the chamber game of the groups $I_2(p)$ (Proposition 2) |
| 3 | `src/figs/fig3` | `python -m kaleidoscopes.make.fig3` | Kaleidoscopes under the stochastic rule (Theorem 3 and Corollary 4) |
| S1 | `src/figs/figS1` | `python -m kaleidoscopes.make.figS1` | One kaleidoscope for each group $I_2(p)$ with $p = 2, \dots, 8$ |
| S2 | `src/figs/figS2` | `python -m kaleidoscopes.make.figS2` | Expanding fronts on the cube and on the hypercube |
| S3 | `src/figs/figS3` | `python -m kaleidoscopes.make.figS3` | The group $H_3$ on the icosahedron |
| S4 | `src/figs/figS4` | `python -m kaleidoscopes.make.figS4` | Planes through kaleidoscopes of lattices in three and four dimensions |

The notebooks of Figs. 2, 3, and S1 to S4 are being added.

## Running

```
pip install -e src
cd src/figs/fig1/a
jupyter nbconvert --to notebook --execute --inplace a.ipynb
```

The data of a figure are recomputed with the module of the figure, run from `src/`, for example
`python -m kaleidoscopes.make.fig1`. The data files in every panel folder of the figure are overwritten.
The run times are listed in the Figures table. The checks are run with `python -m pytest src/tests`.

## Model

Each individual of a graph is a cooperator (C) or a defector (D). A cooperator with k cooperating neighbors
earns w + k. A defector with k cooperating neighbors earns bk. In the deterministic rule, all individuals update
at once. Each individual adopts the strategy of the highest earner in the closed neighborhood. The closed
neighborhood of an individual consists of the individual and the neighbors. In the stochastic rule, individual
y adopts the strategy of a member x of the closed neighborhood of y with probability proportional to exp(βπ_x),
where π_x is the payoff of x and β is the selection strength. Payoffs of the deterministic rule are compared
in exact integer arithmetic. A tie between the best cooperator and the best defector of a closed neighborhood is
reported as an error.

## Notation

| Paper | Code | Meaning |
|---|---|---|
| $b$ | `b` | payoff of a defector per cooperating neighbor |
| $w$ | `w` | payoff of a cooperator in addition to the number of cooperating neighbors |
| $t$, $T$ | `t`, `T` | generation, last generation |
| $s_t$ | `C` | state in generation $t$, an array with `True` for a cooperator |
| $\beta$ | `beta` | selection strength of the stochastic rule |

## License

The code is released under the MIT license (`LICENSE`).
