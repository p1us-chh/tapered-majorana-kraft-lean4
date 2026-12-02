# Exact Residual Pauli Weight, Blockwise Kraft Capacity, and Spanning Triangle Factors for Parity-Tapered Fermion-to-Qubit Mappings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735759.svg)](https://doi.org/10.5281/zenodo.24735759)

Haohe Chen · Independent Researcher · Preprint, 2 December 2026

[Read the paper (PDF)](paper/tapered-majorana-kraft-lean4.pdf) · [LaTeX source](paper/main.tex) · [Theorem and verification audit](AUDIT.md)

Fix the product of each even block of Majorana generators to a prescribed single-qubit $Z$. Which weights can the surviving Pauli words have, and which quadratic terms can act on just one surviving qubit in the same encoding? This standalone artifact gives exact answers over all phase-free Pauli frames on the original $n$ qubits.

## Main theorems

1. **Minimum residual cost.** For one block of $n\ge1$ modes the minimum total weight outside the parity pin is $R(n)=2nh+3(n-3^h)$, where $h=\lfloor\log_3 n\rfloor$. A two-root ternary forest attains it. Every pinned frame pays $2n$ additional letters on its pivot. For $n\ge2$, exchanging a generator for parity gives a strictly lighter unrestricted frame. For positive spin blocks of $u,d$ modes at distinct pins, the minimum residual cost is $R(u)+R(d)$. [Formal target](lean/TaperedMajoranaWeight/Target.lean)
2. **Labelled capacities.** For any partition into nonempty even blocks and any distinct prescribed pivots, nonnegative integer caps $\ell_i$ are feasible exactly when each block $B$ satisfies $\sum_{i\in B}3^{-\ell_i}\le2$. Every feasible budget admits a witness with disjoint spectators across blocks and one local anticommutation per pair. The Pareto frontier is equality in every block. [Formal target](lean/DeepDiveExpansionFollowup2/Target.lean)
3. **One-qubit bilinears.** Requests must preserve each block. Two labels allow no local pair, and four labels allow all six. In every larger block, each requested component must have at most three vertices and the request must differ from a spanning perfect matching. The sharp edge maximum adds across blocks. A block of $N\ge6$ labels contributes $N$ if $3\mid N$ and $N-1$ otherwise. For a parity-preserving graph with all block sizes divisible by six, a frame localizes at least $2n$ requested pairs exactly when the graph has a spanning triangle factor. [Formal target](lean/DeepDiveExpansionFollowup9/Target.lean)

For an individual generator, residual weight describes its map between parity sectors. For a within-block bilinear, the residual word acts inside the fixed sector. Edges count unordered pairs of original labels.

## Reproduce the Lean checks

With [Elan](https://github.com/leanprover/elan) and Git installed, run the following from the directory containing `lakefile.toml`. The toolchain is Lean **4.36.0**. The manifest pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes all transitive revisions.

```sh
lake exe cache get
lake build
lake env lean lean/TaperedMajoranaWeight/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup2/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup9/Verify.lean
```

The default build checks each module's definitions, sanity examples, target and proof. Each final command prints the dependencies of its theorem. The observed set for all three is `[propext, Classical.choice, Quot.sound]`. The release contains 15 Lean files and 2,744 physical source lines. [Audit and proof hashes](AUDIT.md)

## Reproduce the finite examples

The three independent Python programs require Python 3.12 or later and the `z3-solver` package. The audit used Python 3.13.16 and `z3-solver` 5.4.1.0. From the same directory, the following commands reproduce the finite checks using [uv](https://docs.astral.sh/uv/).

```sh
uv run --no-project --python 3.13 --with z3-solver==5.4.1.0 python lean/TaperedMajoranaWeight/explore.py --max-n 7 --witnesses
uv run --no-project --python 3.13 --with z3-solver==5.4.1.0 python lean/DeepDiveExpansionFollowup2/explore.py
uv run --no-project --python 3.13 --with z3-solver==5.4.1.0 python lean/DeepDiveExpansionFollowup9/explore.py
```

The module directories preserve their original `NOVELTY_CHECK.md` search records. Some historical paths in those records refer to the larger discovery workspace. The commands above use the entry points shipped in this release.

## Build and cite the paper

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

This produces `main.pdf`. The distributed PDF has the descriptive filename linked above. Citation metadata for the preprint and artifact is in [CITATION.cff](CITATION.cff). The distribution uses the [MIT license](LICENSE).
