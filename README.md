# A 12-Approximation for Generalized Binary Search in Weighted Trees

[![Lean 4 CI](https://github.com/Changjian-Zeng/weighted-tree-search-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Changjian-Zeng/weighted-tree-search-lean4/actions/workflows/lean_ci.yml)
[![Paper DOI 10.5281/zenodo.25734440](https://img.shields.io/badge/Paper_DOI-10.5281%2Fzenodo.25734440-0077B6)](https://doi.org/10.5281/zenodo.25734440)
[![Software DOI 10.5281/zenodo.25734401](https://img.shields.io/badge/Software_DOI-10.5281%2Fzenodo.25734401-087F68)](https://doi.org/10.5281/zenodo.25734401)

A query at a vertex costs its price. It either finds the hidden target or points to the next vertex on the path to it. The goal is to minimize the **worst total cost** over all targets.

This Lean 4 development proves a deterministic **12-approximation** and an **integrality-gap upper bound of $6+4\sqrt{2}$**. Prices need not be monotone. The results cover both standard stopping rules and a common generalization.

| Model | When may the search stop? | Prices |
| --- | --- | --- |
| [Hitting](src/GenStandard.lean#L26) | The target must be queried, even on a singleton. | Positive |
| [Identification](src/GenStandard.lean#L34) | A uniquely determined target may be reported for free. | Nonnegative |
| [Mixed](src/ParametricSearch.lean#L50) | Only designated targets require a hit. The candidate and query sets can differ. | Nonnegative |

In the mixed model, required hits must be legal, and every path between two distinct candidates must contain a legal query, endpoints included. These are the [feasibility conditions](src/MixLiftGap.lean#L15).

## One policy for all targets

Fix any feasible matrix $x$ of the [path relaxation](docs/PROOFS.md). Row $i$ assigns a fractional cost $q_i=\sum_v w_v x_{iv}$ to target $i$. For each real $T>1$, [simultaneous rounding](src/GenMixed.lean#L26) constructs **one policy** whose bill satisfies

$$
C_i \le \frac{2T(T+1)}{T-1}\,q_i \qquad \text{for every target } i.
$$

Choosing $T=1+\sqrt{2}$ [minimizes this expression](src/GenParam.lean#L76). For each model, let $\mathrm{LP}$ be the minimum possible maximum row cost and $\mathrm{OPT}$ the minimum worst-case search cost. Rounding an optimal matrix gives the [gap bound](src/GenStandard.lean#L57)

$$
\mathrm{LP} \le \mathrm{OPT} \le (6+4\sqrt{2})\,\mathrm{LP}.
$$

For identification this uses the direct relaxation `LP_free`. An optional diagonal entry $x_{ii}$ still costs $w_i x_{ii}$.

The algorithm constructs the rows from the input using projected subgradient steps and bisection, without an LP solver. At $T=7/3$ and $k=106$, the rounding and projection factors multiply to $(35/3)(108/105)=12$.

## Check the results

Start with [the two standard models](src/GenStandard.lean#L86) or [the mixed theorem](src/ParametricSearch.lean#L50). Import `ParametricSearch` for the full development. The [proof guide](docs/PROOFS.md) explains the rounding argument and rational parameter choices.

With [elan](https://github.com/leanprover/elan) and Python 3 installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env python3 scripts/check_axioms.py
```

The project pins [Lean 4.36.0](lean-toolchain) and [Mathlib](lake-manifest.json). CI builds 115 proof modules and audits 1,079 named declarations. The proofs use non-executable relations in `Prop`. They cover correctness, selected counts and arithmetic bounds. The paper proves strong polynomiality in the arithmetic model for fixed $k$ and analyzes bit complexity separately.

[Module index](docs/MODULES.md) · [Earlier algorithms](docs/EARLIER.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)
