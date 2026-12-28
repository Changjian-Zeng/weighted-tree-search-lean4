# Constant-Factor Approximation and Integrality Gap for Generalized Binary Search in Weighted Trees (Lean 4 Formalization)

[![Lean 4 CI](https://github.com/Changjian-Zeng/weighted-tree-search-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Changjian-Zeng/weighted-tree-search-lean4/actions/workflows/lean_ci.yml)

This repository contains a self-contained Lean 4 formalization of constant-factor approximation algorithms, fractional relaxation integrality gaps, and operation-count bounds for **Generalized Binary Search (adaptive vertex querying) in arbitrary finite vertex-weighted trees**.

## Parametric and mixed search

Import `ParametricSearch` for the full development. The original `PrefixSearch` import remains available with its original proofs. The extensions use the same Lean and Mathlib versions. No table of formal proofs substitutes for the mathematical arguments in the paper.

A mixed instance has candidate targets `I`, legal questions `L` and a set `F` of candidates requiring an actual hit. The assumptions in [Mixed.Legal](MixLiftGap.lean) are `F ⊆ I`, `F ⊆ L` and at least one legal question on every path between distinct candidates. Prices can be zero. The LP diagonal is fixed to one only for required targets. On each legal answer branch a single continuation serves all surviving targets.

| Result | Entry points in the `TreeSearch` namespace |
| --- | --- |
| Every real `T > 1`, every feasible matrix, one policy and all targets with factor `A(T) = 2 T (T+1)/(T-1)` | [Parametric.real_parameter](GenMixed.lean), [Parametric.trace_sound](GenRound.lean) |
| Optimum of this factor at `T = 1 + sqrt 2` and gap at most `6 + 4 sqrt 2` | [Param.minimum](GenParam.lean), [Parametric.sharp_parameter_gap](GenMixed.lean), [Parametric.optimal_gaps](GenStandard.lean) |
| Both original LPs and policies, including identification with zero prices | [Parametric.parametric_gaps and rational_solver_12](GenStandard.lean) |
| Monotone homogeneous objectives and finite distributions at fixed prices | [Parametric.objectives and distribution](GenMixed.lean), [standard specializations](GenStandardObjectives.lean) |
| A non-target can be priced using all branches except a largest one, with peak at most twice the LP value | [MixedPrice.Price.bound](MixPrice.lean), [MixedPrice.cross_charge](MixPriceCross.lean), [budget_equivalence](MixPriceInt.lean) |
| Mixed projected solver with `h = 2k`, including the factor 12 at `k = 106` | [Projected.run_total, run_sound, mixed_param and mixed_12](MixRun.lean) |
| One rational input, one integer run, original-price bounds against LP and OPT | [Projected.mixed_rational_12 and mixed_rational_tuned](ParametricSearch.lean) |

### Grid and parameter choices

The mixed solver uses the conservative choice `h = 2k` on every active block, including all-target blocks. It works without trimming. A column mask removes unavailable entries and each update resets mandatory diagonals. At `T = 7/3` and `k = 106` the multiplier is 12. For a block of size `s` and cleared peak `W`, the saved and inflated matrices have denominators `D = h s W` and `E = (h−1)D`. The corresponding thresholds and total retained masses have denominator `15E`. The original standard solvers below keep `h = k`.

The alternative `T = 41/17` gives `A = 1189/102`. The product `A (k+2)/(k−1)` equals `12 − 1/3468` at `k = 103`. Its grid uses `493E`. The minimality result in [GenTuning](GenTuning.lean) applies only to this product formula optimized over `T`. It gives no lower bound on necessary probes or achievable approximation factors. The real minimizer is used for a mathematical gap bound. The rational solvers use rational parameters throughout.

### Scope of verification

[MixRun](MixRun.lean) proves existence of recorded runs and proves the guarantee for every such run. [MixUnits](MixUnits.lean) relates the saved matrix, its inflation and the rounding trace on the same block. A trace is a proposition. It allows valid choices of violated constraints and tied entries, and certifies stopping and progress without listing every intermediate move. The proof bounds the bisection depth and recursive calls per active block. The bound on updates per test is built into the fuel. [GenBit](GenBit.lean) bounds original-price labels and selected stage numerators even when the projection peak is clipped. No bound is asserted for each entry of an arbitrary split of tied mass.

The formalization excludes executable extraction, an instruction-level RAM model, a complete primitive-operation count, and the end-to-end bit running time. In particular, the mathematical approximation theorem and the exact arithmetic analysis have different verification scopes. The principal mixed solver statements do not assume an oracle for the LP, packing, or rounding.

## Standard prefix rounding

Import `PrefixSearch` to load the original 70-module development. All vertices of the finite tree are candidates and legal queries. Prices are strictly positive for hitting and nonnegative for identification. The search tree depends on the matrix and prices but works simultaneously for every target.

| Statement | Where to start |
| --- | --- |
| One tree has cost at most `(35/3) * row cost` for each target. | [TwelveSearch](TwelveSearch.lean), `TreeSearch.P12.hitting_rows` and `identification_rows` |
| The gap is at most `35/3` for the hitting LP and for the direct free-diagonal identification LP. | [TwelveSearch](TwelveSearch.lean), `hitting_gap` and `identification_gap` |
| Additive Euclidean projected subgradient steps and bisection give `(35/3)*(k+2)/(k-1)` for integer `k ≥ 2`. The smallest parameter giving at most 12 in this expression is 106. | [FreeParam](FreeParam.lean), `hitting_param`, `identification_param` and `least_parameter_twelve` |
| With `k = 106`, one strategy and one run certify both LP and optimum bounds. | [TwelveSearch](TwelveSearch.lean), `hitting_12` and `identification_12` |
| Clearing rational denominators gives integer grid and trace certificates with the original price guarantee. | [PfxUnits](PfxUnits.lean), [FreeUnits](FreeUnits.lean) and [FreeRatTrace](FreeRatTrace.lean), including `free_rational_trace_12` and `freeRat_block` |
| Simultaneous approximation extends to monotone, positively homogeneous objectives and finite distributions of legal trees at fixed prices. | [PfxObjective](PfxObjective.lean) |
| If each scenario can change query prices, the two-endpoint coordinate path has an exact gap greater than n/2 for the shared fractional matrix. | [PfxScenario](PfxScenario.lean), `scenario_gap` and `no_constant` |

### Reading the development

* [FreeLP](FreeLP.lean) defines `LP_free` using free diagonal entries. [FreeCompare](FreeCompare.lean) proves `LP_id ≤ LP_free ≤ 2 * LP_id`, where `LP_id` is the original half-normalized block bound. The transferred upper bound on `OPT_id` in terms of `LP_id` is `70/3`. On the unit edge, [CritEdge](CritEdge.lean) proves `LP_id = 3/4`, `LP_free = 1` and `LP = 3/2`.
* [TwelveBasics](TwelveBasics.lean) and [TwelveBatch](TwelveBatch.lean) use the maximum score capped by both vertex price and row cost. [CritScale](CritScale.lean) compares an edge formula with that score. An explicit example gives 11 and 10.
* [TwelvePacking](TwelvePacking.lean) obtains tight covers at every prefix. [PfxTrial](PfxTrial.lean) establishes the threshold with strict breakpoints. [PfxArea](PfxArea.lean), [TwelveCharge](TwelveCharge.lean), [TwelveTransfer](TwelveTransfer.lean) and [TwelveWalk](TwelveWalk.lean) rule out reversal and supply a stopping vertex. [TwelveCut](TwelveCut.lean) and [TwelveBatch](TwelveBatch.lean) prove the payment and progress conditions.
* [TwelveTrace](TwelveTrace.lean) records completed choices at a batch, component recursion, scans and the resulting policy. The proof of existence uses the stopping argument. The trace does not enumerate every intervening trial. `trace_sound` certifies every such trace under the stated matrix hypotheses. `trace_total` supplies a trace.
* [FreeLift](FreeLift.lean) and [FreeProject](FreeProject.lean) handle the price cap and the free-diagonal solver. [FreeCount](FreeCount.lean) sums the recursive counts over all active blocks. [PfxGrid](PfxGrid.lean) places the thresholds and retained total mass on a `1/(15D)` grid for integer prices and a `1/D` matrix. Arbitrary splits of tied flows have no asserted entrywise grid.

The original prefix proofs use `T = 7/3`. The formal traces are non-executable propositions. Matrix checks, bisection depth, and recursive calls have certified bounds. The number of elementary operations in packing, walking, compiling scans, and performing arithmetic is outside these counters. The results below describe the earlier constructions retained for reference.

## Earlier guarantees

A solver-free projected subgradient method (additive Euclidean projection in `Potential.lean` and `Direction.lean`) and multiscale rounding support two stopping conventions.

1. **Target-Hitting Model with Positive Vertex Weights** — as formulated in Dereniowski and Wrosz (`arXiv:2401.13747`, Section 1.1 and Definition 2.1), where the search policy must explicitly query the target vertex even when only one candidate vertex remains (`0 < w v`). The guarantees are an **integrality gap at most 16** and a **17-approximation** (`Main.lean`).
2. **Target-Identification Model with Nonnegative Vertex Weights** — as formulated in Dereniowski, Kosowski, Uznański, and Zou (*ICALP 2017*, LIPIcs 80, 84:1–84:14; `arXiv:1702.08207`, Sections 2.1–2.2), where the search can terminate at zero additional cost once the surviving candidate set has cardinality at most `1`, and arbitrary nonnegative weights (`0 ≤ w v`, including `w v = 0`) are permitted. The guarantees are an **integrality gap at most 32** and a **34-approximation** (`Identification.lean`).

---

## Maximum-scale rounding

[StrongSearch.lean](StrongSearch.lean) gives two entry points for binary rational prices. `TreeSearch.certified_hit_17` treats positive prices. `TreeSearch.certified_identification_34` allows zero prices. Both statements bound the sweep budget, the total number of combined rounding calls by `N` and the sum of anchor product visits and comparisons by `N*(N^3+N^2)`. The counts are independent of the price spread.

[StrongWork.lean](StrongWork.lean) also proves `TreeSearch.strong_linear_round` for a supplied feasible LP matrix. A single strategy achieves the factor 16 guarantee on every row. See [Maximum-scale rounding](STRONG_SEARCH.md) for the selection rule, grid and numerator bounds, proof structure and the limits of the formal cost model.

## Original results and doubling schedule

The earlier results in `TreeSearch` use the packing and charging lemmas of `TreeFlow`. They apply to any finite simple graph `G : SimpleGraph V` (`[Fintype V]`) equipped with a tree proof `h : G.IsTree`. In the tables, `N = Fintype.card V`.

### 1. Target-Hitting Model (`Main.lean`)

In the target-hitting model (`Search`), querying a vertex `q` either hits the target (`i = q`) or reveals the connected component (`side`) of `K \ {q}` containing `i`. Every target `i` is eventually queried (`i ∈ Q i`).

| Declaration | File | Statement Summary |
|---|---|---|
| `TreeSearch.Search` | `Plan.lean` | Inductive specification of deterministic adaptive target-hitting search trees. |
| `TreeSearch.worst`, `TreeSearch.OPT`, `TreeSearch.LP` | `Main.lean` | Worst-case query cost `max_{i} ∑_{t ∈ Q i} w t`, exact deterministic optimum `OPT`, and solver-independent fractional relaxation value `LP`. |
| `TreeSearch.linear_sandwich` | `Main.lean` | Exact fractional lower bound and constructive `16 * D` rounding theorem on any nonempty convex vertex subset. |
| `TreeSearch.lp_opt` | `Main.lean` | **16-Integrality Gap**: `LP h w ≤ OPT h w ∧ OPT h w ≤ 16 * LP h w` for arbitrary positive vertex weights `0 < w t`. |
| `TreeSearch.weighted_tree_search` | `Main.lean` | Constructive solver-free policy achieving `factor k = 16 * (k + 2) / (k - 1)` against all valid strategies for any integer accuracy parameter `k > 1`, with one initial upper-budget test followed by `s` bisection probes satisfying `2^s ≤ 2 * (k * N) + 1`, where `N = Fintype.card V`. The formal statement names this probe count `n`. |
| `TreeSearch.tree_search_guarantee` | `Main.lean` | Joint 16-integrality-gap and `factor k * OPT h w` approximation theorem. |
| `TreeSearch.tree_search_17` | `Main.lean` | **17-Approximation** (`k = 49`): explicit deterministic strategy satisfying `worst w univ Q ≤ 17 * worst w univ P` for every valid strategy `P` under arbitrary positive real weights `0 < w t`. |
| `TreeSearch.integer_tree`, `TreeSearch.resource_bounds` | `Main.lean` | Fixed-denominator rational grid representation (`den = (k - 1) * (k * N * W)`) and bounds on full matrix sweeps and hitting-stage calls (`Calls`). |
| `TreeSearch.integer_search_17` | `Main.lean` | **17-Approximation and Counts for Integer Weights**: for `p : V → ℕ` with `0 < p t < 2^L` and `N = Fintype.card V`, bounds total matrix-sweep checks by `(2 * (49 * N) + 1) * (49^2 * N^3 + 1)` and total tree-construction stage entries by `N * (N * (L + 3) + 1)`. |

### 2. Target-Identification Model with Nonnegative Weights (`Identification.lean`)

In the ICALP 2017 identification model (`SearchId`), once the surviving candidate set `K` satisfies `K.card ≤ 1`, the policy may report the target for free (`SearchId.stop`). Vertex weights satisfy `0 ≤ w t` (allowing zero-weight vertices).

The reduction works on the ambient vertex type `V` and preserves zero prices exactly.
- Zero-weight vertices `zeroVerts w = univ.filter (fun t => w t = 0)` are handled by a zero-cost `Scan` that skips excluded vertices, splitting the remaining tree into convex components (`activeBlocks h w` for components of size `≥ 2`).
- On each active block `A` (`2 ≤ A.card`, `0 < w t` on `A`), if an identification policy identifies `i ∈ A` without querying `i`, it must query every neighbor of `i` in `A` (`SearchId.neighbors_subset`). Defining the locally star-truncated weight `posStar G w A v = min (w v) (∑_{u ∈ N_A(v)} w u)` on `A` gives a factor-2 lower-bound bridge (`toSearch_posStar_cost`) and a lossless factor-1 upper-bound restoration (`hit_to_id`) back to `SearchId`.

| Declaration | File | Statement Summary |
|---|---|---|
| `TreeSearch.SearchId` | `Identification.lean` | Inductive specification of deterministic adaptive identification strategies (`stop` when `K.card ≤ 1`, or `ask`). |
| `TreeSearch.OPT_id`, `TreeSearch.LP_id` | `Identification.lean` | Optimal worst-case identification cost `OPT_id` and block-normalized fractional relaxation `LP_id` under `0 ≤ w t`. |
| `TreeSearch.toSearch_posStar_cost`, `TreeSearch.hit_to_id` | `Identification.lean` | Two-sided star-truncated weight bridge between `SearchId` under `w` and `Search` under `posStar G w A`. |
| `TreeSearch.icalp2017_lp_id_opt` | `Identification.lean` | **32-Integrality Gap (General Nonnegative Weights)**: `0 ≤ LP_id h w ∧ LP_id h w ≤ OPT_id h w ∧ OPT_id h w ≤ 32 * LP_id h w` for all `0 ≤ w t` and `N ≥ 1`. |
| `TreeSearch.icalp2017_lp_posStar_opt` | `Identification.lean` | Direct fractional sandwich against `TreeSearch.LP` at `w_star = posStar G w univ` when `N ≥ 2` and `0 < w t`: `LP h w_star ≤ 2 * OPT_id h w` and `OPT_id h w ≤ 16 * LP h w_star`. |
| `TreeSearch.icalp2017_weighted_tree_search`, `TreeSearch.icalp2017_tree_search_guarantee` | `Identification.lean` | Parameterized solver-free `2 * factor k` identification strategy and fractional sandwich for all `0 ≤ w t` and `k > 1`. |
| `TreeSearch.icalp2017_tree_search_34` | `Identification.lean` | **34-Approximation** (`k = 49`): explicit `SearchId` policy satisfying `worst w univ Q ≤ 34 * OPT_id h w` for arbitrary nonnegative real weights `0 ≤ w t`. |
| `TreeSearch.icalp2017_integer_search_34` | `Identification.lean` | **34-Approximation and Counts for Nonnegative Integer Weights**: for `p : V → ℕ` with `p t < 2^L` (allowing `p t = 0`), achieves 34-approximation on a fixed-denominator rational grid per active block while preserving the exact global polynomial bounds `(2 * (49 * N) + 1) * (49^2 * N^3 + 1)` and `N * (N * (L + 3) + 1)` summed over all active blocks. |

### Verification scope and running time

The strategies and their operational traces are non-executable specifications in `Prop`. A policy has one continuation per answer component. The relations allow choices of legal moves. Fixed vertex and pair orders resolve ties deterministically. In `RunTree` the saved matrix and the resulting hitting tree belong to the same run.

For integer prices below `2^L`, Lean bounds matrix sweeps and hitting-stage calls, including sums across the active blocks for `k = 49`. It also proves fixed denominators. For a block of size `m` and peak truncated price `W` the denominators are `k*m*W` during iteration and `(k-1)*k*m*W` after inflation. The original doubling construction runs in **weakly polynomial time** for fixed `k` on binary rational input after clearing denominators. Its stage bound depends on `L`. Dependence on a variable `k` is polynomial in its numerical value.

The maximum-scale variant has a strongly polynomial arithmetic-operation bound for fixed `k` under the implementation analysis in [STRONG_SEARCH.md](STRONG_SEARCH.md). Lean proves the indicated counts and number bounds. Executable extraction, a RAM step model, the bit-operation analysis and step counts for the zero-price scan and `hit_to_id` are outside the mechanized bounds. Lean proves the mathematical correctness of both transformations. The paper supplies their implementation and time analysis.

The identification LP uses one common nonnegative budget `D` and row caps `2 * D` in every positive active block. Its value is half the maximum of the block hitting LPs at `posStar` prices, with empty maximum zero. All stated gap factors are upper bounds.

---

## Earlier modules (39 Lean modules)

- **Flow, Cut, and Prefix-Run Arithmetic**: `TreeFlow.lean` (`namespace TreeFlow`: capacity-constrained path flows, series-parallel branch duality, pairwise cross-charging, and geometric prefix-scale bounds yielding factor `16`), `Cut.lean`.
- **Tree Geometry and Component Decomposition**: `Geo.lean`, `Graph.lean`, `Basic.lean`, `Delete.lean`, `Components.lean`.
- **Search Policies and Batch Scanning**: `Plan.lean`, `Scan.lean`, `Extra.lean`, `Lower.lean`.
- **Laminar Charging, Anchors, and Multiscale Rounding**: `Charge.lean`, `Routing.lean`, `Sink.lean`, `Walk.lean`, `Build.lean`, `Modes.lean`, `Trace.lean`.
- **Projected Subgradient Iteration, Bisection, and Rational Grid**: `Linear.lean`, `Potential.lean`, `Direction.lean`, `Iterate.lean`, `Scale.lean`, `Solve.lean`, `Grid.lean`, `Bound.lean`.
- **Maximum-scale computation and rounding**: `MaxScale.lean`, `ScoreWork.lean`, `MaxRound.lean`, `RoundWork.lean`.
- **Approximation, grids and operation counts**: `StrongHit.lean`, `StrongIdentification.lean`, `StrongGrid.lean`, `ScaleSize.lean`, `PriceUnits.lean`, `StrongWork.lean`.
- **Combined rational certificates**: `StrongSearch.lean`.
- **Original top-level theorems**:
  - `Main.lean`: Target-hitting model (`OPT`, `LP`, 16-integrality gap, 17-approximation, integer grids and counts).
  - `Identification.lean`: ICALP 2017 target-identification model with nonnegative weights (`OPT_id`, `LP_id`, 32-integrality gap, 34-approximation, nonnegative integer grids and counts).

---

## Building and Verification

### Toolchain and Dependencies

- **Lean 4**: `leanprover/lean4:v4.36.0` (specified in `lean-toolchain`)
- **Mathlib**: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lakefile.lean` and `lake-manifest.json`)

### Reproducing the Build

With [`elan`](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```bash
# Optional: fetch precompiled Mathlib cache if available
lake exe cache get

# Compile all modules and verify the named declarations
lake build
lake env python3 scripts/check_axioms.py
```

To request a single Lean worker on memory-constrained machines, use

```bash
LEAN_NUM_THREADS=1 lake build
```

### Axiom Footprint and Soundness

The proof modules use `set_option autoImplicit false`. The workflow checks project Lean sources, including comments and strings, for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `partial`, `opaque` and `sorryAx`. This conservative textual check supplements the build and dependency audit.

The CI audit requests named `#print axioms` reports for all explicitly named declarations in the proof modules. It cross-checks `scripts/audit_names.txt` against the source names and audit directives. It checks each name exactly once and permits only `propext`, `Classical.choice` and `Quot.sound`. A declaration with no axioms is also accepted.

## Citation and license

See [CITATION.cff](CITATION.cff) for software citation metadata. The repository is distributed under the [Apache License 2.0](LICENSE).

## References

1. Dariusz Dereniowski, Adrian Kosowski, Przemysław Uznański, and Mengchuan Zou. [Approximation Strategies for Generalized Binary Search in Weighted Trees](https://doi.org/10.4230/LIPIcs.ICALP.2017.84). *ICALP 2017*, LIPIcs 80, 84:1–84:14 (2017). [arXiv:1702.08207](https://arxiv.org/abs/1702.08207).
2. Dariusz Dereniowski and Izajasz Wrosz. [Searching in trees with monotonic query times](https://doi.org/10.1016/j.tcs.2026.115850). *Theoretical Computer Science* **1071**, 115850 (2026). [arXiv:2401.13747](https://arxiv.org/abs/2401.13747).
