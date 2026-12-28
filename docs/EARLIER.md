# Earlier algorithms for weighted tree search

The [current approximation bound](../README.md) is 12 in both standard models. This guide documents the earlier doubling and maximum-scale constructions and their different certificates. The bound for identification here uses the half-normalized block relaxation `LP_id`. The current 12-approximation uses the direct relaxation `LP_free`.

## Two stopping conventions

A solver-free projected subgradient method (additive Euclidean projection in `Potential.lean` and `Direction.lean`) and multiscale rounding support two stopping conventions.

1. **Target-Hitting Model with Positive Vertex Weights** — as formulated in Dereniowski and Wrosz (`arXiv:2401.13747`, Section 1.1 and Definition 2.1), where the search policy must explicitly query the target vertex even when only one candidate vertex remains (`0 < w v`). The guarantees are an **integrality gap at most 16** and a **17-approximation** (`Main.lean`).
2. **Target-Identification Model with Nonnegative Vertex Weights** — as formulated in Dereniowski, Kosowski, Uznański, and Zou (*ICALP 2017*, LIPIcs 80, 84:1–84:14; `arXiv:1702.08207`, Sections 2.1–2.2), where the search can terminate at zero additional cost once the surviving candidate set has cardinality at most `1`, and arbitrary nonnegative weights (`0 ≤ w v`, including `w v = 0`) are permitted. The guarantees are an **integrality gap at most 32** and a **34-approximation** (`Identification.lean`).

---

## Maximum-scale rounding

[StrongSearch.lean](../src/StrongSearch.lean) gives two entry points for binary rational prices. `TreeSearch.certified_hit_17` treats positive prices. `TreeSearch.certified_identification_34` allows zero prices. Both statements bound the sweep budget, the total number of combined rounding calls by `N` and the sum of anchor product visits and comparisons by `N*(N^3+N^2)`. The counts are independent of the price spread.

[StrongWork.lean](../src/StrongWork.lean) also proves `TreeSearch.strong_linear_round` for a supplied feasible LP matrix. A single strategy achieves the factor 16 guarantee on every row. See [Maximum-scale rounding](STRONG_SEARCH.md) for the selection rule, grid and numerator bounds, proof structure and the limits of the formal cost model.

## Original results and doubling schedule

The earlier results in `TreeSearch` use the packing and charging lemmas of `TreeFlow`. They apply to any finite simple graph `G : SimpleGraph V` (`[Fintype V]`) equipped with a tree proof `h : G.IsTree`. In the tables, `N = Fintype.card V`.

### 1. Target-Hitting Model (`Main.lean`)

In the target-hitting model (`Search`), querying a vertex `q` either hits the target (`i = q`) or reveals the connected component (`side`) of `K \ {q}` containing `i`. Every target `i` is eventually queried (`i ∈ Q i`).

| Declaration | File | Statement Summary |
|---|---|---|
| `TreeSearch.Search` | `Plan.lean` | Inductive specification of deterministic adaptive target-hitting search trees. |
| `TreeSearch.worst`, `TreeSearch.OPT`, `TreeSearch.LP` | `Main.lean` | Worst-case query cost `max_{i} ∑_{t ∈ Q i} w t`, exact deterministic optimum `OPT`, and solver-independent fractional relaxation value `LP`. |
| `TreeSearch.linear_sandwich` | `Main.lean` | Exact fractional lower bound and constructive `16 * D` rounding theorem on any nonempty convex vertex subset. |
| `TreeSearch.lp_opt` | `Main.lean` | **Gap upper bound of 16**  `LP h w ≤ OPT h w ∧ OPT h w ≤ 16 * LP h w` for arbitrary positive vertex weights `0 < w t`. |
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
| `TreeSearch.icalp2017_lp_id_opt` | `Identification.lean` | **Gap upper bound of 32**  `0 ≤ LP_id h w ∧ LP_id h w ≤ OPT_id h w ∧ OPT_id h w ≤ 32 * LP_id h w` for all `0 ≤ w t` and `N ≥ 1`. |
| `TreeSearch.icalp2017_lp_posStar_opt` | `Identification.lean` | Direct fractional sandwich against `TreeSearch.LP` at `w_star = posStar G w univ` when `N ≥ 2` and `0 < w t`: `LP h w_star ≤ 2 * OPT_id h w` and `OPT_id h w ≤ 16 * LP h w_star`. |
| `TreeSearch.icalp2017_weighted_tree_search`, `TreeSearch.icalp2017_tree_search_guarantee` | `Identification.lean` | Parameterized solver-free `2 * factor k` identification strategy and fractional sandwich for all `0 ≤ w t` and `k > 1`. |
| `TreeSearch.icalp2017_tree_search_34` | `Identification.lean` | **34-Approximation** (`k = 49`): explicit `SearchId` policy satisfying `worst w univ Q ≤ 34 * OPT_id h w` for arbitrary nonnegative real weights `0 ≤ w t`. |
| `TreeSearch.icalp2017_integer_search_34` | `Identification.lean` | **34-Approximation and Counts for Nonnegative Integer Weights**: for `p : V → ℕ` with `p t < 2^L` (allowing `p t = 0`), achieves 34-approximation on a fixed-denominator rational grid per active block while preserving the exact global polynomial bounds `(2 * (49 * N) + 1) * (49^2 * N^3 + 1)` and `N * (N * (L + 3) + 1)` summed over all active blocks. |

### Verification scope and running time

The strategies and their operational traces are non-executable specifications in `Prop`. A policy has one continuation per answer component. The relations allow choices of legal moves. The paper fixes vertex and pair orders to resolve ties deterministically. In `RunTree` the saved matrix and the resulting hitting tree belong to the same run.

For integer prices below `2^L`, Lean bounds matrix sweeps and hitting-stage calls, including sums across the active blocks for `k = 49`. It also proves fixed denominators. For a block of size `m` and peak truncated price `W` the denominators are `k*m*W` during iteration and `(k-1)*k*m*W` after inflation. The original doubling construction runs in **weakly polynomial time** for fixed `k` on binary rational input after clearing denominators. Its stage bound depends on `L`. Dependence on a variable `k` is polynomial in its numerical value.

The maximum-scale variant has a strongly polynomial arithmetic-operation bound for fixed `k` under the implementation analysis in [STRONG_SEARCH.md](STRONG_SEARCH.md). Lean proves the indicated counts and number bounds. Executable extraction, a RAM step model, the bit-operation analysis and step counts for the zero-price scan and `hit_to_id` are outside the mechanized bounds. Lean proves the mathematical correctness of both transformations. The implementation costs are analyzed on paper.

The earlier identification LP uses one common nonnegative budget `D` and row caps `2 * D` in every positive active block. Its value is half the maximum of the block hitting LPs at `posStar` prices, with empty maximum zero. All stated gap factors are upper bounds.

---

## Modules for these two constructions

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

## References

1. Dariusz Dereniowski, Adrian Kosowski, Przemysław Uznański, and Mengchuan Zou. [Approximation Strategies for Generalized Binary Search in Weighted Trees](https://doi.org/10.4230/LIPIcs.ICALP.2017.84). *ICALP 2017*, LIPIcs 80, 84:1–84:14 (2017). [arXiv:1702.08207](https://arxiv.org/abs/1702.08207).
2. Dariusz Dereniowski and Izajasz Wrosz. [Searching in trees with monotonic query times](https://doi.org/10.1016/j.tcs.2026.115850). *Theoretical Computer Science* **1071**, 115850 (2026). [arXiv:2401.13747](https://arxiv.org/abs/2401.13747).
