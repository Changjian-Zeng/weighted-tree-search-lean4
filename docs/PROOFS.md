# Proof guide

[Overview](../README.md) · [All modules](MODULES.md) · [Earlier algorithms](EARLIER.md)

[ParametricSearch](../src/ParametricSearch.lean) imports the entire library. The declaration names below are relative to the `TreeSearch` namespace. The approximation guarantees use one fixed price vector for all targets.

## From a policy to a fractional matrix

Let $I$ be the candidate targets, $L$ the legal queries and $F\subseteq I\cap L$ the targets that must be hit. At each step a [policy](../src/MixPolicy.lean) either reports a uniquely determined optional target or asks a legal query. On a miss it uses a common continuation for all candidates giving the same answer.

For each $i\in I$ and vertex $v$, let $x_{iv}$ lie in $[0,1]$. An illegal query has a zero column on candidate rows. If $i\in F$, then $x_{ii}=1$. An optional diagonal entry still contributes $w_i x_{ii}$ to its row cost. For the unique path $P(i,j)$ including both endpoints, require

$$
\sum_{v\in P(i,j)}\min(x_{iv},x_{jv})\ge 1 \qquad(i,j\in I,\ i\ne j).
$$

Minimize the maximum row cost. The first query that distinguishes $i$ from $j$ lies on this path and is paid for by both targets. This makes every policy's incidence matrix feasible. See [the constraints](../src/MixLift.lean#L15), [the policy lower bound](../src/MixLiftGap.lean#L69) and [the linear formulation](../src/MixLiftLP.lean#L16).

## From the rows to one policy

For any feasible matrix and $T>1$, the factor is $A(T)=2T(T+1)/(T-1)$. The [proof](../src/GenMixed.lean#L26) first chooses one policy and then bounds each target's bill by $A(T)$ times its own row cost.

1. **Choose an anchor.** Within a current region, the [score](../src/GenScore.lean) measures how much row cost would be left outside a target's branch. A batch that separates a target from the anchor can be charged to that loss.
2. **Find a cut.** If the anchor costs too much, pack paths in order of their labels. A trial uses only labels strictly below the chosen threshold. An overloaded branch forces a move even if the test succeeded. The [transfer](../src/GenTransfer.lean) and [area](../src/GenArea.lean) estimates [rule out reversal](../src/GenWalk.lean#L37). A [stopping trial](../src/GenStop.lean#L21) supplies a full prefix for the ordinary cut.
3. **Pay for progress.** A surviving component that keeps the anchor retains the old reference region. Its scale increases enough to pay for the batch unless the remaining target can be reported for free. [Batch certificates](../src/GenBatch.lean), [the cost argument](../src/GenBudget.lean) and [trace soundness](../src/GenRound.lean#L65) combine the two cases.

The policy works for [all monotone positively homogeneous objectives](../src/GenMixed.lean#L57) on the candidate costs. The [comparison with randomized policies](../src/GenMixed.lean#L71) covers finite distributions at the same prices. Varying prices across hidden scenarios gives a [different problem](../src/PfxScenario.lean).

## From the input to the rows

Projection needs a price bound even at a vertex that has no target row. In [the mixed construction](../src/MixPrice.lean), a non-target may be replaced by branch cuts omitting a largest branch. At least one of the two branches of every target path through that vertex is still covered. The [cross-branch inequality](../src/MixPriceCross.lean#L17) and [balancing argument](../src/MixPriceBalance.lean) yield a peak at most twice the LP value. Removing expensive columns [preserves feasible budgets](../src/MixPriceInt.lean#L73).

The [projection test](../src/MixProbe.lean) allows additive slack. A rejection certifies that the original budget was too small. [Bisection](../src/MixSolve.lean) keeps an accepted matrix and inflation restores the path constraints. At $T=7/3$ and integer $k\ge2$, [the mixed solver](../src/MixRun.lean#L117) guarantees $(35/3)(k+2)/(k-1)$ times the LP value. The full statement [combining the gap and algorithm](../src/ParametricSearch.lean#L50) allows different policies for the two bounds.

The minimum $6+4\sqrt{2}$ of $A(T)$ gives an upper bound on the integrality gap. It does not establish the exact gap.



## Specialization to the two standard models

Import `PrefixSearch` to load the original 70-module development. All vertices of the finite tree are candidates and legal queries. Prices are strictly positive for hitting and nonnegative for identification. The search tree depends on the matrix and prices but works simultaneously for every target.

| Statement | Where to start |
| --- | --- |
| One tree has cost at most `(35/3) * row cost` for each target. | [TwelveSearch](../src/TwelveSearch.lean), `TreeSearch.P12.hitting_rows` and `identification_rows` |
| The gap is at most `35/3` for the hitting LP and for the direct free-diagonal identification LP. | [TwelveSearch](../src/TwelveSearch.lean), `hitting_gap` and `identification_gap` |
| Additive Euclidean projected subgradient steps and bisection give `(35/3)*(k+2)/(k-1)` for integer `k ≥ 2`. The smallest parameter giving at most 12 in this expression is 106. | [FreeParam](../src/FreeParam.lean), `hitting_param`, `identification_param` and `least_parameter_twelve` |
| With `k = 106`, one strategy and one run certify both LP and optimum bounds. | [TwelveSearch](../src/TwelveSearch.lean), `hitting_12` and `identification_12` |
| Clearing rational denominators gives integer grid and trace certificates with the original price guarantee. | [PfxUnits](../src/PfxUnits.lean), [FreeUnits](../src/FreeUnits.lean) and [FreeRatTrace](../src/FreeRatTrace.lean), including `free_rational_trace_12` and `freeRat_block` |
| Simultaneous approximation extends to monotone, positively homogeneous objectives and finite distributions of legal trees at fixed prices. | [PfxObjective](../src/PfxObjective.lean) |
| If each scenario can change query prices, the two-endpoint coordinate path has an exact gap greater than n/2 for the shared fractional matrix. | [PfxScenario](../src/PfxScenario.lean), `scenario_gap` and `no_constant` |

### Reading the development

* [FreeLP](../src/FreeLP.lean) defines `LP_free` using free diagonal entries. [FreeCompare](../src/FreeCompare.lean) proves `LP_id ≤ LP_free ≤ 2 * LP_id`, where `LP_id` is the original half-normalized block bound. The transferred upper bound on `OPT_id` in terms of `LP_id` is `70/3`. On the unit edge, [CritEdge](../src/CritEdge.lean) proves `LP_id = 3/4`, `LP_free = 1` and `LP = 3/2`.
* [TwelveBasics](../src/TwelveBasics.lean) and [TwelveBatch](../src/TwelveBatch.lean) use the maximum score capped by both vertex price and row cost. [CritScale](../src/CritScale.lean) compares an edge formula with that score. An explicit example gives 11 and 10.
* [TwelvePacking](../src/TwelvePacking.lean) obtains tight covers at every prefix. [PfxTrial](../src/PfxTrial.lean) establishes the threshold with strict breakpoints. [PfxArea](../src/PfxArea.lean), [TwelveCharge](../src/TwelveCharge.lean), [TwelveTransfer](../src/TwelveTransfer.lean) and [TwelveWalk](../src/TwelveWalk.lean) rule out reversal and supply a stopping vertex. [TwelveCut](../src/TwelveCut.lean) and [TwelveBatch](../src/TwelveBatch.lean) prove the payment and progress conditions.
* [TwelveTrace](../src/TwelveTrace.lean) records completed choices at a batch, component recursion, scans and the resulting policy. The proof of existence uses the stopping argument. The trace does not enumerate every intervening trial. `trace_sound` certifies every such trace under the stated matrix hypotheses. `trace_total` supplies a trace.
* [FreeLift](../src/FreeLift.lean) and [FreeProject](../src/FreeProject.lean) handle the price cap and the free-diagonal solver. [FreeCount](../src/FreeCount.lean) sums the recursive counts over all active blocks. [PfxGrid](../src/PfxGrid.lean) places the thresholds and retained total mass on a `1/(15D)` grid for integer prices and a `1/D` matrix. Arbitrary splits of tied flows have no asserted entrywise grid.

The original prefix proofs use `T = 7/3`. The formal traces are non-executable propositions. Matrix checks, bisection depth, and recursive calls have certified bounds. The number of elementary operations in packing, walking, compiling scans, and performing arithmetic is outside these counters. The [earlier algorithms](EARLIER.md) use a different rounding analysis.

## Grid and parameter choices

The mixed solver uses the conservative choice `h = 2k` on every active block, including all-target blocks. It works without trimming. A column mask removes unavailable entries and each update resets mandatory diagonals. At `T = 7/3` and `k = 106` the multiplier is 12. For a block of size `s` and cleared peak `W`, the saved and inflated matrices have denominators `D = h s W` and `E = (h−1)D`. The corresponding thresholds and total retained masses have denominator `15E`. The standard solvers keep `h = k`.

The [rational alternative](../src/ParametricSearch.lean#L36) at `T = 41/17` gives `A = 1189/102`. The product `A (k+2)/(k−1)` equals `12 − 1/3468` at `k = 103`. Its grid uses `493E`. The minimality result in [GenTuning](../src/GenTuning.lean) applies only to this product formula optimized over `T`. It gives no lower bound on necessary probes or achievable approximation factors. The real minimizer is used for a mathematical gap bound. The rational solvers use rational parameters throughout.

## Scope of verification

[MixRun](../src/MixRun.lean) proves existence of recorded runs and proves the guarantee for every such run. [MixUnits](../src/MixUnits.lean) relates the saved matrix, its inflation and the rounding trace on the same block. A trace is a proposition. It allows valid choices of violated constraints and tied entries, and certifies stopping and progress without listing every intermediate move. The proof bounds the bisection depth and recursive calls per active block. The bound on updates per test is built into the fuel. [GenBit](../src/GenBit.lean) bounds original-price labels and selected stage numerators even when the projection peak is clipped. No bound is asserted for each entry of an arbitrary split of tied mass.

The formalization excludes executable extraction, an instruction-level RAM model, a complete primitive-operation count, and the end-to-end bit running time. In particular, the mathematical approximation theorem and the exact arithmetic analysis have different verification scopes. The principal mixed solver statements do not assume an oracle for the LP, packing, or rounding.

## Axiom audit

The proof modules use `set_option autoImplicit false`. The workflow checks project Lean sources, including comments and strings, for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `partial`, `opaque` and `sorryAx`. This conservative textual check supplements the build and dependency audit.

The CI audit requests named `#print axioms` reports for all explicitly named declarations in the proof modules. It cross-checks `scripts/audit_names.txt` against the source names and audit directives. It checks each name exactly once and permits only `propext`, `Classical.choice` and `Quot.sound`. A declaration with no axioms is also accepted.
