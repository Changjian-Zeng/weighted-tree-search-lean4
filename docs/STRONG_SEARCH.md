# Maximum-scale rounding for weighted trees

For the current results, see the [project overview](../README.md). The entry module for the earlier maximum-scale construction is [StrongSearch.lean](../src/StrongSearch.lean). All declarations below are in `TreeSearch`.

| Theorem | Input | Conclusion |
| --- | --- | --- |
| [strong_linear_round](../src/StrongWork.lean) | A feasible linear relaxation on a nonempty connected domain | One search strategy obeys the factor 16 row bound simultaneously for every target. Its rounding witness includes the whole-tree call count and the work of scoring the anchors. |
| [certified_hit_17](../src/StrongSearch.lean) | A finite tree and strictly positive rational vertex prices | One strategy has cost at most 17 times the hitting optimum in the original units, with a certificate for the scaled integer input. |
| [certified_identification_34](../src/StrongSearch.lean) | A finite tree and nonnegative rational prices | One identification strategy costs at most 34 times its optimum. Its free scan, surviving block policies and aggregate resource bounds refer to the same construction. |

## What changes in the algorithm

Let $H$ be the reference set and $K\subseteq H$ the current connected set. When considering an anchor $c$, write $J_c^K(i)$ for the component containing $i$ after deleting $c$ from $K$. The row cost on $S$ is $q_i(S)=\sum_{t\in S} w(t)x_{it}$. Each nonsingleton call maximizes the admissible scale

$$
R=\max_{c\in K}\min\bigl(\{w(c)\}\cup
  \{q_i(H\setminus J_c^K(i)):i\in K\setminus\{c\}\}\bigr).
$$

[MaxScale.lean](../src/MaxScale.lean) proves that testing each entire branch is equivalent to the original loss condition on every connected subset avoiding the anchor. Restricting the original feasible matrix to $K$ supplies positive initial credit, which extends to $H$. [ScoreWork.lean](../src/ScoreWork.lean) implements the finite choice as three mathematical list folds. The traversal returns a maximizing vertex, the scale, and two counters. Equal scores may be resolved by the traversal order. Only attainment of the maximum matters to the local inequalities.

For $w(c)\le4R$, the batch consists of $c$. Otherwise the original cut construction applies. Any surviving component containing the parent anchor has a witness at scale $2R$. An empty batch would leave all of $K$ intact and contradict maximality. The lemma `maxScale_progress` proves that every batch contains a currently active vertex.

[MaxRound.lean](../src/MaxRound.lean) uses the anchor selected in the **parent** to decide whether the child keeps $H$. For a surviving component $A$ that misses this anchor the child starts with $(A,A)$. Otherwise it starts with $(H,A)$ and chooses its own maximizer. The new scale in the retained component is at least $2R$. In both cases the entire batch price plus the child allowance fits in the parent allowance $16q_i(H)-8R$. A singleton pays for itself by the unit diagonal. The proof by strict subset induction uses no price spread or doubling horizon.

## Counts and arithmetic

Write $N$ for the input size in vertices. In `StrongRun`, `n` counts probes after the initial top probe. In `BlockCertificate`, `b` is the total number of combined calls and `u` is the charge for computing anchor scores. One charge counts either a product visit in a row or one comparison for a minimum or maximum. A singleton has a call and no fold charge. The final theorems give the following bounds, summed over active components for identification.

| Quantity at $k=49$ | Upper bound |
| --- | --- |
| Matrix sweep budget | $(2\cdot49N+1)(49^2N^3+1)$ |
| Combined calls | $N$ |
| Product visits and score comparisons together | $N(N^3+N^2)$ |

The first bound budgets the maximum number of checks in each actual probe. An early acceptance can use fewer checks. The second bound follows by charging a different removed vertex to every call and using disjointness of the children. The third bound uses at most $|K|^2|H|$ product visits and $|K|^2-1$ real comparisons on a nonsingleton. [RoundWork.lean](../src/RoundWork.lean) proves that the annotated and unannotated recursions agree after forgetting the extra charge. [StrongWork.lean](../src/StrongWork.lean) gives the corresponding aggregate estimates.

[StrongHit.lean](../src/StrongHit.lean) and [StrongIdentification.lean](../src/StrongIdentification.lean) retain the parameterized bounds $16(k+2)/(k-1)$ and $32(k+2)/(k-1)$ for $k>1$. The dependence on $k$ is polynomial in its numerical value. The original `RunTree` and `Trace` keep their original statements and still refer to the doubling schedule.

For an integer block of size $m$ with peak price $W$, set $D_0=kmW$ and $D_1=(k-1)D_0$. The saved and inflated matrices lie in their respective grid boxes. Every new scale is a price or an original row sum. [StrongGrid.lean](../src/StrongGrid.lean) and [ScaleSize.lean](../src/ScaleSize.lean) prove a common denominator $D_1$ throughout rounding. Scale numerators are positive and at most $D_1W$. The numerators of subset row sums for the inflated matrix are between zero and $D_1mW$. The arbitrary-matrix rounding theorem has no box assumption. Its input size must include the matrix whenever it is supplied externally.

[PriceUnits.lean](../src/PriceUnits.lean) represents rational prices by natural numerators and positive natural denominators. Clearing denominators scales each worst cost by the same positive number. If the two fields at vertex $i$ are less than $2^{L_i}$, both the common denominator and every scaled price are at most $2^{\sum_i L_i}$. The final results evaluate the produced strategies against the original rational optima.

## Verification boundary

The mathematical construction uses non-executable relations in `Prop`. A certificate couples the solver output, the actual fold winner, the scans, the continuation costs and the resource witnesses. It permits choices among legal search moves. It does not claim uniqueness of a policy or of a trace.

For fixed $k$, the usual strong polynomiality argument also counts the implementation steps. A direct implementation can label branches in a tree traversal, build the row index sets from labels, perform at most $m$ cut trials with $O(m^2)$ work each, and compile the scan in $O(m^3)$ work per call. With shared path lists this gives $O(m^4)$ arithmetic and indexing operations for rounding. The matrix phase takes $O(k^2m^6\log(km+1))$ operations. Compiling the zero scan and expanding and restricting the stored policies take $O(N^3)$ and $O(m^4)$ operations, respectively. Disjoint block sizes sum to at most $N$. The grid and magnitude bounds prevent repeated denominator growth. Bit operations still depend on the encodings.

These implementation estimates are mathematical arguments. The Lean counters cover the sweep budget, combined calls, and the two score charges. They exclude building the index sets, path membership and list conversions, the internal cost of constructing cuts, zero-scan compilation, and the implementation steps of `hit_to_id`. There is no extracted executable, general RAM semantics or machine-checked end-to-end bit-operation theorem.

## Reproduction

In a configured Lean environment, run the following commands from the root.

```sh
lake exe cache get
lake build
lake env python3 scripts/check_axioms.py
lake env leanchecker -v --fresh StrongSearch
```

The last command replays the import closure into an empty kernel environment. The audit checks named declarations and fails on missing or repeated reports and unexpected dependencies. The toolchain and package manifest are unchanged.
