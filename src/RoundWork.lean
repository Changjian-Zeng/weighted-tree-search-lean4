import MaxRound

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H U : Finset V} {Q : V → Finset V} {b u cap : ℕ}
    {fee : Finset V → Finset V → ℕ}

/-- Annotate a combined run with the sum of a local fee over all its
    nonsingleton calls. Both counters use exactly the same components,
    reference sets, anchors, scans and continuations. -/
inductive RoundWork (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (fee : Finset V → Finset V → ℕ) :
    Finset V → Finset V → (V → Finset V) → ℕ → ℕ → Prop where
  | hit {H : Finset V} {i : V} {Q : V → Finset V}
      (eq : Q i = {i}) : RoundWork g w x fee H {i} Q 1 0
  | query {H K C : Finset V} {Q : V → Finset V} {c z : V}
      (T : Finset V → V → Finset V) (bill spend : Finset V → ℕ)
      (many : 1 < K.card)
      (winner : scoreFold g w x H K =
        some (c,⟨maxScale g w x H K,scoreVisits g H K,scoreComparisons K⟩))
      (r : Credit g w x H K (maxScale g w x H K) c)
      (a : Act g w x H K (maxScale g w x H K) c z C)
      (sc : Scan g T K C Q)
      (next : ∀ A ∈ groups g K C,
        RoundWork g w x fee (maxRunRef H c A) A (T A) (bill A) (spend A)) :
      RoundWork g w x fee H K Q ((∑ A ∈ groups g K C, bill A)+1)
        (fee H K + ∑ A ∈ groups g K C, spend A)

theorem MaxRun.withWork (run : MaxRun g w x H K Q b) (fee : Finset V → Finset V → ℕ) :
    ∃ u, RoundWork g w x fee H K Q b u := by
  induction run with
  | hit eq => exact ⟨0,.hit eq⟩
  | @query H K C Q c z T bill many winner r a sc _ ih =>
    have pick (A : Finset V) : ∃ u, A ∈ groups g K C →
        RoundWork g w x fee (maxRunRef H c A) A (T A) (bill A) u := by
      by_cases ha : A ∈ groups g K C
      · obtain ⟨u,h⟩ := ih A ha
        exact ⟨u,fun _ => h⟩
      · exact ⟨0,fun h => (ha h).elim⟩
    exact ⟨_,.query T bill (fun A => (pick A).choose) many winner r a sc
      (fun A => (pick A).choose_spec)⟩

theorem RoundWork.toMaxRun (run : RoundWork g w x fee H K Q b u) :
    MaxRun g w x H K Q b := by
  induction run with
  | hit eq => exact .hit eq
  | query T bill _ many winner r a sc _ ih => exact .query T bill many winner r a sc ih

/-- A uniform fee bound on the original universe applies through every
    restart and through every call that retains the parent's reference set. -/
theorem RoundWork.bound (run : RoundWork g w x fee H K Q b u) (hH : H ⊆ U)
    (localBound : ∀ H K : Finset V, K ⊆ H → H ⊆ U → fee H K ≤ cap) :
    u ≤ b * cap := by
  induction run with
  | hit => exact Nat.zero_le _
  | @query H K C Q c z T bill spend _ _ r _ _ _ ih =>
    have children : (∑ A ∈ groups g K C, spend A) ≤
        (∑ A ∈ groups g K C, bill A) * cap := by
      rw [sum_mul]
      apply sum_le_sum
      intro A ha
      apply ih A ha
      unfold maxRunRef
      split
      · exact hH
      · exact ((groups_iff r.active).mp ha).1.trans (r.small.trans hH)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (fee H K)]
    exact Nat.add_le_add children (localBound H K r.small hH)

end TreeSearch

#print axioms TreeSearch.RoundWork
#print axioms TreeSearch.MaxRun.withWork
#print axioms TreeSearch.RoundWork.toMaxRun
#print axioms TreeSearch.RoundWork.bound
