import RoundWork
import StrongIdentification

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {H K U : Finset V} {Q : V → Finset V} {b u : ℕ}

/-- Product visits and real comparisons in the anchor fold. The scope excludes
    path indexing, the cut routine, and compiling a scan into a policy. -/
def scoreCharge (g : Geo V) (H K : Finset V) : ℕ :=
  scoreVisits g H K + scoreComparisons K

theorem scoreCharge_bound (g : Geo V) (sub : K ⊆ H) (hu : H ⊆ U) :
    scoreCharge g H K ≤ U.card^3 + U.card^2 := by
  have sq := Nat.pow_le_pow_left (card_le_card (sub.trans hu)) 2
  have pv := (scoreVisits_bound g H K).trans (Nat.mul_le_mul sq (card_le_card hu))
  rw [← pow_succ] at pv
  exact Nat.add_le_add pv ((scoreComparisons_bound K).trans sq)

/-- This holds for every annotated recursion, regardless of which legal
    cuts were selected. The top-level domain U also bounds the columns of
    the reference set of each call that retains its parent's anchor. -/
theorem RoundWork.score_bound (run : RoundWork g w x (scoreCharge g) H K Q b u)
    (hu : H ⊆ U) : u ≤ b * (U.card^3 + U.card^2) :=
  run.bound hu (fun _ _ sub h => scoreCharge_bound g sub h)

/-- Explicit LP rows can be rounded directly without a spread parameter.
    The score counter, policy and per-target costs belong to one witness. -/
theorem strong_linear_round {y : V → V → V → ℝ} (rows : LinearRows g w x H y)
    (cv : Conv g H) (ne : H.Nonempty) :
    ∃ Q b u, RoundWork g w x (scoreCharge g) H H Q b u ∧
      b ≤ H.card ∧ u ≤ H.card * (H.card^3 + H.card^2) ∧
      Search g H Q ∧ ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ 16 * cost w (x i) H := by
  obtain ⟨⟨Q,b,run⟩,sound⟩ := max_rounding (linear_iff.mp ⟨y,rows⟩) cv ne
  obtain ⟨valid,calls,pay⟩ := sound Q b run
  obtain ⟨u,ann⟩ := run.withWork (scoreCharge g)
  exact ⟨Q,b,u,ann,calls,(ann.score_bound Subset.rfl).trans
    (Nat.mul_le_mul_right _ calls),valid,pay⟩

variable [Fintype V] {G : SimpleGraph V}

theorem strong_hit_work (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    let N := Fintype.card V
    ∃ W j x n Q b u, Peak w univ W ∧
      Solve (treeGeo h) w univ W 49 j x n ∧
      RoundWork (treeGeo h) w (inflate x (1/(49:ℝ))) (scoreCharge (treeGeo h)) univ univ Q b u ∧
      (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧
      b ≤ N ∧ u ≤ N*(N^3+N^2) ∧
      Search (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 17 * OPT h w := by
  obtain ⟨W,j,x,n,Q,b,top,run,sweeps,calls,valid,pay⟩ := strong_tree_search_17 h hw
  obtain ⟨u,ann⟩ := run.2.withWork (scoreCharge (treeGeo h))
  have hb := ann.score_bound Subset.rfl
  rw [card_univ] at hb
  norm_num only [Nat.cast_ofNat] at ann
  exact ⟨W,j,x,n,Q,b,u,top,run.1,ann,sweeps,calls,hb.trans (Nat.mul_le_mul_right _ calls),valid,pay⟩

/-- Total charged work over only the active blocks. In particular the sum
    is zero on an empty family. The charges are for the search on star prices. -/
theorem strong_identification_work (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    let N := Fintype.card V
    ∃ (n b u : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w, ∃ W j x P, Peak (posStar G w A) A W ∧
        Solve (treeGeo h) (posStar G w A) A W 49 j x (n A) ∧
        RoundWork (treeGeo h) (posStar G w A) (inflate x (1/(49:ℝ)))
          (scoreCharge (treeGeo h)) A A P (b A) (u A) ∧
        SearchId (treeGeo h) A (T A) ∧
        ∀ i ∈ A, (∑ t ∈ T A i, w t) ≤ ∑ t ∈ P i, posStar G w A t) ∧
      (∑ A ∈ activeBlocks h w, (n A+1)*(49^2*A.card^3+1)) ≤
        (2*(49*N)+1)*(49^2*N^3+1) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ N ∧
      (∑ A ∈ activeBlocks h w, u A) ≤ N*(N^3+N^2) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  obtain ⟨W,j,x,n,P,b,T,Q,blocks,checks,calls,scan,valid,_,pay⟩ :=
    strong_icalp2017_tree_search_34 h hw
  let N := Fintype.card V
  have pick (A : Finset V) : ∃ v, A ∈ activeBlocks h w →
      RoundWork (treeGeo h) (posStar G w A) (inflate (x A) (1/(49:ℝ)))
        (scoreCharge (treeGeo h)) A A (P A) (b A) v := by
    by_cases ha : A ∈ activeBlocks h w
    · obtain ⟨v,ann⟩ := (blocks A ha).2.1.2.withWork (scoreCharge (treeGeo h))
      norm_num only [Nat.cast_ofNat] at ann
      exact ⟨v,fun _ => ann⟩
    · exact ⟨0,fun ha' => (ha ha').elim⟩
  let charge := fun A => (pick A).choose
  refine ⟨n,b,charge,T,Q,?_,checks,calls,?_,scan,valid,pay⟩
  · intro A ha
    obtain ⟨top,run,_,_,ok,restore⟩ := blocks A ha
    exact ⟨W A,j A,x A,P A,top,run.1,(pick A).choose_spec ha,ok,restore⟩
  · calc
      (∑ A ∈ activeBlocks h w, charge A) ≤ ∑ A ∈ activeBlocks h w, b A * (N^3+N^2) := by
        refine sum_le_sum fun A ha => ?_
        simpa only [card_univ] using ((pick A).choose_spec ha).score_bound (subset_univ A)
      _ ≤ N*(N^3+N^2) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ calls

end TreeSearch

#print axioms TreeSearch.scoreCharge
#print axioms TreeSearch.scoreCharge_bound
#print axioms TreeSearch.RoundWork.score_bound
#print axioms TreeSearch.strong_linear_round
#print axioms TreeSearch.strong_hit_work
#print axioms TreeSearch.strong_identification_work
