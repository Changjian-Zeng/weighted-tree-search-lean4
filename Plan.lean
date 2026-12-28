import Basic

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type}

/-- Every answer other than a hit has one strategy for its entire component. -/
inductive Search (g : Geo V) : Finset V → (V → Finset V) → Prop where
  | empty (Q : V → Finset V) : Search g ∅ Q
  | ask {K : Finset V} {Q : V → Finset V} (q : V) (hq : q ∈ K)
      (hit : Q q = {q})
      (T : Finset V → V → Finset V)
      (branch : ∀ v ∈ K, v ≠ q → Search g (side g K q v) (T (side g K q v)))
      (bills : ∀ v ∈ K, v ≠ q → ∀ i ∈ side g K q v, Q i = insert q (T (side g K q v) i)) :
      Search g K Q

def Can (g : Geo V) (w : V → ℝ) (K : Finset V) (b : V → ℝ) : Prop :=
  ∃ Q, Search g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ b i

theorem can_empty (g : Geo V) (w b : V → ℝ) : Can g w ∅ b :=
  ⟨fun _ => ∅, Search.empty _, fun i hi => (notMem_empty i hi).elim⟩

variable {g : Geo V} {w b b' : V → ℝ} {C K : Finset V}

theorem can_weaken (h : Can g w K b) (hbb : ∀ i ∈ K, b i ≤ b' i) : Can g w K b' := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, fun i hi => (hb i hi).trans (hbb i hi)⟩

theorem can_ask (hw : ∀ t, 0 < w t) {q : V} (hq : q ∈ K) (hcost : w q ≤ b q)
    (branch : ∀ v ∈ K, v ≠ q → Can g w (side g K q v) (fun i => b i - w q)) :
    Can g w K b := by
  let B := fun i => b i - w q
  have reps (A : Finset V) : ∃ T : V → Finset V, Can g w A B →
      Search g A T ∧ ∀ i ∈ A, (∑ t ∈ T i, w t) ≤ B i := by
    by_cases h : Can g w A B
    · obtain ⟨T, hT⟩ := h
      exact ⟨T, fun _ => hT⟩
    · exact ⟨fun _ => ∅, fun ha => (h ha).elim⟩
  let T := fun A => (reps A).choose
  let Q := fun i => if i = q then ({q} : Finset V) else insert q (T (side g K q i) i)
  refine ⟨Q, Search.ask q hq (ite_eq_left rfl) T ?_ ?_, ?_⟩
  · intro v hv hvq
    exact ((reps _).choose_spec (branch v hv hvq)).1
  · intro v _ _ i hi
    have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hi)
    have he : side g K q i = side g K q v := side_eq (mem_filter.mp hi).2
    rw [show Q i = insert q (T (side g K q i) i) from ite_eq_right hiq, he]
  · intro i hi
    by_cases he : i = q
    · subst i
      rw [show Q q = {q} from ite_eq_left rfl, sum_singleton]
      exact hcost
    · have hc : (∑ t ∈ T (side g K q i) i, w t) ≤ b i - w q :=
        ((reps _).choose_spec (branch i hi he)).2 i (side_mem hi he)
      rw [show Q i = insert q (T (side g K q i) i) from ite_eq_right he]
      by_cases hm : q ∈ T (side g K q i) i
      · rw [insert_eq_of_mem hm]
        exact hc.trans (sub_le_self _ (hw q).le)
      · rw [sum_insert hm, add_comm]
        exact le_sub_iff_add_le.mp hc

/-- Queries outside the current component are skipped. A hit ends the batch. -/
theorem batch (hw : ∀ t, 0 < w t) (hk : Conv g K)
    (hbudget : ∀ i ∈ K, (∑ t ∈ C, w t) ≤ b i)
    (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty → Disjoint A C →
      Can g w A (fun i => b i - ∑ t ∈ C, w t)) : Can g w K b := by
  induction C using Finset.strongInductionOn generalizing K b with
  | _ C ih =>
    by_cases hd : Disjoint K C
    · rcases K.eq_empty_or_nonempty with rfl | hne
      · exact can_empty g w b
      · exact can_weaken (next K Subset.rfl hk hne hd) fun _ _ =>
          sub_le_self _ (sum_nonneg fun t _ => (hw t).le)
    obtain ⟨q, hq, hqc⟩ := not_disjoint_iff.mp hd
    have hsum := add_sum_erase C w hqc
    have hcost : w q ≤ b q :=
      (single_le_sum (f := w) (fun t _ => (hw t).le) hqc).trans (hbudget q hq)
    refine can_ask hw hq hcost ?_
    intro v _ _
    refine ih (C.erase q) (erase_ssubset hqc) (side_conv hk) ?_ ?_
    · intro i hi
      have hb := hbudget i (side_sub g K q v hi)
      linarith only [hb, hsum]
    · intro A hA ha hn hd'
      have hdA : Disjoint A C := by
        refine disjoint_left.mpr fun i hi hic => ?_
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hA hi)
        exact disjoint_left.mp hd' hi (mem_erase.mpr ⟨hiq, hic⟩)
      refine can_weaken (next A (hA.trans (side_sub g K q v)) ha hn hdA) ?_
      intro i _
      linarith only [hsum]

end TreeSearch

#print axioms TreeSearch.Search
#print axioms TreeSearch.Can
#print axioms TreeSearch.can_empty
#print axioms TreeSearch.can_weaken
#print axioms TreeSearch.can_ask
#print axioms TreeSearch.batch
