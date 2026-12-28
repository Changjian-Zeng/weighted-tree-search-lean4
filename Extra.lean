import Plan

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type}


variable {g : Geo V} {w b : V → ℝ} {C K : Finset V}
def Whole (g : Geo V) (K C A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ K, Disjoint (g.p u v) C → v ∈ A

/-- Queries outside the current component are skipped. A hit ends the batch. -/
theorem component_batch (hw : ∀ t, 0 < w t) (hk : Conv g K)
    (hbudget : ∀ i ∈ K, (∑ t ∈ C, w t) ≤ b i)
    (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty → Disjoint A C → Whole g K C A →
      Can g w A (fun i => b i - ∑ t ∈ C, w t)) : Can g w K b := by
  induction C using Finset.strongInductionOn generalizing K b with
  | _ C ih =>
    by_cases hd : Disjoint K C
    · rcases K.eq_empty_or_nonempty with rfl | hne
      · exact can_empty g w b
      · exact can_weaken (next K Subset.rfl hk hne hd (fun _ _ _ hv _ => hv)) fun _ _ =>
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
    · intro A hA ha hn hd' whole
      have hdA : Disjoint A C := by
        refine disjoint_left.mpr fun i hi hic => ?_
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hA hi)
        exact disjoint_left.mp hd' hi (mem_erase.mpr ⟨hiq, hic⟩)
      have hall : Whole g K C A := by
        intro i hi j hj hsep
        have ha1 : q ∉ g.p i j := fun h => disjoint_left.mp hsep h hqc
        have hj1 : j ∈ side g K q v :=
          mem_filter.mpr ⟨hj,notPath (reverseAvoid ha1) (mem_filter.mp (hA hi)).2⟩
        exact whole i hi j hj1 (hsep.mono_right (erase_subset _ _))
      refine can_weaken (next A (hA.trans (side_sub g K q v)) ha hn hdA hall) ?_
      intro i _
      linarith only [hsum]

end TreeSearch

#print axioms TreeSearch.Whole
#print axioms TreeSearch.component_batch
