import Extra

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type}

/-- Scan a fixed batch of candidate queries. Each response component has
    one common continuation. Stop immediately on a hit, and only call T
    when no query in the remaining batch is in the current component. -/
inductive Scan (g : Geo V) (T : Finset V → V → Finset V) :
    Finset V → Finset V → (V → Finset V) → Prop where
  | done {K C : Finset V} (hd : Disjoint K C) : Scan g T K C (T K)
  | ask {K C : Finset V} (q : V) (hq : q ∈ K) (hc : q ∈ C)
      (U : Finset V → V → Finset V)
      (branch : ∀ v ∈ K, v ≠ q →
        Scan g T (side g K q v) (C.erase q) (U (side g K q v))) :
      Scan g T K C (fun i => if i = q then {q} else insert q (U (side g K q i) i))

theorem scan_total (g : Geo V) (T : Finset V → V → Finset V) (K C : Finset V) :
    ∃ Q, Scan g T K C Q := by
  induction C using Finset.strongInductionOn generalizing K with
  | _ C ih =>
    by_cases hd : Disjoint K C
    · exact ⟨_,Scan.done hd⟩
    obtain ⟨q,hq,hc⟩ := not_disjoint_iff.mp hd
    let U := fun A => (ih (C.erase q) (erase_ssubset hc) A).choose
    exact ⟨_,Scan.ask q hq hc U (fun _ _ _ =>
      (ih (C.erase q) (erase_ssubset hc) _).choose_spec)⟩

theorem scan_sound {g : Geo V} {K C : Finset V} {w b : V → ℝ} {Q : V → Finset V}
    {T : Finset V → V → Finset V} (hw : ∀ t, 0 < w t) (hk : Conv g K)
    (run : Scan g T K C Q) (hbudget : ∀ i ∈ K, (∑ t ∈ C, w t) ≤ b i)
    (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty → Disjoint A C → Whole g K C A →
      Search g A (T A) ∧ ∀ i ∈ A, (∑ t ∈ T A i, w t) ≤ b i - ∑ t ∈ C, w t) :
    Search g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ b i := by
  induction C using Finset.strongInductionOn generalizing K Q b with
  | _ C ih =>
    cases run with
    | done hd =>
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨Search.empty _,fun i hi => (notMem_empty i hi).elim⟩
      have ht := next K Subset.rfl hk hne hd (fun _ _ _ hv _ => hv)
      exact ⟨ht.1,fun i hi => (ht.2 i hi).trans
        (sub_le_self _ (sum_nonneg fun t _ => (hw t).le))⟩
    | ask q hq hc U branch =>
      have hsum := add_sum_erase C w hc
      have child (v : V) (hv : v ∈ K) (hne : v ≠ q) :
          Search g (side g K q v) (U (side g K q v)) ∧
          ∀ i ∈ side g K q v, (∑ t ∈ U (side g K q v) i, w t) ≤ b i - w q := by
        refine ih (C.erase q) (erase_ssubset hc) (b := fun i => b i - w q)
          (side_conv hk) (branch v hv hne) ?_ ?_
        · intro i hi
          have hb := hbudget i (side_sub g K q v hi)
          linarith only [hb,hsum]
        · intro A hA ha hn hd whole
          have hdA : Disjoint A C := by
            refine disjoint_left.mpr fun i hi hic => ?_
            have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hA hi)
            exact disjoint_left.mp hd hi (mem_erase.mpr ⟨hiq,hic⟩)
          have hall : Whole g K C A := by
            intro i hi j hj hsep
            have ha1 : q ∉ g.p i j := fun h => disjoint_left.mp hsep h hc
            have hj1 : j ∈ side g K q v :=
              mem_filter.mpr ⟨hj,notPath (reverseAvoid ha1) (mem_filter.mp (hA hi)).2⟩
            exact whole i hi j hj1 (hsep.mono_right (erase_subset _ _))
          obtain ⟨ht,hb⟩ := next A (hA.trans (side_sub g K q v)) ha hn hdA hall
          refine ⟨ht,?_⟩
          intro i hi
          linarith only [hsum,hb i hi]
      refine ⟨Search.ask q hq (ite_eq_left rfl) U (fun v hv hne => (child v hv hne).1) ?_,?_⟩
      · intro v _ _ i hi
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hi)
        have he : side g K q i = side g K q v := side_eq (mem_filter.mp hi).2
        rw [ite_eq_right hiq,he]
      · intro i hi
        change (∑ t ∈ (if i = q then ({q} : Finset V) else insert q (U (side g K q i) i)), w t) ≤ b i
        by_cases he : i = q
        · subst i
          rw [ite_eq_left rfl,sum_singleton]
          exact (single_le_sum (f := w) (fun t _ => (hw t).le) hc).trans (hbudget q hq)
        · have ht := (child i hi he).2 i (side_mem hi he)
          rw [ite_eq_right he]
          by_cases hm : q ∈ U (side g K q i) i
          · rw [insert_eq_of_mem hm]
            exact ht.trans (sub_le_self _ (hw q).le)
          · rw [sum_insert hm,add_comm]
            exact le_sub_iff_add_le.mp ht

end TreeSearch
#print axioms TreeSearch.Scan
#print axioms TreeSearch.scan_total
#print axioms TreeSearch.scan_sound
