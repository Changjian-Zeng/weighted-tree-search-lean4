import TwelveBasics
import FreeLP

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {K I L F C : Finset V}
    {w b : V → ℝ} {Q : V → Finset V} {i : V}

/-- Deterministic search on a connected current region K. Targets are
    K ∩ I, questions must be legal, and a target in F must be hit.
    Continuations are indexed by answer components and shared by all
    targets in that component. Unreachable inputs impose no cost data. -/
inductive Policy (g : Geo V) (I L F : Finset V) : Finset V → (V → Finset V) → Prop where
  | stop {K : Finset V} (Q : V → Finset V) (one : (K ∩ I).card ≤ 1)
      (free : ∀ i ∈ K ∩ I, i ∉ F) (eq : ∀ i ∈ K ∩ I, Q i = ∅) :
      Policy g I L F K Q
  | ask {K : Finset V} {Q : V → Finset V} (q : V) (hq : q ∈ K) (leg : q ∈ L)
      (hit : q ∈ I → Q q = {q}) (T : Finset V → V → Finset V)
      (next : ∀ v ∈ K, v ≠ q → Policy g I L F (side g K q v) (T (side g K q v)))
      (bill : ∀ v ∈ K, v ≠ q → ∀ i ∈ side g K q v ∩ I,
         Q i = insert q (T (side g K q v) i)) : Policy g I L F K Q

theorem Policy.empty (Q : V → Finset V) (h : K ∩ I = ∅) : Policy g I L F K Q :=
  Policy.stop Q (by simp [h]) (by simp [h]) (by simp [h])

theorem Policy.singleton (h : K ∩ I = {i}) (hl : i ∈ F → i ∈ L)
    (eq : Q i = if i ∈ F then {i} else ∅) : Policy g I L F K Q := by
  have hi : i ∈ K ∩ I := h.symm ▸ mem_singleton_self i
  by_cases hf : i ∈ F
  · have no (v : V) : side g K i v ∩ I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      have e : j ∈ K ∩ I := mem_inter.mpr ⟨side_sub _ _ _ _ a,b⟩
      exact side_miss g K i v ((mem_singleton.mp (h ▸ e)) ▸ a)
    refine Policy.ask i (mem_inter.mp hi).1 (hl hf) (fun _ => by simpa [hf] using eq)
      (fun _ _ => ∅) (fun v _ _ => Policy.empty _ (no v)) ?_
    intro v _ _ j hj
    exact (notMem_empty j (no v ▸ hj)).elim
  exact Policy.stop Q (by simp [h]) (by simp [h,hf]) (by simp [h,eq,hf])

theorem scan_sound {T : Finset V → V → Finset V} (hw : ∀ t, 0 ≤ w t) (hk : Conv g K)
    (leg : C ⊆ L) (run : Scan g T K C Q) (hbudget : ∀ i ∈ K ∩ I, (∑ t ∈ C, w t) ≤ b i)
    (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty → Disjoint A C → Whole g K C A →
      Policy g I L F A (T A) ∧ ∀ i ∈ A ∩ I, (∑ t ∈ T A i, w t) ≤ b i - ∑ t ∈ C, w t) :
    Policy g I L F K Q ∧ ∀ i ∈ K ∩ I, (∑ t ∈ Q i, w t) ≤ b i := by
  induction C using Finset.strongInductionOn generalizing K Q b with
  | _ C ih =>
    cases run with
    | done hd =>
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨Policy.empty _ (by simp),by simp⟩
      have ht := next K Subset.rfl hk hne hd (fun _ _ _ hv _ => hv)
      exact ⟨ht.1,fun i hi => (ht.2 i hi).trans
        (sub_le_self _ (sum_nonneg fun t _ => hw t))⟩
    | ask q hq hc U branch =>
      have hsum := add_sum_erase C w hc
      have child (v : V) (hv : v ∈ K) (hne : v ≠ q) :
          Policy g I L F (side g K q v) (U (side g K q v)) ∧
          ∀ i ∈ side g K q v ∩ I, (∑ t ∈ U (side g K q v) i, w t) ≤ b i - w q := by
        refine ih (C.erase q) (erase_ssubset hc) (b := fun i => b i - w q)
          (side_conv hk) ((erase_subset _ _).trans leg) (branch v hv hne) ?_ ?_
        · intro i hi
          obtain ⟨ha,hI⟩ := mem_inter.mp hi
          have hb := hbudget i (mem_inter.mpr ⟨side_sub g K q v ha,hI⟩)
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
      refine ⟨Policy.ask q hq (leg hc) (fun _ => ite_eq_left rfl) U
        (fun v hv hne => (child v hv hne).1) ?_,?_⟩
      · intro v _ _ i hi
        have ha := (mem_inter.mp hi).1
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ ha)
        have he : side g K q i = side g K q v := side_eq (mem_filter.mp ha).2
        rw [ite_eq_right hiq,he]
      · intro i hi
        change (∑ t ∈ (if i = q then ({q} : Finset V) else insert q (U (side g K q i) i)), w t) ≤ b i
        by_cases he : i = q
        · subst i
          rw [ite_eq_left rfl,sum_singleton]
          exact (single_le_sum (f := w) (fun t _ => hw t) hc).trans (hbudget q hi)
        · obtain ⟨ha,hI⟩ := mem_inter.mp hi
          have ht := (child i ha he).2 i (mem_inter.mpr ⟨side_mem ha he,hI⟩)
          rw [ite_eq_right he]
          by_cases hm : q ∈ U (side g K q i) i
          · rw [insert_eq_of_mem hm]
            exact ht.trans (sub_le_self _ (hw q))
          · rw [sum_insert hm,add_comm]
            exact le_sub_iff_add_le.mp ht

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.Policy
#print axioms TreeSearch.Mixed.Policy.empty
#print axioms TreeSearch.Mixed.Policy.singleton
#print axioms TreeSearch.Mixed.scan_sound
