import Plan

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TreeSearch
open Finset TreeFlow
open scoped Classical
variable {V : Type} {g : Geo V} {w : V → ℝ} {H : Finset V} {Q : V → Finset V}

def incidence (Q : V → Finset V) (i t : V) : ℝ := if t ∈ Q i then 1 else 0

theorem incidence_box (Q : V → Finset V) (i t : V) :
    0 ≤ incidence Q i t ∧ incidence Q i t ≤ 1 := by
  unfold incidence
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- Every billed query lies in the active component, including the hit. -/
theorem Search.support (h : Search g H Q) : ∀ i ∈ H, Q i ⊆ H ∧ i ∈ Q i := by
  induction h with
  | empty => exact fun i hi => (notMem_empty i hi).elim
  | @ask K Q q hq hit T _ bills ih =>
    intro i hi
    by_cases he : i = q
    · subst i
      rw [hit]
      exact ⟨singleton_subset_iff.mpr hq,mem_singleton_self _⟩
    · have hm : i ∈ side g K q i := side_mem hi he
      obtain ⟨hsub,hi'⟩ := ih i hi he i hm
      rw [bills i hi he i hm]
      exact ⟨insert_subset hq (hsub.trans (side_sub g K q i)),mem_insert_of_mem hi'⟩

/-- No child can ask its parent query, so insertion never erases a cost. -/
theorem Search.fresh {K : Finset V} {q v : V} (h : Search g (side g K q v) Q)
    {i : V} (hi : i ∈ side g K q v) : q ∉ Q i :=
  fun hq => side_miss g K q v ((h.support i hi).1 hq)

/-- If the first query does not separate the two targets, both targets
    are in the very same child and inherit a common path witness there. -/
theorem Search.common (h : Search g H Q) : ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
    ∃ t ∈ g.p i j, t ∈ Q i ∧ t ∈ Q j := by
  induction h with
  | empty => exact fun i hi => (notMem_empty i hi).elim
  | @ask K Q q _ hit T _ bills ih =>
    intro i hi j hj hij
    by_cases hp : q ∈ g.p i j
    · have first (v : V) (hv : v ∈ K) : q ∈ Q v := by
        by_cases hvq : v = q
        · subst v
          rw [hit]
          exact mem_singleton_self _
        · rw [bills v hv hvq v (side_mem hv hvq)]
          exact mem_insert_self _ _
      exact ⟨q,hp,first i hi,first j hj⟩
    · have hjq : j ≠ q := fun he => hp (he ▸ endMem g i j)
      have ha : i ∈ side g K q j := mem_filter.mpr ⟨hi,hp⟩
      have hb : j ∈ side g K q j := side_mem hj hjq
      obtain ⟨t,ht,ht1,ht2⟩ := ih j hj hjq i ha j hb hij
      rw [bills j hj hjq i ha,bills j hj hjq j hb]
      exact ⟨t,ht,mem_insert_of_mem ht1,mem_insert_of_mem ht2⟩

theorem lower (hw : ∀ t, 0 < w t) (h : Search g H Q) :
    Feasible g w (incidence Q) H ∧
      ∀ i ∈ H, cost w (incidence Q i) H = ∑ t ∈ Q i, w t := by
  refine ⟨⟨hw,fun i t => (incidence_box Q i t).1,?_,?_⟩,?_⟩
  · intro i hi
    exact ite_eq_left (h.support i hi).2
  · intro i hi j hj hij
    obtain ⟨t,ht,hi',hj'⟩ := h.common i hi j hj hij
    calc
      1 = min (incidence Q i t) (incidence Q j t) := by simp [incidence,hi',hj']
      _ ≤ _ := single_le_sum (f := fun u => min (incidence Q i u) (incidence Q j u))
        (fun u _ => le_min (incidence_box Q i u).1 (incidence_box Q j u).1) ht
  · intro i hi
    have hf : H.filter (fun t => t ∈ Q i) = Q i := by
      ext t
      rw [mem_filter]
      exact ⟨fun ht => ht.2,fun ht => ⟨(h.support i hi).1 ht,ht⟩⟩
    unfold cost incidence
    simp only [mul_ite,mul_one,mul_zero]
    rw [← sum_filter,hf]

end TreeSearch

#print axioms TreeSearch.incidence
#print axioms TreeSearch.incidence_box
#print axioms TreeSearch.Search.support
#print axioms TreeSearch.Search.fresh
#print axioms TreeSearch.Search.common
#print axioms TreeSearch.lower
