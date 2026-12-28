import MixLiftLP
import Components

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {I L F K A Z : Finset V}
    {w b : V → ℝ} {Q : V → Finset V}

/-- Simulate a policy in a convex subregion, suppressing queries whose
    answers are already known. Every resulting target bill is a subset
    of that target's old bill. -/
theorem Policy.restrict (h : Policy g I L F K Q) (ca : Conv g A) (sub : A ⊆ K) :
    ∃ P, Policy g I L F A P ∧ ∀ i ∈ A ∩ I, P i ⊆ Q i := by
  induction h generalizing A with
  | stop Q one free eq =>
    have inc : A ∩ I ⊆ _ := inter_subset_inter sub (Subset.rfl : I ⊆ I)
    exact ⟨Q,Policy.stop Q ((card_le_card inc).trans one) (fun i hi => free i (inc hi))
      (fun i hi => eq i (inc hi)),fun _ _ => Subset.rfl⟩
  | @ask K Q q hq leg hit T _ bill ih =>
    by_cases inA : q ∈ A
    · have child (B : Finset V) : ∃ P, (∃ v ∈ A, v ≠ q ∧ B = side g A q v) →
          Policy g I L F B P ∧ ∀ i ∈ B ∩ I, insert q (P i) ⊆ Q i := by
        by_cases hs : ∃ v ∈ A, v ≠ q ∧ B = side g A q v
        · obtain ⟨v,hv,nv,rfl⟩ := hs
          have inc : side g A q v ⊆ side g K q v := fun i hi =>
            mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
          obtain ⟨P,hp,ss⟩ := ih v (sub hv) nv (side_conv ca) inc
          refine ⟨P,fun _ => ⟨hp,fun i hi => ?_⟩⟩
          rw [bill v (sub hv) nv i (inter_subset_inter inc Subset.rfl hi)]
          exact insert_subset_insert _ (ss i hi)
        exact ⟨fun _ => ∅,fun hh => (hs hh).elim⟩
      let U := fun B => (child B).choose
      let P := fun i => if i = q then ({q} : Finset V) else insert q (U (side g A q i) i)
      refine ⟨P,Policy.ask q inA leg (fun _ => ite_eq_left rfl) U ?_ ?_,?_⟩
      · intro v hv ne
        exact ((child (side g A q v)).choose_spec ⟨v,hv,ne,rfl⟩).1
      · intro v _ _ i hi
        have ha := (mem_inter.mp hi).1
        have hiq : i ≠ q := fun he => side_miss g A q v (he ▸ ha)
        have he : side g A q i = side g A q v := side_eq (mem_filter.mp ha).2
        unfold P
        rw [ite_eq_right hiq,he]
      intro i hi
      obtain ⟨ha,hI⟩ := mem_inter.mp hi
      unfold P
      by_cases ne : i = q
      · subst i
        rw [ite_eq_left rfl,hit hI]
      rw [ite_eq_right ne]
      exact ((child (side g A q i)).choose_spec ⟨i,ha,ne,rfl⟩).2 i
        (mem_inter.mpr ⟨side_mem ha ne,hI⟩)
    rcases A.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · exact ⟨Q,Policy.empty _ (by simp),fun _ _ => Subset.rfl⟩
    have ne : v ≠ q := fun he => inA (he ▸ hv)
    have inc : A ⊆ side g K q v := fun i hi =>
      mem_filter.mpr ⟨sub hi,fun hm => inA (ca hi hv hm)⟩
    obtain ⟨P,hp,ss⟩ := ih v (sub hv) ne ca inc
    refine ⟨P,hp,fun i hi => ?_⟩
    rw [bill v (sub hv) ne i (inter_subset_inter inc Subset.rfl hi)]
    exact (ss i hi).trans (subset_insert _ _)

/-- Reassemble a block matrix by setting every scanned column to one. -/
def join (g : Geo V) (K Z : Finset V) (X : Finset V → V → V → ℝ) (i t : V) : ℝ :=
  let A := block g K Z i
  if t ∈ Z then 1 else if t ∈ A then X A i t else 0

theorem join_cost (g : Geo V) (K : Finset V) (X : Finset V → V → V → ℝ)
    (hz : ∀ t ∈ Z, w t = 0) (i : V) :
    let A := block g K Z i
    cost w (join g K Z X i) K = cost w (X A i) A := by
  let A := block g K Z i
  have eq (t : V) : w t * join g K Z X i t = if t ∈ A then w t * X A i t else 0 := by
    by_cases ht : t ∈ Z
    · simp [hz t ht]
    simp only [join,ite_eq_right ht,mul_ite,mul_zero,A]
  unfold cost
  simp only [eq]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show A ⊆ K from filter_subset _ _)]

theorem join_rows (cv : Conv g K) (leg : Z ⊆ L) {X : Finset V → V → V → ℝ}
    (box : ∀ A i t, 0 ≤ X A i t ∧ X A i t ≤ 1)
    (good : ∀ A ∈ groups g K Z, Rows g (A ∩ I) L F (X A)) :
    Rows g (K ∩ I) L F (join g K Z X) := by
  have bound (i t) : 0 ≤ join g K Z X i t ∧ join g K Z X i t ≤ 1 := by
    unfold join
    dsimp only
    split
    · exact ⟨zero_le_one,le_rfl⟩
    split
    · exact box _ _ _
    exact ⟨le_refl _,zero_le_one⟩
  let B := block g K Z
  have grp (u : V) (hu : u ∈ K) (nu : u ∉ Z) : B u ∈ groups g K Z :=
    mem_image_of_mem B (mem_sdiff.mpr ⟨hu,nu⟩)
  have mem (i) (hi : i ∈ K ∩ I) (ni : i ∉ Z) : i ∈ B i ∩ I :=
    mem_inter.mpr ⟨survivor (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,ni⟩),(mem_inter.mp hi).2⟩
  refine ⟨fun i t => (bound i t).1,fun i t => (bound i t).2,?_,?_,?_⟩
  · intro i hi t ht
    have nz : t ∉ Z := fun h => ht (leg h)
    change (if t ∈ Z then 1 else if t ∈ B i then X (B i) i t else 0) = 0
    rw [ite_eq_right nz]
    split
    · next hb =>
      have ni := disjoint_left.mp (mem_filter.mp hb).2 (g.left i t)
      exact (good _ (grp i (mem_inter.mp hi).1 ni)).off i (mem i hi ni) t ht
    rfl
  · intro i hi hf
    by_cases ni : i ∈ Z
    · exact ite_eq_left ni
    have hm := mem i hi ni
    change (if i ∈ Z then 1 else if i ∈ B i then X (B i) i i else 0) = 1
    rw [ite_eq_right ni,ite_eq_left (mem_inter.mp hm).1]
    exact (good _ (grp i (mem_inter.mp hi).1 ni)).diag i hm hf
  intro i hi j hj ne
  by_cases dis : Disjoint (g.p i j) Z
  · have ni := disjoint_left.mp dis (g.left i j)
    have nj := disjoint_left.mp dis (endMem _ _ _)
    have gi := grp i (mem_inter.mp hi).1 ni
    have hii := mem i hi ni
    have hjj := mem j hj nj
    have hji : j ∈ B i ∩ I := mem_inter.mpr
      ⟨mem_filter.mpr ⟨(mem_inter.mp hj).1,dis⟩,(mem_inter.mp hj).2⟩
    have same : B i = B j := groups_unique cv gi (grp j (mem_inter.mp hj).1 nj)
      (mem_inter.mp hji).1 (mem_inter.mp hjj).1
    have ca := ((groups_iff cv).mp gi).2.1
    refine ((good _ gi).sep i hii j hji ne).trans (le_of_eq (sum_congr rfl ?_))
    intro t ht
    have htB := ca (mem_inter.mp hii).1 (mem_inter.mp hji).1 ht
    change min (X (B i) i t) (X (B i) j t) =
      min (if t ∈ Z then 1 else if t ∈ B i then X (B i) i t else 0)
        (if t ∈ Z then 1 else if t ∈ B j then X (B j) j t else 0)
    rw [← same,ite_eq_right (disjoint_left.mp dis ht),ite_eq_right (disjoint_left.mp dis ht),
      ite_eq_left htB,ite_eq_left htB]
  obtain ⟨t,ht,hz⟩ := not_disjoint_iff.mp dis
  refine le_trans ?_ (single_le_sum
    (f := fun u => min (join g K Z X i u) (join g K Z X j u))
    (fun u _ => le_min (bound i u).1 (bound j u).1) ht)
  simp [join,hz]

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.Policy.restrict
#print axioms TreeSearch.Mixed.join
#print axioms TreeSearch.Mixed.join_cost
#print axioms TreeSearch.Mixed.join_rows
