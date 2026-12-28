import TwelveBasics
import PfxArea

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {P : V → Finset V}

/-- One feasible packing saturates an arm in every strict prefix that contains it. -/
def Tight (S : Finset V) (P : V → Finset V) (w a : V → ℝ) :=
  ∀ i ∈ S, ∃ t ∈ P i, w t ≤ load S a P t

theorem ordered (q : V → ℝ) (hw : ∀ t, 0 < w t) (hn : ∀ i ∈ S, (P i).Nonempty) :
    ∃ a : V → ℝ, Flow S a P w ∧
      ∀ r : ℝ, Tight (S.filter fun i => q i < r) P w a := by
  induction S using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, fun t => ?_⟩, ?_⟩
      · simpa only [load, sum_empty] using (hw t).le
      · simp [Tight]
    obtain ⟨i,hiU,hmax⟩ := exists_max_image U q ne
    let S := U.erase i
    have hi : i ∉ S := notMem_erase _ _
    obtain ⟨a,ha,hs⟩ := ih S (erase_ssubset hiU) (fun j hj => hn j (mem_erase.mp hj).2)
    have eu : U = insert i S := (insert_erase hiU).symm
    have full : ∀ j ∈ S, ∃ t ∈ P j, w t ≤ load S a P t := by
      have ee : (S.filter fun j => q j < q i + 1) = S :=
        filter_true_of_mem fun j hj => (hmax j (mem_erase.mp hj).2).trans_lt (by linarith)
      have h := hs (q i+1)
      rw [ee] at h
      exact h
    rw [eu]
    obtain ⟨e,he,hm⟩ := (P i).exists_min_image (fun t => w t - load S a P t)
      (hn i hiU)
    let d := w e - load S a P e
    have hd : 0 ≤ d := sub_nonneg.mpr (ha.2 e)
    let b := fun j => if j = i then d else a j
    have heq (t : V) : load (insert i S) b P t =
        (if t ∈ P i then d else 0) + load S a P t := load_extend hi a P d t
    refine ⟨b, ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      unfold b
      split
      · exact hd
      · next h => exact ha.1 j ((mem_insert.mp hj).resolve_left h)
    · intro t
      rw [heq]
      by_cases ht : t ∈ P i
      · rw [ite_eq_left ht]
        exact (le_sub_iff_add_le).mp (hm t ht)
      · rw [ite_eq_right ht, zero_add]
        exact ha.2 t
    · intro r
      by_cases hri : q i < r
      · have ee : ((insert i S).filter fun j => q j < r) = insert i S :=
          filter_true_of_mem fun j hj => (hmax j (eu.symm ▸ hj)).trans_lt hri
        rw [ee]
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · refine ⟨e,he,?_⟩
          rw [heq, ite_eq_left he]
          exact (sub_add_cancel (w e) (load S a P e)).ge
        · obtain ⟨t,ht,hl⟩ := full j hj
          refine ⟨t,ht,hl.trans ?_⟩
          rw [heq]
          exact le_add_of_nonneg_left (by split <;> first | exact hd | exact le_rfl)

      · rw [filter_insert, ite_eq_right hri]
        have hsame : ∀ t, load (S.filter fun j => q j < r) b P t =
            load (S.filter fun j => q j < r) a P t := by
          intro t
          refine sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun e => hi (e ▸ (mem_filter.mp hj).1)
          simp [b,hji]
        intro j hj
        obtain ⟨t,ht,h⟩ := hs r j hj
        exact ⟨t,ht,by rw [hsame]; exact h⟩

theorem cut_of_tight (ht : Tight S (arm g z) w a) :
    ∃ C : Finset V, (∀ i ∈ S, ∃ t ∈ C, t ∈ arm g z i) ∧
      (∑ t ∈ C, w t) ≤ (∑ i ∈ S, a i) ∧ ∀ t ∈ C, w t ≤ load S a (arm g z) t := by
  let P := arm g z
  have hl := arm_laminar g z S
  have hs : ∀ i ∈ S, ∃ t ∈ P i, w t ≤ load S a P t := ht
  let D := (S.biUnion P).filter (fun t => w t ≤ load S a P t)
  have hc : ∀ i ∈ S, ∃ t ∈ D, t ∈ P i := by
    intro i hi
    obtain ⟨t,ht,ht'⟩ := hs i hi
    exact ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ht⟩,ht'⟩,ht⟩
  obtain ⟨C,hC,hit,uniq⟩ := trim_cover hl D hc
  have sat : ∀ t ∈ C, w t ≤ load S a P t := fun t ht => (mem_filter.mp (hC ht)).2
  refine ⟨C,hit,?_,sat⟩
  calc
    _ ≤ ∑ t ∈ C, load S a P t := sum_le_sum sat
    _ = ∑ i ∈ S, a i := by
      unfold load
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨t,ht,hp⟩ := hit i hi
      rw [sum_eq_single_of_mem t ht, ite_eq_left hp]
      intro u hu hne
      exact ite_eq_right (fun hu' => hne (uniq i hi u hu hu' t ht hp))

/-- A competing branch flow and the unchanged flow on all other
    branches can be paid out of disjoint parts of the same cut. -/
theorem best_branch (hsK : S ⊆ K.erase z)
    (ha : Flow (S) a (arm g z) w)
    (hit : ∀ i ∈ S, ∃ t ∈ C, t ∈ arm g z i)
    (fee : (∑ t ∈ C, w t) ≤ ∑ i ∈ S, a i)
    (near : Near g z y)
    (sub : B ⊆ S) (on : ∀ i ∈ B, y ∈ arm g z i)
    (hb : Flow B b (arm g z) w) :
    (∑ i ∈ B, b i) ≤ ∑ i ∈ S with y ∈ arm g z i, a i := by
  let p := fun i => y ∈ arm g z i
  let used := fun t => ∃ j ∈ B, t ∈ arm g z j
  have left : Cuts B (arm g z) (C.filter used) := by
    intro i hi
    obtain ⟨t,ht,ht'⟩ := hit i (sub hi)
    exact ⟨t,ht',mem_filter.mpr ⟨ht,i,hi,ht'⟩⟩
  have right : Cuts (S.filter (fun i => ¬p i)) (arm g z)
      (C.filter (fun t => ¬used t)) := by
    intro i hi
    obtain ⟨hS,hnot⟩ := mem_filter.mp hi
    obtain ⟨t,ht,ht'⟩ := hit i hS
    refine ⟨t,ht',mem_filter.mpr ⟨ht,?_⟩⟩
    rintro ⟨j,hj,hjt⟩
    exact hnot (along_side ((mem_erase.mp (hsK (sub hj))).2) ((mem_erase.mp (hsK (sub hj))).1) near
      (on j hj) (common_arm hjt ht'))
  have rest : Flow (S.filter (fun i => ¬p i)) a (arm g z) w :=
    reduced ha (filter_subset _ _) (fun _ _ => Subset.rfl)
  have joint := add_le_add (lower_cut hb left) (lower_cut rest right)
  rw [sum_filter_add_sum_filter_not C used w] at joint
  have hs := joint.trans fee
  change _ ≤ ∑ i ∈ S, a i at hs
  rw [← sum_filter_add_sum_filter_not S p a] at hs
  exact le_of_add_le_add_right hs

end TreeSearch.P12

#print axioms TreeSearch.P12.Tight
#print axioms TreeSearch.P12.ordered
#print axioms TreeSearch.P12.cut_of_tight
#print axioms TreeSearch.P12.best_branch
