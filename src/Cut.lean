import TreeFlow
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TreeSearch
open Finset TreeFlow
open scoped Classical

variable {V : Type} {S : Finset V} {P : V → Finset V} {w : V → ℝ}

/-- Extend a flow by adding one previously absent source. -/
theorem load_extend {i : V} (hi : i ∉ S) (a : V → ℝ) (P : V → Finset V)
    (d : ℝ) (t : V) :
    load (insert i S) (fun j => if j = i then d else a j) P t =
      (if t ∈ P i then d else 0) + load S a P t := by
  unfold load
  simp only [sum_insert hi]
  refine congrArg (fun x : ℝ => (if t ∈ P i then d else 0) + x) ?_
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj))]

/-- Each new source receives the least remaining capacity on its path.
    A saturated witness of an earlier source stays saturated. -/
theorem saturate (hw : ∀ t, 0 < w t) (hn : ∀ i ∈ S, (P i).Nonempty) :
    ∃ a : V → ℝ, Flow S a P w ∧
      ∀ i ∈ S, ∃ t ∈ P i, w t ≤ load S a P t := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, fun t => ?_⟩, fun _ h => (notMem_empty _ h).elim⟩
    simpa only [load, sum_empty] using (hw t).le
  | @insert i S hi ih =>
    obtain ⟨a,ha,hs⟩ := ih (fun j hj => hn j (mem_insert_of_mem hj))
    obtain ⟨e,he,hm⟩ := (P i).exists_min_image (fun t => w t - load S a P t)
      (hn i (mem_insert_self _ _))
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
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · refine ⟨e,he,?_⟩
        rw [heq, ite_eq_left he]
        exact (sub_add_cancel (w e) (load S a P e)).ge
      · obtain ⟨t,ht,hl⟩ := hs j hj
        refine ⟨t,ht,hl.trans ?_⟩
        rw [heq]
        exact le_add_of_nonneg_left (by split <;> first | exact hd | exact le_rfl)

/-- Remove a point whenever another point in the cover serves all of
    its sources. Comparability is needed only on intersecting supports. -/
theorem trim_cover
    (hl : ∀ i ∈ S, ∀ t ∈ P i, ∀ u ∈ P i,
      (∀ j ∈ S, t ∈ P j → u ∈ P j) ∨ (∀ j ∈ S, u ∈ P j → t ∈ P j))
    (D : Finset V) (hc : ∀ i ∈ S, ∃ t ∈ D, t ∈ P i) :
    ∃ C ⊆ D, (∀ i ∈ S, ∃ t ∈ C, t ∈ P i) ∧
      ∀ i ∈ S, ∀ t ∈ C, t ∈ P i → ∀ u ∈ C, u ∈ P i → t = u := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : ∃ t ∈ D, ∃ u ∈ D, t ≠ u ∧ (∀ j ∈ S, t ∈ P j → u ∈ P j)
    · obtain ⟨t,ht,u,hu,hne,sub⟩ := hd
      have hcut : ∀ i ∈ S, ∃ v ∈ D.erase t, v ∈ P i := by
        intro i hi
        obtain ⟨v,hv,hp⟩ := hc i hi
        by_cases h : v = t
        · exact ⟨u,mem_erase.mpr ⟨hne.symm,hu⟩,sub i hi (h ▸ hp)⟩
        · exact ⟨v,mem_erase.mpr ⟨h,hv⟩,hp⟩
      obtain ⟨C,hC,h1,h2⟩ := ih (D.erase t) (erase_ssubset ht) hcut
      exact ⟨C,hC.trans (erase_subset _ _),h1,h2⟩
    · refine ⟨D,Subset.rfl,hc,?_⟩
      intro i hi t ht hti u hu hui
      by_contra hne
      rcases hl i hi t hti u hui with sub | sub
      · exact hd ⟨t,ht,u,hu,hne,sub⟩
      · exact hd ⟨u,hu,t,ht,Ne.symm hne,sub⟩

theorem packing (hw : ∀ t, 0 < w t) (hn : ∀ i ∈ S, (P i).Nonempty)
    (hl : ∀ i ∈ S, ∀ t ∈ P i, ∀ u ∈ P i,
      (∀ j ∈ S, t ∈ P j → u ∈ P j) ∨ (∀ j ∈ S, u ∈ P j → t ∈ P j)) :
    ∃ (a : V → ℝ) (C : Finset V), Flow S a P w ∧
      (∀ i ∈ S, ∃ t ∈ C, t ∈ P i) ∧
      (∑ t ∈ C, w t) ≤ (∑ i ∈ S, a i) ∧ ∀ t ∈ C, w t ≤ load S a P t := by
  obtain ⟨a,ha,hs⟩ := saturate hw hn
  let D := (S.biUnion P).filter (fun t => w t ≤ load S a P t)
  have hc : ∀ i ∈ S, ∃ t ∈ D, t ∈ P i := by
    intro i hi
    obtain ⟨t,ht,ht'⟩ := hs i hi
    exact ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ht⟩,ht'⟩,ht⟩
  obtain ⟨C,hC,hit,uniq⟩ := trim_cover hl D hc
  have sat : ∀ t ∈ C, w t ≤ load S a P t := fun t ht => (mem_filter.mp (hC ht)).2
  refine ⟨a,C,ha,hit,?_,sat⟩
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

end TreeSearch

#print axioms TreeSearch.load_extend
#print axioms TreeSearch.saturate
#print axioms TreeSearch.trim_cover
#print axioms TreeSearch.packing
