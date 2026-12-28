import Sink

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TreeSearch
open Finset TreeFlow
open scoped Classical
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {H K B C : Finset V} {R : ℝ} {z y : V} {a b : V → ℝ}

/-- A competing branch flow and the unchanged flow on all other
    branches can be paid out of disjoint parts of the same cut. -/
theorem branch_maximum
    (ha : Flow (low g w x H K R z) a (arm g z) w)
    (hit : ∀ i ∈ low g w x H K R z, ∃ t ∈ C, t ∈ arm g z i)
    (fee : (∑ t ∈ C, w t) ≤ ∑ i ∈ low g w x H K R z, a i)
    (near : Near g z y)
    (sub : B ⊆ low g w x H K R z) (on : ∀ i ∈ B, y ∈ arm g z i)
    (hb : Flow B b (arm g z) w) :
    (∑ i ∈ B, b i) ≤ ∑ i ∈ low g w x H K R z with y ∈ arm g z i, a i := by
  let S := low g w x H K R z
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
    exact hnot (along_side (low_in (sub hj)) (low_ne (sub hj)) near
      (on j hj) (common_arm hjt ht'))
  have rest : Flow (S.filter (fun i => ¬p i)) a (arm g z) w :=
    reduced ha (filter_subset _ _) (fun _ _ => Subset.rfl)
  have joint := add_le_add (lower_cut hb left) (lower_cut rest right)
  rw [sum_filter_add_sum_filter_not C used w] at joint
  have hs := joint.trans fee
  change _ ≤ ∑ i ∈ S, a i at hs
  rw [← sum_filter_add_sum_filter_not S p a] at hs
  exact le_of_add_le_add_right hs

/-- Each outgoing arrow is decided by a sum in one fixed packing. -/
theorem arrow_iff_branch
    (ha : Flow (low g w x H K R z) a (arm g z) w)
    (hit : ∀ i ∈ low g w x H K R z, ∃ t ∈ C, t ∈ arm g z i)
    (fee : (∑ t ∈ C, w t) ≤ ∑ i ∈ low g w x H K R z, a i)
    (hy : y ∈ K) (near : Near g z y) :
    arrow g w x H K R z y ↔
      4*R < ∑ i ∈ low g w x H K R z with y ∈ arm g z i, a i := by
  constructor
  · rintro ⟨_,_,B,b,sub,mem,hb,hgt⟩
    exact hgt.trans_le (branch_maximum ha hit fee near sub mem hb)
  · intro hgt
    let B := (low g w x H K R z).filter (fun i => y ∈ arm g z i)
    have sub : B ⊆ low g w x H K R z := filter_subset _ _
    exact ⟨hy,near,B,a,sub,fun _ hi => (mem_filter.mp hi).2,
      reduced ha sub (fun _ _ => Subset.rfl),hgt⟩

theorem stop_iff_branches
    (ha : Flow (low g w x H K R z) a (arm g z) w)
    (hit : ∀ i ∈ low g w x H K R z, ∃ t ∈ C, t ∈ arm g z i)
    (fee : (∑ t ∈ C, w t) ≤ ∑ i ∈ low g w x H K R z, a i) :
    (∀ y, ¬ arrow g w x H K R z y) ↔
      ∀ y ∈ K, Near g z y →
        (∑ i ∈ low g w x H K R z with y ∈ arm g z i, a i) ≤ 4*R := by
  constructor
  · intro stop y hy near
    exact le_of_not_gt (fun gt => stop y ((arrow_iff_branch ha hit fee hy near).mpr gt))
  · intro bound y go
    exact (not_lt_of_ge (bound y go.1 go.2.1))
      ((arrow_iff_branch ha hit fee go.1 go.2.1).mp go)

/-- At a certified stopping point the same cut serves as the gate. -/
theorem gate_from_totals {c : V} (f : Feasible g w x H)
    (hr : 0 < R) (hk : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (high : ∀ t ∈ g.p c z, 4*R < w t)
    (ha : Flow (low g w x H K R z) a (arm g z) w)
    (hit : ∀ i ∈ low g w x H K R z, ∃ t ∈ C, t ∈ arm g z i)
    (fee : (∑ t ∈ C, w t) ≤ ∑ i ∈ low g w x H K R z, a i)
    (sat : ∀ t ∈ C, w t ≤ load (low g w x H K R z) a (arm g z) t)
    (totals : ∀ y ∈ K, Near g z y →
      (∑ i ∈ low g w x H K R z with y ∈ arm g z i, a i) ≤ 4*R) :
    Gate g w x H K R c z C := by
  have stop := (stop_iff_branches ha hit fee).mpr totals
  exact ⟨hz,high,fun t ht => saturated_small (f.pos t) hk hz stop ha (sat t ht),
    fee.trans (sink_total f hr hk sub hz (high z (endMem g c z)) stop ha),hit⟩

end TreeSearch

#print axioms TreeSearch.branch_maximum
#print axioms TreeSearch.arrow_iff_branch
#print axioms TreeSearch.stop_iff_branches
#print axioms TreeSearch.gate_from_totals
