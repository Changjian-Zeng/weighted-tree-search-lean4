import Charge
import Cut

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
local instance sinkDec {T : Type} : DecidableEq (Finset T) := fun _ _ => Classical.propDecidable _
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}

theorem pair_to_arms (f : Feasible g w x H) (hi : i ∈ H) (hj : j ∈ H)
    (hne : side g K z i ≠ side g K z j) :
    1 ≤ (∑ t ∈ arm g z j, min (x i t) (x j t)) +
      (∑ t ∈ arm g z i, min (x i t) (x j t)) + min (x i z) (x j z) := by
  have ne : i ≠ j := by rintro rfl; exact hne rfl
  let d := fun t => min (x i t) (x j t)
  have sub : g.p i j ⊆ (arm g z j ∪ arm g z i) ∪ {z} := by
    intro t ht
    by_cases h : t = z
    · exact mem_union_right _ (mem_singleton.mpr h)
    apply mem_union_left
    rcases mem_union.mp (g.tri i j z ht) with a|a
    · exact mem_union_right _ (mem_erase.mpr ⟨h,a⟩)
    · rw [g.symm] at a
      exact mem_union_left _ (mem_erase.mpr ⟨h,a⟩)
  have nn : ∀ t, 0 ≤ d t := fun t => le_min (f.nn i t) (f.nn j t)
  have a := (f.sep i hi j hj ne).trans (sum_cover d nn sub)
  rw [sum_singleton] at a
  exact a.trans (add_le_add_left (sum_cover d nn (Subset.refl _)) _)

theorem single_charge (f : Feasible g w x H) (hz : z ∈ H) (exp : 4*R < w z)
    (hi : i ∈ low g w x H K R z) :
    cost w (x i) ((H \ side g K z i).erase z) + 4*R*x i z ≤ 2*R := by
  have sub : z ∈ H \ side g K z i := mem_sdiff.mpr ⟨hz,side_miss _ _ _ _⟩
  have a := low_price hi
  unfold cost at *
  rw [← sum_erase_add _ _ sub] at a
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right exp.le (f.nn i z))) a.le

theorem sink_total (f : Feasible g w x H) (hr : 0 < R) (hk : Conv g K)
    (sub : K ⊆ H) (hz : z ∈ K) (exp : 4*R < w z)
    (stop : ∀ y, ¬ arrow g w x H K R z y) {a : V → ℝ}
    (hf : Flow (low g w x H K R z) a (arm g z) w) :
    (∑ i ∈ low g w x H K R z, a i) ≤ 8*R := by
  refine sink_from_min (tag := side g K z) (y := fun i => x i z) (x := x)
    (F := fun i => (H \ side g K z i).erase z)
    hf hr (fun t => (f.pos t).le) ?_ (fun i _ => f.nn i) (fun i _ => f.nn i z)
    (fun _ hi => single_charge f (sub hz) exp hi)
    (local_cap hk hz stop hf) ?_
  · intro i _ j hj
    obtain ⟨hm,ne⟩ := mem_filter.mp hj
    exact arm_cross hk sub (low_in hm) hz ne
  · exact fun _ hi _ hj ne => pair_to_arms f (sub (low_in hi)) (sub (low_in hj)) ne

theorem saturated_small (hw : 0 < w t) (hk : Conv g K) (hz : z ∈ K)
    (stop : ∀ y, ¬ arrow g w x H K R z y) {a : V → ℝ}
    (hf : Flow (low g w x H K R z) a (arm g z) w)
    (sat : w t ≤ load (low g w x H K R z) a (arm g z) t) :
    t ∈ K ∧ w t ≤ 4*R := by
  let S := low g w x H K R z
  obtain ⟨i,hi,ht⟩ : ∃ i ∈ S, t ∈ arm g z i := by
    by_contra! no
    have h0 : load S a (arm g z) t = 0 :=
      sum_eq_zero fun i h => ite_eq_right (no i h)
    exact hw.not_ge (sat.trans h0.le)
  refine ⟨arm_sub hk (low_in hi) hz ht,
    sat.trans (le_trans ?_ (local_cap hk hz stop hf i hi))⟩
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  by_cases hm : t ∈ arm g z j
  · rw [ite_eq_left hm,ite_eq_left (common_arm (K := K) ht hm)]
  · rw [ite_eq_right hm]
    split
    · exact hf.1 j hj
    · exact le_rfl

structure Gate (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (R : ℝ) (c z : V) (C : Finset V) : Prop where
  center : z ∈ K
  high : ∀ t ∈ g.p c z, 4*R < w t
  cheap : ∀ t ∈ C, t ∈ K ∧ w t ≤ 4*R
  pay : (∑ t ∈ C, w t) ≤ 8*R
  hits : ∀ i ∈ low g w x H K R z, ∃ t ∈ C, t ∈ arm g z i

theorem get_gate (f : Feasible g w x H) (hr : 0 < R) (hk : Conv g K)
    (sub : K ⊆ H) (hc : c ∈ K) (hw : 4*R < w c) :
    ∃ z C, Gate g w x H K R c z C := by
  obtain ⟨z,hz,exp,stop⟩ := find_center f hr hk sub hc hw
  have hn : ∀ i ∈ low g w x H K R z, (arm g z i).Nonempty :=
    fun i hi => ⟨i,mem_erase.mpr ⟨low_ne hi,g.left i z⟩⟩
  obtain ⟨a,C,ha,hit,price,sat⟩ := packing f.pos hn (arm_laminar g z _)
  exact ⟨z,C,hz,exp,
    fun t ht => saturated_small (f.pos t) hk hz stop ha (sat t ht),
    price.trans (sink_total f hr hk sub hz (exp z (endMem g c z)) stop ha),hit⟩

end TreeSearch

#print axioms TreeSearch.sinkDec
#print axioms TreeSearch.pair_to_arms
#print axioms TreeSearch.single_charge
#print axioms TreeSearch.sink_total
#print axioms TreeSearch.saturated_small
#print axioms TreeSearch.Gate
#print axioms TreeSearch.get_gate
