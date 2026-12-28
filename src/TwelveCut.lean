import TwelveWalk

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

attribute [local instance] TreeSearch.P12.capDec

theorem keep_limit (cv : Conv g K) (hz : z ∈ K) (fund : 7*R/3 ≤ cost w (x z) H)
    (s : PStage g w K z (outer g w x H K z) R r a b)
    (stop : ∀ y, ¬direction g w x H K R z y) (i : V) (hi : i ∈ K.erase z) :
    (∑ j ∈ K.erase z with side g K z i = side g K z j, b j) ≤ 10*R/3 := by
  obtain ⟨hne,hin⟩ := mem_erase.mp hi
  obtain ⟨y,hy,e,hm⟩ := first_on_arm cv hz hin hne
  have le : (∑ j ∈ fan g K z y, b j) ≤ 10*R/3 :=
    le_of_not_gt fun h => stop y ⟨hy,e,fund,r,a,b,s,h⟩
  apply le_trans _ le
  apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => s.tr.nn j (fan_sub hj))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
    along_side hin hne e hm (mem_filter.mp hj).2⟩

theorem step_cover (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (hz : z ∈ K) (exp : 10*R/3 < w z)
    (fund : 7*R/3 ≤ cost w (x z) H) (hi : score g w x H K z ≤ R)
    (stop : ∀ y, ¬direction g w x H K R z y) :
    ∃ (r : ℝ) (C : Finset V), R < r ∧ r ≤ 7*R/3 ∧
      (∃ a b, PStage g w K z (outer g w x H K z) R r a b ∧
        (∀ i ∈ K.erase z, outer g w x H K z i < r → b i = a i) ∧
        ∀ t ∈ C, w t ≤ load ((K.erase z).filter fun i => outer g w x H K z i < r)
          a (arm g z) t) ∧
      C.Nonempty ∧
      (∀ t ∈ C, t ∈ K ∧ w t ≤ 10*R/3) ∧
      (∑ t ∈ C, w t) ≤ 5*(r-R) ∧
      ∀ i ∈ K.erase z, outer g w x H K z i < r → ∃ t ∈ C, t ∈ arm g z i := by
  obtain ⟨r,a,b,s⟩ := stage_exists f hr exp fund hi
  have cap := keep_limit cv hz fund s stop
  rcases s.tr.outcome with good|bad
  case inr =>
    exact (pref_no_stop bad.1 bad.2 (sink_lower f cv sub hz exp s.kept bad.2 cap)
      (pref_area s.tr.nn s.tr.zero s.tr.lo s.tr.lower)).elim
  let S := (K.erase z).filter fun i => outer g w x H K z i < r
  have hs : S ⊆ K.erase z := filter_subset _ _
  obtain ⟨C,hit,fee,sat⟩ := cut_of_tight (s.sat r)
  have val : (∑ i ∈ S, a i) = ∑ i ∈ K.erase z, b i := s.tr.full_prefix good
  have ne : C.Nonempty := by
    have pos := s.tr.positive
    rw [← val] at pos
    obtain ⟨i,hi⟩ := nonempty_of_ne_empty (s := S) (by
      intro h
      rw [h,sum_empty] at pos
      exact lt_irrefl _ pos)
    obtain ⟨t,ht,_⟩ := hit i hi
    exact ⟨t,ht⟩
  refine ⟨r,C,s.tr.lo,s.tr.hi,⟨a,b,s,good,sat⟩,ne,?_,fee.trans (val.trans s.tr.total).le,
    fun i hi h => hit i (mem_filter.mpr ⟨hi,h⟩)⟩
  intro t ht
  have sat' : w t ≤ load (K.erase z) b (arm g z) t := by
    apply (sat t ht).trans
    apply le_trans (b := load S b (arm g z) t)
    · refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [good i (hs hi) (mem_filter.mp hi).2]
    · exact sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => by
        split <;> first | exact s.tr.nn j hj | exact le_rfl)
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ K.erase z, t ∈ arm g z i := by
    by_contra! h
    have h0 : load (K.erase z) b (arm g z) t = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (h i hi)
    exact (f.pos t).not_ge (sat'.trans h0.le)
  refine ⟨arm_sub cv (mem_erase.mp hi).2 hz hit, sat'.trans (le_trans ?_ (cap i hi))⟩
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  by_cases hm : t ∈ arm g z j
  · rw [ite_eq_left hm,ite_eq_left (common_arm (K := K) hit hm)]
  rw [ite_eq_right hm]
  split <;> first | exact s.tr.nn j hj | exact le_rfl

/-- The row of an expensive optional target buys a cut of all its arms. -/
theorem isolate (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) (hz : z ∈ K) (exp : cost w (x z) H < w z) :
    ∃ C : Finset V, C.Nonempty ∧ C ⊆ K ∧ (∑ t ∈ C, w t) ≤ cost w (x z) H ∧
      ∀ i ∈ K.erase z, ∃ t ∈ C, t ∈ arm g z i := by
  let S := K.erase z
  have arms (i : V) (hi : i ∈ S) : (arm g z i).Nonempty :=
    ⟨i,mem_erase.mpr ⟨(mem_erase.mp hi).1,g.left _ _⟩⟩
  obtain ⟨a,C,ha,hit,fee,sat⟩ := packing f.pos arms (arm_laminar g z _)
  obtain ⟨i,hi,ne⟩ := exists_mem_ne many z
  obtain ⟨t,ht,_⟩ := hit i (mem_erase.mpr ⟨ne,hi⟩)
  refine ⟨C,⟨t,ht⟩,?_,fee.trans ?_,hit⟩
  · intro u hu
    by_contra hm
    have zero : load S a (arm g z) u = 0 :=
      sum_eq_zero fun j hj => ite_eq_right
        (fun h => hm (arm_sub cv (mem_erase.mp hj).2 hz h))
    exact (f.pos u).not_ge ((sat u hu).trans zero.le)
  have he : cost w (x z) (H.erase z) + w z * x z z = cost w (x z) H :=
    sum_erase_add _ _ (sub hz)
  have hl : w z * x z z ≤ cost w (x z) H :=
    single_le_sum (f := fun t => w t * x z t)
      (fun t _ => mul_nonneg (f.pos t).le (f.nn z t)) (sub hz)
  have hy : 0 < 1 - x z z := by
    by_contra! ht
    nlinarith only [ht, hl, exp, f.pos z]
  have hh : ∀ j ∈ S, arm g z j ⊆ H.erase z := by
    intro j hj v hv
    exact mem_erase.mpr ⟨(mem_erase.mp hv).1,sub (arm_sub cv (mem_erase.mp hj).2 hz hv)⟩
  have hh' : (∑ j ∈ S, a j) * (1-x z z) ≤ cost w (x z) (H.erase z) := by
    rw [sum_mul]
    apply le_trans _ (pay ha hh (fun u _ => f.nn z u))
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (ha.1 j hj)
    have h := (f.sep j (sub (mem_erase.mp hj).2) z (sub hz) (mem_erase.mp hj).1).trans
      (sum_le_sum (fun t _ => min_le_right (x j t) (x z t)))
    rw [← sum_erase_add _ _ (endMem g j z)] at h
    exact sub_le_iff_le_add.mpr h
  apply le_of_mul_le_mul_right _ hy
  exact hh'.trans (by nlinarith only [he,mul_le_mul_of_nonneg_right exp.le (f.nn z z)])

end TreeSearch.P12

#print axioms TreeSearch.P12.keep_limit
#print axioms TreeSearch.P12.step_cover
#print axioms TreeSearch.P12.isolate
