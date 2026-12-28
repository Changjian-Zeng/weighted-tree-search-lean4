import GenWalk
import MixPriceCross

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
open TreeSearch.P12 (Rows outer fan rest fan_sub rest_sub fan_split split_pref
  extend_arm fan_mem Tight cut_of_tight best_branch ordered cross_bills)
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H I A B C S F : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {P : Param}

attribute [local instance] TreeSearch.P12.capDec

theorem keep_limit (cv : Conv g K) (hz : z ∈ K) (fund : z ∈ I → P.T*R ≤ cost w (x z) H)
    (s : PStage P g w (K ∩ I) z (outer g w x H K z) R r a b)
    (stop : ∀ y, ¬direction P g w x H K I R z y) (i : V) (hi : i ∈ (K ∩ I).erase z) :
    (∑ j ∈ (K ∩ I).erase z with side g K z i = side g K z j, b j) ≤ P.p*R := by
  obtain ⟨hne,hin⟩ := mem_erase.mp hi
  obtain ⟨y,hy,e,hm⟩ := first_on_arm cv hz (mem_inter.mp hin).1 hne
  have le : (∑ j ∈ fan g (K ∩ I) z y, b j) ≤ P.p*R :=
    le_of_not_gt fun h => stop y ⟨hy,e,fund,r,a,b,s,h⟩
  apply le_trans _ le
  apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => s.tr.nn j (fan_sub hj))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
    along_side (mem_inter.mp hin).1 hne e hm (mem_filter.mp hj).2⟩

theorem step_cover (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (hz : z ∈ K) (exp : P.p*R < w z)
    (fund : z ∈ I → P.T*R ≤ cost w (x z) H) (hi : score g w x H K I z ≤ R)
    (stop : ∀ y, ¬direction P g w x H K I R z y) :
    ∃ (r : ℝ) (C : Finset V), R < r ∧ r ≤ P.T*R ∧
      (∃ a b, PStage P g w (K ∩ I) z (outer g w x H K z) R r a b ∧
        (∀ i ∈ (K ∩ I).erase z, outer g w x H K z i < r → b i = a i) ∧
        ∀ t ∈ C, w t ≤ load (((K ∩ I).erase z).filter fun i => outer g w x H K z i < r)
          a (arm g z) t) ∧
      C.Nonempty ∧
      (∀ t ∈ C, t ∈ K ∧ w t ≤ P.p*R) ∧
      (∑ t ∈ C, w t) ≤ P.b*(r-R) ∧
      ∀ i ∈ (K ∩ I).erase z, outer g w x H K z i < r → ∃ t ∈ C, t ∈ arm g z i := by
  obtain ⟨r,a,b,s⟩ := stage_exists f hr exp fund hi
  have cap := keep_limit cv hz fund s stop
  rcases s.tr.outcome with good|bad
  case inr =>
    exact (pref_no_stop P bad.1 bad.2
      (MixedPrice.cross_bound f cv sub hz (erase_subset _ _)
        (fun _ ht => mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_inter.mp (mem_erase.mp ht).2).1⟩)
        s.kept (by linarith only [exp,bad.2]) cap)
      (pref_area P s.tr.nn s.tr.zero s.tr.lo s.tr.lower)).elim
  let S := ((K ∩ I).erase z).filter fun i => outer g w x H K z i < r
  have hs : S ⊆ (K ∩ I).erase z := filter_subset _ _
  obtain ⟨C,hit,fee,sat⟩ := cut_of_tight (s.sat r)
  have val : (∑ i ∈ S, a i) = ∑ i ∈ (K ∩ I).erase z, b i := s.tr.full_prefix good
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
  have sat' : w t ≤ load ((K ∩ I).erase z) b (arm g z) t := by
    apply (sat t ht).trans
    apply le_trans (b := load S b (arm g z) t)
    · refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [good i (hs hi) (mem_filter.mp hi).2]
    · exact sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => by
        split <;> first | exact s.tr.nn j hj | exact le_rfl)
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ (K ∩ I).erase z, t ∈ arm g z i := by
    by_contra! h
    have h0 : load ((K ∩ I).erase z) b (arm g z) t = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (h i hi)
    exact (f.pos t).not_ge (sat'.trans h0.le)
  refine ⟨arm_sub cv (mem_inter.mp (mem_erase.mp hi).2).1 hz hit, sat'.trans (le_trans ?_ (cap i hi))⟩
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  by_cases hm : t ∈ arm g z j
  · rw [ite_eq_left hm,ite_eq_left (common_arm (K := K) hit hm)]
  rw [ite_eq_right hm]
  split <;> first | exact s.tr.nn j hj | exact le_rfl

/-- The row of an expensive optional target buys a cut of all its arms. -/
theorem isolate (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) (hz : z ∈ K) (hzi : z ∈ I) (exp : cost w (x z) H < w z) :
    ∃ C : Finset V, C.Nonempty ∧ C ⊆ K ∧ (∑ t ∈ C, w t) ≤ cost w (x z) H ∧
      ∀ i ∈ (K ∩ I).erase z, ∃ t ∈ C, t ∈ arm g z i := by
  let S := (K ∩ I).erase z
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
        (fun h => hm (arm_sub cv (mem_inter.mp (mem_erase.mp hj).2).1 hz h))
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
    exact mem_erase.mpr ⟨(mem_erase.mp hv).1,sub (arm_sub cv (mem_inter.mp (mem_erase.mp hj).2).1 hz hv)⟩
  have hh' : (∑ j ∈ S, a j) * (1-x z z) ≤ cost w (x z) (H.erase z) := by
    rw [sum_mul]
    apply le_trans _ (pay ha hh (fun u _ => f.nn z u))
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (ha.1 j hj)
    have h := (f.sep j (mem_erase.mp hj).2 z (mem_inter.mpr ⟨hz,hzi⟩) (mem_erase.mp hj).1).trans
      (sum_le_sum (fun t _ => min_le_right (x j t) (x z t)))
    rw [← sum_erase_add _ _ (endMem g j z)] at h
    exact sub_le_iff_le_add.mpr h
  apply le_of_mul_le_mul_right _ hy
  exact hh'.trans (by nlinarith only [he,mul_le_mul_of_nonneg_right exp.le (f.nn z z)])

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.keep_limit
#print axioms TreeSearch.Parametric.step_cover
#print axioms TreeSearch.Parametric.isolate
