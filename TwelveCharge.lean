import TwelvePacking

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
local instance capDec {T : Type} : DecidableEq (Finset T) := fun _ _ => Classical.propDecidable _
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {P Q F G : V → Finset V}

theorem bill_outer (ha : Flow A a P w) (hb : Flow B b Q w)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (hx : ∀ i ∈ A, ∀ e, 0 ≤ x i e) :
    (∑ i ∈ A, ∑ j ∈ B, a i * b j * (∑ e ∈ Q j, x i e)) ≤
      (∑ i ∈ A, a i * cost w (x i) (F i)) := by
  apply sum_le_sum
  intro i hi
  simp only [mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (pay hb (hs i hi) (fun e _ => hx i hi e)) (ha.1 i hi)

/-- Charge each packing to the rows of the other family, using the two path segments separately. -/
theorem cross_bills (ha : Flow A a P w) (hb : Flow B b Q w)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (ht : ∀ j ∈ B, ∀ i ∈ A, P i ⊆ G j)
    (hx : ∀ i, ∀ e, 0 ≤ x i e)
    (hp : ∀ i ∈ A, ∀ j ∈ B, 1 ≤ (∑ e ∈ Q j, x i e) + ∑ e ∈ P i, x j e) :
    (∑ i ∈ A, a i) * (∑ j ∈ B, b j) ≤
      (∑ i ∈ A, a i * cost w (x i) (F i)) + ∑ j ∈ B, b j * cost w (x j) (G j) := by
  have h : ∀ i ∈ A, ∀ j ∈ B, a i * b j ≤
      a i * b j * (∑ e ∈ Q j, x i e) + b j * a i * (∑ e ∈ P i, x j e) := by
    intro i hi j hj
    have h := mul_le_mul_of_nonneg_left (hp i hi j hj)
      (mul_nonneg (ha.1 i hi) (hb.1 j hj))
    rw [mul_one,mul_add] at h
    simpa only [mul_comm (b j) (a i)] using h
  have htot := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at htot
  have ha₁ := bill_outer ha hb hs (fun i _ => hx i)
  have hb₁ := bill_outer hb ha ht (fun i _ => hx i)
  rw [sum_comm] at hb₁
  linarith

theorem pair_arms (f : Rows g w x H) (hi : i ∈ H) (hj : j ∈ H)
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


variable {tag : V → Finset V}
theorem pairs_lower {t : V → V → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    (hcap : ∀ i ∈ S, (∑ j ∈ S with tag i = tag j, a j) ≤ 10*R/3)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j → 1 ≤ t i j + t j i)
    (hrow : ∀ i ∈ S, (∑ j ∈ other S tag i, a j * t i j) ≤ q i) :
    (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) - 10*R/3) ≤
      2 * (∑ i ∈ S, a i * q i) := by
  have hl : (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) - 10*R/3) ≤
      ∑ i ∈ S, ∑ j ∈ S, pair tag a (fun _ _ => 1) i j := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [pair_row]
    simp only [mul_one]
    apply mul_le_mul_of_nonneg_left _ (ha i hi)
    have h := sum_filter_add_sum_filter_not S (fun j => tag i = tag j) a
    unfold other
    change (∑ i ∈ S, a i) - 10*R/3 ≤ ∑ j ∈ S with ¬tag i = tag j, a j
    linarith [hcap i hi]
  have hu : (∑ i ∈ S, ∑ j ∈ S, pair tag a t i j) ≤
      (∑ i ∈ S, a i * q i) := by
    apply sum_le_sum
    intro i hi
    rw [pair_row]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (ha i hi)
  have hm : ∀ i ∈ S, ∀ j ∈ S,
      pair tag a (fun _ _ => 1) i j ≤ pair tag a t i j + pair tag a t j i := by
    intro i hi j hj
    by_cases h : tag i = tag j
    · simp [pair,h]
    simp only [pair, ite_eq_left h, ite_eq_left (Ne.symm h)]
    have hp := mul_le_mul_of_nonneg_left (hpair i hi j hj h) (mul_nonneg (ha i hi) (ha j hj))
    nlinarith only [hp]
  have h := sum_le_sum (fun i hi => sum_le_sum (hm i hi))
  simp only [sum_add_distrib] at h
  have hu' := hu
  rw [sum_comm] at hu'
  linarith

theorem sink_lower (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H) (hz : z ∈ K)
    (exp : 10*R/3 < w z) (ha : Flow (K.erase z) a (arm g z) w)
    (total : (∑ i ∈ K.erase z, a i) = 20*R/3)
    (hcap : ∀ i ∈ K.erase z,
      (∑ j ∈ K.erase z with side g K z i = side g K z j, a j) ≤ 10*R/3) :
    (∑ i ∈ K.erase z, a i) * ((∑ i ∈ K.erase z, a i) - 10*R/3) ≤
      2 * (∑ i ∈ K.erase z, a i * outer g w x H K z i) := by
  apply pairs_lower (t := share x (arm g z) (fun i => x i z)) ha.1 hcap
  · intro i hi j hj ne
    exact from_min (pair_arms f (sub (mem_erase.mp hi).2) (sub (mem_erase.mp hj).2) ne)
  intro i _
  let B := other (K.erase z) (side g K z) i
  have sa : B ⊆ K.erase z := filter_subset _ _
  have hb : Flow B a (arm g z) w := reduced ha sa (fun _ _ => Subset.rfl)
  have inc : ∀ j ∈ B, arm g z j ⊆ (H \ side g K z i).erase z := by
    intro j hj
    exact arm_cross cv sub (mem_erase.mp (sa hj)).2 hz (mem_filter.mp hj).2
  have payB := pay (p := x i) hb inc (fun t _ => f.nn i t)
  have le : (∑ j ∈ B, a j) ≤ 2*w z := by
    have h := sum_le_sum_of_subset_of_nonneg sa (f := a) (fun j hj _ => ha.1 j hj)
    linarith
  have hmem : z ∈ H \ side g K z i := mem_sdiff.mpr ⟨sub hz,side_miss _ _ _ _⟩
  have he : outer g w x H K z i =
      cost w (x i) ((H \ side g K z i).erase z) + w z * x i z :=
    (sum_erase_add _ _ hmem).symm
  simp only [share,mul_add,sum_add_distrib]
  rw [← sum_mul, he]
  exact add_le_add payB (by nlinarith only [mul_le_mul_of_nonneg_right le (f.nn i z)])

end TreeSearch.P12

#print axioms TreeSearch.P12.capDec
#print axioms TreeSearch.P12.bill_outer
#print axioms TreeSearch.P12.cross_bills
#print axioms TreeSearch.P12.pair_arms
#print axioms TreeSearch.P12.pairs_lower
#print axioms TreeSearch.P12.sink_lower
