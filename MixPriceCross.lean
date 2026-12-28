import TwelveCharge

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.MixedPrice
open TreeSearch.P12
attribute [local instance] TreeSearch.P12.capDec
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {I K H F S C : Finset V} {z i j l : V} {a : V → ℝ} {D P U : ℝ}


/-- In the ordered-pair argument the source set need not be a region.
Only rows belonging to these sources are used. -/
theorem cross_charge_exact (f : Rows g w x I) (cv : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (hs : S ⊆ I) (sk : S ⊆ K.erase z)
    (ha : Flow S a (arm g z) w) :
    (∑ i ∈ S, a i * ∑ j ∈ other S (side g K z) i, a j) ≤
      2 * (∑ i ∈ S, a i * (outer g w x H K z i - w z * x i z +
        ((∑ j ∈ other S (side g K z) i, a j)/2)*x i z)) := by
  let tag := side g K z
  let t := share x (arm g z) (fun i => x i z)
  let q := fun i => outer g w x H K z i - w z * x i z +
    ((∑ j ∈ other S tag i, a j)/2)*x i z
  have row : ∀ i ∈ S, (∑ j ∈ other S tag i, a j * t i j) ≤ q i := by
    intro i _
    let B := other S tag i
    have sa : B ⊆ S := filter_subset _ _
    have hb : Flow B a (arm g z) w := reduced ha sa (fun _ _ => Subset.rfl)
    have inc : ∀ j ∈ B, arm g z j ⊆ (H \ side g K z i).erase z := by
      intro j hj
      exact arm_cross cv sub (mem_erase.mp (sk (sa hj))).2 hz (mem_filter.mp hj).2
    have payB := pay (p := x i) hb inc (fun u _ => f.nn i u)
    have hmem : z ∈ H \ side g K z i := mem_sdiff.mpr ⟨sub hz,side_miss _ _ _ _⟩
    have he : outer g w x H K z i =
        cost w (x i) ((H \ side g K z i).erase z) + w z * x i z :=
      (sum_erase_add _ _ hmem).symm
    simp only [q,t,share,mul_add,sum_add_distrib]
    rw [← sum_mul, he]
    unfold B at payB
    linarith only [payB]
  have upper : (∑ i ∈ S, ∑ j ∈ S, pair tag a t i j) ≤
      ∑ i ∈ S, a i * q i := by
    refine sum_le_sum fun i hi => ?_
    rw [pair_row]
    exact mul_le_mul_of_nonneg_left (row i hi) (ha.1 i hi)
  have compare : ∀ i ∈ S, ∀ j ∈ S,
      pair tag a (fun _ _ => 1) i j ≤ pair tag a t i j + pair tag a t j i := by
    intro i hi j hj
    by_cases h : tag i = tag j
    · simp [pair,h]
    have cov : 1 ≤ t i j + t j i := from_min (pair_arms f (hs hi) (hs hj) h)
    simp only [pair, ite_eq_left h, ite_eq_left (Ne.symm h)]
    nlinarith only [mul_le_mul_of_nonneg_left cov (mul_nonneg (ha.1 i hi) (ha.1 j hj))]
  have h := sum_le_sum (fun i hi => sum_le_sum (compare i hi))
  simp only [sum_add_distrib] at h
  have same : (∑ i ∈ S, ∑ j ∈ S, pair tag a (fun _ _ => 1) i j) =
      ∑ i ∈ S, a i * ∑ j ∈ other S tag i, a j := by
    simp only [pair_row,mul_one]
  rw [same] at h
  have upper' := upper
  rw [sum_comm] at upper'
  exact h.trans (by rw [two_mul]; exact add_le_add upper upper')

theorem cross_charge (f : Rows g w x I) (cv : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (hs : S ⊆ I) (sk : S ⊆ K.erase z)
    (ha : Flow S a (arm g z) w) (total : (∑ i ∈ S, a i) ≤ 2*w z) :
    (∑ i ∈ S, a i * ∑ j ∈ other S (side g K z) i, a j) ≤
      2 * (∑ i ∈ S, a i * outer g w x H K z i) := by
  apply le_trans (cross_charge_exact f cv sub hz hs sk ha)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha.1 i hi)
  have bound : (∑ j ∈ other S (side g K z) i, a j) ≤ 2*w z :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ => ha.1 j hj)).trans total
  nlinarith only [mul_le_mul_of_nonneg_right bound (f.nn i z)]

/-- A uniform bound on each branch gives a product lower bound,
for arbitrary candidate sets and arbitrary price scales. -/
theorem cross_bound (f : Rows g w x I) (cv : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (hs : S ⊆ I) (sk : S ⊆ K.erase z)
    (ha : Flow S a (arm g z) w) (total : (∑ i ∈ S, a i) ≤ 2*w z)
    (hcap : ∀ i ∈ S, (∑ j ∈ S with side g K z i = side g K z j, a j) ≤ U) :
    (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) - U) ≤
      2 * (∑ i ∈ S, a i * outer g w x H K z i) := by
  apply le_trans _ (cross_charge f cv sub hz hs sk ha total)
  rw [sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha.1 i hi)
  have he := sum_filter_add_sum_filter_not S (fun j => side g K z i = side g K z j) a
  unfold other
  change (∑ j ∈ S, a j) - U ≤ ∑ j ∈ S with ¬side g K z i = side g K z j, a j
  linarith only [hcap i hi,he]

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.cross_charge_exact
#print axioms TreeSearch.MixedPrice.cross_charge
#print axioms TreeSearch.MixedPrice.cross_bound
