import MixPriceCross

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


variable {tag : V → Finset V}

/-- Each occupied branch can be indexed by any one of its sources. -/
def mass (S : Finset V) (tag : V → Finset V) (a : V → ℝ) (l : V) : ℝ :=
  ∑ j ∈ S with tag l = tag j, a j

theorem split_mass (S : Finset V) (tag : V → Finset V) (a : V → ℝ) (l : V) :
    mass S tag a l + (∑ j ∈ other S tag l, a j) = ∑ j ∈ S, a j :=
  sum_filter_add_sum_filter_not S (fun j => tag l = tag j) a

theorem mass_nonneg (nn : ∀ i ∈ S, 0 ≤ a i) (tag : V → Finset V) (l : V) :
    0 ≤ mass S tag a l :=
  sum_nonneg fun j hj => nn j (mem_filter.mp hj).1

theorem mass_outside (nn : ∀ i ∈ S, 0 ≤ a i) (different : tag l ≠ tag i) :
    mass S tag a i ≤ ∑ j ∈ other S tag l, a j := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => nn j (mem_filter.mp hj).1)
  intro j hj
  obtain ⟨hin,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hin,fun h => different (h.trans he.symm)⟩

/-- Reduce just the largest branch to the smaller of its own mass and
the combined mass outside it. Every branch then fits under the reduced cap. -/
theorem balance {A : V → Finset V} (ha : Flow S a A w)
    (big : ∀ i ∈ S, mass S tag a i ≤ mass S tag a l)
    (fee : (∑ i ∈ other S tag l, a i) = D) :
    ∃ b, Flow S b A w ∧ (∑ i ∈ S, b i) = min (mass S tag a l) D + D ∧
      ∀ i ∈ S, mass S tag b i ≤ min (mass S tag a l) D := by
  have hd : 0 ≤ D := fee ▸ sum_nonneg (fun j hj => ha.1 j (mem_filter.mp hj).1)
  rcases le_or_gt (mass S tag a l) D with small|large
  · rw [min_eq_left small]
    exact ⟨a,ha,by rw [← fee,split_mass],big⟩
  rw [min_eq_right large.le]
  have hm := hd.trans_lt large
  let r := D / mass S tag a l
  have hr : 0 ≤ r := div_nonneg hd hm.le
  have hr1 : r ≤ 1 := (div_le_one hm).mpr large.le
  let b := fun i => if tag l = tag i then r * a i else a i
  have hb : Flow S b A w := by
    constructor
    · intro i hi
      unfold b
      split
      · exact mul_nonneg hr (ha.1 i hi)
      · exact ha.1 i hi
    intro e
    apply le_trans _ (ha.2 e)
    refine sum_le_sum fun i hi => ?_
    by_cases h : e ∈ A i
    · rw [ite_eq_left h,ite_eq_left h]
      unfold b
      split
      · exact mul_le_of_le_one_left (ha.1 i hi) hr1
      · exact le_rfl
    · rw [ite_eq_right h,ite_eq_right h]
  have heavy : mass S tag b l = D := by
    calc
      _ = r * mass S tag a l := by
        unfold mass
        rw [mul_sum]
        exact sum_congr rfl fun j hj => ite_eq_left (mem_filter.mp hj).2
      _ = D := div_mul_cancel₀ _ hm.ne'
  have off : (∑ i ∈ other S tag l, b i) = D :=
    (sum_congr rfl fun j hj => show b j = a j from ite_eq_right (mem_filter.mp hj).2).trans fee
  refine ⟨b,hb,by rw [← split_mass S tag b l,heavy,off],?_⟩
  intro i hi
  by_cases h : tag l = tag i
  · rw [← heavy]
    unfold mass
    rw [h]
  exact (mass_outside hb.1 h).trans off.le

/-- Scale down uniformly until the surviving mass outside each branch
is at least the chosen replacement price. -/
theorem normalized {A : V → Finset V} (ha : Flow S a A w)
    (big : ∀ i ∈ S, mass S tag a i ≤ mass S tag a l)
    (fee : (∑ i ∈ other S tag l, a i) = D) (hp : 0 < P) (small : P ≤ D) :
    ∃ b U, Flow S b A w ∧ (∑ i ∈ S, b i) = U + P ∧
      0 ≤ U ∧ U ≤ P ∧ (∀ i ∈ S, mass S tag b i ≤ U) := by
  obtain ⟨a',ha',eq,caps⟩ := balance ha big fee
  have hd := hp.trans_le small
  let r := P / D
  have hr : 0 ≤ r := div_nonneg hp.le hd.le
  have he : r * D = P := div_mul_cancel₀ _ hd.ne'
  refine ⟨fun i => r * a' i, r * min (mass S tag a l) D,
    shrink_flow ha' hr ((div_le_one hd).mpr small),?_,?_,?_,?_⟩
  · rw [← mul_sum,eq,mul_add,he]
  · exact mul_nonneg hr (le_min (mass_nonneg ha.1 _ _) hd.le)
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hr).trans he.le
  intro i hi
  unfold mass
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (caps i hi) hr

/-- A non-target may carry no row of its own. The proof uses only the
budget of each source and the maximum arm packing supplied on its branch. -/
theorem without_row (f : Rows g w x I) (cv : Conv g K) (inc : I ⊆ K)
    (hz : z ∈ K) (out : z ∉ I) (ha : Flow I a (arm g z) w)
    (big : ∀ i ∈ I, mass I (side g K z) a i ≤ mass I (side g K z) a l)
    (cap : ∀ i ∈ I, cost w (x i) K ≤ D) (hd : 0 ≤ D) :
    min (w z) (∑ j ∈ other I (side g K z) l, a j) ≤ 2*D := by
  let p := min (w z) (∑ j ∈ other I (side g K z) l, a j)
  by_cases hp : 0 < p
  · obtain ⟨b,U,hb,eq,hu,hu',caps⟩ := normalized ha big rfl hp (min_le_right _ _)
    have sk : I ⊆ K.erase z := fun i hi =>
      mem_erase.mpr ⟨fun e => out (e ▸ hi), inc hi⟩
    have hs : 0 < ∑ i ∈ I, b i := eq.symm ▸ add_pos_of_nonneg_of_pos hu hp
    have le : (∑ i ∈ I, b i) ≤ 2*w z := by
      have wp : p ≤ w z := min_le_left _ _
      linarith only [eq,hu',wp]
    have low := cross_bound f cv (Subset.refl K) hz (Subset.refl I) sk hb le caps
    have high : (∑ i ∈ I, b i * outer g w x K K z i) ≤ (∑ i ∈ I, b i) * D := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        ((f.mono i sdiff_subset).trans (cap i hi)) (hb.1 i hi)
    have hsub : (∑ i ∈ I, b i) - U = p := by rw [eq]; ring
    rw [hsub] at low
    apply le_of_mul_le_mul_left _ hs
    change _ * p ≤ _
    linarith only [low,high]
  · exact le_trans (le_of_not_gt hp) (by positivity)

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.mass
#print axioms TreeSearch.MixedPrice.split_mass
#print axioms TreeSearch.MixedPrice.mass_nonneg
#print axioms TreeSearch.MixedPrice.mass_outside
#print axioms TreeSearch.MixedPrice.balance
#print axioms TreeSearch.MixedPrice.normalized
#print axioms TreeSearch.MixedPrice.without_row
