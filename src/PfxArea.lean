import TreeFlow
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical
namespace TreeFlow
variable {V : Type} {A B : Finset V} {q p a b : V → ℝ} {R r t u : ℝ}

/-- Strict thresholds include all members of a tie together. -/
def pref (A : Finset V) (q a : V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ A.filter (fun i => q i < t), a i

theorem pref_mono (ha : ∀ i ∈ A, 0 ≤ a i) (htu : t ≤ u) :
    pref A q a t ≤ pref A q a u :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_le htu⟩)
    (fun i hi _ => ha i (mem_filter.mp hi).1)

theorem pref_le_total (ha : ∀ i ∈ A, 0 ≤ a i) :
    pref A q a t ≤ ∑ i ∈ A, a i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => ha i hi)

theorem pref_restrict (A : Finset V) (q a : V → ℝ) (htu : t ≤ u) :
    pref (A.filter (fun i => q i < u)) q a t = pref A q a t := by
  unfold pref
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le htu⟩, h.2⟩⟩

theorem pref_total (hq : ∀ i ∈ A, t ≤ q i → a i = 0) :
    pref A q a t = ∑ i ∈ A, a i := by
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  exact hq i hi (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi, h⟩))

/-- The weak endpoint bound follows by testing midway between the endpoint
and the putative earlier intersection with the total mass. -/
theorem pref_endpoint (ha : ∀ i ∈ A, 0 ≤ a i) (hr : R < r)
    (hl : ∀ t, R < t → t < r → 5*(t-R) < pref A q a t) :
    5*(r-R) ≤ ∑ i ∈ A, a i := by
  by_contra! h
  let t := (r + (R + (∑ i ∈ A, a i)/5))/2
  have ht : R < t := by unfold t; linarith [sum_nonneg ha]
  have ht' : t < r := by unfold t; linarith
  have h' := (hl t ht ht').trans_le (pref_le_total ha)
  unfold t at h'
  linarith

/-- Remove the largest label and all its ties. The last rectangle alone
exceeds the increment of the quadratic by at least 5/2 times the square of
its width. No integral or limiting argument is needed. -/
theorem pref_rectangles (ha : ∀ i ∈ A, 0 ≤ a i) (hq : ∀ i ∈ A, q i < r)
    (hr : R < r) (hl : ∀ t, R < t → t < r → 5*(t-R) < pref A q a t) :
    5/2*(r-R)^2 < ∑ i ∈ A, a i * (r-q i) := by
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    have hend := pref_endpoint ha hr hl
    have hne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hend
      linarith
    obtain ⟨j, hj, hmax⟩ := exists_max_image A q hne
    let u := max R (q j)
    have hul : R ≤ u := le_max_left _ _
    have hur : u < r := max_lt hr (hq j hj)
    have hbase : 5/2*(u-R)^2 ≤ ∑ i ∈ A, a i * (u-q i) := by
      rcases hul.eq_or_lt with h | h
      · rw [← h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact sum_nonneg fun i hi =>
          mul_nonneg (ha i hi) (sub_nonneg.mpr
            ((hmax i hi).trans ((le_max_right R (q j)).trans h.ge)))
      · have hu : u = q j := max_eq_right (le_of_not_gt fun e => h.ne (max_eq_left e.le).symm)
        let D := A.filter (fun i => q i < u)
        have sub : D ⊆ A := filter_subset _ _
        have ss : D ⊂ A := ⟨sub, fun back =>
          (show q j < u from (mem_filter.mp (back hj)).2).ne hu.symm⟩
        have hd := ih D ss (r := u) (fun i hi => ha i (sub hi))
          (fun i hi => (mem_filter.mp hi).2) h
          (fun t ht htu => by
            rw [pref_restrict A q a htu.le]
            exact hl t ht (htu.trans hur))
        refine hd.le.trans (le_of_eq (sum_subset sub ?_))
        intro i hi hn
        have hle : u ≤ q i := le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩)
        rw [le_antisymm hle ((hmax i hi).trans hu.ge), sub_self, mul_zero]
    have heq : (∑ i ∈ A, a i * (r-q i)) =
        (∑ i ∈ A, a i * (u-q i)) + (∑ i ∈ A, a i) * (r-u) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [heq]
    have hw := sub_pos.mpr hur
    nlinarith only [hbase, mul_le_mul_of_nonneg_right hend hw.le, mul_pos hw hw]

theorem pref_area (ha : ∀ i ∈ A, 0 ≤ a i) (hq : ∀ i ∈ A, r ≤ q i → a i = 0)
    (hr : R < r) (hl : ∀ t, R < t → t < r → 5*(t-R) < pref A q a t) :
    (∑ i ∈ A, a i * q i) < r * (∑ i ∈ A, a i) - 5/2*(r-R)^2 := by
  let D := A.filter (fun i => q i < r)
  have hsub : D ⊆ A := filter_subset _ _
  have h : 5/2*(r-R)^2 < ∑ i ∈ D, a i * (r-q i) := by
    refine pref_rectangles (fun i hi => ha i (hsub hi)) (fun i hi => (mem_filter.mp hi).2)
      hr fun t ht ht' => ?_
    rw [pref_restrict A q a ht'.le]
    exact hl t ht ht'
  have heq : (∑ i ∈ D, a i * (r-q i)) = ∑ i ∈ A, a i * (r-q i) := by
    refine sum_subset hsub fun i hi hn => ?_
    rw [hq i hi (le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩)), zero_mul]
  rw [heq] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  linarith

theorem pref_area_pair (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ i ∈ B, 0 ≤ b i)
    (hq : ∀ i ∈ A, r ≤ q i → a i = 0) (hp : ∀ i ∈ B, r ≤ p i → b i = 0)
    (hr : R < r)
    (hl : ∀ t, R < t → t < r → 5*(t-R) < pref A q a t + pref B p b t) :
    (∑ i ∈ A, a i * q i) + (∑ i ∈ B, b i * p i) <
      r * ((∑ i ∈ A, a i) + ∑ i ∈ B, b i) - 5/2*(r-R)^2 := by
  have h := pref_area (A := A.disjSum B) (a := Sum.elim a b) (q := Sum.elim q p)
    (R := R) (r := r)
    (by rintro (i|i) hi; exact ha i (by simpa using hi); exact hb i (by simpa using hi))
    (by rintro (i|i) hi; exact hq i (by simpa using hi); exact hp i (by simpa using hi))
    hr (by
      intro t ht ht'
      simpa only [pref, sum_filter, sum_disjSum] using! hl t ht ht')
  simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr] using h

theorem pref_no_reverse {f g C : ℝ} (hR : 0 < R) (hr : r ≤ 7*R/3)
    (hf : 10*R/3 < f) (hg : 10*R/3 < g) (hfg : f*g ≤ C)
    (hC : C < r*(f+g)-5/2*(r-R)^2) : False := by
  have hsum : 0 ≤ f + g - 20*R/3 := by linarith
  have hwidth := sub_nonneg.mpr hr
  nlinarith only [hfg, hC, mul_nonneg hwidth hsum, sq_nonneg (7*R/3-r),
    mul_pos (sub_pos.mpr hf) (sub_pos.mpr hg), mul_nonneg hR.le hsum]

theorem pref_no_stop {s C : ℝ} (hr : r = 7*R/3) (hs : s = 20*R/3)
    (hl : s*(s-10*R/3) ≤ 2*C) (hu : C < r*s-5/2*(r-R)^2) : False := by
  rw [hs] at hl
  rw [hr, hs] at hu
  linarith

end TreeFlow

#print axioms TreeFlow.pref
#print axioms TreeFlow.pref_mono
#print axioms TreeFlow.pref_le_total
#print axioms TreeFlow.pref_restrict
#print axioms TreeFlow.pref_total
#print axioms TreeFlow.pref_endpoint
#print axioms TreeFlow.pref_rectangles
#print axioms TreeFlow.pref_area
#print axioms TreeFlow.pref_area_pair
#print axioms TreeFlow.pref_no_reverse
#print axioms TreeFlow.pref_no_stop
