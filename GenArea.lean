import GenParam

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
variable {V : Type} {A B : Finset V} {q p a b : V → ℝ} {R r : ℝ}

/-- Multiplying every mass by a positive scalar commutes with each
strict prefix, with no assumption on tie breaking. -/
theorem pref_scale (A : Finset V) (q a : V → ℝ) (t k : ℝ) :
    pref A q (fun i => k * a i) t = k * pref A q a t := by
  unfold pref
  rw [mul_sum]

variable (P : Param)

theorem Param.scale_pos : 0 < 5 / P.b := div_pos (by norm_num) P.bpos

theorem Param.scale_slope (y : ℝ) : 5 / P.b * (P.b * y) = 5 * y := by
  rw [← mul_assoc, div_mul_cancel₀ _ P.bpos.ne']

/-- Rescale the flow, not the labels, to apply the finite rectangle
argument to an arbitrary positive slope. -/
theorem pref_area (ha : ∀ i ∈ A, 0 ≤ a i) (hq : ∀ i ∈ A, r ≤ q i → a i = 0)
    (hr : R < r) (hl : ∀ t, R < t → t < r → P.b*(t-R) < pref A q a t) :
    (∑ i ∈ A, a i * q i) < r * (∑ i ∈ A, a i) - P.b/2*(r-R)^2 := by
  have h := TreeFlow.pref_area (a := fun i => 5 / P.b * a i) (q := q)
    (A := A) (fun i hi => mul_nonneg P.scale_pos.le (ha i hi))
    (fun i hi e => by rw [hq i hi e, mul_zero]) hr (fun t ht htr => by
      rw [pref_scale, ← P.scale_slope]
      exact mul_lt_mul_of_pos_left (hl t ht htr) P.scale_pos)
  simp only [mul_assoc, ← mul_sum] at h
  have eq : 5/2*(r-R)^2 = (5 / P.b) * (P.b/2*(r-R)^2) := by
    nlinarith only [P.scale_slope ((r-R)^2)]
  apply lt_of_mul_lt_mul_left _ P.scale_pos.le
  rw [mul_sub, ← eq, mul_left_comm (5/P.b) r]
  exact h

theorem pref_area_pair (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ i ∈ B, 0 ≤ b i)
    (hq : ∀ i ∈ A, r ≤ q i → a i = 0) (hp : ∀ i ∈ B, r ≤ p i → b i = 0)
    (hr : R < r)
    (hl : ∀ t, R < t → t < r → P.b*(t-R) < pref A q a t + pref B p b t) :
    (∑ i ∈ A, a i * q i) + (∑ i ∈ B, b i * p i) <
      r * ((∑ i ∈ A, a i) + ∑ i ∈ B, b i) - P.b/2*(r-R)^2 := by
  have h := pref_area P (A := A.disjSum B) (a := Sum.elim a b) (q := Sum.elim q p)
    (R := R) (r := r)
    (by rintro (i|i) hi; exact ha i (by simpa using hi); exact hb i (by simpa using hi))
    (by rintro (i|i) hi; exact hq i (by simpa using hi); exact hp i (by simpa using hi))
    hr (by
      intro t ht ht'
      simpa only [pref, sum_filter, sum_disjSum] using! hl t ht ht')
  simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr] using h

/-- Completing the square at the endpoint gives the common estimate
for a reversal and a failed stop. -/
theorem Param.area_identity (R r : ℝ) :
    r * (2 * P.p * R) - P.b / 2 * (r - R)^2 =
      (P.p * R)^2 - P.b / 2 * (P.T * R - r)^2 := by
  have h := P.max_mass R
  have hp := congrArg (fun t => t * (P.p * R^2)) P.hp
  nlinarith only [hp, congrArg (fun t => t * ((P.T*R + R)/2 - r)) h]

theorem pref_no_reverse {f g C : ℝ} (hR : 0 < R) (hr : r ≤ P.T*R)
    (hf : P.p*R < f) (hg : P.p*R < g) (hfg : f*g ≤ C)
    (hC : C < r*(f+g)-P.b/2*(r-R)^2) : False := by
  have hs : 0 ≤ f + g - 2*P.p*R := by linarith
  have hp : r ≤ P.p * R := hr.trans (mul_le_mul_of_nonneg_right (by linarith [P.hp]) hR.le)
  nlinarith only [hfg, hC, P.area_identity R r,
    mul_nonneg (sub_nonneg.mpr hp) hs,
    mul_nonneg (half_pos P.bpos).le (sq_nonneg (P.T * R - r)),
    mul_pos (sub_pos.mpr hf) (sub_pos.mpr hg)]

theorem pref_no_stop {s C : ℝ} (hr : r = P.T*R) (hs : s = 2*P.p*R)
    (hl : s*(s-P.p*R) ≤ 2*C) (hu : C < r*s-P.b/2*(r-R)^2) : False := by
  rw [hs] at hl
  rw [hs, P.area_identity, hr, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] at hu
  nlinarith only [hl,hu]

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.pref_scale
#print axioms TreeSearch.Parametric.Param.scale_pos
#print axioms TreeSearch.Parametric.Param.scale_slope
#print axioms TreeSearch.Parametric.pref_area
#print axioms TreeSearch.Parametric.pref_area_pair
#print axioms TreeSearch.Parametric.Param.area_identity
#print axioms TreeSearch.Parametric.pref_no_reverse
#print axioms TreeSearch.Parametric.pref_no_stop
