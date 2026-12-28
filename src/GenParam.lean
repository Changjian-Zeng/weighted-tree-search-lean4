import PfxTrial
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TreeSearch.Parametric

/-- Parameters of the rounding proof. The two identities connect the
branch threshold and the slope of the retained prefix to its endpoint. -/
structure Param where
  T : ℝ
  p : ℝ
  b : ℝ
  hT : 1 < T
  hp : p = T + 1
  hb : b * (T - 1) = 2 * p
  bpos : 0 < b

namespace Param

def ofReal (T : ℝ) (hT : 1 < T) : Param where
  T := T
  p := T + 1
  b := 2 * (T + 1) / (T - 1)
  hT := hT
  hp := rfl
  hb := div_mul_cancel₀ _ (sub_pos.mpr hT).ne'
  bpos := div_pos (by linarith) (sub_pos.mpr hT)

/-- The exact rational parameters for the integral grid. -/
def rational : Param where
  T := 7/3
  p := 10/3
  b := 5
  hT := by norm_num
  hp := by norm_num
  hb := by norm_num
  bpos := by norm_num

/-- The real minimizer is used for an existence result only. -/
def optimal : Param :=
  ofReal (1 + Real.sqrt 2) (lt_add_of_pos_right _ (Real.sqrt_pos_of_pos (by norm_num)))

variable (P : Param)

def factor : ℝ := P.b * P.T

theorem ppos : 0 < P.p := by linarith [P.hp, P.hT]

theorem max_mass (R : ℝ) : P.b * (P.T * R - R) = 2 * P.p * R := by
  rw [← P.hb]
  ring

theorem mass_le {r R : ℝ} (h : r ≤ P.T * R) : P.b * (r - R) ≤ 2 * P.p * R :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_right h R) P.bpos.le).trans_eq (P.max_mass R)

theorem factor_eq : P.factor = P.b + 2 * P.p := by
  unfold factor
  linarith only [P.hb]

theorem factor_formula : P.factor = 2 * P.T * (P.T + 1) / (P.T - 1) := by
  rw [eq_div_iff (sub_pos.mpr P.hT).ne', ← P.hp]
  unfold factor
  rw [mul_right_comm, P.hb]
  ring

/-- The distance to the best constant is a nonnegative square divided
by the distance of the endpoint parameter from one. -/
theorem factor_excess :
    (P.factor - (6 + 4 * Real.sqrt 2)) * (P.T - 1) =
      2 * (P.T - 1 - Real.sqrt 2)^2 := by
  rw [sub_mul, P.factor_formula, div_mul_cancel₀ _ (sub_pos.mpr P.hT).ne']
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem minimum : 6 + 4 * Real.sqrt 2 ≤ P.factor := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr P.hT)
  rw [P.factor_excess]
  positivity

theorem optimal_factor : optimal.factor = 6 + 4 * Real.sqrt 2 := by
  have h := optimal.factor_excess
  have eq : optimal.T - 1 - Real.sqrt 2 = 0 := by
    change 1 + Real.sqrt 2 - 1 - Real.sqrt 2 = 0
    ring
  rw [eq, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_pos.mpr optimal.hT).ne')

theorem rational_factor : rational.factor = 35/3 := by norm_num [factor, rational]

end Param
end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Param
#print axioms TreeSearch.Parametric.Param.ofReal
#print axioms TreeSearch.Parametric.Param.rational
#print axioms TreeSearch.Parametric.Param.optimal
#print axioms TreeSearch.Parametric.Param.factor
#print axioms TreeSearch.Parametric.Param.ppos
#print axioms TreeSearch.Parametric.Param.max_mass
#print axioms TreeSearch.Parametric.Param.mass_le
#print axioms TreeSearch.Parametric.Param.factor_eq
#print axioms TreeSearch.Parametric.Param.factor_formula
#print axioms TreeSearch.Parametric.Param.factor_excess
#print axioms TreeSearch.Parametric.Param.minimum
#print axioms TreeSearch.Parametric.Param.optimal_factor
#print axioms TreeSearch.Parametric.Param.rational_factor
