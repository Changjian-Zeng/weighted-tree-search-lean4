import GenStandardGrid

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace TreeSearch.Parametric

/-- An alternative rational choice close to the real minimum. -/
def Param.tuned : Param where
  T := 41/17
  p := 58/17
  b := 29/6
  hT := by norm_num
  hp := by norm_num
  hb := by norm_num
  bpos := by norm_num

theorem Param.tuned_factor : Param.tuned.factor = 1189/102 := by
  norm_num [Param.factor,Param.tuned]

theorem GridParam.tuned : GridParam Param.tuned 493 := by
  exact ⟨by decide,⟨1189,by norm_num [Param.tuned]⟩,⟨102,by norm_num [Param.tuned]⟩,
    ⟨1682,by norm_num [Param.tuned]⟩⟩

theorem tuned_ratio : Param.tuned.factor * matrixFactor 103 = 41615/3468 := by
  rw [Param.tuned_factor]
  norm_num [matrixFactor]

theorem tuned_twelve : Param.tuned.factor * matrixFactor 103 < 12 := by
  rw [tuned_ratio]
  norm_num

/-- Even the best real rounding factor is insufficient at k ≤ 102
under the displayed product analysis. This is not an algorithmic lower bound. -/
theorem small_parameter (P : Param) {k : ℕ} (hk : 1 < k) (lo : k ≤ 102) :
    12 < P.factor * matrixFactor k := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  have low : (104:ℝ)/101 ≤ matrixFactor k := by
    rw [matrixFactor,le_div_iff₀ (sub_pos.mpr h)]
    linarith only [show (k:ℝ) ≤ 102 by exact_mod_cast lo]
  have root : (147:ℝ)/104 < Real.sqrt 2 := by
    by_contra! bad
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg 2) bad
    nlinarith only [hsq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have first : (12:ℝ) < (6 + 4 * Real.sqrt 2) * (104/101) := by linarith only [root]
  exact first.trans_le (mul_le_mul P.minimum low (by norm_num) (by
    linarith only [P.minimum, Real.sqrt_nonneg 2]))

/-- The least feasible accuracy index in this family is attained with
a rational endpoint, with no search over irrational parameters. -/
theorem least_tuned_parameter :
    IsLeast {k : ℕ | 1 < k ∧ ∃ P : Param, P.factor * matrixFactor k ≤ 12} 103 := by
  refine ⟨⟨by decide,Param.tuned,tuned_twelve.le⟩,?_⟩
  rintro k ⟨hk,P,good⟩
  by_contra! bad
  exact (small_parameter P hk (by omega)).not_ge good

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Param.tuned
#print axioms TreeSearch.Parametric.Param.tuned_factor
#print axioms TreeSearch.Parametric.GridParam.tuned
#print axioms TreeSearch.Parametric.tuned_ratio
#print axioms TreeSearch.Parametric.tuned_twelve
#print axioms TreeSearch.Parametric.small_parameter
#print axioms TreeSearch.Parametric.least_tuned_parameter
