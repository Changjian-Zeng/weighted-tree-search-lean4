import GenBit
import GenStandardObjectives
import MixUnits
import GenScaleBound
import GenStop
import GenRoute

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

open TreeSearch.Parametric (Param GridParam)
variable [Fintype V] {G : SimpleGraph V}

/-- A mixed target problem over rational prices. The recorded solver acts
on cleared prices and its output is evaluated in the input units. -/
theorem mixed_rational_12 (h : G.IsTree) (p d : V → ℕ) (hd : ∀ t, 0 < d t)
    (leg : Mixed.Legal (treeGeo h) I L F) :
    ∃ Q, IntegerRun Param.rational 15 (treeGeo h) (clearedPrice p d) I L F 106 Q ∧
      Mixed.Policy (treeGeo h) I L F univ Q ∧
      Mixed.peak I (rationalPrice p d) Q ≤ 12 * Mixed.LP (treeGeo h) I L F (rationalPrice p d) ∧
      Mixed.peak I (rationalPrice p d) Q ≤ 12 * Mixed.OPT (treeGeo h) I L F (rationalPrice p d) := by
  have eq : Param.rational.factor * matrixFactor 106 = 12 := by
    rw [Param.rational_factor]
    exact freeFactor_12
  simpa only [eq] using rational_param h p d hd leg (show 1 < 106 by decide)
    (by rw [Param.rational_factor]; norm_num) GridParam.rational

/-- A separate rational specialization. The smaller accuracy index refers
to the product bound. It does not compare running times between solvers. -/
theorem mixed_rational_tuned (h : G.IsTree) (p d : V → ℕ) (hd : ∀ t, 0 < d t)
    (leg : Mixed.Legal (treeGeo h) I L F) :
    ∃ Q, IntegerRun Param.tuned 493 (treeGeo h) (clearedPrice p d) I L F 103 Q ∧
      Mixed.Policy (treeGeo h) I L F univ Q ∧
      Mixed.peak I (rationalPrice p d) Q ≤ (12-1/3468) * Mixed.LP (treeGeo h) I L F (rationalPrice p d) ∧
      Mixed.peak I (rationalPrice p d) Q ≤ (12-1/3468) * Mixed.OPT (treeGeo h) I L F (rationalPrice p d) := by
  have eq : Param.tuned.factor * matrixFactor 103 = 12-1/3468 := by
    rw [Parametric.tuned_ratio]
    norm_num
  simpa only [eq] using rational_param h p d hd leg (show 1 < 103 by decide)
    (by rw [Param.tuned_factor]; norm_num) GridParam.tuned

/-- The mixed problem, with all three sets quantified independently subject
only to feasibility. The two guarantees need not use the same policy. -/
theorem combined (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (leg : Mixed.Legal (treeGeo h) I L F) :
    let d := Mixed.LP (treeGeo h) I L F w
    let o := Mixed.OPT (treeGeo h) I L F w
    0 ≤ d ∧ d ≤ o ∧ o ≤ (6+4*Real.sqrt 2)*d ∧
      ∃ Q, Run Param.rational (treeGeo h) w I L F 106 Q ∧
        Mixed.Policy (treeGeo h) I L F univ Q ∧
        Mixed.peak I w Q ≤ 12*d ∧ Mixed.peak I w Q ≤ 12*o := by
  obtain ⟨nn,lo,hi,_⟩ := Parametric.sharp_parameter_gap h hw leg
  exact ⟨nn,lo,hi,mixed_12 h hw leg⟩

end TreeSearch.Projected

#print axioms TreeSearch.Projected.mixed_rational_12
#print axioms TreeSearch.Projected.mixed_rational_tuned
#print axioms TreeSearch.Projected.combined
