import MixLiftLP
import PfxUnits
import PriceUnits

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed
variable {V : Type} {g : Geo V} {I L F : Finset V}
    {w u : V → ℝ} {c : ℝ}

/-- The fallback value zero at an empty target set scales with the
bills of a genuine policy, even when some prices vanish. -/
theorem scale_peak (I : Finset V) (Q : V → Finset V)
    (hc : 0 < c) (eq : ∀ t, u t = c*w t) : peak I u Q = c * peak I w Q := by
  have price (i) : (∑ t ∈ Q i, u t) = c * ∑ t ∈ Q i, w t := by
    rw [mul_sum]
    exact sum_congr rfl fun t _ => eq t
  apply le_antisymm
  · obtain ⟨nn,cap⟩ := peak_le.mp (le_refl (peak I w Q))
    exact peak_le.mpr ⟨mul_nonneg hc.le nn,fun i hi =>
      (price i).trans_le (mul_le_mul_of_nonneg_left (cap i hi) hc.le)⟩
  obtain ⟨nn,cap⟩ := peak_le.mp (le_refl (peak I u Q))
  rw [mul_comm,← le_div_iff₀ hc]
  refine peak_le.mpr ⟨div_nonneg nn hc.le,fun i hi => ?_⟩
  rw [le_div_iff₀ hc,mul_comm,← price]
  exact cap i hi

variable [Fintype V]

/-- A common positive price multiplier preserves the feasible matrices
and scales the original minimax relaxation. -/
theorem scale_lp (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (hc : 0 < c) (eq : ∀ t, u t = c*w t) : LP g I L F u = c * LP g I L F w := by
  have hu (t) : 0 ≤ u t := (eq t).symm ▸ mul_nonneg hc.le (hw t)
  have lb (v : V → ℝ) : BddBelow (fractional g I L F v) := ⟨0,fun _ h => h.1⟩
  apply le_antisymm
  · obtain ⟨nn,x,f,cap⟩ := lp_attained hw leg
    refine csInf_le (lb u) ⟨mul_nonneg hc.le nn,x,f,fun i hi => ?_⟩
    rw [P12.cost_reprice eq]
    exact mul_le_mul_of_nonneg_left (cap i hi) hc.le
  obtain ⟨nn,x,f,cap⟩ := lp_attained hu leg
  rw [mul_comm,← le_div_iff₀ hc]
  refine csInf_le (lb w) ⟨div_nonneg nn hc.le,x,f,fun i hi => ?_⟩
  rw [le_div_iff₀ hc,mul_comm,← P12.cost_reprice eq]
  exact cap i hi

theorem scale_opt (cv : Conv g univ) (leg : Legal g I L F)
    (hc : 0 < c) (eq : ∀ t, u t = c*w t) : OPT g I L F u = c * OPT g I L F w := by
  have lb (v : V → ℝ) : BddBelow (integral g I L F v) := ⟨0,fun _ h => h.1⟩
  have least (v : V → ℝ) (Q : V → Finset V) (pol : Policy g I L F univ Q) :
      OPT g I L F v ≤ peak I v Q := by
    obtain ⟨nn,cap⟩ := peak_le.mp (le_refl (peak I v Q))
    exact csInf_le (lb v) ⟨nn,Q,pol,cap⟩
  apply le_antisymm
  · obtain ⟨nn,Q,pol,cap⟩ := opt_attained (w := w) leg cv
    exact (least u Q pol).trans ((scale_peak I Q hc eq).trans_le
      (mul_le_mul_of_nonneg_left (peak_le.mpr ⟨nn,cap⟩) hc.le))
  obtain ⟨nn,Q,pol,cap⟩ := opt_attained (w := u) leg cv
  exact (mul_le_mul_of_nonneg_left (least w Q pol) hc.le).trans
    ((scale_peak I Q hc eq).symm.trans_le (peak_le.mpr ⟨nn,cap⟩))

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.scale_peak
#print axioms TreeSearch.Mixed.scale_lp
#print axioms TreeSearch.Mixed.scale_opt
