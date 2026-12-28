import GenRound
import MixLiftLP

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

variable [Fintype V] {L : Finset V}

/-- Simultaneous rounding on the full mixed domain, including zero prices.
The policy is chosen before the target. -/
theorem simultaneous (P : Param) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t)
    (f : Mixed.Rows g I L F x) :
    ∃ Q, Mixed.Policy g I L F univ Q ∧
      ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ := by
  simpa only [univ_inter] using Mixed.round (positive_rounder P g I F) P.one_le cv hw f

theorem real_parameter (T : ℝ) (ht : 1 < T) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t)
    (f : Mixed.Rows g I L F x) :
    ∃ Q, Mixed.Policy g I L F univ Q ∧
      ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ 2*T*(T+1)/(T-1) * cost w (x i) univ := by
  have h := simultaneous (Param.ofReal T ht) cv hw f
  rw [Param.factor_formula] at h
  exact h

theorem mixed_gap (P : Param) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t)
    (leg : Mixed.Legal g I L F) :
    0 ≤ Mixed.LP g I L F w ∧ Mixed.LP g I L F w ≤ Mixed.OPT g I L F w ∧
    Mixed.OPT g I L F w ≤ P.factor * Mixed.LP g I L F w :=
  Mixed.gap (positive_rounder P g I F) P.one_le cv hw leg

theorem sharp_parameter_gap {G : SimpleGraph V} (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (leg : Mixed.Legal (treeGeo h) I L F) :
    let d := Mixed.LP (treeGeo h) I L F w
    let o := Mixed.OPT (treeGeo h) I L F w
    0 ≤ d ∧ d ≤ o ∧ o ≤ (6+4*Real.sqrt 2)*d ∧
      ∃ x Q, Mixed.Rows (treeGeo h) I L F x ∧ Mixed.Policy (treeGeo h) I L F univ Q ∧
        (∀ i ∈ I, cost w (x i) univ ≤ d) ∧
        (∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ (6+4*Real.sqrt 2)*cost w (x i) univ) ∧
        Mixed.peak I w Q ≤ (6+4*Real.sqrt 2)*d := by
  obtain ⟨hn,hlo,hu⟩ := mixed_gap Param.optimal (tree_conv h) hw leg
  obtain ⟨x,Q,f,pol,cap,bill,peak,_⟩ :=
    Mixed.at_optimum (positive_rounder Param.optimal _ _ _) Param.optimal.one_le (tree_conv h) hw leg
  rw [Param.optimal_factor] at hu bill peak
  exact ⟨hn,hlo,hu,x,Q,f,pol,cap,bill,peak⟩

/-- The vector is indexed only by candidate targets. No monotonicity
assumption is imposed on the remaining vertices. -/
theorem objectives (P : Param) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t)
    (f : Mixed.Rows g I L F x) :
    ∃ Q, Mixed.Policy g I L F univ Q ∧
      (∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ) ∧
      ∀ Φ : (↥I → ℝ) → ℝ, P12.CostObjective Φ →
        Φ (fun i => ∑ t ∈ Q i.val, w t) ≤ P.factor * Φ (fun i => cost w (x i.val) univ) := by
  obtain ⟨Q,hq,fee⟩ := simultaneous P cv hw f
  refine ⟨Q,hq,fee,fun Φ h => ?_⟩
  have nn (i : ↥I) : 0 ≤ cost w (x i.val) univ :=
    sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn _ _)
  rw [← h.hom P.factor P.pos _ nn]
  exact h.mono _ _ (fun _ => sum_nonneg fun t _ => hw t) (fun i => fee i.val i.property)

/-- Averaging keeps the mandatory diagonals and zeroed columns. -/
theorem distribution {D : Type} {J : Finset D} {μ : D → ℝ} {B : D → V → Finset V}
    (P : Param) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t)
    (hn : ∀ k ∈ J, 0 ≤ μ k) (hs : (∑ k ∈ J, μ k) = 1)
    (ok : ∀ k ∈ J, Mixed.Policy g I L F univ (B k)) :
    ∃ Q, Mixed.Policy g I L F univ Q ∧
      ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ P.factor * P12.meanExpense J μ B w i := by
  have comp (k) (hk : k ∈ J) := (ok k hk).lower w
  simp only [univ_inter] at comp
  have m := P12.mean_free_rows (P := B) hn hs (fun k hk => (comp k hk).1.sep)
  have f : Mixed.Rows g I L F (P12.meanIncidence J μ B) := by
    refine ⟨m.nn,m.ub,?_,?_,m.sep⟩
    · intro i hi t ht
      exact sum_eq_zero fun k hk => by rw [(comp k hk).1.off i hi t ht,mul_zero]
    intro i hi hf
    exact (sum_congr rfl (fun k hk => by rw [(comp k hk).1.diag i hi hf,mul_one])).trans hs
  obtain ⟨Q,hq,fee⟩ := simultaneous P cv hw f
  refine ⟨Q,hq,fun i hi => ?_⟩
  have eq : cost w (P12.meanIncidence J μ B i) univ = P12.meanExpense J μ B w i := by
    unfold cost P12.meanIncidence P12.meanExpense
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, ← (comp k hk).2 i hi,cost,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  exact (fee i hi).trans_eq (congrArg _ eq)

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.simultaneous
#print axioms TreeSearch.Parametric.real_parameter
#print axioms TreeSearch.Parametric.mixed_gap
#print axioms TreeSearch.Parametric.sharp_parameter_gap
#print axioms TreeSearch.Parametric.objectives
#print axioms TreeSearch.Parametric.distribution
