import GenRound
import GenStandardCore

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset TreeFlow
open scoped Classical

namespace TreeSearch.Parametric
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {x : V → V → ℝ}

/-- One policy for all rows, even without explicit upper bounds on the
off-diagonal coordinates of the mandatory relaxation. -/
theorem hitting_rows (P : Param) (h : G.IsTree) (f : Feasible (treeGeo h) w x univ) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ :=
  hit_reduction (positive_rounder P (treeGeo h) univ univ) (tree_conv h) f

theorem identification_rows (P : Param) (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x univ) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ :=
  free_reduction (positive_rounder P (treeGeo h) univ ∅) (tree_conv h) hw f

theorem hitting_gap (P : Param) (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    LP h w ≤ OPT h w ∧ OPT h w ≤ P.factor * LP h w := by
  refine ⟨(lp_opt h hw).1,pref_hit_inf h hw P.pos ?_⟩
  intro y D f cap
  obtain ⟨Q,valid,pay⟩ := hitting_rows P h f
  exact (min_expense h hw valid).trans (worst_upper (tree_nonempty h) fun i hi =>
    (pay i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) P.pos.le))

theorem identification_gap (P : Param) (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧ OPT_id h w ≤ P.factor * LP_free h w := by
  refine ⟨(lp_free_lower h hw).1,(lp_free_lower h hw).2,?_⟩
  rw [mul_comm, ← div_le_iff₀ P.pos]
  refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
  rintro D ⟨_,y,f,cap⟩
  obtain ⟨Q,valid,pay⟩ := identification_rows P h hw f
  rw [div_le_iff₀ P.pos, mul_comm]
  exact (min_expense_id h hw valid).trans (worst_upper (tree_nonempty h) fun i hi =>
    (pay i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) P.pos.le))

/-- The infimum bounds use the original two LPs and optima, including
the case of a zero identification optimum. -/
theorem parametric_gaps (h : G.IsTree) (w : V → ℝ) (T : ℝ) (ht : 1 < T) :
    let A := 2*T*(T+1)/(T-1)
    ((∀ t, 0 < w t) → LP h w ≤ OPT h w ∧ OPT h w ≤ A * LP h w) ∧
    ((∀ t, 0 ≤ w t) → 0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧
      OPT_id h w ≤ A * LP_free h w) := by
  have hp : (Param.ofReal T ht).factor = 2*T*(T+1)/(T-1) := (Param.ofReal T ht).factor_formula
  dsimp only
  rw [← hp]
  exact ⟨hitting_gap _ h,identification_gap _ h⟩

theorem optimal_gaps (h : G.IsTree) (w : V → ℝ) :
    ((∀ t, 0 < w t) → LP h w ≤ OPT h w ∧ OPT h w ≤ (6 + 4 * Real.sqrt 2) * LP h w) ∧
    ((∀ t, 0 ≤ w t) → 0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧
      OPT_id h w ≤ (6 + 4 * Real.sqrt 2) * LP_free h w) := by
  rw [← Param.optimal_factor]
  exact ⟨hitting_gap _ h,identification_gap _ h⟩

theorem rational_gaps (h : G.IsTree) (w : V → ℝ) :
    ((∀ t, 0 < w t) → LP h w ≤ OPT h w ∧ OPT h w ≤ 35/3 * LP h w) ∧
    ((∀ t, 0 ≤ w t) → 0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧
      OPT_id h w ≤ 35/3 * LP_free h w) := by
  rw [← Param.rational_factor]
  exact ⟨hitting_gap _ h,identification_gap _ h⟩

/-- At T = 7/3 the general proof supplies both interfaces used by the
original projected solvers, also on a proper connected subregion. -/
theorem rational_rounders (g : Geo V) : HitRounder g ∧ FreeRounder g := by
  let P := Param.rational
  constructor
  · intro w x H f cv _
    rw [← Param.rational_factor]
    exact hit_reduction (positive_rounder P g univ univ) cv f
  intro w x H pos cv _ nn _ sep
  have f : P12.Rows g w x (H ∩ univ) :=
    ⟨pos,nn,fun i hi j hj => sep i (mem_inter.mp hi).1 j (mem_inter.mp hj).1⟩
  obtain ⟨Q,pol,pay⟩ := positive_rounder P g univ ∅ H w x cv f (fun i _ hi => (notMem_empty i hi).elim)
  rw [← Param.rational_factor]
  exact ⟨Q,policy_free pol,fun i hi => pay i (mem_inter.mpr ⟨hi,mem_univ i⟩)⟩

theorem rational_solver_12 (h : G.IsTree) (w : V → ℝ) :
    ((∀ t, 0 < w t) → ∃ Q, Search (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT h w) ∧
    ((∀ t, 0 ≤ w t) → ∃ Q, SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w) := by
  obtain ⟨hit,free⟩ := rational_rounders (treeGeo h)
  constructor
  · intro hw
    obtain ⟨_,_,_,_,Q,_,_,_,_,hs,_,hl,ho⟩ := pref_tree_search_12 h hit hw
    exact ⟨Q,hs,hl,ho⟩
  intro hw
  obtain ⟨_,_,Q,_,_,hs,hl,ho,_⟩ := free_search_12 h free hw
  exact ⟨Q,hs,hl,ho⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.hitting_rows
#print axioms TreeSearch.Parametric.identification_rows
#print axioms TreeSearch.Parametric.hitting_gap
#print axioms TreeSearch.Parametric.identification_gap
#print axioms TreeSearch.Parametric.parametric_gaps
#print axioms TreeSearch.Parametric.optimal_gaps
#print axioms TreeSearch.Parametric.rational_gaps
#print axioms TreeSearch.Parametric.rational_rounders
#print axioms TreeSearch.Parametric.rational_solver_12
