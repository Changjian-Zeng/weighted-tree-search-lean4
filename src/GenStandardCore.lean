import MixLift
import GenBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical

namespace TreeSearch.Parametric
variable {V : Type} {w : V → ℝ} {x : V → V → ℝ} {Q : V → Finset V}
    {g : Geo V} {K L F : Finset V} {P : Param}

/-- The same output vector works for all order-preserving, positively
homogeneous objectives, including objectives that ignore some targets. -/
theorem all_objectives {d : V → ℝ} (hw : ∀ t, 0 ≤ w t)
    (pay : ∀ i, (∑ t ∈ Q i, w t) ≤ P.factor * d i) :
    ∀ F : (V → ℝ) → ℝ, P12.CostObjective F →
      F (fun i => ∑ t ∈ Q i, w t) ≤ P.factor * F d := by
  intro F hf
  have hn (i : V) : 0 ≤ ∑ t ∈ Q i, w t := sum_nonneg fun t _ => hw t
  have hd (i : V) : 0 ≤ d i := nonneg_of_mul_nonneg_right ((hn i).trans (pay i)) P.pos
  exact (hf.mono _ _ hn pay).trans_eq (hf.hom _ P.pos d hd)

variable [Fintype V]

/-- With every vertex mandatory, stopping is possible only on the empty set.
The same query sets are valid under the original hitting semantics. -/
theorem policy_hit (h : Mixed.Policy g univ L univ K Q) : Search g K Q := by
  induction h with
  | @stop K Q _ free _ =>
    have hK : K = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      free i (mem_inter.mpr ⟨hi,mem_univ i⟩) (mem_univ i)
    rw [hK]
    exact .empty Q
  | ask q hq _ hit T _ bill ih =>
    exact .ask q hq (hit (mem_univ q)) T ih
      (fun v hv ne i hi => bill v hv ne i (mem_inter.mpr ⟨hi,mem_univ i⟩))

/-- When every vertex is a target, the mixed stopping rule implies the
identification stopping rule for any set of mandatory targets. -/
theorem policy_free (h : Mixed.Policy g univ L F K Q) : SearchId g K Q := by
  induction h with
  | stop Q one _ eq =>
    exact .stop Q (by simpa using one)
      (fun i hi => eq i (mem_inter.mpr ⟨hi,mem_univ i⟩))
  | ask q hq _ hit T _ bill ih =>
    exact .ask q hq (hit (mem_univ q)) T ih
      (fun v hv ne i hi => bill v hv ne i (mem_inter.mpr ⟨hi,mem_univ i⟩))

/-- The positive-price interface also handles unbounded off-diagonal
entries in the original hitting relaxation. -/
theorem hit_reduction (run : Mixed.PositiveRounder g univ univ P.factor)
    (cv : Conv g K) (f : Feasible g w x K) :
    ∃ Q, Search g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) K := by
  have fr : P12.Rows g w x (K ∩ univ) :=
    ⟨f.pos, f.nn,fun i hi j hj => f.sep i (mem_inter.mp hi).1 j (mem_inter.mp hj).1⟩
  obtain ⟨Q,policy,pay⟩ := run K w x cv fr (fun i hi _ => f.diag i (mem_inter.mp hi).1)
  exact ⟨Q,policy_hit policy,fun i hi => pay i (mem_inter.mpr ⟨hi,mem_univ i⟩)⟩

/-- The mixed zero-price scan also works when zero prices isolate a
single free target or exhaust the entire tree. -/
theorem free_reduction (run : Mixed.PositiveRounder g univ ∅ P.factor)
    (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (f : FreeRows g x univ) :
    ∃ Q, SearchId g univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ := by
  have fr : Mixed.Rows g univ univ ∅ x :=
    ⟨f.nn,f.ub,fun _ _ t off => (off (mem_univ t)).elim,
     fun i _ hi => (notMem_empty i hi).elim,f.sep⟩
  obtain ⟨Q,policy,pay⟩ := Mixed.round run P.one_le cv hw fr
  exact ⟨Q,policy_free policy,fun i hi => pay i (mem_inter.mpr ⟨hi,hi⟩)⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.all_objectives
#print axioms TreeSearch.Parametric.policy_hit
#print axioms TreeSearch.Parametric.policy_free
#print axioms TreeSearch.Parametric.hit_reduction
#print axioms TreeSearch.Parametric.free_reduction
