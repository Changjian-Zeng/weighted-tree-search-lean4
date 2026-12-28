import GenStandard

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
open TreeSearch.P12 (CostObjective meanExpense meanIncidence hitting_average identification_average)
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {x : V → V → ℝ}
    {S : Finset I} {μ : I → ℝ} {Y : I → V → Finset V}

/-- The policy depends on the input rows, not on the objective subsequently
chosen to evaluate its cost vector. -/
theorem hitting_objectives (P : Param) (h : G.IsTree) (f : Feasible (treeGeo h) w x univ) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ P.factor * F (fun i => cost w (x i) univ) := by
  obtain ⟨Q,valid,pay⟩ := hitting_rows P h f
  have bound := fun i => pay i (mem_univ i)
  exact ⟨Q,valid,bound,all_objectives (fun t => (f.pos t).le) bound⟩

theorem identification_objectives (P : Param) (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x univ) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) univ) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ P.factor * F (fun i => cost w (x i) univ) := by
  obtain ⟨Q,valid,pay⟩ := identification_rows P h hw f
  have bound := fun i => pay i (mem_univ i)
  exact ⟨Q,valid,bound,all_objectives hw bound⟩

/-- For one fixed price vector, compare a single deterministic search
to the vector of target-wise expectations under a finite distribution. -/
theorem hitting_derandomize (P : Param) (h : G.IsTree) (hw : ∀ t, 0 < w t)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, Search (treeGeo h) univ (Y k)) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ P.factor * meanExpense S μ Y w i) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ P.factor * F (meanExpense S μ Y w) := by
  obtain ⟨f,he⟩ := hitting_average hw hn hs ok
  have eq : (fun i => cost w (meanIncidence S μ Y i) univ) = meanExpense S μ Y w :=
    funext fun i => he i (mem_univ i)
  rw [← eq]
  exact hitting_objectives P h f

theorem identification_derandomize (P : Param) (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, SearchId (treeGeo h) univ (Y k)) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ P.factor * meanExpense S μ Y w i) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ P.factor * F (meanExpense S μ Y w) := by
  obtain ⟨f,he⟩ := identification_average w hn hs ok
  have eq : (fun i => cost w (meanIncidence S μ Y i) univ) = meanExpense S μ Y w :=
    funext fun i => he i (mem_univ i)
  rw [← eq]
  exact identification_objectives P h hw f

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.hitting_objectives
#print axioms TreeSearch.Parametric.identification_objectives
#print axioms TreeSearch.Parametric.hitting_derandomize
#print axioms TreeSearch.Parametric.identification_derandomize
