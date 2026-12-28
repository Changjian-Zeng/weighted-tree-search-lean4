import TwelveSearch

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V I : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {H : Finset V} {S : Finset I} {μ : I → ℝ} {P : I → V → Finset V}

/-- Only the restriction of the objective to nonnegative costs matters. -/
structure CostObjective (F : (V → ℝ) → ℝ) : Prop where
  mono : ∀ a b, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → F a ≤ F b
  hom : ∀ c : ℝ, 0 < c → ∀ a, (∀ i, 0 ≤ a i) → F (fun i => c * a i) = c * F a

theorem all_objectives {Q : V → Finset V} {d : V → ℝ}
    (hw : ∀ t, 0 ≤ w t) (pay : ∀ i, (∑ t ∈ Q i, w t) ≤ 35/3 * d i) :
    ∀ F : (V → ℝ) → ℝ, CostObjective F →
      F (fun i => ∑ t ∈ Q i, w t) ≤ 35/3 * F d := by
  intro F hf
  have hn (i : V) : 0 ≤ ∑ t ∈ Q i, w t := sum_nonneg fun t _ => hw t
  have hd (i : V) : 0 ≤ d i := by linarith only [hn i,pay i]
  exact (hf.mono _ _ hn pay).trans_eq (hf.hom (35/3) (by norm_num) d hd)

/-- Average incidence for a finite support S and a fixed family of policies. -/
def meanIncidence (S : Finset I) (μ : I → ℝ) (P : I → V → Finset V) (i t : V) :=
  ∑ k ∈ S, μ k * incidence (P k) i t

def meanExpense (S : Finset I) (μ : I → ℝ) (P : I → V → Finset V)
    (w : V → ℝ) (i : V) := ∑ k ∈ S, μ k * ∑ t ∈ P k i, w t

/-- The sum of the averaged path minima dominates the average of the
individual sums of path minima. -/
theorem mean_free_rows (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (sep : ∀ k ∈ S, ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
      1 ≤ ∑ t ∈ g.p i j, min (incidence (P k) i t) (incidence (P k) j t)) :
    FreeRows g (meanIncidence S μ P) H := by
  refine ⟨fun i t => sum_nonneg fun k hk =>
    mul_nonneg (hn k hk) (incidence_box (P k) i t).1,?_,?_⟩
  · intro i t
    exact (sum_le_sum fun k hk =>
      mul_le_of_le_one_right (hn k hk) (incidence_box (P k) i t).2).trans_eq hs
  · intro i hi j hj hij
    calc
      1 = ∑ k ∈ S, μ k := hs.symm
      _ ≤ ∑ k ∈ S, μ k * ∑ t ∈ g.p i j,
          min (incidence (P k) i t) (incidence (P k) j t) :=
        sum_le_sum fun k hk => le_mul_of_one_le_right (hn k hk) (sep k hk i hi j hj hij)
      _ ≤ _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_le_sum fun t _ => le_min (sum_le_sum fun k hk => ?_)
          (sum_le_sum fun k hk => ?_)
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hn k hk)
        · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hn k hk)

theorem mean_cost (he : ∀ k ∈ S, ∀ i ∈ H,
    cost w (incidence (P k) i) H = ∑ t ∈ P k i, w t) (i : V) (hi : i ∈ H) :
    cost w (meanIncidence S μ P i) H = meanExpense S μ P w i := by
  unfold cost meanIncidence meanExpense
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum, ← he k hk i hi, cost, mul_sum]
  exact sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem hitting_average (hw : ∀ t, 0 < w t)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, Search g H (P k)) :
    Feasible g w (meanIncidence S μ P) H ∧
      ∀ i ∈ H, cost w (meanIncidence S μ P i) H = meanExpense S μ P w i := by
  have f := mean_free_rows (P := P) hn hs (fun k hk => (lower hw (ok k hk)).1.sep)
  refine ⟨⟨hw,f.nn,?_,f.sep⟩,mean_cost (fun k hk => (lower hw (ok k hk)).2)⟩
  intro i hi
  refine (sum_congr rfl ?_).trans hs
  intro k hk
  rw [(lower hw (ok k hk)).1.diag i hi, mul_one]

theorem identification_average (w : V → ℝ)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, SearchId g H (P k)) :
    FreeRows g (meanIncidence S μ P) H ∧
      ∀ i ∈ H, cost w (meanIncidence S μ P i) H = meanExpense S μ P w i :=
  ⟨mean_free_rows hn hs (fun k hk => ((ok k hk).free_lower w).1.sep),
    mean_cost (fun k hk => ((ok k hk).free_lower w).2)⟩

variable [Fintype V] {G : SimpleGraph V}

theorem hitting_objectives (h : G.IsTree) (f : Feasible (treeGeo h) w x univ) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (x i) univ) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ 35/3 * F (fun i => cost w (x i) univ) := by
  obtain ⟨Q,valid,pay⟩ := hitting_rows h f
  have bound := fun i => pay i (mem_univ i)
  exact ⟨Q,valid,bound,all_objectives (fun t => (f.pos t).le) bound⟩

theorem identification_objectives (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x univ) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (x i) univ) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ 35/3 * F (fun i => cost w (x i) univ) := by
  obtain ⟨Q,valid,pay⟩ := identification_rows h hw f
  have bound := fun i => pay i (mem_univ i)
  exact ⟨Q,valid,bound,all_objectives hw bound⟩

/-- Fix prices before selecting the policy. The entire expected cost vector
and every admissible objective of that vector share a single output tree. -/
theorem hitting_derandomize (h : G.IsTree) (hw : ∀ t, 0 < w t)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, Search (treeGeo h) univ (P k)) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ 35/3 * meanExpense S μ P w i) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ 35/3 * F (meanExpense S μ P w) := by
  obtain ⟨f,he⟩ := hitting_average hw hn hs ok
  have eq : (fun i => cost w (meanIncidence S μ P i) univ) = meanExpense S μ P w :=
    funext fun i => he i (mem_univ i)
  rw [← eq]
  exact hitting_objectives h f

theorem identification_derandomize (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (hn : ∀ k ∈ S, 0 ≤ μ k) (hs : (∑ k ∈ S, μ k) = 1)
    (ok : ∀ k ∈ S, SearchId (treeGeo h) univ (P k)) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      (∀ i, (∑ t ∈ Q i, w t) ≤ 35/3 * meanExpense S μ P w i) ∧
      ∀ F : (V → ℝ) → ℝ, CostObjective F →
        F (fun i => ∑ t ∈ Q i, w t) ≤ 35/3 * F (meanExpense S μ P w) := by
  obtain ⟨f,he⟩ := identification_average w hn hs ok
  have eq : (fun i => cost w (meanIncidence S μ P i) univ) = meanExpense S μ P w :=
    funext fun i => he i (mem_univ i)
  rw [← eq]
  exact identification_objectives h hw f

end TreeSearch.P12

#print axioms TreeSearch.P12.CostObjective
#print axioms TreeSearch.P12.all_objectives
#print axioms TreeSearch.P12.meanIncidence
#print axioms TreeSearch.P12.meanExpense
#print axioms TreeSearch.P12.mean_free_rows
#print axioms TreeSearch.P12.mean_cost
#print axioms TreeSearch.P12.hitting_average
#print axioms TreeSearch.P12.identification_average
#print axioms TreeSearch.P12.hitting_objectives
#print axioms TreeSearch.P12.identification_objectives
#print axioms TreeSearch.P12.hitting_derandomize
#print axioms TreeSearch.P12.identification_derandomize
