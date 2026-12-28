import PfxObjective
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch.P12.Scenario
variable {n : ℕ}

/-- Coordinates on the path 0,...,n-1. Only its endpoints are candidates.
All vertices are legal queries and both targets can be reported for free. -/
def endpoint (hn : 2 ≤ n) : Bool → Fin n
  | false => ⟨0, by omega⟩
  | true  => ⟨n-1, by omega⟩

def path (hn : 2 ≤ n) : Finset (Fin n) :=
  univ.filter fun t => endpoint hn false ≤ t ∧ t ≤ endpoint hn true

theorem path_all (hn : 2 ≤ n) : path hn = univ := by
  ext t
  simp only [path, mem_filter, mem_univ, true_and, iff_true, endpoint, Fin.le_def]
  omega

/-- Equality or the direction of the first edge towards the target. -/
def answer (hn : 2 ≤ n) (t : Fin n) (i : Bool) : Ordering :=
  if endpoint hn i = t then .eq else if i then .gt else .lt

theorem answer_order (hn : 2 ≤ n) (t : Fin n) (i : Bool) :
    answer hn t i =
      if endpoint hn i < t then .lt else if t < endpoint hn i then .gt else .eq := by
  cases i <;> simp only [answer,endpoint,Fin.ext_iff,Fin.lt_def,
    Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> first | rfl | omega

theorem answers_differ (hn : 2 ≤ n) (t : Fin n) :
    answer hn t false ≠ answer hn t true := by
  have ne : endpoint hn false ≠ endpoint hn true := by
    intro h
    have e := congrArg Fin.val h
    simp only [endpoint] at e
    omega
  by_cases h : endpoint hn false = t
  · subst t
    simp [answer,ne.symm]
  · simp only [answer,ite_eq_right h,Bool.false_eq_true,ite_false,ite_true]
    split <;> decide

/-- The scenario is hidden from the policy. It changes prices only. -/
def price (s t : Fin n) : ℝ := if t = s then 1 else 1/(n:ℝ)^2

theorem price_bounds (hn : 2 ≤ n) (s t : Fin n) :
    0 < price s t ∧ price s t ≤ 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^2 := by nlinarith
  unfold price
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  exact ⟨div_pos zero_lt_one hp,(div_le_one hp).mpr (by nlinarith)⟩

/-- A fixed finite deterministic decision tree, allowing redundant queries.
Its next query depends on observations and has no access to the scenario. -/
inductive Strategy (n : ℕ) : Type where
  | report (i : Bool)
  | ask (t : Fin n) (next : Ordering → Strategy n)

def Strategy.first : Strategy n → Option (Fin n)
  | .report _ => none
  | .ask t _ => some t

def Strategy.result (hn : 2 ≤ n) (i : Bool) : Strategy n → Bool
  | .report j => j
  | .ask t next => (next (answer hn t i)).result hn i

def Strategy.correct (hn : 2 ≤ n) (Q : Strategy n) : Prop :=
  ∀ i, Q.result hn i = i

def Strategy.bill (hn : 2 ≤ n) (s : Fin n) (i : Bool) : Strategy n → ℝ
  | .report _ => 0
  | .ask t next => price s t + (next (answer hn t i)).bill hn s i

theorem Strategy.nonneg (hn : 2 ≤ n) (s : Fin n) (i : Bool) (Q : Strategy n) :
    0 ≤ Q.bill hn s i := by
  induction Q with
  | report => exact le_rfl
  | ask t next ih =>
    rw [bill]
    exact add_nonneg (price_bounds hn s t).1.le (ih _)

theorem Strategy.first_pays (hn : 2 ≤ n) {Q : Strategy n} (ok : Q.correct hn) :
    ∃ t, Q.first = some t ∧ ∀ s i, price s t ≤ Q.bill hn s i := by
  cases Q with
  | report j =>
    have h : false = true := (ok false).symm.trans (ok true)
    exact (Bool.false_ne_true h).elim
  | ask t next =>
    refine ⟨t,rfl,fun s i => ?_⟩
    rw [bill]
    exact le_add_of_nonneg_right (nonneg hn s i _)

theorem adversarial_scenario (hn : 2 ≤ n) {Q : Strategy n} (ok : Q.correct hn) :
    ∃ s, Q.first = some s ∧ ∀ i, 1 ≤ Q.bill hn s i := by
  obtain ⟨s,he,hp⟩ := Strategy.first_pays hn ok
  exact ⟨s,he,fun i => by simpa [price] using hp s i⟩

def oneTest (hn : 2 ≤ n) (t : Fin n) : Strategy n :=
  .ask t fun a => .report (if a = answer hn t false then false else true)

theorem oneTest_correct (hn : 2 ≤ n) (t : Fin n) :
    (oneTest hn t).correct hn ∧ ∀ s i, (oneTest hn t).bill hn s i ≤ 1 := by
  constructor
  · intro i
    cases i <;> simp [oneTest, Strategy.result, (answers_differ hn t).symm]
  · intro s i
    simpa only [oneTest, Strategy.bill, add_zero] using (price_bounds hn s t).2

def deterministicBudgets (hn : 2 ≤ n) : Set ℝ :=
  {B | ∃ Q : Strategy n, Q.correct hn ∧ ∀ s i, Q.bill hn s i ≤ B}

theorem deterministic_optimum (hn : 2 ≤ n) : IsLeast (deterministicBudgets hn) 1 := by
  refine ⟨⟨_,oneTest_correct hn (endpoint hn false)⟩,?_⟩
  rintro B ⟨Q,ok,cap⟩
  obtain ⟨s,_,h⟩ := adversarial_scenario hn ok
  exact (h false).trans (cap s false)

/-- One common two-row matrix is used in all scenarios. The only pair of
distinct targets has the entire path as its separating set. -/
structure Rows (hn : 2 ≤ n) (x : Bool → Fin n → ℝ) : Prop where
  box : ∀ i t, 0 ≤ x i t ∧ x i t ≤ 1
  sep : 1 ≤ ∑ t ∈ path hn, min (x false t) (x true t)

def rowCost (x : Bool → Fin n → ℝ) (s : Fin n) (i : Bool) : ℝ :=
  ∑ t, price s t * x i t

def fractionalBudgets (hn : 2 ≤ n) : Set ℝ :=
  {B | ∃ x, Rows hn x ∧ ∀ s i, rowCost x s i ≤ B}

/-- The fixed first query yields a feasible matrix with each row paid
by the corresponding execution under every price scenario. -/
theorem strategy_relaxation (hn : 2 ≤ n) {Q : Strategy n} (ok : Q.correct hn) :
    ∃ x, Rows hn x ∧ ∀ s i, rowCost x s i ≤ Q.bill hn s i := by
  obtain ⟨t,_,hp⟩ := Strategy.first_pays hn ok
  let x := fun (_ : Bool) (u : Fin n) => if u = t then (1:ℝ) else 0
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i u
    unfold x
    split <;> norm_num
  · simp [x,path_all]
  · intro s i
    simpa [rowCost,x] using hp s i

def uniform (n : ℕ) (_ : Bool) (_ : Fin n) : ℝ := 1/(n:ℝ)

def totalPrice (n : ℕ) : ℝ := 1 + ((n:ℝ)-1)/(n:ℝ)^2

def budget (n : ℕ) : ℝ := totalPrice n / n

theorem price_sum (s : Fin n) : (∑ t, price s t) = totalPrice n := by
  have he (t : Fin n) : price s t =
      (if t = s then (1:ℝ)-1/(n:ℝ)^2 else 0) + 1/(n:ℝ)^2 := by
    unfold price
    split <;> ring
  simp [he,sum_add_distrib,totalPrice]
  ring

theorem uniform_rows (hn : 2 ≤ n) : Rows hn (uniform n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  refine ⟨fun _ _ => ⟨div_nonneg zero_le_one hp.le,(div_le_one hp).mpr (by linarith)⟩,?_⟩
  rw [path_all hn]
  simp [uniform,hp.ne']

theorem uniform_cost (s : Fin n) (i : Bool) : rowCost (uniform n) s i = budget n := by
  unfold rowCost uniform budget
  rw [← sum_mul,price_sum]
  ring

theorem budget_bounds (hn : 2 ≤ n) : 0 < budget n ∧ budget n < 2/(n:ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < (n:ℝ)^2 := pow_pos hp _
  have frac : 0 < ((n:ℝ)-1)/(n:ℝ)^2 := div_pos (by linarith) hq
  have small : ((n:ℝ)-1)/(n:ℝ)^2 < 1 := (div_lt_one hq).mpr (by nlinarith)
  unfold budget totalPrice
  exact ⟨div_pos (by linarith) hp,div_lt_div_of_pos_right (by linarith) hp⟩

/-- Each column has exactly the same sum of prices over all scenarios.
Summing the row constraints proves that the uniform witness is optimal. -/
theorem fractional_optimum (hn : 2 ≤ n) : IsLeast (fractionalBudgets hn) (budget n) := by
  refine ⟨⟨_,uniform_rows hn,fun s i => (uniform_cost s i).le⟩,?_⟩
  rintro B ⟨x,f,cap⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : 1 ≤ ∑ t, x false t := by
    have h := f.sep
    rw [path_all] at h
    exact h.trans (sum_le_sum fun _ _ => min_le_left _ _)
  have hsum (t : Fin n) : (∑ s, price s t) = totalPrice n := by
    refine (sum_congr rfl ?_).trans (price_sum t)
    exact fun s _ => by simp only [price,eq_comm]
  have pos : 0 ≤ totalPrice n := by
    rw [← price_sum (endpoint hn false)]
    exact sum_nonneg fun t _ => (price_bounds hn _ t).1.le
  unfold budget
  rw [div_le_iff₀ hp]
  calc
    _ ≤ totalPrice n * ∑ t, x false t := le_mul_of_one_le_right pos he
    _ = ∑ s, rowCost x s false := by
      unfold rowCost
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_mul,hsum]
    _ ≤ ∑ _s : Fin n, B := sum_le_sum fun s _ => cap s false
    _ = _ := by simp [mul_comm]

theorem scenario_gap (hn : 2 ≤ n) :
    IsLeast (deterministicBudgets hn) 1 ∧ IsLeast (fractionalBudgets hn) (budget n) ∧
      (n:ℝ)/2 < 1 / budget n := by
  obtain ⟨hp,hu⟩ := budget_bounds hn
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hp]
  exact ⟨deterministic_optimum hn,fractional_optimum hn,by linarith [(lt_div_iff₀ hpos).mp hu]⟩

theorem no_constant (C : ℝ) :
    ∃ n : ℕ, ∃ hn : 2 ≤ n, Rows hn (uniform n) ∧
      ∀ Q : Strategy n, Q.correct hn → ∃ s, ∀ i,
        C * rowCost (uniform n) s i < Q.bill hn s i := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 2 (2*C))
  have ht : (2:ℝ) < n := (le_max_left _ _).trans_lt h
  have hn : 2 ≤ n := by exact_mod_cast ht.le
  have hc : C < (n:ℝ)/2 := by linarith [(le_max_right (2:ℝ) (2*C)).trans_lt h]
  have hbound := (lt_div_iff₀ (budget_bounds hn).1).mp (hc.trans (scenario_gap hn).2.2)
  refine ⟨n,hn,uniform_rows hn,?_⟩
  intro Q ok
  obtain ⟨s,_,hs⟩ := adversarial_scenario hn ok
  exact ⟨s,fun i => by rw [uniform_cost]; exact hbound.trans_le (hs i)⟩

end TreeSearch.P12.Scenario

#print axioms TreeSearch.P12.Scenario.endpoint
#print axioms TreeSearch.P12.Scenario.path
#print axioms TreeSearch.P12.Scenario.path_all
#print axioms TreeSearch.P12.Scenario.answer
#print axioms TreeSearch.P12.Scenario.answer_order
#print axioms TreeSearch.P12.Scenario.answers_differ
#print axioms TreeSearch.P12.Scenario.price
#print axioms TreeSearch.P12.Scenario.price_bounds
#print axioms TreeSearch.P12.Scenario.Strategy
#print axioms TreeSearch.P12.Scenario.Strategy.first
#print axioms TreeSearch.P12.Scenario.Strategy.result
#print axioms TreeSearch.P12.Scenario.Strategy.correct
#print axioms TreeSearch.P12.Scenario.Strategy.bill
#print axioms TreeSearch.P12.Scenario.Strategy.nonneg
#print axioms TreeSearch.P12.Scenario.Strategy.first_pays
#print axioms TreeSearch.P12.Scenario.adversarial_scenario
#print axioms TreeSearch.P12.Scenario.oneTest
#print axioms TreeSearch.P12.Scenario.oneTest_correct
#print axioms TreeSearch.P12.Scenario.deterministicBudgets
#print axioms TreeSearch.P12.Scenario.deterministic_optimum
#print axioms TreeSearch.P12.Scenario.Rows
#print axioms TreeSearch.P12.Scenario.rowCost
#print axioms TreeSearch.P12.Scenario.fractionalBudgets
#print axioms TreeSearch.P12.Scenario.strategy_relaxation
#print axioms TreeSearch.P12.Scenario.uniform
#print axioms TreeSearch.P12.Scenario.totalPrice
#print axioms TreeSearch.P12.Scenario.budget
#print axioms TreeSearch.P12.Scenario.price_sum
#print axioms TreeSearch.P12.Scenario.uniform_rows
#print axioms TreeSearch.P12.Scenario.uniform_cost
#print axioms TreeSearch.P12.Scenario.budget_bounds
#print axioms TreeSearch.P12.Scenario.fractional_optimum
#print axioms TreeSearch.P12.Scenario.scenario_gap
#print axioms TreeSearch.P12.Scenario.no_constant
