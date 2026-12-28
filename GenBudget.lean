import GenBatch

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

variable {P : Param}

theorem Param.one_le (P : Param) : 1 ≤ P.factor := by
  linarith only [P.minimum,Real.sqrt_nonneg (2:ℝ)]

theorem Param.pos (P : Param) : 0 < P.factor := zero_lt_one.trans_le P.one_le

/-- Each leaf can decide separately whether the last query has to be paid. -/
def budget (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K I F : Finset V) (i : V) :=
  if i ∉ F ∧ (K ∩ I).card = 1 then (0:ℝ)
  else P.factor * cost w (x i) H - P.b * scale g w x H K I

theorem reserve (P : Param) (f : Rows g w x (K ∩ I)) (hi : i ∈ K ∩ I) :
    2*P.p * cost w (x i) H ≤
      P.factor * cost w (x i) H - P.b * scale g w x H K I := by
  rw [P.factor_eq,add_mul]
  linarith only [mul_le_mul_of_nonneg_left (scale_fund (H := H) f hi) P.bpos.le]

theorem budget_le (P : Param) (F : Finset V) (f : Rows g w x (K ∩ I)) (hi : i ∈ K ∩ I) :
    budget P g w x H K I F i ≤ P.factor * cost w (x i) H - P.b*scale g w x H K I := by
  unfold budget
  split
  · exact (mul_nonneg (mul_nonneg (by norm_num) P.ppos.le)
      (sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn i t))).trans (reserve P f hi)
  exact le_rfl

theorem budget_many (P : Param) (F : Finset V) (many : 1 < (K ∩ I).card) (i : V) :
    budget P g w x H K I F i = P.factor * cost w (x i) H - P.b*scale g w x H K I := by
  rw [budget,ite_eq_right (fun h => many.ne h.2.symm)]

theorem paid (f : Rows g w x (K ∩ I)) (many : 1 < (K ∩ I).card)
    (bat : Batch P g w x H K I (scale g w x H K I) c C) (hi : i ∈ K ∩ I) :
    (∑ t ∈ C, w t) ≤ budget P g w x H K I F i := by
  rw [budget_many P F many]
  exact bat.bound.trans ((mul_le_mul_of_nonneg_left (scale_fund f hi)
    (mul_nonneg (by norm_num) P.ppos.le)).trans (reserve P f hi))

theorem self_charge (f : Rows g w x (K ∩ I)) (sub : K ⊆ H)
    (hi : i ∈ K ∩ I) (diag : x i i = 1) : w i ≤ cost w (x i) H := by
  have h := single_le_sum (f := fun t => w t * x i t)
    (fun t _ => mul_nonneg (f.pos t).le (f.nn i t)) (sub (mem_inter.mp hi).1)
  rwa [diag,mul_one] at h

theorem next_paid (f : Rows g w x (K ∩ I)) (sub : K ⊆ H)
    (diag : ∀ i ∈ K ∩ I, i ∈ F → x i i = 1)
    (many : 1 < (K ∩ I).card) (best : score g w x H K I c = scale g w x H K I)
    (bat : Batch P g w x H K I (scale g w x H K I) c C)
    (sa : A ⊆ K) (ca : Conv g A) (dis : Disjoint A C) (wh : Whole g K C A)
    (hi : i ∈ A ∩ I) :
    budget P g w x (maxRunRef H c A) A I F i ≤
      budget P g w x H K I F i - ∑ t ∈ C, w t := by
  have si : A ∩ I ⊆ K ∩ I := inter_subset_inter sa Subset.rfl
  have fa := f.restrict si
  unfold maxRunRef
  split
  · next hc =>
    rcases bat.advance A sa ca dis wh hc with ⟨z,one,lt⟩ | step
    · have eq : i = z := mem_singleton.mp (one ▸ hi : i ∈ ({z} : Finset V))
      subst z
      have no : i ∉ F := fun hf => lt.not_ge (self_charge f sub (si hi) (diag i (si hi) hf))
      rw [budget,ite_eq_left ⟨no,card_eq_one.mpr ⟨i,one⟩⟩]
      exact sub_nonneg.mpr (paid f many bat (si hi))
    · rw [budget_many P F many]
      linarith only [budget_le (H := H) P F fa hi,step]
  · next miss =>
    have low := score_avoid f best.ge sub sa ca miss hi
    have drop := mul_le_mul_of_nonneg_left low P.pos.le
    have cap := bat.bound
    have nn := mul_nonneg P.bpos.le (scale_nn (H := A) fa ⟨i,(mem_inter.mp hi).1⟩)
    rw [budget_many P F many]
    rw [mul_add,P.factor_eq] at drop
    have small := budget_le (H := A) P F fa hi
    rw [P.factor_eq] at small ⊢
    linarith only [small,nn,cap,drop]

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Param.one_le
#print axioms TreeSearch.Parametric.Param.pos
#print axioms TreeSearch.Parametric.budget
#print axioms TreeSearch.Parametric.reserve
#print axioms TreeSearch.Parametric.budget_le
#print axioms TreeSearch.Parametric.budget_many
#print axioms TreeSearch.Parametric.paid
#print axioms TreeSearch.Parametric.self_charge
#print axioms TreeSearch.Parametric.next_paid
