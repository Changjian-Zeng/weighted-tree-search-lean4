import Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type}

def Loose (g : Geo V) (w : V → ℝ) (H : Finset V) (W B δ : ℝ) (x : V → V → ℝ) : Prop :=
  (∀ i ∈ H, cost w (x i) H ≤ B + δ * W) ∧
  ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 - δ ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

def moveOne (owner : V → V) (a : V → ℝ) (i t : V) : ℝ :=
  if i = owner t then a t else 0

def moveRow (w : V → ℝ) (W : ℝ) (i : V) : V → V → ℝ :=
  moveOne (fun _ => i) (fun t => -(w t / W))

def moveMin (x : V → V → ℝ) (i j t : V) : V :=
  if x i t ≤ x j t then i else j

def movePath (g : Geo V) (x : V → V → ℝ) (i j : V) : V → V → ℝ :=
  moveOne (moveMin x i j) (fun t => if t ∈ g.p i j then 1 else 0)

/-- The test and the chosen direction depend on x alone, including ties. -/
def OnlyMove (g : Geo V) (w : V → ℝ) (H : Finset V) (W B δ : ℝ)
    (x d : V → V → ℝ) : Prop :=
  (∃ i ∈ H, B + δ * W < cost w (x i) H ∧ d = moveRow w W i) ∨
  (∃ i ∈ H, ∃ j ∈ H, i ≠ j ∧
    (∑ t ∈ g.p i j, min (x i t) (x j t)) < 1 - δ ∧ d = movePath g x i j)

variable {g : Geo V} {w : V → ℝ} {H : Finset V} {W B δ : ℝ} {x d : V → V → ℝ}

theorem move_exists (bad : ¬ Loose g w H W B δ x) : ∃ d, OnlyMove g w H W B δ x d := by
  by_contra no
  apply bad
  constructor
  · intro i hi
    exact le_of_not_gt fun h => no ⟨_, Or.inl ⟨i, hi, h, rfl⟩⟩
  · intro i hi j hj hne
    exact le_of_not_gt fun h => no ⟨_, Or.inr ⟨i, hi, j, hj, hne, h, rfl⟩⟩

theorem moveOne_norm {owner : V → V} {a : V → ℝ}
    (ho : ∀ t ∈ H, owner t ∈ H) (ha : ∀ t ∈ H, (a t)^2 ≤ 1) :
    (∑ i ∈ H, ∑ t ∈ H, (moveOne owner a i t)^2) ≤ (H.card : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ H, (1 : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      rw [sum_eq_single_of_mem (owner t) (ho t ht)]
      · rw [moveOne, ite_eq_left rfl]
        exact ha t ht
      · intro i _ hi
        simp [moveOne, hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem moveOne_eval {owner : V → V} (ho : ∀ t ∈ H, owner t ∈ H)
    (a : V → ℝ) (x y : V → V → ℝ) :
    (∑ i ∈ H, ∑ t ∈ H, moveOne owner a i t * (y i t - x i t)) =
      ∑ t ∈ H, a t * (y (owner t) t - x (owner t) t) := by
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_eq_single_of_mem (owner t) (ho t ht)]
  · rw [moveOne, ite_eq_left rfl]
  · intro i _ hi
    rw [moveOne, ite_eq_right hi, zero_mul]

theorem moveMin_mem {i j : V} (hi : i ∈ H) (hj : j ∈ H) (x : V → V → ℝ) (t : V) :
    moveMin x i j t ∈ H := by
  unfold moveMin
  split
  · exact hi
  · exact hj

theorem moveMin_gain (x y : V → V → ℝ) (i j t : V) :
    min (y i t) (y j t) - min (x i t) (x j t) ≤
      y (moveMin x i j t) t - x (moveMin x i j t) t := by
  by_cases h : x i t ≤ x j t
  · rw [moveMin, ite_eq_left h, min_eq_left h]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [moveMin, ite_eq_right h, min_eq_right (le_of_not_ge h)]
    exact sub_le_sub (min_le_right _ _) le_rfl

theorem direction (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (move : OnlyMove g w H W B δ x d) :
    (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) ≤ (H.card : ℝ) ∧
    ∀ y, Feasible g w y H → (∀ i ∈ H, cost w (y i) H ≤ B) →
      δ ≤ ∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t) := by
  rcases move with ⟨i, hi, bad, rfl⟩ | ⟨i, hi, j, hj, hne, bad, rfl⟩
  · constructor
    · unfold moveRow
      refine moveOne_norm (fun _ _ => hi) ?_
      intro t ht
      rw [neg_sq, sq]
      have h1 := (div_le_one hp).mpr (hm t ht)
      exact (mul_le_of_le_one_right (div_nonneg (hw t).le hp.le) h1).trans h1
    · intro y _ hy
      unfold moveRow
      rw [moveOne_eval (fun _ _ => hi)]
      calc
        δ ≤ (cost w (x i) H - cost w (y i) H) / W :=
          (le_div_iff₀ hp).mpr (by linarith only [bad, hy i hi])
        _ = _ := by
          unfold cost
          rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun t _ => ?_
          rw [div_eq_mul_inv]
          ring
  · have ho : ∀ t ∈ H, moveMin x i j t ∈ H := fun t _ => moveMin_mem hi hj x t
    constructor
    · unfold movePath
      refine moveOne_norm ho ?_
      intro t _
      split <;> norm_num
    · intro y hy _
      unfold movePath
      rw [moveOne_eval ho]
      calc
        δ ≤ ∑ t ∈ g.p i j, (min (y i t) (y j t) - min (x i t) (x j t)) := by
          rw [sum_sub_distrib]
          linarith only [bad, hy.sep i hi j hj hne]
        _ ≤ ∑ t ∈ g.p i j, (if t ∈ g.p i j then (1 : ℝ) else 0) *
            (y (moveMin x i j t) t - x (moveMin x i j t) t) := by
          refine sum_le_sum fun t ht => ?_
          rw [ite_eq_left ht, one_mul]
          exact moveMin_gain x y i j t
        _ = _ := by
          refine sum_subset (hc hi hj) fun t _ ht => ?_
          rw [ite_eq_right ht, zero_mul]

end TreeSearch

#print axioms TreeSearch.Loose
#print axioms TreeSearch.moveOne
#print axioms TreeSearch.moveRow
#print axioms TreeSearch.moveMin
#print axioms TreeSearch.movePath
#print axioms TreeSearch.OnlyMove
#print axioms TreeSearch.move_exists
#print axioms TreeSearch.moveOne_norm
#print axioms TreeSearch.moveOne_eval
#print axioms TreeSearch.moveMin_mem
#print axioms TreeSearch.moveMin_gain
#print axioms TreeSearch.direction
