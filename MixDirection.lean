import MixLiftLP
import PrefixSearch

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

/-- Non-retained columns carry zero prices and are projected to zero on
every target row. The energy is computed in the full ambient square. -/
def masked (w : V → ℝ) (J : Finset V) (t : V) : ℝ := if t ∈ J then w t else 0

def Pass (g : Geo V) (w : V → ℝ) (H I : Finset V) (W B δ : ℝ) (x : V → V → ℝ) : Prop :=
  (∀ i ∈ I, cost w (x i) H ≤ B + δ * W) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 - δ ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

def Move (g : Geo V) (w : V → ℝ) (H I : Finset V) (W B δ : ℝ)
    (x d : V → V → ℝ) : Prop :=
  (∃ i ∈ I, B + δ * W < cost w (x i) H ∧ d = moveRow w W i) ∨
  (∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
    (∑ t ∈ g.p i j, min (x i t) (x j t)) < 1 - δ ∧ d = movePath g x i j)

theorem Move.ambient (m : Move g w H I W B δ x d) (si : I ⊆ H) :
    OnlyMove g w H W B δ x d := by
  rcases m with ⟨i,hi,p⟩|⟨i,hi,j,hj,p⟩
  · exact Or.inl ⟨i,si hi,p⟩
  exact Or.inr ⟨i,si hi,j,si hj,p⟩

theorem move_exists (bad : ¬ Pass g w H I W B δ x) : ∃ d, Move g w H I W B δ x d := by
  by_contra no
  apply bad
  constructor
  · intro i hi
    exact le_of_not_gt fun h => no ⟨_, Or.inl ⟨i, hi, h, rfl⟩⟩
  · intro i hi j hj hne
    exact le_of_not_gt fun h => no ⟨_, Or.inr ⟨i, hi, j, hj, hne, h, rfl⟩⟩

/-- The direction argument only needs the path constraints of the comparator. -/
theorem direction (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (move : Move g w H I W B δ x d) :
    (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) ≤ (H.card : ℝ) ∧
    ∀ y, Mixed.Rows g I J F y → (∀ i ∈ I, cost w (y i) H ≤ B) →
      δ ≤ ∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t) := by
  rcases move with ⟨i, hi, bad, rfl⟩ | ⟨i, hi, j, hj, hne, bad, rfl⟩
  · constructor
    · unfold moveRow
      refine moveOne_norm (fun _ _ => si hi) ?_
      intro t ht
      rw [neg_sq, sq]
      have h1 := (div_le_one hp).mpr (hm t ht)
      exact (mul_le_of_le_one_right (div_nonneg (hw t) hp.le) h1).trans h1
    · intro y _ hy
      unfold moveRow
      rw [moveOne_eval (fun _ _ => si hi)]
      calc
        δ ≤ (cost w (x i) H - cost w (y i) H) / W :=
          (le_div_iff₀ hp).mpr (by linarith only [bad, hy i hi])
        _ = _ := by
          unfold cost
          rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun t _ => ?_
          rw [div_eq_mul_inv]
          ring
  · have ho : ∀ t ∈ H, moveMin x i j t ∈ H := fun t _ => moveMin_mem (si hi) (si hj) x t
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
          refine sum_subset (hc (si hi) (si hj)) fun t _ ht => ?_
          rw [ite_eq_right ht, zero_mul]


def seed (I F : Finset V) (i t : V) : ℝ :=
  if i ∈ I ∧ i ∈ F ∧ i = t then 1 else 0

def update (I J F : Finset V) (x d : V → V → ℝ) (η : ℝ) (i t : V) : ℝ :=
  if i ∈ I ∧ t ∉ J then 0 else
  if i ∈ I ∧ i ∈ F ∧ i = t then 1 else freeUpdate x d η i t

structure Fixed (I J F : Finset V) (x : V → V → ℝ) : Prop where
  nn : ∀ i t, 0 ≤ x i t
  off : ∀ i ∈ I, ∀ t, t ∉ J → x i t = 0
  diag : ∀ i ∈ I, i ∈ F → x i i = 1

theorem seed_fixed (keep : I ∩ F ⊆ J) : Fixed I J F (seed I F) := by
  refine ⟨fun i t => by unfold seed; split <;> norm_num,?_,fun i hi hf => ite_eq_left ⟨hi,hf,rfl⟩⟩
  intro i hi t ht
  unfold seed
  apply ite_eq_right
  rintro ⟨_,hf,rfl⟩
  exact ht (keep (mem_inter.mpr ⟨hi,hf⟩))

theorem update_fixed (keep : I ∩ F ⊆ J) : Fixed I J F (update I J F x d η) := by
  refine ⟨?_,fun i hi t ht => ite_eq_left ⟨hi,ht⟩,?_⟩
  · intro i t
    unfold update
    split
    · exact le_rfl
    split
    · exact zero_le_one
    exact (freeUpdate_box _ _ _ _ _).1
  intro i hi hf
  simp [update,hi,hf,keep (mem_inter.mpr ⟨hi,hf⟩)]

theorem progress (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W) (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : Mixed.Rows g I J F y) (cap : ∀ i ∈ I, cost w (y i) H ≤ B₀)
    (step : Move g w H I W B₀ δ x d) :
    energy H (update I J F x d η) y + η * δ ≤ energy H x y := by
  obtain ⟨size,gain⟩ := direction (J := J) (F := F) hc si hw hp hm step
  refine le_trans (add_le_add_left ?_ _) (freeDescent (fun i t => ⟨fy.nn i t,fy.ub i t⟩)
    he ((mul_le_mul_of_nonneg_left size he.le).trans hn) (gain y fy cap))
  refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  unfold update
  split
  · next h =>
    rw [fy.off i h.1 t h.2,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  split
  · next h =>
    have heq : y i t = 1 := h.2.2 ▸ fy.diag i h.1 h.2.1
    rw [heq,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  exact le_rfl

end TreeSearch.Projected

#print axioms TreeSearch.Projected.masked
#print axioms TreeSearch.Projected.Pass
#print axioms TreeSearch.Projected.Move
#print axioms TreeSearch.Projected.Move.ambient
#print axioms TreeSearch.Projected.move_exists
#print axioms TreeSearch.Projected.direction
#print axioms TreeSearch.Projected.seed
#print axioms TreeSearch.Projected.update
#print axioms TreeSearch.Projected.Fixed
#print axioms TreeSearch.Projected.seed_fixed
#print axioms TreeSearch.Projected.update_fixed
#print axioms TreeSearch.Projected.progress
