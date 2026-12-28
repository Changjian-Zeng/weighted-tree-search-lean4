import Basic

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TreeSearch
open Finset
open scoped Classical
variable {V : Type}

def clamp (i t : V) (a : ℝ) := if i = t then (1:ℝ) else max 0 (min 1 a)
def update (x d : V → V → ℝ) (η : ℝ) (i t : V) := clamp i t (x i t + η * d i t)
def energy (H : Finset V) (x y : V → V → ℝ) :=
  ∑ i ∈ H, ∑ t ∈ H, (x i t - y i t)^2

theorem update_box (x d : V → V → ℝ) (η : ℝ) (i t : V) :
    0 ≤ update x d η i t ∧ update x d η i t ≤ 1 := by
  unfold update clamp
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem update_diag (x d : V → V → ℝ) (η : ℝ) (i : V) :
    update x d η i i = 1 := by
  simp [update, clamp]

theorem clamp_square (i t : V) (a b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1)
    (hd : i = t → b = 1) : (clamp i t a - b)^2 ≤ (a - b)^2 := by
  unfold clamp
  split
  · next h =>
      rw [hd h, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  · rcases le_total a 0 with ha | ha
    · rw [max_eq_left ((min_le_right _ _).trans ha)]
      nlinarith only [sq_nonneg a, mul_nonpos_of_nonpos_of_nonneg ha hb.1]
    · rcases le_total a 1 with ha' | ha'
      · rw [min_eq_right ha', max_eq_right ha]
      · rw [min_eq_left ha', max_eq_right zero_le_one]
        nlinarith only [sq_nonneg (a-1),
          mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb.2)]

theorem descent {H : Finset V} {x y d : V → V → ℝ} {η δ : ℝ}
    (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1) (diag : ∀ i ∈ H, y i i = 1) (pos : 0 < η)
    (norm : η * (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) ≤ δ)
    (sep : δ ≤ ∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t)) :
    energy H (update x d η) y + η * δ ≤ energy H x y := by
  have hs : energy H (update x d η) y ≤ energy H x y +
      η^2 * (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) -
      (2*η) * (∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t)) := by
    unfold energy
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun t _ => ?_
    refine (clamp_square i t (x i t + η * d i t) (y i t) (hy i t) ?_).trans ?_
    · rintro rfl
      exact diag i hi
    · apply le_of_eq
      ring
  linarith only [hs, mul_le_mul_of_nonneg_left norm pos.le,
    mul_le_mul_of_nonneg_left sep pos.le]

end TreeSearch
#print axioms TreeSearch.clamp
#print axioms TreeSearch.update
#print axioms TreeSearch.energy
#print axioms TreeSearch.update_box
#print axioms TreeSearch.update_diag
#print axioms TreeSearch.clamp_square
#print axioms TreeSearch.descent
