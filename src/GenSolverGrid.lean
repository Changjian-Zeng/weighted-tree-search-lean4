import MixSolve
import GenStandardGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {H I J F : Finset V} {p : V → ℕ}
    {B δ : ℝ} {x y d : V → V → ℝ} {U k j n : ℕ}

/-- Every forced coordinate is either zero or one. -/
theorem seed_grid (I F : Finset V) (D : ℕ) : GridBox D (seed I F) := by
  intro i t
  unfold seed
  split
  · exact ⟨zero_le_one,le_rfl,grid_one D⟩
  exact ⟨le_rfl,zero_le_one,grid_zero D⟩

/-- Masking the legal prices preserves integrality. The unforced update
has the same denominator as in the ambient free projection. -/
theorem update_grid (ne : H.Nonempty) (si : I ⊆ H) (hk : 1 < k) (hu : 0 < U)
    (step : Move g (masked (fun t => (p t : ℝ)) J) H I (U : ℝ) B δ x d)
    (hx : GridBox (k*H.card*U) x) :
    GridBox (k*H.card*U) (update I J F x d (1 / ((k:ℝ)*H.card))) := by
  let v := fun t => if t ∈ J then p t else 0
  have eq : masked (fun t => (p t : ℝ)) J = (fun t => (v t : ℝ)) := by
    funext t
    by_cases h : t ∈ J <;> simp [masked,v,h]
  rw [eq] at step
  intro i t
  unfold update
  split
  · exact ⟨le_rfl,zero_le_one,grid_zero _⟩
  split
  · exact ⟨zero_le_one,le_rfl,grid_one _⟩
  exact freeGrid_update ne hk hu (step.ambient si) hx i t

theorem probe_grid (ne : H.Nonempty) (si : I ⊆ H) (hk : 1 < k) (hu : 0 < U)
    (run : Probe g (masked (fun t => (p t : ℝ)) J) H I J F (U : ℝ) B δ
      (1 / ((k:ℝ)*H.card)) n x (some y)) (hx : GridBox (k*H.card*U) x) :
    GridBox (k*H.card*U) y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept _ => exact hx
  | succ n ih =>
    cases run with
    | accept _ => exact hx
    | advance step tail => exact ih tail (update_grid ne si hk hu step hx)

/-- The projection uses the masked integer prices. Subsequent rounding
can use any integer price extension, including penalties on illegal columns.
For the mixed construction the accuracy argument k here is twice the
accuracy index of the comparison theorem. -/
theorem solve_grid {P : Parametric.Param} {d : ℕ} (gp : Parametric.GridParam P d)
    (ne : H.Nonempty) (si : I ⊆ H) (hk : 1 < k) (hu : 0 < U)
    (sol : Solve g (masked (fun t => (p t : ℝ)) J) H I J F (U : ℝ) k j x n) :
    let D := k*H.card*U
    let E := (k-1)*D
    let y := inflate x (1/(k:ℝ))
    GridBox D x ∧ GridBox E y ∧
      ∀ v : V → ℕ, Parametric.PrefixGrid P g v d E y := by
  have hx := probe_grid ne si hk hu (accepted sol) (seed_grid _ _ _)
  have hy := grid_inflate hk hx
  have he := Nat.mul_pos (Nat.sub_pos_of_lt hk)
    (Nat.mul_pos (Nat.mul_pos (lt_trans Nat.zero_lt_one hk) (card_pos.mpr ne)) hu)
  exact ⟨hx,hy,fun _ => Parametric.prefix_grid gp (fun i t => (hy i t).2.2) he⟩

end TreeSearch.Projected

#print axioms TreeSearch.Projected.seed_grid
#print axioms TreeSearch.Projected.update_grid
#print axioms TreeSearch.Projected.probe_grid
#print axioms TreeSearch.Projected.solve_grid
