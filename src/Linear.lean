import Basic

set_option autoImplicit false
noncomputable section
namespace TreeSearch
open Finset TreeFlow
open scoped Classical
variable {V : Type} {g : Geo V} {w : V → ℝ} {H : Finset V} {x : V → V → ℝ}

structure LinearRows (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H : Finset V)
    (y : V → V → V → ℝ) : Prop where
  pos : ∀ t, 0 < w t
  nn : ∀ i t, 0 ≤ x i t
  diag : ∀ i ∈ H, x i i = 1
  aux : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∀ t ∈ g.p i j,
    0 ≤ y i j t ∧ y i j t ≤ x i t ∧ y i j t ≤ x j t
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, y i j t

theorem linear_iff : (∃ y, LinearRows g w x H y) ↔ Feasible g w x H := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨h.pos,h.nn,h.diag,?_⟩
    intro i hi j hj hij
    apply (h.sep i hi j hj hij).trans
    refine sum_le_sum fun t ht => ?_
    exact le_min (h.aux i hi j hj hij t ht).2.1 (h.aux i hi j hj hij t ht).2.2
  · intro h
    refine ⟨fun i j t => min (x i t) (x j t), h.pos, h.nn, h.diag, ?_, h.sep⟩
    intro i _ j _ _ t _
    exact ⟨le_min (h.nn i t) (h.nn j t),min_le_left _ _,min_le_right _ _⟩

end TreeSearch
#print axioms TreeSearch.LinearRows
#print axioms TreeSearch.linear_iff
