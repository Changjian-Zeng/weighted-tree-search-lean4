import FreeGrid
import PriceUnits

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The same feasible rows can be billed in cleared integer units. -/
theorem free_cleared_mem (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    {D : ℝ} (hD : D ∈ fractionalFree h (rationalPrice p d)) :
    (priceDenominator d : ℝ) * D ∈ fractionalFree h (fun t => (clearedPrice p d t : ℝ)) := by
  obtain ⟨hn,x,f,cap⟩ := hD
  have hc : 0 ≤ (priceDenominator d : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg hc hn,x,f,fun i hi => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cap i hi) hc)
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by simp only [clearedPrice_eq p d hd, mul_assoc]

/-- Run the integer construction once. Its certificates use the cleared
    prices, while the guarantees use the original rational prices. -/
theorem free_rational_12 (h : G.IsTree) (r : FreeRounder (treeGeo h))
    (p d : V → ℕ) (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    let n := Fintype.card V
    ∃ (N : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V) (M : ℕ),
      (∀ A ∈ activeBlocks h w, FreeIntegerBlock h (clearedPrice p d) A 106 (N A) (T A)) ∧
      2^M ≤ 2*(106*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(106^2*A.card^3+1)) ≤ (M+1)*n*(106^2*n^2+1) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w := by
  let w := rationalPrice p d
  let u := fun t => (clearedPrice p d t : ℝ)
  have hw (t : V) : 0 ≤ w t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu (t : V) : 0 ≤ u t := Nat.cast_nonneg _
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have hz : zeroVerts u = zeroVerts w := by
    ext i
    simp only [zeroVerts, mem_filter, mem_univ, true_and, u, clearedPrice_eq p d hd,
      mul_eq_zero, hc.ne', false_or, w]
  have ha : activeBlocks h u = activeBlocks h w := by unfold activeBlocks; rw [hz]
  obtain ⟨N,T,Q,M,run,blocks,depth,budget,valid,_,_⟩ := free_integer_12 h r (clearedPrice p d)
  have sc := run.2
  rw [ha] at blocks budget
  rw [hz] at sc
  have lp : worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w := by
    rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 12)]
    refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
    intro D hD
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 12), mul_comm]
    have hD' := free_cleared_mem h p d hd hD
    have cost' := (freeSearch_budget h hu (by decide : 1 < (106:ℕ)) run hD').2
    rw [freeFactor_12, clearedPrice_worst p d hd (tree_nonempty h) Q, mul_left_comm (12:ℝ)] at cost'
    exact (mul_le_mul_iff_right₀ hc).mp cost'
  exact ⟨N,T,Q,M,blocks,depth,budget,sc,valid,lp,
    lp.trans (mul_le_mul_of_nonneg_left (lp_free_lower h hw).2 (by norm_num))⟩

end TreeSearch

#print axioms TreeSearch.free_cleared_mem
#print axioms TreeSearch.free_rational_12
