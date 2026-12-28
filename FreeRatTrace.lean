import FreeUnits
import FreeRational

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {k n b : ℕ} {Q : V → Finset V}

/-- Changing the unit of account scales every restricted row by the same factor. -/
theorem freeRat_cost (p d : V → ℕ) (hd : ∀ i, 0 < d i) (v : V → ℝ) (A : Finset V) :
    cost (fun t => (clearedPrice p d t : ℝ)) v A =
      (priceDenominator d : ℝ) * cost (rationalPrice p d) v A := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by simp only [clearedPrice_eq p d hd, mul_assoc]

/-- Every budget in cleared units converts back to an original-price budget using
    exactly the same matrix. This direction does not require an optimum witness. -/
theorem freeRat_unscale (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    {D : ℝ} (hD : D ∈ fractionalFree h (fun t => (clearedPrice p d t : ℝ))) :
    D / (priceDenominator d : ℝ) ∈ fractionalFree h (rationalPrice p d) := by
  obtain ⟨hn,x,f,cap⟩ := hD
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  refine ⟨div_nonneg hn hc.le,x,f,fun i hi => ?_⟩
  rw [le_div_iff₀ hc,mul_comm,← freeRat_cost p d hd]
  exact cap i hi

theorem freeRat_lp (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i) :
    LP_free h (fun t => (clearedPrice p d t : ℝ)) =
      (priceDenominator d : ℝ) * LP_free h (rationalPrice p d) := by
  let w := rationalPrice p d
  let u := fun t => (clearedPrice p d t : ℝ)
  have hw (t : V) : 0 ≤ w t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu (t : V) : 0 ≤ u t := Nat.cast_nonneg _
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hc]
    refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
    intro D hD
    rw [div_le_iff₀ hc,mul_comm]
    exact csInf_le (show BddBelow (fractionalFree h u) from ⟨0,fun _ hd' => hd'.1⟩)
      (free_cleared_mem h p d hd hD)
  · refine le_csInf ⟨_,opt_id_mem_free h hu⟩ ?_
    intro D hD
    rw [mul_comm, ← le_div_iff₀ hc]
    exact csInf_le (show BddBelow (fractionalFree h w) from ⟨0,fun _ hd' => hd'.1⟩)
      (freeRat_unscale h p d hd hD)

/-- One integer construction, with its actual block projections, prefix grids,
    recursive traces and counts. All global guarantees use the rational prices. -/
theorem free_rational_trace_12 (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    let n := Fintype.card V
    ∃ (N B : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V) (M : ℕ),
      (∀ A ∈ activeBlocks h w, FreeUnitsBlock h (clearedPrice p d) A 106 (N A) (B A) (T A)) ∧
      (∑ A ∈ activeBlocks h w, B A) ≤ n ∧ 2^M ≤ 2*(106*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(106^2*A.card^3+1)) ≤ (M+1)*n*(106^2*n^2+1) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 12 * worst w univ P (tree_nonempty h) := by
  let w := rationalPrice p d
  let u := fun t => (clearedPrice p d t : ℝ)
  have hw (t : V) : 0 ≤ w t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have hz : zeroVerts u = zeroVerts w := by
    ext i
    simp only [zeroVerts, mem_filter, mem_univ, true_and, u, clearedPrice_eq p d hd,
      mul_eq_zero, hc.ne', false_or, w]
  have ha : activeBlocks h u = activeBlocks h w := by unfold activeBlocks; rw [hz]
  obtain ⟨N,B,T,Q,M,blocks,calls,depth,budget,sc,valid,lp,_,allP⟩ :=
    free_integer_trace_12 h (clearedPrice p d)
  rw [ha] at blocks calls budget
  rw [hz] at sc
  rw [freeRat_lp h p d hd,clearedPrice_worst p d hd (tree_nonempty h) Q,
    mul_left_comm (12:ℝ)] at lp
  have bound := (mul_le_mul_iff_right₀ hc).mp lp
  exact ⟨N,B,T,Q,M,blocks,calls,depth,budget,sc,valid,bound,
    bound.trans (mul_le_mul_of_nonneg_left (lp_free_lower h hw).2 (by norm_num)),
    fun P hp => (clearedPrice_compare_iff p d hd (tree_nonempty h) Q P 12).mp (allP P hp)⟩

/-- A cleared-price projection competes with the original global free LP on
    every target of the block. No comparison matrix is an input to the run. -/
theorem freeRat_matrix (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    (ha : A ∈ activeBlocks h (rationalPrice p d)) (hk : 1 < k)
    {W : ℝ} {j : ℕ} {x : V → V → ℝ}
    (top : Peak (posStar G (fun t => (clearedPrice p d t : ℝ)) A) A W)
    (s : FreeSolve (treeGeo h) (posStar G (fun t => (clearedPrice p d t : ℝ)) A) A W k j x n) :
    ∀ i ∈ A, cost (rationalPrice p d)
      (freeMatrix G (fun t => (clearedPrice p d t : ℝ)) A k x i) A ≤
        matrixFactor k * LP_free h (rationalPrice p d) := by
  let w := rationalPrice p d
  let u := fun t => (clearedPrice p d t : ℝ)
  have hw (t : V) : 0 ≤ w t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu (t : V) : 0 ≤ u t := Nat.cast_nonneg _
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
  have hp (t : V) (ht : t ∈ A) : 0 < u t := by
    unfold u
    rw [clearedPrice_eq p d hd]
    exact mul_pos hc (pos hw t ht)
  have pay := (freeMatrix_sound h hu cv many hp hk top s).2.2
  intro i hi
  rw [mul_comm, ← div_le_iff₀ (matrixFactor_pos hk)]
  refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
  intro D hD
  rw [div_le_iff₀ (matrixFactor_pos hk),mul_comm]
  obtain ⟨_,z,f,cap⟩ := free_cleared_mem h p d hd hD
  have bound := pay z _ (f.restrict (subset_univ A))
    (fun t _ => (f.mono hu t (subset_univ A)).trans (cap t (mem_univ t))) i hi
  rw [freeRat_cost p d hd,mul_left_comm (matrixFactor k)] at bound
  exact (mul_le_mul_iff_right₀ hc).mp bound

/-- Expand a block certificate with rational row bounds for its very same
    matrix and policy. D' is the common matrix denominator. Restricted costs
    in the original units use the extra denominator from the input prices. -/
theorem freeRat_block (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    (ha : A ∈ activeBlocks h (rationalPrice p d)) (hk : 1 < k)
    (run : FreeUnitsBlock h (clearedPrice p d) A k n b Q) :
    let a := clearedPrice p d
    let w := rationalPrice p d
    let u := fun t => (a t : ℝ)
    ∃ (W : ℕ), ∃ j x,
      let D := k*A.card*W
      let D' := (k-1)*D
      let y := freeMatrix G u A k x
      0 < W ∧ Peak (posStar G u A) A W ∧
      FreeSolve (treeGeo h) (posStar G u A) A W k j x n ∧ 2^n ≤ 2*(k*A.card)+1 ∧
      GridBox D x ∧ GridBox D' (inflate x (1/(k:ℝ))) ∧ GridBox D' y ∧
      P12.PrefixGrid (treeGeo h) a D' y ∧ P12.PrefixGrid (treeGeo h) (blockPriceNat a A) D' y ∧
      FreeRows (treeGeo h) y A ∧ P12.Trace (treeGeo h) (blockPrice u A) y false A A Q b ∧
      b ≤ A.card ∧ SearchId (treeGeo h) A Q ∧
      (∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (y i) A) ∧
      (∀ i ∈ A, cost w (y i) A ≤ matrixFactor k * LP_free h w) ∧
      (∀ i S, OnGrid (D' * priceDenominator d) (cost w (y i) S)) ∧
      ∀ L : V → ℕ, (∀ t, p t < 2 ^ L t) → (∀ t, d t < 2 ^ L t) →
        priceDenominator d ≤ 2^(∑ t, L t) ∧ W ≤ 2^(∑ t, L t) ∧
        D' ≤ (k-1)*(k*A.card*2^(∑ t, L t)) := by
  obtain ⟨W,j,x,hW,top,s,probes,gx,gi,gy,pg,pg',rows,tr,count,valid,pay⟩ := run
  have hc : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  refine ⟨W,j,x,hW,top,s,probes,gx,gi,gy,pg,pg',rows,tr,count,valid,?_,
    freeRat_matrix h p d hd ha hk top s,?_,?_⟩
  · intro i hi
    have bill := pay i hi
    rw [clearedPrice_sum p d hd, freeRat_cost p d hd, mul_left_comm (35/3:ℝ)] at bill
    exact (mul_le_mul_iff_right₀ hc).mp bill
  · intro i S
    obtain ⟨m,hm⟩ := pg.rows i S
    rw [freeRat_cost p d hd] at hm
    exact ⟨m,by rw [Nat.cast_mul,mul_assoc]; exact hm⟩
  · intro L hp hd'
    obtain ⟨t,ht,eq⟩ := top.1
    have cap : (W:ℝ) ≤ (clearedPrice p d t : ℝ) := eq.ge.trans (posStar_le_self ht)
    have hle : W ≤ clearedPrice p d t := by exact_mod_cast cap
    have hmax := hle.trans (clearedPrice_le_pow_sum p d L hp hd' t)
    exact ⟨priceDenominator_le_pow_sum d L hd',hmax,
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmax)⟩

end TreeSearch

#print axioms TreeSearch.freeRat_cost
#print axioms TreeSearch.freeRat_unscale
#print axioms TreeSearch.freeRat_lp
#print axioms TreeSearch.free_rational_trace_12
#print axioms TreeSearch.freeRat_matrix
#print axioms TreeSearch.freeRat_block
