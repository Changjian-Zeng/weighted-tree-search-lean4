import TwelveSearch

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12

variable {V : Type} {g : Geo V} {w : V → ℝ} {x y : V → V → ℝ}
    {A : Finset V} {k j n : ℕ} {W D : ℝ}

/-- The common solver factor for both search objectives. -/
theorem factor_formula (k : ℕ) :
    freeFactor k = (35/3:ℝ) * ((k:ℝ)+2) / ((k:ℝ)-1) := by
  unfold freeFactor matrixFactor
  ring

/-- This threshold concerns the certified expression as a function of k. -/
theorem factor_le_twelve_iff (hk : 1 < k) : freeFactor k ≤ 12 ↔ 106 ≤ k := by
  have kp : (1:ℝ) < k := by exact_mod_cast hk
  rw [factor_formula, div_le_iff₀ (sub_pos.mpr kp)]
  constructor
  · intro h
    have h' : (106:ℝ) ≤ k := by linarith only [h]
    exact_mod_cast h'
  · intro h
    have h' : (106:ℝ) ≤ k := by exact_mod_cast h
    linarith only [h']

theorem least_parameter_twelve : IsLeast {k : ℕ | 1 < k ∧ freeFactor k ≤ 12} 106 := by
  refine ⟨⟨by decide,freeFactor_12.le⟩,?_⟩
  exact fun _ h => (factor_le_twelve_iff h.1).mp h.2

/-- Each accepted hitting matrix competes with every feasible row budget.
    The comparison matrix can have entries above one. -/
theorem hitting_matrix_param (cv : Conv g A) (ne : A.Nonempty) (hk : 1 < k)
    (top : Peak w A W) (s : Solve g w A W k j x n) (f : Feasible g w y A)
    (cap : ∀ i ∈ A, cost w (y i) A ≤ D) :
    ∀ i ∈ A, cost w (inflate x (1/(k:ℝ)) i) A ≤ matrixFactor k * D := by
  have hd : W ≤ D := by
    obtain ⟨i,hi,eq⟩ := top.1
    exact eq.ge.trans ((f.billSelf hi).trans (cap i hi))
  obtain ⟨z,fz,box,hcost⟩ := pref_hit_box f
  have hu := price_upper cv f.pos (top_positive f.pos top) top.2 ne hk s fz box
    (fun i hi => (hcost i).trans (cap i hi)) hd
  have ratio := ratio_arith hk hd hu
  have eq : factor k = 16 * matrixFactor k := by unfold factor matrixFactor; ring
  rw [eq] at ratio
  intro i hi
  have bill := (test_pass f.pos hk (accepted s)).2 i hi
  linarith only [bill,ratio]

variable [Fintype V] {G : SimpleGraph V}

/-- The projection and the counted mandatory trace share the same inflated
    matrix. The strategy is independent of the comparison LP witness. -/
theorem hitting_param (h : G.IsTree) (hw : ∀ t, 0 < w t) (hk : 1 < k) :
    let N := Fintype.card V
    ∃ W j x n Q b, Peak w univ W ∧ Solve (treeGeo h) w univ W k j x n ∧
      2^n ≤ 2*(k*N)+1 ∧
      (n+1)*(k^2*N^3+1) ≤ (2*(k*N)+1)*(k^2*N^3+1) ∧
      Trace (treeGeo h) w (inflate x (1/(k:ℝ))) true univ univ Q b ∧ b ≤ N ∧
      Search (treeGeo h) univ Q ∧
      (∀ i ∈ (univ : Finset V),
        (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (inflate x (1/(k:ℝ)) i) univ) ∧
      (∀ i ∈ (univ : Finset V), cost w (inflate x (1/(k:ℝ)) i) univ ≤ matrixFactor k * LP h w) ∧
      worst w univ Q (tree_nonempty h) ≤ freeFactor k * LP h w ∧
      worst w univ Q (tree_nonempty h) ≤ freeFactor k * OPT h w ∧
      ∀ P, Search (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ freeFactor k * worst w univ P (tree_nonempty h) := by
  have ne := tree_nonempty h
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ w ne
  have top : Peak w univ (w u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  obtain ⟨j,x,n,s⟩ := solve_total (tree_conv h) hw (hw u) hmax ne hk
  have f := (test_pass hw hk (accepted s)).1
  have rows : Rows (treeGeo h) w (inflate x (1/(k:ℝ))) univ := ⟨hw,f.nn,f.sep⟩
  obtain ⟨Q,b,run,count,hs,pay⟩ := rounded true rows (tree_conv h) ne (fun _ => f.diag)
  rw [card_univ] at count
  have probes := probe_bound s
  rw [card_univ] at probes
  have matrix (i : V) (hi : i ∈ (univ : Finset V)) :
      cost w (inflate x (1/(k:ℝ)) i) univ ≤ matrixFactor k * LP h w :=
    pref_hit_inf h hw (matrixFactor_pos hk)
      (fun fy cap => hitting_matrix_param (tree_conv h) ne hk top s fy cap i hi)
  have lp : worst w univ Q ne ≤ freeFactor k * LP h w := by
    rw [freeFactor,mul_assoc]
    exact worst_upper ne fun i hi =>
      (pay i hi).trans (mul_le_mul_of_nonneg_left (matrix i hi) (by norm_num))
  have opt := lp.trans (mul_le_mul_of_nonneg_left (lp_opt h hw).1 (freeFactor_pos hk).le)
  exact ⟨w u,j,x,n,Q,b,top,s,probes,
    Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).trans_le probes),
    run,count,hs,pay,matrix,lp,opt,fun _ hp =>
      opt.trans (mul_le_mul_of_nonneg_left (min_expense h hw hp) (freeFactor_pos hk).le)⟩

/-- The identification run includes all active block projections, the traces
    on their lifted rows and the top-level zero-price scan. -/
theorem identification_param (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (hk : 1 < k) :
    let n := Fintype.card V
    ∃ N B T Q M, FreeCountRun h (freeTrace (treeGeo h)) w k N B T Q ∧
      (∑ A ∈ activeBlocks h w, B A) ≤ n ∧ 2^M ≤ 2*(k*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(k^2*A.card^3+1)) ≤ (M+1)*n*(k^2*n^2+1) ∧
      (∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(k*A.card)+1) ∧
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ freeFactor k * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ freeFactor k * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ freeFactor k * worst w univ P (tree_nonempty h) := by
  obtain ⟨N,B,T,Q,run⟩ := freeCount_total h (counted _) hw hk
  have sound := freeSearch_sound h hw hk run.toFreeSearchRun
  obtain ⟨M,depth,budget⟩ := freeSweep_budget h w sound.1
  exact ⟨N,B,T,Q,M,run,run.total_calls,depth,budget,sound⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.factor_formula
#print axioms TreeSearch.P12.factor_le_twelve_iff
#print axioms TreeSearch.P12.least_parameter_twelve
#print axioms TreeSearch.P12.hitting_matrix_param
#print axioms TreeSearch.P12.hitting_param
#print axioms TreeSearch.P12.identification_param
