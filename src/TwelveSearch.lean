import TwelveTrace
import FreeCount
import FreeCompare
import FreeRational

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}

def freeTrace (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (A : Finset V) (Q : V → Finset V) (b : ℕ) : Prop :=
  Trace g w x false A A Q b

theorem counted (g : Geo V) : FreeCountRounder g (freeTrace g) := by
  intro w x A hw cv many nn _ sep
  have rows : Rows g w x A := ⟨hw,nn,sep⟩
  obtain ⟨Q,b,run,count,valid,pay⟩ := rounded false rows cv (card_pos.mp (by omega)) (by simp)
  exact ⟨Q,valid,pay,b,count,run⟩

variable [Fintype V] {G : SimpleGraph V}

theorem hitting_rows (h : G.IsTree) (f : Feasible (treeGeo h) w x univ) :
    ∃ Q, Search (treeGeo h) univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) univ :=
  mandatory (treeGeo h) f (tree_conv h) (tree_nonempty h)

theorem identification_rows (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x univ) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) univ :=
  free_round_global h (optional _) hw f

theorem hitting_gap (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    LP h w ≤ OPT h w ∧ OPT h w ≤ (35/3:ℝ) * LP h w :=
  pref_lp_opt h (mandatory _) hw

theorem identification_gap (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧
      OPT_id h w ≤ (35/3:ℝ) * LP_free h w :=
  lp_free_gap h (optional _) hw

theorem earlier_identification_gap (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    LP_id h w ≤ OPT_id h w ∧ OPT_id h w ≤ (70/3:ℝ) * LP_id h w :=
  lp_id_gap_from_free h (optional _) hw

theorem hitting_12 (h : G.IsTree)
    (hw : ∀ t, 0 < w t) :
    let N := Fintype.card V
    ∃ W j x n Q b, Peak w univ W ∧ Solve (treeGeo h) w univ W 106 j x n ∧
      2^n ≤ 2*(106*N)+1 ∧
      (n+1)*(106^2*N^3+1) ≤ (2*(106*N)+1)*(106^2*N^3+1) ∧
      Trace (treeGeo h) w (inflate x (1/(106:ℝ))) true univ univ Q b ∧ b ≤ N ∧
      Search (treeGeo h) univ Q ∧
      (∀ i ∈ (univ : Finset V),
        (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (inflate x (1/(106:ℝ)) i) univ) ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT h w := by
  have ne := tree_nonempty h
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ w ne
  have top : Peak w univ (w u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  have hk : 1 < (106:ℕ) := by decide
  obtain ⟨j,x,n,s⟩ := solve_total (tree_conv h) hw (hw u) hmax ne hk
  have f := (test_pass hw hk (accepted s)).1
  norm_num only [Nat.cast_ofNat] at f
  have rows : Rows (treeGeo h) w (inflate x (1/(106:ℝ))) univ := ⟨hw,f.nn,f.sep⟩
  obtain ⟨Q,b,run,count,hs,pay⟩ := rounded true rows (tree_conv h) ne (fun _ => f.diag)
  rw [card_univ] at count
  have probes := probe_bound s
  rw [card_univ] at probes
  have bound := pref_solve_12 h hw top s pay
  exact ⟨w u,j,x,n,Q,b,top,s,probes,
    Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).trans_le probes),
    run,count,hs,pay,bound,bound.trans (mul_le_mul_of_nonneg_left (lp_opt h hw).1 (by norm_num))⟩

theorem identification_12 (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    ∃ N B T Q, FreeCountRun h (freeTrace (treeGeo h)) w 106 N B T Q ∧
      (∑ A ∈ activeBlocks h w, B A) ≤ Fintype.card V ∧
      (∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(106*A.card)+1) ∧
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 12 * worst w univ P (tree_nonempty h) :=
  free_count_12 h (counted _) hw

theorem identification_rational_12 (h : G.IsTree)
    (p d : V → ℕ) (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    let n := Fintype.card V
    ∃ (N : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V) (M : ℕ),
      (∀ A ∈ activeBlocks h w, FreeIntegerBlock h (clearedPrice p d) A 106 (N A) (T A)) ∧
      2^M ≤ 2*(106*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(106^2*A.card^3+1)) ≤ (M+1)*n*(106^2*n^2+1) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w :=
  free_rational_12 h (optional _) p d hd

end TreeSearch.P12

#print axioms TreeSearch.P12.freeTrace
#print axioms TreeSearch.P12.counted
#print axioms TreeSearch.P12.hitting_rows
#print axioms TreeSearch.P12.identification_rows
#print axioms TreeSearch.P12.hitting_gap
#print axioms TreeSearch.P12.identification_gap
#print axioms TreeSearch.P12.earlier_identification_gap
#print axioms TreeSearch.P12.hitting_12
#print axioms TreeSearch.P12.identification_12
#print axioms TreeSearch.P12.identification_rational_12
