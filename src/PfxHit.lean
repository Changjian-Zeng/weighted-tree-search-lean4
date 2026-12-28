import StrongSearch

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x y : V → V → ℝ}
    {H : Finset V} {W D : ℝ} {j n : ℕ} {Q : V → Finset V}

/-- Simultaneous rounding for the mandatory hitting model. -/
def HitRounder (g : Geo V) : Prop :=
  ∀ {w : V → ℝ} {x : V → V → ℝ} {H : Finset V},
    Feasible g w x H → Conv g H → H.Nonempty →
      ∃ Q, Search g H Q ∧ ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (x i) H

/-- A coefficient above one is unnecessary. If a path minimum reaches one,
that vertex alone witnesses separation after capping. Everywhere else the
minimum can be kept without change. -/
theorem pref_hit_box (f : Feasible g w x H) :
    ∃ z, Feasible g w z H ∧ (∀ i t, 0 ≤ z i t ∧ z i t ≤ 1) ∧
      ∀ i, cost w (z i) H ≤ cost w (x i) H := by
  let z := fun i t => min 1 (x i t)
  have hn (i t : V) : 0 ≤ z i t := le_min zero_le_one (f.nn i t)
  refine ⟨z,⟨f.pos,hn,?_,?_⟩,fun i t => ⟨hn i t,min_le_left _ _⟩,?_⟩
  · intro i hi
    simp only [z, f.diag i hi, min_self]
  · intro i hi l hl hne
    by_cases h : ∃ t ∈ g.p i l, 1 ≤ min (x i t) (x l t)
    · obtain ⟨t,ht,ge⟩ := h
      have h₁ : 1 ≤ z i t := le_min le_rfl (ge.trans (min_le_left _ _))
      have h₂ : 1 ≤ z l t := le_min le_rfl (ge.trans (min_le_right _ _))
      exact (le_min h₁ h₂).trans
        (single_le_sum (f := fun s => min (z i s) (z l s))
          (fun s _ => le_min (hn i s) (hn l s)) ht)
    · refine (f.sep i hi l hl hne).trans (sum_le_sum fun t ht => ?_)
      have le : min (x i t) (x l t) ≤ 1 :=
        le_of_not_gt fun e => h ⟨t,ht,e.le⟩
      exact le_min (le_min le (min_le_left _ _)) (le_min le (min_le_right _ _))
  · exact fun i => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (min_le_right 1 (x i t)) (f.pos t).le

/-- The saved matrix of any completed sweep and bisection run compares
simultaneously with every fractional row budget, even outside the box. -/
theorem pref_hit_rows (cv : Conv g H) (ne : H.Nonempty) (top : Peak w H W)
    (s : Solve g w H W 106 j x n) (fy : Feasible g w y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ D) :
    ∀ i ∈ H, 35/3 * cost w (inflate x (1/(106:ℝ)) i) H ≤ 12 * D := by
  have hk : 1 < (106:ℕ) := by decide
  have hd : W ≤ D := by
    obtain ⟨i,hi,h⟩ := top.1
    exact h.ge.trans ((fy.billSelf hi).trans (cap i hi))
  obtain ⟨z,fz,box,hcost⟩ := pref_hit_box fy
  have hu := price_upper cv fy.pos (top_positive fy.pos top) top.2 ne hk s fz box
    (fun i hi => (hcost i).trans (cap i hi)) hd
  have bill := (test_pass fy.pos hk (accepted s)).2
  norm_num only [Nat.cast_ofNat] at bill hu
  intro i hi
  refine (mul_le_mul_of_nonneg_left (bill i hi) (by norm_num : (0:ℝ) ≤ 35/3)).trans ?_
  norm_num
  linarith only [hu,hd]

variable [Fintype V] {G : SimpleGraph V}

/-- Pass a universal comparison to the infimum without an attainment
hypothesis for the fractional program. -/
theorem pref_hit_inf (h : G.IsTree) (hw : ∀ t, 0 < w t) {B c : ℝ} (hc : 0 < c)
    (pay : ∀ {y D}, Feasible (treeGeo h) w y univ →
      (∀ i ∈ (univ : Finset V), cost w (y i) univ ≤ D) → B ≤ c * D) :
    B ≤ c * LP h w := by
  have ne : (fractional h w).Nonempty := by
    obtain ⟨y,hy⟩ := linear_iff.mpr (ones_rows (treeGeo h) hw univ)
    exact ⟨∑ t, w t,_,y,hy,fun i _ => by simp [cost]⟩
  rw [mul_comm, ← div_le_iff₀ hc]
  refine le_csInf ne ?_
  rintro D ⟨x,y,f,cap⟩
  rw [div_le_iff₀ hc, mul_comm]
  exact pay (linear_iff.mp ⟨y,f⟩) cap

theorem pref_lp_opt (h : G.IsTree) (rounder : HitRounder (treeGeo h))
    (hw : ∀ t, 0 < w t) : LP h w ≤ OPT h w ∧ OPT h w ≤ 35/3 * LP h w := by
  refine ⟨(lp_opt h hw).1,pref_hit_inf h hw (by norm_num) ?_⟩
  intro y D f cap
  obtain ⟨Q,hs,pay⟩ := rounder f (tree_conv h) (tree_nonempty h)
  exact (min_expense h hw hs).trans (worst_upper (tree_nonempty h) fun i hi =>
    (pay i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) (by norm_num)))

/-- Every admissible solver run and every policy satisfying its row bounds
give the same guarantee. The comparison is to the LP itself. -/
theorem pref_solve_12 (h : G.IsTree) (hw : ∀ t, 0 < w t)
    (top : Peak w univ W) (s : Solve (treeGeo h) w univ W 106 j x n)
    (pay : ∀ i ∈ (univ : Finset V),
      (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (inflate x (1/(106:ℝ)) i) univ) :
    worst w univ Q (tree_nonempty h) ≤ 12 * LP h w := by
  refine pref_hit_inf h hw (by norm_num) ?_
  intro y D f cap
  have hb := pref_hit_rows (tree_conv h) (tree_nonempty h) top s f cap
  exact worst_upper (tree_nonempty h) fun i hi => (pay i hi).trans (hb i hi)

/-- The matrix saved by the displayed Solve run is the one used in the
simultaneous row guarantee. The counts cover bisection probes and the
corresponding whole-matrix sweeps, including the initial probe. -/
theorem pref_tree_search_12 (h : G.IsTree) (rounder : HitRounder (treeGeo h))
    (hw : ∀ t, 0 < w t) :
    let N := Fintype.card V
    ∃ W j x n Q, Peak w univ W ∧ Solve (treeGeo h) w univ W 106 j x n ∧
      2^n ≤ 2*(106*N)+1 ∧
      (n+1)*(106^2*N^3+1) ≤ (2*(106*N)+1)*(106^2*N^3+1) ∧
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
  obtain ⟨Q,hs,pay⟩ := rounder f (tree_conv h) ne
  have probes := probe_bound s
  rw [card_univ] at probes
  have bound := pref_solve_12 h hw top s pay
  exact ⟨w u,j,x,n,Q,top,s,probes,
    Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).trans_le probes),
    hs,pay,bound,bound.trans (mul_le_mul_of_nonneg_left (lp_opt h hw).1 (by norm_num))⟩

end TreeSearch

#print axioms TreeSearch.HitRounder
#print axioms TreeSearch.pref_hit_box
#print axioms TreeSearch.pref_hit_rows
#print axioms TreeSearch.pref_hit_inf
#print axioms TreeSearch.pref_lp_opt
#print axioms TreeSearch.pref_solve_12
#print axioms TreeSearch.pref_tree_search_12
