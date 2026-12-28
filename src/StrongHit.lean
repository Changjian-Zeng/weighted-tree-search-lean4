import MaxRound
import Main

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {H : Finset V} {W : ℝ} {k j n b : ℕ} {Q : V → Finset V}

/-- One tree meets the original row bound for all targets, including for
    matrices whose off-diagonal entries have no prescribed upper bound. -/
theorem max_rounding (f : Feasible g w x H) (cv : Conv g H) (ne : H.Nonempty) :
    (∃ Q b, MaxRun g w x H H Q b) ∧
    ∀ Q b, MaxRun g w x H H Q b → Search g H Q ∧ b ≤ H.card ∧
      ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ 16 * cost w (x i) H := by
  refine ⟨maxRun_total f cv Subset.rfl ne, ?_⟩
  intro Q b hr
  obtain ⟨hs,hb,pay⟩ := maxRun_sound f cv Subset.rfl hr
  obtain ⟨_,credit⟩ := maxScale_credit f cv Subset.rfl ne
  refine ⟨hs,hb,fun i hi => (pay i hi).trans ?_⟩
  exact sub_le_self _ (mul_nonneg (by norm_num) credit.pos.le)

/-- The two phases share the very same saved matrix. The last index
    counts the calls of the combined rounding routine across the entire tree. -/
def StrongRun (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ)
    (k j : ℕ) (x : V → V → ℝ) (n : ℕ) (Q : V → Finset V) (b : ℕ) : Prop :=
  Solve g w H W k j x n ∧ MaxRun g w (inflate x (1/(k:ℝ))) H H Q b

theorem strong_run_exists (cv : Conv g H) (hw : ∀ t, 0 < w t) (ne : H.Nonempty)
    (top : Peak w H W) (hk : 1 < k) :
    ∃ j x n Q b, StrongRun g w H W k j x n Q b := by
  obtain ⟨j,x,n,s⟩ := solve_total cv hw (top_positive hw top) top.2 ne hk
  have f := (test_pass hw hk (accepted s)).1
  obtain ⟨Q,b,tr⟩ := maxRun_total f cv Subset.rfl ne
  exact ⟨j,x,n,Q,b,s,tr⟩

/-- The comparison is universal over all competing deterministic strategies.
    Only the combinatorial size and the chosen accuracy enter the counts. -/
theorem strong_run_sound (cv : Conv g H) (hw : ∀ t, 0 < w t) (ne : H.Nonempty)
    (top : Peak w H W) (hk : 1 < k) (run : StrongRun g w H W k j x n Q b) :
    2^n ≤ 2*(k*H.card)+1 ∧ b ≤ H.card ∧ Search g H Q ∧
    ∀ (P : V → Finset V) (D : ℝ), Search g H P →
      (∀ i ∈ H, (∑ t ∈ P i, w t) ≤ D) → ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ factor k * D := by
  obtain ⟨s,tr⟩ := run
  obtain ⟨f,bill⟩ := test_pass hw hk (accepted s)
  obtain ⟨search,count,pay⟩ := (max_rounding f cv ne).2 Q b tr
  refine ⟨probe_bound s,count,search,?_⟩
  intro P D hs upper i hi
  obtain ⟨fy,eq⟩ := lower hw hs
  have cap (u : V) (hu : u ∈ H) : cost w (incidence P u) H ≤ D := by
    rw [eq u hu]
    exact upper u hu
  have hd : W ≤ D := by
    obtain ⟨u,hu,h⟩ := top.1
    exact h.ge.trans ((fy.billSelf hu).trans (cap u hu))
  have hb := price_upper cv hw (top_positive hw top) top.2 ne hk s fy (incidence_box P) cap hd
  exact (pay i hi).trans ((mul_le_mul_of_nonneg_left (bill i hi) (by norm_num : (0:ℝ) ≤ 16)).trans
    (ratio_arith hk hd hb))

variable [Fintype V] {G : SimpleGraph V}

/-- The sweep budget, the call count, and the guarantee against OPT refer to
    one and the same policy. The construction takes no bound on price spread. -/
theorem strong_weighted_tree_search (h : G.IsTree) (hw : ∀ t, 0 < w t) (hk : 1 < k)
    (top : Peak w univ W) :
    (∃ j x n Q b, StrongRun (treeGeo h) w univ W k j x n Q b) ∧
    ∀ j x n Q b, StrongRun (treeGeo h) w univ W k j x n Q b →
      let N := Fintype.card V
      2^n ≤ 2*(k*N)+1 ∧ (n+1)*(k^2*N^3+1) ≤ (2*(k*N)+1)*(k^2*N^3+1) ∧
      b ≤ N ∧ Search (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ factor k * OPT h w := by
  have ne := tree_nonempty h
  refine ⟨strong_run_exists (tree_conv h) hw ne top hk,?_⟩
  intro j x n Q b run
  obtain ⟨probes,calls,valid,pay⟩ := strong_run_sound (tree_conv h) hw ne top hk run
  rw [card_univ] at probes calls
  obtain ⟨P,hs,eq⟩ := optimum_attained h hw
  exact ⟨probes,Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n:=n)).trans_le probes),
    calls,valid,worst_upper ne (pay P _ hs fun _ hi => (worst_target ne hi).trans eq.le)⟩

theorem strong_tree_search_17 (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    let N := Fintype.card V
    ∃ W j x n Q b, Peak w univ W ∧ StrongRun (treeGeo h) w univ W 49 j x n Q b ∧
      (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧ b ≤ N ∧
      Search (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 17 * OPT h w := by
  obtain ⟨u,hu,mx⟩ := exists_max_image _ w (tree_nonempty h)
  have top : Peak w univ (w u) := ⟨⟨u,hu,rfl⟩,mx⟩
  obtain ⟨⟨j,x,n,Q,b,run⟩,sound⟩ := strong_weighted_tree_search h hw (by decide : 1 < 49) top
  obtain ⟨_,sweeps,calls,valid,pay⟩ := sound j x n Q b run
  rw [factor_17] at pay
  exact ⟨_,j,x,n,Q,b,top,run,sweeps,calls,valid,pay⟩

end TreeSearch

#print axioms TreeSearch.max_rounding
#print axioms TreeSearch.StrongRun
#print axioms TreeSearch.strong_run_exists
#print axioms TreeSearch.strong_run_sound
#print axioms TreeSearch.strong_weighted_tree_search
#print axioms TreeSearch.strong_tree_search_17
