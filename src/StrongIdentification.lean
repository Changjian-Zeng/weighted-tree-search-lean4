import StrongHit
import Identification

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Run the maximum-scale routine on the positive star prices of each nontrivial
    component left by the free scan. The total rounding count is bounded by the
    number of vertices, including when there are no active components. -/
theorem strong_icalp2017_weighted_tree_search (h : G.IsTree) {w : V → ℝ}
    (hw : ∀ t, 0 ≤ w t) {k : ℕ} (hk : 1 < k) :
    ∃ (W : Finset V → ℝ) (j : Finset V → ℕ) (x : Finset V → V → V → ℝ)
      (n : Finset V → ℕ) (Q_hit : Finset V → V → Finset V) (b : Finset V → ℕ)
      (Q_blk : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w,
        Peak (posStar G w A) A (W A) ∧
        StrongRun (treeGeo h) (posStar G w A) A (W A) k (j A) (x A) (n A) (Q_hit A) (b A) ∧
        2 ^ (n A) ≤ 2 * (k * A.card) + 1 ∧
        b A ≤ A.card ∧
        SearchId (treeGeo h) A (Q_blk A) ∧
        ∀ i ∈ A, (∑ t ∈ Q_blk A i, w t) ≤ ∑ t ∈ Q_hit A i, posStar G w A t) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ Fintype.card V ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 2 * factor k * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 2 * factor k * OPT_id h w := by
  have hfac_nn : 0 ≤ 2 * factor k := mul_nonneg zero_le_two (factor_nonneg hk)
  have blk_data (A : Finset V) :
      ∃ (W₀ : ℝ) (j₀ : ℕ) (x₀ : V → V → ℝ) (n₀ : ℕ) (Qh : V → Finset V)
        (b₀ : ℕ) (QB : V → Finset V),
        A ∈ activeBlocks h w →
          Peak (posStar G w A) A W₀ ∧
          StrongRun (treeGeo h) (posStar G w A) A W₀ k j₀ x₀ n₀ Qh b₀ ∧
          2 ^ n₀ ≤ 2 * (k * A.card) + 1 ∧
          b₀ ≤ A.card ∧
          SearchId (treeGeo h) A QB ∧
          (∀ i ∈ A, (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, posStar G w A t) ∧
          ∀ (neA : A.Nonempty) (P_A : V → Finset V), SearchId (treeGeo h) A P_A →
            worst w A QB neA ≤ 2 * factor k * worst w A P_A neA := by
    by_cases hA : A ∈ activeBlocks h w
    · obtain ⟨cvA, hcard, neA, hwA⟩ := activeBlocks_props h hA
      have hw' := posStar_pos h cvA hcard (hwA hw)
      obtain ⟨u, hu, hmax⟩ := exists_max_image A (posStar G w A) neA
      have top : Peak (posStar G w A) A (posStar G w A u) := ⟨⟨u, hu, rfl⟩, hmax⟩
      obtain ⟨j₀, x₀, n₀, Qh, b₀, run⟩ := strong_run_exists cvA hw' neA top hk
      obtain ⟨cnt, lim, hs_hit, pay_hit⟩ := strong_run_sound cvA hw' neA top hk run
      obtain ⟨QB, hsQB, hrestore⟩ := hit_to_id h hw Subset.rfl cvA hs_hit
      refine ⟨posStar G w A u, j₀, x₀, n₀, Qh, b₀, QB, fun _ =>
        ⟨top, run, cnt, lim, hsQB, hrestore, ?_⟩⟩
      intro neA' P_A hsPA
      obtain ⟨P_hit, hsP_hit, hbridge⟩ := toSearch_posStar_cost h hw hsPA
      have hcap : ∀ i ∈ A, (∑ t ∈ P_hit i, posStar G w A t) ≤ 2 * worst w A P_A neA' :=
        fun i hi => (hbridge i hi).trans
          (mul_le_mul_of_nonneg_left (worst_target neA' hi) zero_le_two)
      have hpay := pay_hit P_hit (2 * worst w A P_A neA') hsP_hit hcap
      refine worst_upper neA' fun i hi => ?_
      calc
        (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, posStar G w A t := hrestore i hi
        _ ≤ factor k * (2 * worst w A P_A neA') := hpay i hi
        _ = 2 * factor k * worst w A P_A neA' := by ring
    · exact ⟨0, 0, fun _ _ => 0, 0, fun _ => ∅, 0, fun _ => ∅, fun hA' => (hA hA').elim⟩
  let W := fun A => (blk_data A).choose
  let j := fun A => (blk_data A).choose_spec.choose
  let x := fun A => (blk_data A).choose_spec.choose_spec.choose
  let n := fun A => (blk_data A).choose_spec.choose_spec.choose_spec.choose
  let Q_hit := fun A => (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let b := fun A =>
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Q_blk := fun A =>
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec (A : Finset V) (hA : A ∈ activeBlocks h w) :=
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hA
  have hsum : (∑ A ∈ activeBlocks h w, b A) ≤ Fintype.card V := by
    calc
      _ ≤ ∑ A ∈ activeBlocks h w, A.card := sum_le_sum fun A hA => (hspec A hA).2.2.2.1
      _ ≤ Fintype.card V := activeBlocks_card_sum_le h w
  obtain ⟨Q, sc, hsQ, hallQ, hoptQ⟩ := assemble_zero_clean h hw hfac_nn Q_blk
    (fun A hA => (hspec A hA).2.2.2.2.1)
    (fun A hA => (hspec A hA).2.2.2.2.2.2)
  refine ⟨W, j, x, n, Q_hit, b, Q_blk, Q, ?_, hsum, sc, hsQ, hallQ, hoptQ⟩
  intro A hA
  obtain ⟨top, run, cnt, lim, hs, restore, _⟩ := hspec A hA
  exact ⟨top, run, cnt, lim, hs, restore⟩

/-- At k = 49 the same policy has approximation ratio 34. The sweep budget
    and the rounding count both sum over the actual surviving components. -/
theorem strong_icalp2017_tree_search_34 (h : G.IsTree) {w : V → ℝ}
    (hw : ∀ t, 0 ≤ w t) :
    let N := Fintype.card V
    ∃ (W : Finset V → ℝ) (j : Finset V → ℕ) (x : Finset V → V → V → ℝ)
      (n : Finset V → ℕ) (Q_hit : Finset V → V → Finset V) (b : Finset V → ℕ)
      (Q_blk : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w,
        Peak (posStar G w A) A (W A) ∧
        StrongRun (treeGeo h) (posStar G w A) A (W A) 49 (j A) (x A) (n A) (Q_hit A) (b A) ∧
        2 ^ (n A) ≤ 2 * (49 * A.card) + 1 ∧
        b A ≤ A.card ∧
        SearchId (treeGeo h) A (Q_blk A) ∧
        ∀ i ∈ A, (∑ t ∈ Q_blk A i, w t) ≤ ∑ t ∈ Q_hit A i, posStar G w A t) ∧
      (∑ A ∈ activeBlocks h w, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1)) ≤
        (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ N ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  let N := Fintype.card V
  obtain ⟨W, j, x, n, Q_hit, b, Q_blk, Q, hspec, hsum, sc, hsQ, hallQ, hoptQ⟩ :=
    strong_icalp2017_weighted_tree_search h hw (by decide : 1 < 49)
  have h34 : (2 : ℝ) * factor 49 = 34 := by rw [factor_17]; norm_num
  rw [h34] at hallQ hoptQ
  refine ⟨W, j, x, n, Q_hit, b, Q_blk, Q, hspec, ?_, hsum, sc, hsQ, hallQ, hoptQ⟩
  calc
    (∑ A ∈ activeBlocks h w, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1))
      ≤ ∑ A ∈ activeBlocks h w, (2 * (49 * A.card) + 1) * (49 ^ 2 * A.card ^ 3 + 1) := by
        refine sum_le_sum fun A hA => ?_
        have cnt := (hspec A hA).2.2.1
        exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n A)).trans_le cnt)
    _ ≤ (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) :=
        sum_probe_poly_le (activeBlocks h w) Finset.card
          (fun A hA => card_pos.mpr (activeBlocks_props h hA).2.2.1)
          (activeBlocks_card_sum_le h w)

/-- Integer prices may vanish. Both denominator grids come from the accepted
    matrix in each recorded run. No price bound is required. -/
theorem strong_icalp2017_integer_search_34 (h : G.IsTree) (p : V → ℕ) :
    let w := fun t => (p t : ℝ)
    let N := Fintype.card V
    ∃ (W j : Finset V → ℕ) (x : Finset V → V → V → ℝ) (n : Finset V → ℕ)
      (Q_hit : Finset V → V → Finset V) (b : Finset V → ℕ)
      (Q_blk : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w,
        Peak (posStar G w A) A (W A) ∧
        0 < W A ∧
        StrongRun (treeGeo h) (posStar G w A) A (W A) 49 (j A) (x A) (n A) (Q_hit A) (b A) ∧
        2 ^ (n A) ≤ 2 * (49 * A.card) + 1 ∧
        b A ≤ A.card ∧
        (let D := 49 * A.card * W A
         (∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (D : ℤ) ∧ x A i t = (m : ℝ) / (D : ℝ)) ∧
         ∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((48 * D : ℕ) : ℤ) ∧
           inflate (x A) (1 / (49 : ℝ)) i t = (m : ℝ) / ((48 * D : ℕ) : ℝ)) ∧
        SearchId (treeGeo h) A (Q_blk A) ∧
        ∀ i ∈ A, (∑ t ∈ Q_blk A i, w t) ≤ ∑ t ∈ Q_hit A i, posStar G w A t) ∧
      (∑ A ∈ activeBlocks h w, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1)) ≤
        (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ N ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  let w := fun t => (p t : ℝ)
  have hw : ∀ t, 0 ≤ w t := fun t => Nat.cast_nonneg (p t)
  obtain ⟨W, j, x, n, Q_hit, b, Q_blk, Q, hspec, probes, calls, sc, hsQ, hallQ, hoptQ⟩ :=
    strong_icalp2017_tree_search_34 h hw
  have liftW (A : Finset V) : ∃ m : ℕ, A ∈ activeBlocks h w → (m : ℝ) = W A := by
    by_cases hA : A ∈ activeBlocks h w
    · obtain ⟨u, _, hu⟩ := (hspec A hA).1.1
      exact ⟨posStarNat G p A u, fun _ => (posStarNat_cast G p A u).trans hu⟩
    · exact ⟨0, fun ha => (hA ha).elim⟩
  let Wn := fun A => (liftW A).choose
  refine ⟨Wn, j, x, n, Q_hit, b, Q_blk, Q, ?_, probes, calls, sc, hsQ, hallQ, hoptQ⟩
  intro A hA
  obtain ⟨top, run, cnt, lim, hs, restore⟩ := hspec A hA
  have heq : (Wn A : ℝ) = W A := (liftW A).choose_spec hA
  rw [← heq] at top run
  obtain ⟨cvA, hcard, neA, hwA⟩ := activeBlocks_props h hA
  have hw' := posStar_pos h cvA hcard (hwA hw)
  have hW : 0 < Wn A := by exact_mod_cast (top_positive hw' top)
  refine ⟨top, hW, run, cnt, lim, ?_, hs, restore⟩
  have hcast : (fun t => (posStarNat G p A t : ℝ)) = posStar G w A :=
    funext (posStarNat_cast G p A)
  have acc : Test (treeGeo h) (fun t => (posStarNat G p A t : ℝ)) A (Wn A : ℝ)
      (price (Wn A : ℝ) 49 (j A)) 49 (some (x A)) := by
    rw [hcast]
    exact accepted run.1
  exact test_grid (w := posStarNat G p A) neA (by decide : 1 < 49) hW acc

end TreeSearch

#print axioms TreeSearch.strong_icalp2017_weighted_tree_search
#print axioms TreeSearch.strong_icalp2017_tree_search_34
#print axioms TreeSearch.strong_icalp2017_integer_search_34
