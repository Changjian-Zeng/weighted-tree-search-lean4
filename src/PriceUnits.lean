import StrongIdentification

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type}

def rationalPrice (p d : V → ℕ) (i : V) : ℝ := (p i : ℝ) / (d i : ℝ)

variable [Fintype V] {G : SimpleGraph V}

def priceDenominator (d : V → ℕ) : ℕ := ∏ i, d i

/-- The product omits the current denominator, so the integer input can be
    formed using multiplication alone. -/
def clearedPrice (p d : V → ℕ) (i : V) : ℕ := p i * ∏ t ∈ univ.erase i, d t

theorem priceDenominator_pos (d : V → ℕ) (hd : ∀ i, 0 < d i) :
    0 < priceDenominator d := by
  unfold priceDenominator
  exact prod_pos fun i _ => hd i

theorem clearedPrice_eq (p d : V → ℕ) (hd : ∀ i, 0 < d i) (i : V) :
    (clearedPrice p d i : ℝ) = (priceDenominator d : ℝ) * rationalPrice p d i := by
  have hprod : d i * (∏ t ∈ univ.erase i, d t) = priceDenominator d :=
    mul_prod_erase univ d (mem_univ i)
  have hi : 0 < (d i : ℝ) := by exact_mod_cast hd i
  unfold clearedPrice rationalPrice
  rw [← hprod, Nat.cast_mul, Nat.cast_mul, mul_comm (d i : ℝ), mul_assoc,
    mul_div_cancel₀ _ hi.ne', mul_comm]

theorem clearedPrice_sum (p d : V → ℕ) (hd : ∀ i, 0 < d i) (S : Finset V) :
    (∑ t ∈ S, (clearedPrice p d t : ℝ)) =
      (priceDenominator d : ℝ) * ∑ t ∈ S, rationalPrice p d t := by
  rw [mul_sum]
  exact sum_congr rfl fun t _ => clearedPrice_eq p d hd t

/-- Changing the unit of account preserves the exact worst cost up to the
    common multiplier for any query sets, even before proving validity. -/
theorem clearedPrice_worst (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    {H : Finset V} (ne : H.Nonempty) (Q : V → Finset V) :
    worst (fun i => (clearedPrice p d i : ℝ)) H Q ne =
      (priceDenominator d : ℝ) * worst (rationalPrice p d) H Q ne := by
  have hD : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  apply le_antisymm
  · refine worst_upper ne fun i hi => ?_
    rw [clearedPrice_sum p d hd]
    exact mul_le_mul_of_nonneg_left (worst_target ne hi) hD.le
  · rw [mul_comm, ← le_div_iff₀ hD]
    refine worst_upper ne fun i hi => ?_
    rw [le_div_iff₀ hD, mul_comm, ← clearedPrice_sum p d hd]
    exact worst_target ne hi

theorem clearedPrice_compare_iff (p d : V → ℕ) (hd : ∀ i, 0 < d i)
    {H : Finset V} (ne : H.Nonempty) (Q P : V → Finset V) (c : ℝ) :
    worst (fun i => (clearedPrice p d i : ℝ)) H Q ne ≤
        c * worst (fun i => (clearedPrice p d i : ℝ)) H P ne ↔
      worst (rationalPrice p d) H Q ne ≤ c * worst (rationalPrice p d) H P ne := by
  have hD : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  rw [clearedPrice_worst p d hd ne Q, clearedPrice_worst p d hd ne P, mul_left_comm c]
  constructor
  · intro h
    exact le_of_not_gt fun hlt => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt hD)
  · exact fun h => mul_le_mul_of_nonneg_left h hD.le

/-- One run on the integer input, evaluated on the original positive prices. -/
theorem strong_rational_tree_search_17 (h : G.IsTree) (p d : V → ℕ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    let u := fun i => (clearedPrice p d i : ℝ)
    let N := Fintype.card V
    ∃ W j x n Q b, Peak u univ W ∧ StrongRun (treeGeo h) u univ W 49 j x n Q b ∧
      (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧ b ≤ N ∧
      Search (treeGeo h) univ Q ∧
      (∀ P, Search (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 17 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 17 * OPT h w := by
  let w := rationalPrice p d
  let u := fun i => (clearedPrice p d i : ℝ)
  have hw : ∀ i, 0 < w i := fun i =>
    div_pos (by exact_mod_cast hp i) (by exact_mod_cast hd i)
  have hu : ∀ i, 0 < u i := by
    intro i
    dsimp only [u]
    rw [clearedPrice_eq p d hd]
    exact mul_pos (by exact_mod_cast priceDenominator_pos d hd) (hw i)
  obtain ⟨W,j,x,n,Q,b,top,run,probes,calls,valid,pay⟩ := strong_tree_search_17 h hu
  have compare (P : V → Finset V) (hs : Search (treeGeo h) univ P) :
      worst w univ Q (tree_nonempty h) ≤ 17 * worst w univ P (tree_nonempty h) :=
    (clearedPrice_compare_iff p d hd (tree_nonempty h) Q P 17).mp
      (pay.trans (mul_le_mul_of_nonneg_left (min_expense h hu hs) (by norm_num)))
  obtain ⟨P, hs, att⟩ := optimum_attained h hw
  refine ⟨W,j,x,n,Q,b,top,run,probes,calls,valid,compare,?_⟩
  rw [← att]
  exact compare P hs

/-- Zero-price deletion and the surviving components coincide in both units.
    The witnesses retain the block runs, counters and assembled policy from the
    integer construction, with the comparison expressed in the original units. -/
theorem strong_rational_identification_34 (h : G.IsTree) (p d : V → ℕ)
    (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    let u := fun i => (clearedPrice p d i : ℝ)
    let N := Fintype.card V
    ∃ (n b : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w, ∃ (W : ℕ), ∃ j x Qh,
        Peak (posStar G u A) A W ∧
        StrongRun (treeGeo h) (posStar G u A) A W 49 j x (n A) Qh (b A) ∧
        SearchId (treeGeo h) A (T A) ∧
        ∀ i ∈ A, (∑ t ∈ T A i, u t) ≤ ∑ t ∈ Qh i, posStar G u A t) ∧
      (∑ A ∈ activeBlocks h w, (n A+1)*(49^2*A.card^3+1)) ≤
        (2*(49*N)+1)*(49^2*N^3+1) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ N ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  let w := rationalPrice p d
  let u := fun i => (clearedPrice p d i : ℝ)
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have hz : zeroVerts u = zeroVerts w := by
    ext i
    simp only [zeroVerts, mem_filter, mem_univ, true_and, u, clearedPrice_eq p d hd,
      mul_eq_zero, hD.ne', false_or, w]
  have hab : activeBlocks h u = activeBlocks h w := by
    unfold activeBlocks
    rw [hz]
  obtain ⟨W,j,x,n,Q_hit,b,T,Q,blocks,probes,calls,sc,valid,pay,_⟩ :=
    strong_icalp2017_integer_search_34 h (clearedPrice p d)
  rw [hab] at blocks probes calls
  rw [hz] at sc
  have compare (P : V → Finset V) (hs : SearchId (treeGeo h) univ P) :
      worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h) :=
    (clearedPrice_compare_iff p d hd (tree_nonempty h) Q P 34).mp (pay P hs)
  obtain ⟨P, hs, att⟩ := optimum_id_attained h hw
  refine ⟨n,b,T,Q,?_,probes,calls,sc,valid,compare,?_⟩
  · intro A hA
    obtain ⟨top,_,run,_,_,_,hsT,restore⟩ := blocks A hA
    exact ⟨W A, j A, x A, Q_hit A, top, run, hsT, restore⟩
  · rw [← att]
    exact compare P hs

omit [Fintype V] in
theorem priceProduct_le_pow_sum (d L : V → ℕ) (hd : ∀ i, d i < 2 ^ L i) (S : Finset V) :
    (∏ t ∈ S, d t) ≤ 2 ^ (∑ t ∈ S, L t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, pow_add]
    exact Nat.mul_le_mul (hd i).le ih

/-- Each denominator contributes its own input length to the exponent. -/
theorem priceDenominator_le_pow_sum (d L : V → ℕ) (hd : ∀ i, d i < 2 ^ L i) :
    priceDenominator d ≤ 2 ^ (∑ t, L t) :=
  priceProduct_le_pow_sum d L hd univ

/-- At the current vertex the numerator replaces its denominator in the product.
    Thus a common bit bound for the two fields at each vertex suffices. -/
theorem clearedPrice_le_pow_sum (p d L : V → ℕ)
    (hp : ∀ i, p i < 2 ^ L i) (hd : ∀ i, d i < 2 ^ L i) (i : V) :
    clearedPrice p d i ≤ 2 ^ (∑ t, L t) := by
  unfold clearedPrice
  rw [← add_sum_erase univ L (mem_univ i), pow_add]
  exact Nat.mul_le_mul (hp i).le (priceProduct_le_pow_sum d L hd (univ.erase i))

theorem priceDenominator_le_pow (d : V → ℕ) {L : ℕ} (hd : ∀ i, d i < 2 ^ L) :
    priceDenominator d ≤ 2 ^ (L * Fintype.card V) := by
  have bound := priceDenominator_le_pow_sum d (fun _ => L) hd
  rw [sum_const, smul_eq_mul, card_univ, Nat.mul_comm] at bound
  exact bound

theorem clearedPrice_le_pow (p d : V → ℕ) {L : ℕ}
    (hp : ∀ i, p i < 2 ^ L) (hd : ∀ i, d i < 2 ^ L) (i : V) :
    clearedPrice p d i ≤ 2 ^ (L * Fintype.card V) := by
  have bound := clearedPrice_le_pow_sum p d (fun _ => L) hp hd i
  rw [sum_const, smul_eq_mul, card_univ, Nat.mul_comm] at bound
  exact bound

end TreeSearch

#print axioms TreeSearch.rationalPrice
#print axioms TreeSearch.priceDenominator
#print axioms TreeSearch.clearedPrice
#print axioms TreeSearch.priceDenominator_pos
#print axioms TreeSearch.clearedPrice_eq
#print axioms TreeSearch.clearedPrice_sum
#print axioms TreeSearch.clearedPrice_worst
#print axioms TreeSearch.clearedPrice_compare_iff
#print axioms TreeSearch.strong_rational_tree_search_17
#print axioms TreeSearch.strong_rational_identification_34
#print axioms TreeSearch.priceProduct_le_pow_sum
#print axioms TreeSearch.priceDenominator_le_pow_sum
#print axioms TreeSearch.clearedPrice_le_pow_sum
#print axioms TreeSearch.priceDenominator_le_pow
#print axioms TreeSearch.clearedPrice_le_pow
