import FreeSearch
import StrongGrid

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {p : V → ℕ} {A : Finset V}
    {B δ : ℝ} {x y d : V → V → ℝ} {D k W n j : ℕ} {Q : V → Finset V}

theorem freeGrid_update (ne : A.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (move : OnlyMove g (fun t => (p t : ℝ)) A (W : ℝ) B δ x d)
    (hx : GridBox (k*A.card*W) x) :
    GridBox (k*A.card*W) (freeUpdate x d (1 / ((k : ℝ)*A.card))) := by
  intro i t
  have hb := freeUpdate_box x d (1 / ((k : ℝ)*A.card)) i t
  refine ⟨hb.1, hb.2, ?_⟩
  simpa [clamp,freeUpdate] using grid_clamp false true
    (grid_add (hx i t).2.2 (grid_increment ne hk hW move i t))

theorem freeGrid_trial (ne : A.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (run : FreeTrial g (fun t => (p t : ℝ)) A (W : ℝ) B δ (1 / ((k : ℝ)*A.card)) n x (some y))
    (hx : GridBox (k*A.card*W) x) : GridBox (k*A.card*W) y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept _ => exact hx
  | succ n ih =>
    cases run with
    | accept _ => exact hx
    | advance step tail => exact ih tail (freeGrid_update ne hk hW step hx)

theorem freeGrid_spread (S : V → Finset V) (hx : GridBox D x) (i t : V) :
    OnGrid D (freeSpread S A x i t) := by
  unfold freeSpread
  induction A using Finset.induction_on with
  | empty => rw [sum_empty]; exact grid_zero D
  | @insert v A hv ih =>
    rw [sum_insert hv]
    apply grid_add _ ih
    split
    · exact (hx i v).2.2
    · exact grid_zero D

/-- Copying, summing, and capping preserves the inflated denominator. -/
theorem freeGrid_lift (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) (hx : GridBox D x) :
    GridBox D (starLift G w A x) := by
  intro i t
  have hn := freeSpread_nn (starDest G w A) A (x := x) (fun u v => (hx u v).1) i t
  unfold starLift
  refine ⟨le_min zero_le_one hn,min_le_left _ _,?_⟩
  rcases le_total 1 (freeSpread (starDest G w A) A x i t) with h | h
  · rw [min_eq_left h]
    exact grid_one D
  · rw [min_eq_right h]
    exact freeGrid_spread _ hx i t

/-- The same run certifies the accepted iterate, its inflation, the lifted
    rounding matrix, and every restricted row cost in the original integer units. -/
def FreeGrid (G : SimpleGraph V) (p : V → ℕ) (A : Finset V) (W k : ℕ) (x : V → V → ℝ) : Prop :=
  let D := k*A.card*W
  let D' := (k-1)*D
  let w := fun t => (p t : ℝ)
  let y := freeMatrix G w A k x
  GridBox D x ∧ GridBox D' (inflate x (1/(k:ℝ))) ∧ GridBox D' y ∧
    ∀ i S, OnGrid D' (cost w (y i) S)

theorem freeGrid_solve (h : G.IsTree) (ne : A.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (s : FreeSolve (treeGeo h) (posStar G (fun t => (p t : ℝ)) A) A W k j x n) :
    FreeGrid G p A W k x := by
  have eq : (fun t => (posStarNat G p A t : ℝ)) = posStar G (fun t => (p t : ℝ)) A :=
    funext (posStarNat_cast G p A)
  rw [← eq] at s
  have hx : GridBox (k*A.card*W) x := freeGrid_trial ne hk hW (freeAccepted s)
    (fun _ _ => ⟨le_rfl,zero_le_one,grid_zero _⟩)
  have hy := grid_inflate hk hx
  have hz := freeGrid_lift G (fun t => (p t : ℝ)) A hy
  exact ⟨hx,hy,hz,grid_row_cost (fun i t => (hz i t).2.2)⟩

def FreeIntegerBlock (h : G.IsTree) (p : V → ℕ) (A : Finset V) (k n : ℕ)
    (Q : V → Finset V) : Prop :=
  let w := fun t => (p t : ℝ)
  ∃ (W : ℕ), ∃ j x, 0 < W ∧ Peak (posStar G w A) A W ∧
    FreeSolve (treeGeo h) (posStar G w A) A W k j x n ∧ FreeGrid G p A W k x ∧
    SearchId (treeGeo h) A Q ∧
    ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (freeMatrix G w A k x i) A

theorem freeInteger_block (h : G.IsTree) (cv : Conv (treeGeo h) A)
    (many : 2 ≤ A.card) (pos : ∀ t ∈ A, 0 < (p t : ℝ)) (hk : 1 < k)
    (run : FreeBlockRun h (fun t => (p t : ℝ)) A k n Q) :
    FreeIntegerBlock h p A k n Q := by
  obtain ⟨W,j,x,top,s,valid,pay⟩ := run
  obtain ⟨u,hu,he⟩ := top.1
  have eq : (posStarNat G p A u : ℝ) = W := (posStarNat_cast G p A u).trans he
  rw [← eq] at top s
  have hp : 0 < posStarNat G p A u := by exact_mod_cast top_positive (posStar_pos h cv many pos) top
  exact ⟨_,j,x,hp,top,s,freeGrid_solve h ⟨u,hu⟩ hk hp s,valid,pay⟩

variable [Fintype V] {w : V → ℝ} {N : Finset V → ℕ}

/-- The total number of matrix checks uses the maximum bisection depth M.
    The proof also covers the empty family, choosing M = 0 in that case. -/
theorem freeSweep_budget (h : G.IsTree) (w : V → ℝ)
    (count : ∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(k*A.card)+1) :
    let n := Fintype.card V
    ∃ M : ℕ, 2^M ≤ 2*(k*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(k^2*A.card^3+1)) ≤ (M+1)*n*(k^2*n^2+1) := by
  let n := Fintype.card V
  rcases (activeBlocks h w).eq_empty_or_nonempty with empty | ne
  · exact ⟨0,by simp,by simp [empty]⟩
  obtain ⟨B,hB,mx⟩ := exists_max_image _ N ne
  refine ⟨N B, (count B hB).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_univ B))) _),?_⟩
  calc
    _ ≤ ∑ A ∈ activeBlocks h w, (N B+1)*A.card*(k^2*n^2+1) := by
      refine sum_le_sum fun A ha => ?_
      have many : 1 ≤ A.card := card_pos.mpr (activeBlocks_props h ha).2.2.1
      have hu : A.card ≤ n := card_le_univ _
      rw [Nat.mul_assoc (N B+1)]
      refine Nat.mul_le_mul (Nat.add_le_add_right (mx A ha) 1) ?_
      calc
        k^2*A.card^3+1 = A.card*(k^2*A.card^2)+1 := by ring
        _ ≤ A.card*(k^2*n^2)+A.card :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))) many
        _ = _ := by ring
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (activeBlocks_card_sum_le h w))

theorem free_integer_12 (h : G.IsTree) (r : FreeRounder (treeGeo h)) (p : V → ℕ) :
    let w := fun t => (p t : ℝ)
    let n := Fintype.card V
    ∃ N T Q M, FreeSearchRun h w 106 N T Q ∧
      (∀ A ∈ activeBlocks h w, FreeIntegerBlock h p A 106 (N A) (T A)) ∧
      2^M ≤ 2*(106*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(106^2*A.card^3+1)) ≤ (M+1)*n*(106^2*n^2+1) ∧
      SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w := by
  let w := fun t => (p t : ℝ)
  have hw (t : V) : 0 ≤ w t := Nat.cast_nonneg _
  obtain ⟨N,T,Q,run,count,valid,lp,opt,_⟩ := free_search_12 h r hw
  obtain ⟨M,depth,budget⟩ := freeSweep_budget h w count
  refine ⟨N,T,Q,M,run,?_,depth,budget,valid,lp,opt⟩
  intro A ha
  obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
  exact freeInteger_block h cv many (pos hw) (by decide) (run.1 A ha)

end TreeSearch

#print axioms TreeSearch.freeGrid_update
#print axioms TreeSearch.freeGrid_trial
#print axioms TreeSearch.freeGrid_spread
#print axioms TreeSearch.freeGrid_lift
#print axioms TreeSearch.FreeGrid
#print axioms TreeSearch.freeGrid_solve
#print axioms TreeSearch.FreeIntegerBlock
#print axioms TreeSearch.freeInteger_block
#print axioms TreeSearch.freeSweep_budget
#print axioms TreeSearch.free_integer_12
