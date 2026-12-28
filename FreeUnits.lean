import FreeCount
import FreeGrid
import TwelveTrace
import PfxGrid

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {G : SimpleGraph V} {p : V → ℕ} {A : Finset V}
    {k n b : ℕ} {Q : V → Finset V}

/-- Instantiate the counting interface with the actual optional-target trace. -/
theorem freeUnits_rounder (g : Geo V) :
    FreeCountRounder g (fun w x A Q b => P12.Trace g w x false A A Q b) := by
  intro w x A hw cv many nn _ sep
  have rows : P12.Rows g w x A := ⟨hw,nn,sep⟩
  obtain ⟨Q,b,tr,count,valid,pay⟩ :=
    P12.rounded false rows cv (card_pos.mp (by omega)) (by simp)
  exact ⟨Q,valid,pay,b,count,tr⟩

/-- Extend the original prices, in integer units, exactly as in the block trace. -/
def blockPriceNat (p : V → ℕ) (A : Finset V) (t : V) : ℕ := if t ∈ A then p t else 1

theorem blockPriceNat_cast (p : V → ℕ) (A : Finset V) :
    (fun t => (blockPriceNat p A t : ℝ)) = blockPrice (fun t => (p t : ℝ)) A := by
  funext t
  by_cases ht : t ∈ A <;> simp [blockPriceNat,blockPrice,ht]

/-- The accepted iterate x produces y by inflation and star transfer. Both the
    block trace and its prefix grids use this same y. The two price functions
    agree on the whole block and differ only in their extension outside it. -/
def FreeUnitsBlock (h : G.IsTree) (p : V → ℕ) (A : Finset V)
    (k n b : ℕ) (Q : V → Finset V) : Prop :=
  let w := fun t => (p t : ℝ)
  ∃ (W : ℕ), ∃ j x,
    let D := k*A.card*W
    let D' := (k-1)*D
    let y := freeMatrix G w A k x
    0 < W ∧ Peak (posStar G w A) A W ∧
    FreeSolve (treeGeo h) (posStar G w A) A W k j x n ∧ 2^n ≤ 2*(k*A.card)+1 ∧
    GridBox D x ∧ GridBox D' (inflate x (1/(k:ℝ))) ∧ GridBox D' y ∧
    P12.PrefixGrid (treeGeo h) p D' y ∧ P12.PrefixGrid (treeGeo h) (blockPriceNat p A) D' y ∧
    FreeRows (treeGeo h) y A ∧ P12.Trace (treeGeo h) (blockPrice w A) y false A A Q b ∧
    b ≤ A.card ∧ SearchId (treeGeo h) A Q ∧
    ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (y i) A

theorem freeUnits_block (h : G.IsTree) (cv : Conv (treeGeo h) A) (many : 2 ≤ A.card)
    (pos : ∀ t ∈ A, 0 < (p t : ℝ)) (hk : 1 < k)
    (run : FreeCountBlock h (fun w x A Q b => P12.Trace (treeGeo h) w x false A A Q b)
      (fun t => (p t : ℝ)) A k n Q b) :
    FreeUnitsBlock h p A k n b Q := by
  obtain ⟨W,j,x,top,s,valid,pay,count,tr⟩ := run
  obtain ⟨u,hu,he⟩ := top.1
  have eq : (posStarNat G p A u : ℝ) = W := (posStarNat_cast G p A u).trans he
  rw [← eq] at top s
  have hp : 0 < posStarNat G p A u := by exact_mod_cast top_positive (posStar_pos h cv many pos) top
  obtain ⟨gx,gi,gy,_⟩ := freeGrid_solve h ⟨u,hu⟩ hk hp s
  have hd : 0 < (k-1)*(k*A.card*posStarNat G p A u) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hk)
      (Nat.mul_pos (Nat.mul_pos (lt_trans Nat.zero_lt_one hk) (card_pos.mpr ⟨u,hu⟩)) hp)
  have hw (t : V) : 0 ≤ (p t : ℝ) := Nat.cast_nonneg _
  obtain ⟨depth,rows,_⟩ := freeMatrix_sound h hw cv many pos hk top s
  exact ⟨_,j,x,hp,top,s,depth,gx,gi,gy,P12.prefix_grid (fun i t => (gy i t).2.2) hd,
    P12.prefix_grid (fun i t => (gy i t).2.2) hd,rows,tr,count,valid,pay⟩

variable [Fintype V]

/-- A single identification strategy with its original-price approximation,
    projection records, prefix grids, zero scan and global recursion count. -/
theorem free_integer_trace_12 (h : G.IsTree) (p : V → ℕ) :
    let w := fun t => (p t : ℝ)
    let n := Fintype.card V
    ∃ (N B : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V) (M : ℕ),
      (∀ A ∈ activeBlocks h w, FreeUnitsBlock h p A 106 (N A) (B A) (T A)) ∧
      (∑ A ∈ activeBlocks h w, B A) ≤ n ∧ 2^M ≤ 2*(106*n)+1 ∧
      (∑ A ∈ activeBlocks h w, (N A+1)*(106^2*A.card^3+1)) ≤ (M+1)*n*(106^2*n^2+1) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 12 * worst w univ P (tree_nonempty h) := by
  let w := fun t => (p t : ℝ)
  have hw (t : V) : 0 ≤ w t := Nat.cast_nonneg _
  obtain ⟨N,B,T,Q,run,calls,depth,valid,lp,opt,allP⟩ :=
    free_count_12 h (freeUnits_rounder (treeGeo h)) hw
  obtain ⟨M,mx,budget⟩ := freeSweep_budget h w depth
  refine ⟨N,B,T,Q,M,?_,calls,mx,budget,run.2,valid,lp,opt,allP⟩
  intro A ha
  obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
  exact freeUnits_block h cv many (pos hw) (by decide) (run.1 A ha)

end TreeSearch

#print axioms TreeSearch.freeUnits_rounder
#print axioms TreeSearch.blockPriceNat
#print axioms TreeSearch.blockPriceNat_cast
#print axioms TreeSearch.FreeUnitsBlock
#print axioms TreeSearch.freeUnits_block
#print axioms TreeSearch.free_integer_trace_12
