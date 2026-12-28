import FreeSearch

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {w : V → ℝ}
    {x : V → V → ℝ} {A : Finset V} {k n b : ℕ} {Q : V → Finset V}
    {L : (V → ℝ) → (V → V → ℝ) → Finset V → (V → Finset V) → ℕ → Prop}

/-- The certificate refers to the very strategy and matrix in the row guarantee. -/
def FreeCountRounder (g : Geo V)
    (L : (V → ℝ) → (V → V → ℝ) → Finset V → (V → Finset V) → ℕ → Prop) : Prop :=
  ∀ {w : V → ℝ} {x : V → V → ℝ} {A : Finset V}, (∀ t, 0 < w t) →
    Conv g A → 1 < A.card → (∀ i t, 0 ≤ x i t) → (∀ i t, x i t ≤ 1) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)) →
    ∃ Q, SearchId g A Q ∧ (∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) A) ∧
      ∃ b ≤ A.card, L w x A Q b

theorem FreeCountRounder.toFreeRounder (r : FreeCountRounder g L) : FreeRounder g := by
  intro w x A hw cv many nn ub sep
  obtain ⟨Q,valid,pay,_⟩ := r hw cv many nn ub sep
  exact ⟨Q,valid,pay⟩

theorem FreeCountRounder.on_block (r : FreeCountRounder g L) (pos : ∀ t ∈ A, 0 < w t)
    (cv : Conv g A) (many : 1 < A.card) (f : FreeRows g x A) :
    ∃ Q b, SearchId g A Q ∧ (∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) A) ∧
      b ≤ A.card ∧ L (blockPrice w A) x A Q b := by
  have hw (t : V) : 0 < blockPrice w A t := by
    unfold blockPrice
    split
    · next ht => exact pos t ht
    · exact zero_lt_one
  obtain ⟨Q,valid,pay,b,count,cert⟩ := r hw cv many f.nn f.ub f.sep
  refine ⟨Q,b,valid,?_,count,cert⟩
  intro i hi
  have left : ∑ t ∈ Q i, w t = ∑ t ∈ Q i, blockPrice w A t :=
    sum_congr rfl fun t ht => (ite_eq_left (valid.support i hi ht)).symm
  have right : cost (blockPrice w A) (x i) A = cost w (x i) A := by
    refine sum_congr rfl fun t ht => ?_
    rw [blockPrice, ite_eq_left ht]
  rw [left, ← right]
  exact pay i hi

/-- One projection witness supplies both the cost bound and the trace. -/
def FreeCountBlock (h : G.IsTree)
    (L : (V → ℝ) → (V → V → ℝ) → Finset V → (V → Finset V) → ℕ → Prop)
    (w : V → ℝ) (A : Finset V) (k n : ℕ) (Q : V → Finset V) (b : ℕ) : Prop :=
  ∃ W j x, Peak (posStar G w A) A W ∧
    FreeSolve (treeGeo h) (posStar G w A) A W k j x n ∧
    SearchId (treeGeo h) A Q ∧
    (∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (freeMatrix G w A k x i) A) ∧
    b ≤ A.card ∧ L (blockPrice w A) (freeMatrix G w A k x) A Q b

theorem FreeCountBlock.forget {h : G.IsTree} (run : FreeCountBlock h L w A k n Q b) :
    FreeBlockRun h w A k n Q := by
  obtain ⟨W,j,x,top,s,valid,pay,_⟩ := run
  exact ⟨W,j,x,top,s,valid,pay⟩

theorem FreeCountBlock.bound {h : G.IsTree} (run : FreeCountBlock h L w A k n Q b) :
    b ≤ A.card := by
  obtain ⟨_,_,_,_,_,_,_,count,_⟩ := run
  exact count

theorem freeCountBlock_total (h : G.IsTree) (r : FreeCountRounder (treeGeo h) L)
    (hw : ∀ t, 0 ≤ w t) (cv : Conv (treeGeo h) A) (many : 2 ≤ A.card)
    (pos : ∀ t ∈ A, 0 < w t) (hk : 1 < k) :
    ∃ n Q b, FreeCountBlock h L w A k n Q b := by
  have hp := posStar_pos h cv many pos
  have ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,hmax⟩ := exists_max_image A (posStar G w A) ne
  have top : Peak (posStar G w A) A (posStar G w A u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  obtain ⟨j,x,n,s⟩ := freeSolve_total cv hp (hp u) hmax ne hk
  have rows := (freeMatrix_sound h hw cv many pos hk top s).2.1
  obtain ⟨Q,b,valid,pay,count,cert⟩ := r.on_block pos cv many rows
  exact ⟨n,Q,b,_,j,x,top,s,valid,pay,count,cert⟩

variable [Fintype V] {N B : Finset V → ℕ} {T : Finset V → V → Finset V}

def FreeCountRun (h : G.IsTree)
    (L : (V → ℝ) → (V → V → ℝ) → Finset V → (V → Finset V) → ℕ → Prop)
    (w : V → ℝ) (k : ℕ) (N B : Finset V → ℕ)
    (T : Finset V → V → Finset V) (Q : V → Finset V) : Prop :=
  (∀ A ∈ activeBlocks h w, FreeCountBlock h L w A k (N A) (T A) (B A)) ∧
  Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q

theorem FreeCountRun.toFreeSearchRun {h : G.IsTree} (run : FreeCountRun h L w k N B T Q) :
    FreeSearchRun h w k N T Q :=
  ⟨fun A ha => (run.1 A ha).forget,run.2⟩

theorem FreeCountRun.total_calls {h : G.IsTree} (run : FreeCountRun h L w k N B T Q) :
    (∑ A ∈ activeBlocks h w, B A) ≤ Fintype.card V :=
  (sum_le_sum fun A ha => (run.1 A ha).bound).trans (activeBlocks_card_sum_le h w)

theorem freeCount_total (h : G.IsTree) (r : FreeCountRounder (treeGeo h) L)
    (hw : ∀ t, 0 ≤ w t) (hk : 1 < k) : ∃ N B T Q, FreeCountRun h L w k N B T Q := by
  have pick (A : Finset V) : ∃ n Q b, A ∈ activeBlocks h w → FreeCountBlock h L w A k n Q b := by
    by_cases ha : A ∈ activeBlocks h w
    · obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
      obtain ⟨n,Q,b,run⟩ := freeCountBlock_total h r hw cv many (pos hw) hk
      exact ⟨n,Q,b,fun _ => run⟩
    · exact ⟨0,fun _ => ∅,0,fun h' => (ha h').elim⟩
  let N := fun A => (pick A).choose
  let T := fun A => (pick A).choose_spec.choose
  let B := fun A => (pick A).choose_spec.choose_spec.choose
  obtain ⟨Q,sc⟩ := scan_total (treeGeo h)
    (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w)
  exact ⟨N,B,T,Q,(fun A => (pick A).choose_spec.choose_spec.choose_spec),sc⟩

/-- The rounded policy, all its block traces, the projection probe bounds and
    the total recursive count are witnessed together. -/
theorem free_count_12 (h : G.IsTree) (r : FreeCountRounder (treeGeo h) L) (hw : ∀ t, 0 ≤ w t) :
    ∃ N B T Q, FreeCountRun h L w 106 N B T Q ∧
      (∑ A ∈ activeBlocks h w, B A) ≤ Fintype.card V ∧
      (∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(106*A.card)+1) ∧
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 12 * worst w univ P (tree_nonempty h) := by
  have hk : 1 < (106 : ℕ) := by decide
  obtain ⟨N,B,T,Q,run⟩ := freeCount_total h r hw hk
  have sound := freeSearch_sound h hw hk run.toFreeSearchRun
  rw [freeFactor_12] at sound
  exact ⟨N,B,T,Q,run,run.total_calls,sound⟩

end TreeSearch

#print axioms TreeSearch.FreeCountRounder
#print axioms TreeSearch.FreeCountRounder.toFreeRounder
#print axioms TreeSearch.FreeCountRounder.on_block
#print axioms TreeSearch.FreeCountBlock
#print axioms TreeSearch.FreeCountBlock.forget
#print axioms TreeSearch.FreeCountBlock.bound
#print axioms TreeSearch.freeCountBlock_total
#print axioms TreeSearch.FreeCountRun
#print axioms TreeSearch.FreeCountRun.toFreeSearchRun
#print axioms TreeSearch.FreeCountRun.total_calls
#print axioms TreeSearch.freeCount_total
#print axioms TreeSearch.free_count_12
