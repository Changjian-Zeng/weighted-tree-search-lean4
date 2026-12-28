import FreeBlocks
import FreeLift
import FreeProject

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {G : SimpleGraph V} {w : V → ℝ} {A : Finset V}
    {x : V → V → ℝ} {W : ℝ} {k n j : ℕ} {Q : V → Finset V}

/-- Inflate the accepted matrix, then apply the star-column transfer. -/
def freeMatrix (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) (k : ℕ)
    (x : V → V → ℝ) : V → V → ℝ :=
  starLift G w A (inflate x (1/(k:ℝ)))

/-- A clipped-price run yields a matrix for the original prices. The bound
    holds for every original-price comparator and uses no supplied LP solution. -/
theorem freeMatrix_sound (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (cv : Conv (treeGeo h) A) (many : 2 ≤ A.card) (pos : ∀ t ∈ A, 0 < w t)
    (hk : 1 < k) (top : Peak (posStar G w A) A W)
    (s : FreeSolve (treeGeo h) (posStar G w A) A W k j x n) :
    2^n ≤ 2*(k*A.card)+1 ∧ FreeRows (treeGeo h) (freeMatrix G w A k x) A ∧
    ∀ y D, FreeRows (treeGeo h) y A → (∀ i ∈ A, cost w (y i) A ≤ D) →
      ∀ i ∈ A, cost w (freeMatrix G w A k x i) A ≤ matrixFactor k * D := by
  have hp := posStar_pos h cv many pos
  have infl := (freeTest_pass hp hk (freeAccepted s)).1
  refine ⟨freeProbe_bound s,starLift_rows h w cv infl,?_⟩
  intro y D fy cap i hi
  have hd : W ≤ D := by
    obtain ⟨u,hu,he⟩ := top.1
    exact he.ge.trans ((fy.star_bound h hw hu).trans (cap u hu))
  have pay := freeSolve_bound cv hp ⟨i,hi⟩ top hk s fy
    (fun t ht => (fy.cost_posStar_le G w t).trans (cap t ht)) hd i hi
  exact (starLift_cost G hw A _ i).trans pay

def freeFactor (k : ℕ) : ℝ := 35 / 3 * matrixFactor k

theorem freeFactor_pos (hk : 1 < k) : 0 < freeFactor k :=
  mul_pos (by norm_num) (matrixFactor_pos hk)

theorem freeFactor_12 : freeFactor 106 = 12 := by norm_num [freeFactor, matrixFactor]

/-- A block records the actual projection and the strategy rounded from the
    very same inflated and lifted rows. -/
def FreeBlockRun (h : G.IsTree) (w : V → ℝ) (A : Finset V) (k n : ℕ)
    (Q : V → Finset V) : Prop :=
  ∃ W j x, Peak (posStar G w A) A W ∧
    FreeSolve (treeGeo h) (posStar G w A) A W k j x n ∧
    SearchId (treeGeo h) A Q ∧
    ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (freeMatrix G w A k x i) A

theorem freeBlock_total (h : G.IsTree) (r : FreeRounder (treeGeo h)) (hw : ∀ t, 0 ≤ w t)
    (cv : Conv (treeGeo h) A) (many : 2 ≤ A.card) (pos : ∀ t ∈ A, 0 < w t)
    (hk : 1 < k) : ∃ n Q, FreeBlockRun h w A k n Q := by
  have hp := posStar_pos h cv many pos
  have ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,hmax⟩ := exists_max_image A (posStar G w A) ne
  have top : Peak (posStar G w A) A (posStar G w A u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  obtain ⟨j,x,n,s⟩ := freeSolve_total cv hp (hp u) hmax ne hk
  have rows := (freeMatrix_sound h hw cv many pos hk top s).2.1
  obtain ⟨Q,valid,pay⟩ := r.on_block pos cv many rows
  exact ⟨n,Q,_,j,x,top,s,valid,pay⟩

theorem freeBlock_sound (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (cv : Conv (treeGeo h) A) (many : 2 ≤ A.card) (pos : ∀ t ∈ A, 0 < w t)
    (hk : 1 < k) (run : FreeBlockRun h w A k n Q) :
    2^n ≤ 2*(k*A.card)+1 ∧ SearchId (treeGeo h) A Q ∧
    ∀ y D, FreeRows (treeGeo h) y A → (∀ i ∈ A, cost w (y i) A ≤ D) →
      ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ freeFactor k * D := by
  obtain ⟨W,j,x,top,s,valid,pay⟩ := run
  obtain ⟨probes,_,costs⟩ := freeMatrix_sound h hw cv many pos hk top s
  refine ⟨probes,valid,?_⟩
  intro y D fy cap i hi
  rw [freeFactor, mul_assoc]
  exact (pay i hi).trans (mul_le_mul_of_nonneg_left (costs y D fy cap i hi) (by norm_num))

variable [Fintype V] {N : Finset V → ℕ} {T : Finset V → V → Finset V}

def FreeSearchRun (h : G.IsTree) (w : V → ℝ) (k : ℕ)
    (N : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V) : Prop :=
  (∀ A ∈ activeBlocks h w, FreeBlockRun h w A k (N A) (T A)) ∧
  Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w) Q

theorem freeSearch_total (h : G.IsTree) (r : FreeRounder (treeGeo h))
    (hw : ∀ t, 0 ≤ w t) (hk : 1 < k) : ∃ N T Q, FreeSearchRun h w k N T Q := by
  have pick (A : Finset V) : ∃ n Q, A ∈ activeBlocks h w → FreeBlockRun h w A k n Q := by
    by_cases ha : A ∈ activeBlocks h w
    · obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
      obtain ⟨n,Q,run⟩ := freeBlock_total h r hw cv many (pos hw) hk
      exact ⟨n,Q,fun _ => run⟩
    · exact ⟨0,fun _ => ∅,fun h' => (ha h').elim⟩
  let N := fun A => (pick A).choose
  let T := fun A => (pick A).choose_spec.choose
  obtain ⟨Q,sc⟩ := scan_total (treeGeo h)
    (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w)
  exact ⟨N,T,Q,(fun A => (pick A).choose_spec.choose_spec),sc⟩

/-- Bisection need not be monotone. The last rejected neighbor bounds
    all accepted block costs against a common global feasible budget. -/
theorem freeSearch_budget (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (hk : 1 < k)
    (run : FreeSearchRun h w k N T Q) {D : ℝ} (hD : D ∈ fractionalFree h w) :
    SearchId (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ freeFactor k * D := by
  obtain ⟨hn,blocks⟩ := (fractionalFree_iff h hw).mp hD
  have hb : 0 ≤ freeFactor k * D := mul_nonneg (freeFactor_pos hk).le hn
  have good (A : Finset V) (ha : A ∈ activeBlocks h w) :
      SearchId (treeGeo h) A (T A) ∧ ∀ i ∈ A, (∑ t ∈ T A i, w t) ≤ freeFactor k * D := by
    obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
    obtain ⟨_,valid,pay⟩ := freeBlock_sound h hw cv many (pos hw) hk (run.1 A ha)
    obtain ⟨y,fy,cap⟩ := blocks A ha
    exact ⟨valid,pay y D fy cap⟩
  obtain ⟨valid,pay⟩ := free_scan_sound h hw (b := fun _ => freeFactor k * D)
    (fun _ => hb) run.2 good
  exact ⟨valid,worst_upper (tree_nonempty h) pay⟩

theorem freeSearch_sound (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (hk : 1 < k)
    (run : FreeSearchRun h w k N T Q) :
    (∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(k*A.card)+1) ∧
    SearchId (treeGeo h) univ Q ∧
    worst w univ Q (tree_nonempty h) ≤ freeFactor k * LP_free h w ∧
    worst w univ Q (tree_nonempty h) ≤ freeFactor k * OPT_id h w ∧
    ∀ P, SearchId (treeGeo h) univ P →
      worst w univ Q (tree_nonempty h) ≤ freeFactor k * worst w univ P (tree_nonempty h) := by
  have opt := freeSearch_budget h hw hk run (opt_id_mem_free h hw)
  refine ⟨?_,opt.1,?_,opt.2,?_⟩
  · intro A ha
    obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
    exact (freeBlock_sound h hw cv many (pos hw) hk (run.1 A ha)).1
  · rw [mul_comm, ← div_le_iff₀ (freeFactor_pos hk)]
    refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
    intro D hD
    rw [div_le_iff₀ (freeFactor_pos hk), mul_comm]
    exact (freeSearch_budget h hw hk run hD).2
  · intro P hp
    exact opt.2.trans (mul_le_mul_of_nonneg_left (min_expense_id h hw hp) (freeFactor_pos hk).le)

/-- The fixed k = 106 run is compared directly with the free-diagonal LP,
    the identification optimum, and every deterministic identification strategy. -/
theorem free_search_12 (h : G.IsTree) (r : FreeRounder (treeGeo h)) (hw : ∀ t, 0 ≤ w t) :
    ∃ N T Q, FreeSearchRun h w 106 N T Q ∧
      (∀ A ∈ activeBlocks h w, 2^(N A) ≤ 2*(106*A.card)+1) ∧
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w ∧
      ∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 12 * worst w univ P (tree_nonempty h) := by
  have hk : 1 < (106 : ℕ) := by decide
  obtain ⟨N,T,Q,run⟩ := freeSearch_total h r hw hk
  have sound := freeSearch_sound h hw hk run
  rw [freeFactor_12] at sound
  exact ⟨N,T,Q,run,sound⟩

end TreeSearch

#print axioms TreeSearch.freeMatrix
#print axioms TreeSearch.freeMatrix_sound
#print axioms TreeSearch.freeFactor
#print axioms TreeSearch.freeFactor_pos
#print axioms TreeSearch.freeFactor_12
#print axioms TreeSearch.FreeBlockRun
#print axioms TreeSearch.freeBlock_total
#print axioms TreeSearch.freeBlock_sound
#print axioms TreeSearch.FreeSearchRun
#print axioms TreeSearch.freeSearch_total
#print axioms TreeSearch.freeSearch_budget
#print axioms TreeSearch.freeSearch_sound
#print axioms TreeSearch.free_search_12
