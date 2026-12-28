import FreeLP

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {w b : V → ℝ}
    {x : V → V → ℝ} {A : Finset V}

/-- Extend the original block prices to a globally positive function. -/
def blockPrice (w : V → ℝ) (A : Finset V) (t : V) := if t ∈ A then w t else 1

theorem FreeRounder.on_block (r : FreeRounder g) (pos : ∀ t ∈ A, 0 < w t)
    (cv : Conv g A) (many : 1 < A.card) (f : FreeRows g x A) :
    ∃ Q, SearchId g A Q ∧ ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) A := by
  have hw (t : V) : 0 < blockPrice w A t := by
    unfold blockPrice
    split
    · next ht => exact pos t ht
    · exact zero_lt_one
  obtain ⟨Q, valid, pay⟩ := r hw cv many f.nn f.ub f.sep
  refine ⟨Q, valid, fun i hi => ?_⟩
  have left : ∑ t ∈ Q i, w t = ∑ t ∈ Q i, blockPrice w A t :=
    sum_congr rfl fun t ht => (ite_eq_left (valid.support i hi ht)).symm
  have right : cost (blockPrice w A) (x i) A = cost w (x i) A := by
    refine sum_congr rfl fun t ht => ?_
    rw [blockPrice, ite_eq_left ht]
  rw [left, ← right]
  exact pay i hi

variable [Fintype V]

/-- Set every zero-price column to one. The remaining entries in row i
    come exclusively from i's component. -/
def joinFree (h : G.IsTree) (w : V → ℝ) (X : Finset V → V → V → ℝ) (i t : V) : ℝ :=
  let A := block (treeGeo h) univ (zeroVerts w) i
  if t ∈ zeroVerts w then 1 else if t ∈ A then X A i t else 0

theorem joinFree_cost (h : G.IsTree) (w : V → ℝ) (X : Finset V → V → V → ℝ) (i : V) :
    let A := block (treeGeo h) univ (zeroVerts w) i
    cost w (joinFree h w X i) univ = cost w (X A i) A := by
  let A := block (treeGeo h) univ (zeroVerts w) i
  have eq (t : V) : w t * joinFree h w X i t = if t ∈ A then w t * X A i t else 0 := by
    by_cases ht : t ∈ zeroVerts w
    · have h0 : w t = 0 := (mem_filter.mp ht).2
      simp [h0]
    · simp only [joinFree, ite_eq_right ht, mul_ite, mul_zero, A]
  unfold cost
  simp only [eq]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem joinFree_rows (h : G.IsTree) {X : Finset V → V → V → ℝ}
    (box : ∀ A i t, 0 ≤ X A i t ∧ X A i t ≤ 1)
    (good : ∀ A ∈ activeBlocks h w, FreeRows (treeGeo h) (X A) A) :
    FreeRows (treeGeo h) (joinFree h w X) univ := by
  have bounds (i t : V) : 0 ≤ joinFree h w X i t ∧ joinFree h w X i t ≤ 1 := by
    unfold joinFree
    dsimp only
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · split
      · exact box _ _ _
      · exact ⟨le_rfl,zero_le_one⟩
  refine ⟨fun i t => (bounds i t).1, fun i t => (bounds i t).2, ?_⟩
  intro i hi j hj hij
  by_cases dis : Disjoint ((treeGeo h).p i j) (zeroVerts w)
  · let B := block (treeGeo h) univ (zeroVerts w)
    have grp (u : V) (hu : u ∉ zeroVerts w) : B u ∈ groups (treeGeo h) univ (zeroVerts w) :=
      mem_image_of_mem B (mem_sdiff.mpr ⟨mem_univ u,hu⟩)
    have ni := disjoint_left.mp dis ((treeGeo h).left i j)
    have nj := disjoint_left.mp dis (endMem _ _ _)
    have hii : i ∈ B i := survivor (mem_sdiff.mpr ⟨hi,ni⟩)
    have hji : j ∈ B i := mem_filter.mpr ⟨hj,dis⟩
    have hjj : j ∈ B j := survivor (mem_sdiff.mpr ⟨hj,nj⟩)
    have same : B i = B j := groups_unique (tree_conv h) (grp i ni) (grp j nj) hji hjj
    have many : 2 ≤ (B i).card := by
      by_contra! hc
      exact hij (card_le_one.mp (by omega : (B i).card ≤ 1) i hii j hji)
    have ha : B i ∈ activeBlocks h w := mem_filter.mpr ⟨grp i ni,many⟩
    have cv := (activeBlocks_props h ha).1
    refine ((good _ ha).sep i hii j hji hij).trans (le_of_eq (sum_congr rfl ?_))
    intro t ht
    have htB : t ∈ B i := cv hii hji ht
    change min (X (B i) i t) (X (B i) j t) =
      min (if t ∈ zeroVerts w then 1 else if t ∈ B i then X (B i) i t else 0)
        (if t ∈ zeroVerts w then 1 else if t ∈ B j then X (B j) j t else 0)
    rw [← same, ite_eq_right (disjoint_left.mp dis ht), ite_eq_right (disjoint_left.mp dis ht),
      ite_eq_left htB, ite_eq_left htB]
  · obtain ⟨t,ht,hz⟩ := not_disjoint_iff.mp dis
    refine le_trans ?_ (single_le_sum
      (f := fun u => min (joinFree h w X i u) (joinFree h w X j u))
      (fun u _ => le_min (bounds i u).1 (bounds j u).1) ht)
    simp [joinFree, hz]

/-- The direct LP factors exactly into its active blocks. This equivalence also
    covers empty block families and input-specific budgets. -/
theorem free_blocks_iff (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (hb : ∀ i, 0 ≤ b i) :
    (∃ x, FreeRows (treeGeo h) x univ ∧ ∀ i ∈ univ, cost w (x i) univ ≤ b i) ↔
    (∀ A ∈ activeBlocks h w, ∃ x, FreeRows (treeGeo h) x A ∧ ∀ i ∈ A, cost w (x i) A ≤ b i) := by
  constructor
  · rintro ⟨x,f,pay⟩ A _
    exact ⟨x,f.restrict (subset_univ _),
      fun i _ => (f.mono hw i (subset_univ _)).trans (pay i (mem_univ i))⟩
  · intro blocks
    have pick (A : Finset V) : ∃ x : V → V → ℝ, (∀ i t, 0 ≤ x i t ∧ x i t ≤ 1) ∧
        (A ∈ activeBlocks h w → FreeRows (treeGeo h) x A) ∧
        (∀ i ∈ A, cost w (x i) A ≤ b i) := by
      by_cases ha : A ∈ activeBlocks h w
      · obtain ⟨x,f,pay⟩ := blocks A ha
        exact ⟨x,fun i t => ⟨f.nn i t,f.ub i t⟩,fun _ => f,pay⟩
      · exact ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl,zero_le_one⟩,fun h' => (ha h').elim,
          fun i _ => by simpa [cost] using hb i⟩
    let X := fun A => (pick A).choose
    refine ⟨joinFree h w X, joinFree_rows h (fun A => (pick A).choose_spec.1)
      (fun A => (pick A).choose_spec.2.1), ?_⟩
    intro i hi
    rw [joinFree_cost]
    let A := block (treeGeo h) univ (zeroVerts w) i
    by_cases hz : i ∈ zeroVerts w
    · have e : A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
        disjoint_left.mp (mem_filter.mp ht).2 ((treeGeo h).left i t) hz
      change cost w (X A i) A ≤ b i
      rw [e]
      simpa [cost] using hb i
    · exact (pick A).choose_spec.2.2 i (survivor (mem_sdiff.mpr ⟨hi,hz⟩))

theorem fractionalFree_iff (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) {D : ℝ} :
    D ∈ fractionalFree h w ↔ 0 ≤ D ∧
      ∀ A ∈ activeBlocks h w, ∃ x, FreeRows (treeGeo h) x A ∧ ∀ i ∈ A, cost w (x i) A ≤ D := by
  exact and_congr_right (fun hD => free_blocks_iff h hw (b := fun _ => D) (fun _ => hD))

/-- The scan consumes zero budget and passes each nontrivial survivor
    to its prescribed block strategy. -/
theorem free_scan_sound (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (hb : ∀ i, 0 ≤ b i)
    {T : Finset V → V → Finset V} {Q : V → Finset V}
    (sc : Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅)
      univ (zeroVerts w) Q)
    (good : ∀ A ∈ activeBlocks h w, SearchId (treeGeo h) A (T A) ∧
      ∀ i ∈ A, (∑ t ∈ T A i, w t) ≤ b i) :
    SearchId (treeGeo h) univ Q ∧ ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ b i := by
  have hz : (∑ t ∈ zeroVerts w, w t) = 0 := sum_eq_zero fun t ht => (mem_filter.mp ht).2
  refine scan_sound_id hw (tree_conv h) sc (fun i _ => by rw [hz]; exact hb i) ?_
  intro A sub cv ne dis wh
  simp only [hz, sub_zero]
  by_cases hc : 2 ≤ A.card
  · rw [ite_eq_left hc]
    exact good A (mem_filter.mpr ⟨(groups_iff (tree_conv h)).mpr ⟨sub,cv,ne,dis,wh⟩,hc⟩)
  · rw [ite_eq_right hc]
    exact ⟨SearchId.stop _ (by omega) (fun _ _ => rfl),
      fun i _ => by rw [sum_empty]; exact hb i⟩

theorem free_round_global (h : G.IsTree) (r : FreeRounder (treeGeo h))
    (hw : ∀ t, 0 ≤ w t) (f : FreeRows (treeGeo h) x univ) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      ∀ i ∈ univ, (∑ t ∈ Q i, w t) ≤ (35/3:ℝ) * cost w (x i) univ := by
  let b := fun i => (35/3:ℝ) * cost w (x i) univ
  have hb (i : V) : 0 ≤ b i :=
    mul_nonneg (by norm_num) (sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn i t))
  have pick (A : Finset V) : ∃ Q, A ∈ activeBlocks h w →
      SearchId (treeGeo h) A Q ∧ ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ b i := by
    by_cases ha : A ∈ activeBlocks h w
    · obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
      obtain ⟨Q,valid,pay⟩ := r.on_block (pos hw) cv many (f.restrict (subset_univ A))
      exact ⟨Q,fun _ => ⟨valid,fun i hi => (pay i hi).trans
        (mul_le_mul_of_nonneg_left (f.mono hw i (subset_univ A)) (by norm_num))⟩⟩
    · exact ⟨fun _ => ∅,fun ha' => (ha ha').elim⟩
  let T := fun A => (pick A).choose
  obtain ⟨Q,sc⟩ := scan_total (treeGeo h)
    (fun A => if 2 ≤ A.card then T A else fun _ => ∅) univ (zeroVerts w)
  exact ⟨Q,free_scan_sound h hw hb sc (fun A => (pick A).choose_spec)⟩

theorem lp_free_gap (h : G.IsTree) (r : FreeRounder (treeGeo h)) (hw : ∀ t, 0 ≤ w t) :
    0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w ∧ OPT_id h w ≤ (35/3:ℝ) * LP_free h w := by
  refine ⟨(lp_free_lower h hw).1,(lp_free_lower h hw).2,?_⟩
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 35/3)]
  refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
  rintro D ⟨_,x,f,cap⟩
  obtain ⟨Q,valid,pay⟩ := free_round_global h r hw f
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 35/3),mul_comm]
  exact (min_expense_id h hw valid).trans (worst_upper (tree_nonempty h)
    (fun i hi => (pay i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) (by norm_num))))

end TreeSearch

#print axioms TreeSearch.blockPrice
#print axioms TreeSearch.FreeRounder.on_block
#print axioms TreeSearch.joinFree
#print axioms TreeSearch.joinFree_cost
#print axioms TreeSearch.joinFree_rows
#print axioms TreeSearch.free_blocks_iff
#print axioms TreeSearch.fractionalFree_iff
#print axioms TreeSearch.free_scan_sound
#print axioms TreeSearch.free_round_global
#print axioms TreeSearch.lp_free_gap
