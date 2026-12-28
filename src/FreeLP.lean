import Identification

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {w : V → ℝ}
    {x : V → V → ℝ} {A H : Finset V} {Q : V → Finset V}

/-- A free diagonal is subject only to the unit box and the path constraints. -/
structure FreeRows (g : Geo V) (x : V → V → ℝ) (H : Finset V) : Prop where
  nn : ∀ i t, 0 ≤ x i t
  ub : ∀ i t, x i t ≤ 1
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

/-- Interface for rounding a single positive, nonsingleton block. -/
def FreeRounder (g : Geo V) : Prop :=
  ∀ {w : V → ℝ} {x : V → V → ℝ} {A : Finset V}, (∀ t, 0 < w t) →
    Conv g A → 1 < A.card → (∀ i t, 0 ≤ x i t) → (∀ i t, x i t ≤ 1) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)) →
    ∃ Q, SearchId g A Q ∧ ∀ i ∈ A, (∑ t ∈ Q i, w t) ≤ (35 / 3 : ℝ) * cost w (x i) A

structure FreeLinearRows (g : Geo V) (x : V → V → ℝ) (H : Finset V)
    (y : V → V → V → ℝ) : Prop where
  nn : ∀ i t, 0 ≤ x i t
  ub : ∀ i t, x i t ≤ 1
  aux : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∀ t ∈ g.p i j,
    0 ≤ y i j t ∧ y i j t ≤ x i t ∧ y i j t ≤ x j t
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, y i j t

theorem free_linear_iff : (∃ y, FreeLinearRows g x H y) ↔ FreeRows g x H := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨h.nn,h.ub,?_⟩
    intro i hi j hj hij
    apply (h.sep i hi j hj hij).trans
    refine sum_le_sum fun t ht => ?_
    exact le_min (h.aux i hi j hj hij t ht).2.1 (h.aux i hi j hj hij t ht).2.2
  · intro h
    refine ⟨fun i j t => min (x i t) (x j t), h.nn, h.ub, ?_, h.sep⟩
    intro i _ j _ _ t _
    exact ⟨le_min (h.nn i t) (h.nn j t),min_le_left _ _,min_le_right _ _⟩

theorem FreeRows.restrict (f : FreeRows g x H) (sub : A ⊆ H) : FreeRows g x A :=
  ⟨f.nn, f.ub, fun i hi j hj => f.sep i (sub hi) j (sub hj)⟩

theorem FreeRows.mono (f : FreeRows g x H) (hw : ∀ t, 0 ≤ w t)
    (i : V) (sub : A ⊆ H) : cost w (x i) A ≤ cost w (x i) H :=
  sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hw t) (f.nn i t))

/-- The stop case has no distinct pair. Otherwise the two inputs either
    share the first query on their path or enter the same child. -/
theorem SearchId.common (h : SearchId g H Q) : ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
    ∃ t ∈ g.p i j, t ∈ Q i ∧ t ∈ Q j := by
  induction h with
  | stop _ hc _ =>
    intro i hi j hj hij
    exact (hij (card_le_one.mp hc i hi j hj)).elim
  | @ask K Q q _ hit T _ bills ih =>
    intro i hi j hj hij
    by_cases hp : q ∈ g.p i j
    · have first (v : V) (hv : v ∈ K) : q ∈ Q v := by
        by_cases hvq : v = q
        · subst v
          rw [hit]
          exact mem_singleton_self _
        · rw [bills v hv hvq v (side_mem hv hvq)]
          exact mem_insert_self _ _
      exact ⟨q,hp,first i hi,first j hj⟩
    · have hjq : j ≠ q := fun he => hp (he ▸ endMem g i j)
      have ha : i ∈ side g K q j := mem_filter.mpr ⟨hi,hp⟩
      have hb : j ∈ side g K q j := side_mem hj hjq
      obtain ⟨t,ht,ht1,ht2⟩ := ih j hj hjq i ha j hb hij
      rw [bills j hj hjq i ha,bills j hj hjq j hb]
      exact ⟨t,ht,mem_insert_of_mem ht1,mem_insert_of_mem ht2⟩

theorem SearchId.free_lower (h : SearchId g H Q) (w : V → ℝ) :
    FreeRows g (incidence Q) H ∧
      ∀ i ∈ H, cost w (incidence Q i) H = ∑ t ∈ Q i, w t := by
  refine ⟨⟨fun i t => (incidence_box Q i t).1,fun i t => (incidence_box Q i t).2,?_⟩,?_⟩
  · intro i hi j hj hij
    obtain ⟨t,ht,hi',hj'⟩ := h.common i hi j hj hij
    calc
      1 = min (incidence Q i t) (incidence Q j t) := by simp [incidence,hi',hj']
      _ ≤ _ := single_le_sum (f := fun u => min (incidence Q i u) (incidence Q j u))
        (fun u _ => le_min (incidence_box Q i u).1 (incidence_box Q j u).1) ht
  · intro i hi
    have hf : H.filter (fun t => t ∈ Q i) = Q i := by
      ext t
      rw [mem_filter]
      exact ⟨fun ht => ht.2,fun ht => ⟨h.support i hi ht,ht⟩⟩
    unfold cost incidence
    simp only [mul_ite,mul_one,mul_zero]
    rw [← sum_filter,hf]

/-- On a tree edge the unqueried fraction of `i` must also be paid at its neighbor. -/
theorem FreeRows.edge (h : G.IsTree) (f : FreeRows (treeGeo h) x A)
    {i u : V} (hi : i ∈ A) (hu : u ∈ nbrs G A i) : 1 - x i i ≤ x i u := by
  obtain ⟨huA, adj⟩ := mem_filter.mp hu
  have hs := f.sep i hi u huA adj.ne
  rw [adj_interval h adj, sum_insert (by simpa using adj.ne : i ∉ ({u} : Finset V)),
    sum_singleton] at hs
  linarith only [hs, min_le_left (x i i) (x u i), min_le_left (x i u) (x u u)]

/-- Every feasible matrix pays at least the clipped price in that vertex's own row. -/
theorem FreeRows.star_bound (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x A) {i : V} (hi : i ∈ A) :
    posStar G w A i ≤ cost w (x i) A := by
  have ni : i ∉ nbrs G A i := fun hi' => (mem_filter.mp hi').2.ne rfl
  have sub : insert i (nbrs G A i) ⊆ A := insert_subset hi (filter_subset _ _)
  have p : posStar G w A i ≤ ∑ u ∈ nbrs G A i, w u := by
    rw [posStar, ite_eq_left hi]
    exact min_le_right _ _
  refine le_trans ?_ (f.mono hw i sub)
  unfold cost
  rw [sum_insert ni]
  calc
    posStar G w A i = posStar G w A i * x i i + posStar G w A i * (1 - x i i) := by ring
    _ ≤ w i * x i i + (∑ u ∈ nbrs G A i, w u) * (1 - x i i) :=
      add_le_add (mul_le_mul_of_nonneg_right (posStar_le_self hi) (f.nn i i))
        (mul_le_mul_of_nonneg_right p (sub_nonneg.mpr (f.ub i i)))
    _ ≤ _ := by
      rw [sum_mul]
      exact add_le_add le_rfl (sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (f.edge h hi hu) (hw u))

variable [Fintype V]

/-- The direct minimax feasible budgets on the whole tree in the original prices. -/
def fractionalFree (h : G.IsTree) (w : V → ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∃ x, FreeRows (treeGeo h) x univ ∧ ∀ i ∈ univ, cost w (x i) univ ≤ D}

def LP_free (h : G.IsTree) (w : V → ℝ) : ℝ := sInf (fractionalFree h w)

theorem opt_id_mem_free (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    OPT_id h w ∈ fractionalFree h w := by
  obtain ⟨Q, valid, eq⟩ := optimum_id_attained h hw
  obtain ⟨f, bill⟩ := valid.free_lower w
  refine ⟨opt_id_nonneg h hw, _, f, fun i hi => ?_⟩
  rw [bill i hi, ← eq]
  exact worst_target (tree_nonempty h) hi

theorem lp_free_lower (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    0 ≤ LP_free h w ∧ LP_free h w ≤ OPT_id h w :=
  ⟨le_csInf ⟨_, opt_id_mem_free h hw⟩ (fun _ hD => hD.1),
   csInf_le (show BddBelow (fractionalFree h w) from ⟨0, fun _ hD => hD.1⟩)
    (opt_id_mem_free h hw)⟩

end TreeSearch

#print axioms TreeSearch.FreeRows
#print axioms TreeSearch.FreeRounder
#print axioms TreeSearch.FreeLinearRows
#print axioms TreeSearch.free_linear_iff
#print axioms TreeSearch.FreeRows.restrict
#print axioms TreeSearch.FreeRows.mono
#print axioms TreeSearch.SearchId.common
#print axioms TreeSearch.SearchId.free_lower
#print axioms TreeSearch.FreeRows.edge
#print axioms TreeSearch.FreeRows.star_bound
#print axioms TreeSearch.fractionalFree
#print axioms TreeSearch.LP_free
#print axioms TreeSearch.opt_id_mem_free
#print axioms TreeSearch.lp_free_lower
