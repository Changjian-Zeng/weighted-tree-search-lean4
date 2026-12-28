import FreeLP

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {w : V → ℝ}
    {x : V → V → ℝ} {A : Finset V}

/-- Capping preserves separation. If both entries contributing to a minimum
    exceed one, that vertex alone certifies the capped path. -/
theorem free_cap (nn : ∀ i t, 0 ≤ x i t)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)) :
    FreeRows g (fun i t => min 1 (x i t)) A := by
  have cn (i t : V) : 0 ≤ min 1 (x i t) := le_min zero_le_one (nn i t)
  refine ⟨cn, fun _ _ => min_le_left _ _, ?_⟩
  intro i hi j hj ne
  by_cases hit : ∃ t ∈ g.p i j, 1 ≤ min (x i t) (x j t)
  · obtain ⟨t,ht,hv⟩ := hit
    refine le_trans ?_ (single_le_sum
      (f := fun u => min (min 1 (x i u)) (min 1 (x j u)))
      (fun u _ => le_min (cn i u) (cn j u)) ht)
    exact le_min (le_min le_rfl (hv.trans (min_le_left _ _)))
      (le_min le_rfl (hv.trans (min_le_right _ _)))
  · refine (sep i hi j hj ne).trans (sum_le_sum fun t ht => ?_)
    have hu : min (x i t) (x j t) ≤ 1 := le_of_not_ge (fun hv => hit ⟨t,ht,hv⟩)
    exact le_min (le_min hu (min_le_left _ _)) (le_min hu (min_le_right _ _))

/-- Each column is either retained at its own vertex or copied to its neighbors. -/
def starDest (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) (v : V) : Finset V :=
  if w v ≤ ∑ u ∈ nbrs G A v, w u then {v} else nbrs G A v

theorem starDest_sub (G : SimpleGraph V) (w : V → ℝ) {v : V} (hv : v ∈ A) :
    starDest G w A v ⊆ A := by
  unfold starDest
  split
  · exact singleton_subset_iff.mpr hv
  · exact filter_subset _ _

theorem starDest_price (G : SimpleGraph V) (w : V → ℝ) {v : V} (hv : v ∈ A) :
    ∑ t ∈ starDest G w A v, w t = posStar G w A v := by
  rw [posStar, ite_eq_left hv]
  unfold starDest starCap
  split
  · next h => rw [sum_singleton, min_eq_left h]
  · next h => rw [min_eq_right (le_of_not_ge h)]

theorem free_interval_conv (g : Geo V) (i j : V) : Conv g (g.p i j) := by
  intro u v hu hv t ht
  rcases mem_union.mp (g.tri u v i ht) with ht | ht
  · rw [g.symm] at ht
    exact subPath hu ht
  · exact subPath hv ht

theorem starDest_hit (h : G.IsTree) (w : V → ℝ) (cv : Conv (treeGeo h) A)
    {i j v : V} (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) (hv : v ∈ (treeGeo h).p i j) :
    ∃ t ∈ (treeGeo h).p i j, t ∈ starDest G w A v := by
  unfold starDest
  split
  · exact ⟨v,hv,mem_singleton_self _⟩
  · by_cases vi : v = i
    · exact first_step_mem_nbrs h (cv hi hj) (free_interval_conv _ _ _) hv
        (endMem _ _ _) (vi ▸ ne)
    · exact first_step_mem_nbrs h (cv hi hj) (free_interval_conv _ _ _) hv
        ((treeGeo h).left i j) vi

def freeSpread (S : V → Finset V) (A : Finset V) (x : V → V → ℝ) (i t : V) : ℝ :=
  ∑ v ∈ A, if t ∈ S v then x i v else 0

theorem freeSpread_nn (S : V → Finset V) (A : Finset V) (nn : ∀ i t, 0 ≤ x i t)
    (i t : V) : 0 ≤ freeSpread S A x i t := by
  refine sum_nonneg fun v _ => ?_
  split
  · exact nn i v
  · exact le_rfl

/-- Copying a column to several vertices may count it more than once.
    On each path one copy always suffices. -/
theorem freeSpread_sep (cv : Conv g A) (f : FreeRows g x A)
    {S : V → Finset V}
    (hits : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ v ∈ g.p i j, ∃ t ∈ g.p i j, t ∈ S v)
    (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) (ne : i ≠ j) :
    1 ≤ ∑ t ∈ g.p i j, min (freeSpread S A x i t) (freeSpread S A x j t) := by
  let m (v t : V) := if t ∈ S v then min (x i v) (x j v) else 0
  have nn (v t : V) : 0 ≤ m v t := by
    unfold m
    split
    · exact le_min (f.nn i v) (f.nn j v)
    · exact le_rfl
  calc
    1 ≤ ∑ v ∈ g.p i j, min (x i v) (x j v) := f.sep i hi j hj ne
    _ ≤ ∑ v ∈ g.p i j, ∑ t ∈ g.p i j, m v t := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨t,ht,htv⟩ := hits i hi j hj ne v hv
      exact le_trans (le_of_eq (ite_eq_left htv).symm)
        (single_le_sum (f := m v) (fun t _ => nn v t) ht)
    _ ≤ ∑ v ∈ A, ∑ t ∈ g.p i j, m v t :=
      sum_le_sum_of_subset_of_nonneg (cv hi hj) (fun v _ _ => sum_nonneg fun t _ => nn v t)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => le_min (sum_le_sum fun v _ => ?_) (sum_le_sum fun v _ => ?_)
      · unfold m
        split
        · exact min_le_left _ _
        · exact le_rfl
      · unfold m
        split
        · exact min_le_right _ _
        · exact le_rfl

def starLift (G : SimpleGraph V) (w : V → ℝ) (A : Finset V)
    (x : V → V → ℝ) (i t : V) : ℝ :=
  min 1 (freeSpread (starDest G w A) A x i t)

theorem starLift_rows (h : G.IsTree) (w : V → ℝ) (cv : Conv (treeGeo h) A)
    (f : FreeRows (treeGeo h) x A) : FreeRows (treeGeo h) (starLift G w A x) A :=
  free_cap (freeSpread_nn _ _ f.nn) (freeSpread_sep cv f
    (fun _ hi _ hj ne _ hv => starDest_hit h w cv hi hj ne hv))

theorem starLift_cost (G : SimpleGraph V) (hw : ∀ t, 0 ≤ w t) (A : Finset V)
    (x : V → V → ℝ) (i : V) :
    cost w (starLift G w A x i) A ≤ cost (posStar G w A) (x i) A := by
  calc
    _ ≤ cost w (freeSpread (starDest G w A) A x i) A :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw t)
    _ = _ := by
      unfold cost freeSpread
      simp only [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (starDest_sub G w hv),
        ← sum_mul, starDest_price G w hv]

theorem FreeRows.cost_posStar_le (G : SimpleGraph V) (f : FreeRows g x A) (w : V → ℝ) (i : V) :
    cost (posStar G w A) (x i) A ≤ cost w (x i) A :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (posStar_le_self ht) (f.nn i t)

/-- Star clipping preserves the entire feasible budget set, even for unequal row bounds. -/
theorem free_star_iff (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) (cv : Conv (treeGeo h) A)
    (b : V → ℝ) :
    (∃ x, FreeRows (treeGeo h) x A ∧ ∀ i ∈ A, cost w (x i) A ≤ b i) ↔
    (∃ x, FreeRows (treeGeo h) x A ∧ ∀ i ∈ A, cost (posStar G w A) (x i) A ≤ b i) := by
  constructor
  · rintro ⟨x,f,pay⟩
    exact ⟨x,f,fun i hi => (f.cost_posStar_le G w i).trans (pay i hi)⟩
  · rintro ⟨x,f,pay⟩
    exact ⟨_,starLift_rows h w cv f,fun i hi => (starLift_cost G hw A x i).trans (pay i hi)⟩

end TreeSearch

#print axioms TreeSearch.free_cap
#print axioms TreeSearch.starDest
#print axioms TreeSearch.starDest_sub
#print axioms TreeSearch.starDest_price
#print axioms TreeSearch.free_interval_conv
#print axioms TreeSearch.starDest_hit
#print axioms TreeSearch.freeSpread
#print axioms TreeSearch.freeSpread_nn
#print axioms TreeSearch.freeSpread_sep
#print axioms TreeSearch.starLift
#print axioms TreeSearch.starLift_rows
#print axioms TreeSearch.starLift_cost
#print axioms TreeSearch.FreeRows.cost_posStar_le
#print axioms TreeSearch.free_star_iff
