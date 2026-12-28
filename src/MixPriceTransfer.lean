import MixPrice
import MixLift
import FreeLift

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.MixedPrice
open TreeSearch.P12
attribute [local instance] TreeSearch.P12.capDec
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {I K H F S C : Finset V} {z i j l : V} {a : V → ℝ} {D P U : ℝ}


variable {J L : Finset V} {N : V → Finset V} {u : V → ℝ}

/-- Each available source column is copied to a family of destinations.
Illegal columns and columns outside the current region contribute nothing. -/
def spread (K L : Finset V) (N : V → Finset V) (x : V → V → ℝ) (i t : V) : ℝ :=
  min 1 (freeSpread N (K ∩ L) x i t)

theorem spread_sep (cv : Conv g K) (inc : I ⊆ K) (f : Mixed.Rows g I L F x)
    (hits : ∀ v ∈ K ∩ L, Replaces g I v (N v)) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      1 ≤ ∑ t ∈ g.p i j, min (freeSpread N (K ∩ L) x i t) (freeSpread N (K ∩ L) x j t) := by
  intro i hi j hj ne
  let m (v t : V) := if t ∈ N v then min (x i v) (x j v) else 0
  have nn (v t : V) : 0 ≤ m v t := by
    unfold m
    split
    · exact le_min (f.nn i v) (f.nn j v)
    · exact le_rfl
  let A := g.p i j ∩ L
  have sub : A ⊆ K ∩ L := inter_subset_inter (cv (inc hi) (inc hj)) Subset.rfl
  calc
    1 ≤ ∑ v ∈ g.p i j, min (x i v) (x j v) := f.sep i hi j hj ne
    _ = ∑ v ∈ A, min (x i v) (x j v) := by
      symm
      refine sum_subset inter_subset_left fun v hv hn => ?_
      have hl : v ∉ L := fun hl => hn (mem_inter.mpr ⟨hv,hl⟩)
      rw [f.off i hi v hl,f.off j hj v hl,min_self]
    _ ≤ ∑ v ∈ A, ∑ t ∈ g.p i j, m v t := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨t,ht,htv⟩ := hits v (sub hv) i hi j hj ne (mem_inter.mp hv).1
      exact le_trans (le_of_eq (ite_eq_left htv).symm)
        (single_le_sum (f := m v) (fun t _ => nn v t) ht)
    _ ≤ ∑ v ∈ K ∩ L, ∑ t ∈ g.p i j, m v t :=
      sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => sum_nonneg fun t _ => nn v t)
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

theorem spread_cost (f : Mixed.Rows g I L F x)
    (hw : ∀ t ∈ K, t ∈ J → 0 ≤ w t)
    (dest : ∀ v ∈ K ∩ L, N v ⊆ K ∩ J)
    (price : ∀ v ∈ K ∩ L, (∑ t ∈ N v, w t) ≤ u v) (hi : i ∈ I) :
    cost w (spread K L N x i) K ≤ cost u (x i) K := by
  calc
    _ ≤ cost w (freeSpread N (K ∩ L) x i) K := by
      refine sum_le_sum fun t ht => ?_
      by_cases hj : t ∈ J
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw t ht hj)
      have he : freeSpread N (K ∩ L) x i t = 0 :=
        sum_eq_zero fun v hv =>
          ite_eq_right (fun hm => hj (mem_inter.mp (dest v hv hm)).2)
      simp [spread,he]
    _ = ∑ v ∈ K ∩ L, (∑ t ∈ N v, w t) * x i v := by
      unfold cost freeSpread
      simp only [mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
        ((dest v hv).trans inter_subset_left),sum_mul]
    _ ≤ ∑ v ∈ K ∩ L, u v * x i v := sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_right (price v hv) (f.nn i v)
    _ = cost u (x i) K := by
      refine sum_subset inter_subset_left fun v hv hn => ?_
      rw [f.off i hi v (fun hl => hn (mem_inter.mpr ⟨hv,hl⟩)),mul_zero]

/-- Lemma 17, including both changes of prices and changes of the legal
columns, with a diagonal requirement chosen separately for each target. -/
theorem column_transfer (cv : Conv g K) (inc : I ⊆ K) (f : Mixed.Rows g I L F x)
    (hw : ∀ t ∈ K, t ∈ J → 0 ≤ w t)
    (dest : ∀ v ∈ K ∩ L, N v ⊆ K ∩ J)
    (price : ∀ v ∈ K ∩ L, (∑ t ∈ N v, w t) ≤ u v)
    (keep : ∀ i ∈ I, i ∈ F → i ∈ N i)
    (hits : ∀ v ∈ K ∩ L, Replaces g I v (N v)) :
    Mixed.Rows g I J F (spread K L N x) ∧ (∀ i t, t ∉ J → spread K L N x i t = 0) ∧
      (∀ i ∈ I, cost w (spread K L N x i) K ≤ cost u (x i) K) := by
  have ok := free_cap (freeSpread_nn N (K ∩ L) f.nn) (spread_sep cv inc f hits)
  have off (i t : V) (ht : t ∉ J) : spread K L N x i t = 0 := by
    have h : freeSpread N (K ∩ L) x i t = 0 :=
      sum_eq_zero fun v hv =>
        ite_eq_right (fun hv' => ht (mem_inter.mp (dest v hv hv')).2)
    simp [spread,h]
  refine ⟨⟨ok.nn,ok.ub,fun i _ => off i,?_,ok.sep⟩,off,
    fun _ hi => spread_cost f hw dest price hi⟩
  intro i hi hf
  have hl : i ∈ L := by
    by_contra h
    exact zero_ne_one ((f.off i hi i h).symm.trans (f.diag i hi hf))
  apply min_eq_left
  have h := single_le_sum (f := fun v => if i ∈ N v then x i v else 0)
    (s := K ∩ L) (fun v _ => by split <;> first | exact f.nn _ _ | exact le_rfl)
    (mem_inter.mpr ⟨inc hi,hl⟩)
  rw [ite_eq_left (keep i hi hf),f.diag i hi hf] at h
  exact h

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.spread
#print axioms TreeSearch.MixedPrice.spread_sep
#print axioms TreeSearch.MixedPrice.spread_cost
#print axioms TreeSearch.MixedPrice.column_transfer
