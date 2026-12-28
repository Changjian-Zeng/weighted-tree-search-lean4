import StrongGrid

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {x y : V → V → ℝ} {a : ℝ}
  {D M W k b j n : ℕ} {p : V → ℕ} {H U K S : Finset V} {Q : V → Finset V}

theorem OnGrid.bounded_fraction (hg : OnGrid D a) (hD : 0 < D)
    (lo : 0 ≤ a) (hi : a ≤ (M : ℝ)) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((D*M : ℕ) : ℤ) ∧ a = (m : ℝ) / D := by
  obtain ⟨m,hm⟩ := hg
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  have h₀ : 0 ≤ (m : ℝ) := hm ▸ mul_nonneg hp.le lo
  have h₁ : (m : ℝ) ≤ (D : ℝ) * M := hm ▸ mul_le_mul_of_nonneg_left hi hp.le
  exact ⟨m,by exact_mod_cast h₀,by exact_mod_cast h₁,
    (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hm)⟩

/-- Any subset of columns is allowed, including a prefix of a row scan. -/
theorem GridBox.row_fraction (hy : GridBox D y) (hD : 0 < D)
    (top : ∀ t ∈ H, (p t : ℝ) ≤ W) (i : V) (sub : S ⊆ H) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((D*H.card*W : ℕ) : ℤ) ∧
      cost (fun t => (p t : ℝ)) (y i) S = (m : ℝ) / D := by
  rw [Nat.mul_assoc]
  apply (grid_row_cost (p := p) (fun i t => (hy i t).2.2) i S).bounded_fraction hD
  · exact sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg (p t)) (hy i t).1
  · calc
      _ ≤ ∑ _t ∈ S, (W : ℝ) := sum_le_sum fun t ht =>
        (mul_le_of_le_one_right (Nat.cast_nonneg (p t)) (hy i t).2.1).trans (top t (sub ht))
      _ = (S.card : ℝ) * W := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((H.card * W : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right W (card_le_card sub)

/-- A scale has the tighter price bound, even for feasible matrices with
entries larger than one. Only the active prices need an upper bound. -/
theorem maxScale_fraction (hy : ∀ i t, OnGrid D (y i t)) (hD : 0 < D)
    (top : ∀ t ∈ K, (p t : ℝ) ≤ W) (f : Feasible g (fun t => (p t : ℝ)) y U)
    (cv : Conv g K) (sub : K ⊆ U) (ne : K.Nonempty) :
    ∃ m : ℤ, 0 < m ∧ m ≤ ((D*W : ℕ) : ℤ) ∧
      maxScale g (fun t => (p t : ℝ)) y U K = (m : ℝ) / D := by
  obtain ⟨c,r⟩ := maxScale_credit f cv sub ne
  have hg := maxScale_grid (g := g) (p := p) hy U K
  obtain ⟨m,lo,hi,eq⟩ := hg.bounded_fraction hD r.pos.le (r.witness.trans (top c r.anchor))
  refine ⟨m,lt_of_le_of_ne lo ?_,hi,eq⟩
  intro e
  rw [← e,Int.cast_zero,zero_div] at eq
  exact r.pos.ne' eq

/-- Uniform numerator bounds for all row subsets and all valid reference
and active sets inside a block, with one common denominator. -/
def ScaleSize (g : Geo V) (p : V → ℕ) (H : Finset V) (D W : ℕ) (y : V → V → ℝ) : Prop :=
  0 < D ∧
  (∀ i S, S ⊆ H → ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((D*H.card*W : ℕ) : ℤ) ∧
    cost (fun t => (p t : ℝ)) (y i) S = (m : ℝ) / D) ∧
  ∀ U K, U ⊆ H → K ⊆ U → Conv g K → K.Nonempty →
    ∃ m : ℤ, 0 < m ∧ m ≤ ((D*W : ℕ) : ℤ) ∧
      maxScale g (fun t => (p t : ℝ)) y U K = (m : ℝ) / D

theorem strong_run_size (hp : ∀ t, 0 < p t) (hk : 1 < k)
    (top : Peak (fun t => (p t : ℝ)) H W)
    (run : StrongRun g (fun t => (p t : ℝ)) H W k j x n Q b) :
    ScaleSize g p H ((k-1)*(k*H.card*W)) W (inflate x (1/(k:ℝ))) := by
  have hw (t : V) : 0 < (p t : ℝ) := by exact_mod_cast hp t
  have hW : 0 < W := by exact_mod_cast top_positive hw top
  obtain ⟨t,ht,_⟩ := top.1
  have ne : H.Nonempty := ⟨t,ht⟩
  have hD : 0 < (k-1)*(k*H.card*W) := Nat.mul_pos (Nat.sub_pos_of_lt hk)
    (Nat.mul_pos (Nat.mul_pos (lt_trans Nat.zero_lt_one hk) (card_pos.mpr ne)) hW)
  have hy := (strong_run_grid ne hk hW run).2.1
  have f := (test_pass hw hk (accepted run.1)).1
  refine ⟨hD,fun i _ sub => hy.row_fraction hD top.2 i sub,?_⟩
  intro U K su sk cv nk
  exact maxScale_fraction (fun i t => (hy i t).2.2) hD
    (fun t ht => top.2 t (su (sk ht))) (f.restrict su) cv sk nk

theorem strong_block_size [Fintype V] {G : SimpleGraph V} (h : G.IsTree)
    (active : H ∈ activeBlocks h (fun t => (p t : ℝ))) (hk : 1 < k)
    (top : Peak (posStar G (fun t => (p t : ℝ)) H) H W)
    (run : StrongRun (treeGeo h) (posStar G (fun t => (p t : ℝ)) H) H W k j x n Q b) :
    ScaleSize (treeGeo h) (posStarNat G p H) H ((k-1)*(k*H.card*W)) W
      (inflate x (1/(k:ℝ))) := by
  obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h active
  have hp (t : V) (ht : t ∈ H) : 0 < p t := by
    exact_mod_cast pos (fun _ => Nat.cast_nonneg _) t ht
  have eq : (fun t => (posStarNat G p H t : ℝ)) = posStar G (fun t => (p t : ℝ)) H :=
    funext (posStarNat_cast G p H)
  rw [← eq] at top run
  exact strong_run_size (posStarNat_pos h cv many hp) hk top run

end TreeSearch

#print axioms TreeSearch.OnGrid.bounded_fraction
#print axioms TreeSearch.GridBox.row_fraction
#print axioms TreeSearch.maxScale_fraction
#print axioms TreeSearch.ScaleSize
#print axioms TreeSearch.strong_run_size
#print axioms TreeSearch.strong_block_size
