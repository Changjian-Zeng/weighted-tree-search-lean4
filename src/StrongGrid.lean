import StrongIdentification

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {x : V → V → ℝ} {a : ℝ}
  {D W k b j n : ℕ} {p : V → ℕ} {H : Finset V} {Q : V → Finset V}

theorem OnGrid.nat_mul (ha : OnGrid D a) (v : ℕ) : OnGrid D ((v : ℝ) * a) := by
  obtain ⟨z,hz⟩ := ha
  refine ⟨(v : ℤ) * z, ?_⟩
  rw [mul_left_comm, hz, Int.cast_mul, Int.cast_natCast]

theorem grid_row_cost (hx : ∀ i t, OnGrid D (x i t)) (i : V) (S : Finset V) :
    OnGrid D (cost (fun t => (p t : ℝ)) (x i) S) := by
  unfold cost
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact grid_zero D
  | @insert t S ht ih =>
    rw [sum_insert ht]
    exact grid_add ((hx i t).nat_mul (p t)) ih

/-- A scale is a price or a row sum. No new division occurs when the
    reference set changes. This also works on external matrices off the box. -/
theorem maxScale_grid (hx : ∀ i t, OnGrid D (x i t)) (U K : Finset V) :
    OnGrid D (maxScale g (fun t => (p t : ℝ)) x U K) := by
  by_cases ne : K.Nonempty
  · rcases maxScale_eq_term (g := g) (w := fun t => (p t : ℝ)) (x := x) (H := U) ne with
      ⟨c,_,eq⟩ | ⟨c,_,i,_,_,eq⟩
    · rw [eq]
      simpa only [mul_one] using (grid_one D).nat_mul (p c)
    · rw [eq]
      exact grid_row_cost hx i _
  · rw [maxScale,dite_eq_right ne]
    exact grid_zero D

/-- A certificate for the actual saved matrix, its inflated form, every
    outside row sum and every recomputed scale on the original block. -/
def StrongGrid (g : Geo V) (p : V → ℕ) (H : Finset V) (W k : ℕ) (x : V → V → ℝ) : Prop :=
  let D := k * H.card * W
  let D' := (k-1)*D
  let y := inflate x (1/(k:ℝ))
  GridBox D x ∧ GridBox D' y ∧
    (∀ i S, OnGrid D' (cost (fun t => (p t : ℝ)) (y i) S)) ∧
    ∀ U K, OnGrid D' (maxScale g (fun t => (p t : ℝ)) y U K)

theorem strong_run_grid (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (run : StrongRun g (fun t => (p t : ℝ)) H W k j x n Q b) :
    StrongGrid g p H W k x := by
  have hx := grid_trial ne hk hW (accepted run.1) (grid_seed _)
  have hy := grid_inflate hk hx
  exact ⟨hx,hy,grid_row_cost (fun i t => (hy i t).2.2),
    maxScale_grid (fun i t => (hy i t).2.2)⟩

variable [Fintype V] {G : SimpleGraph V}

/-- Integer hitting, with arbitrary price magnitudes, budget and scale grid
    for the very same run as the approximation. -/
theorem strong_integer_search_17 (h : G.IsTree) (p : V → ℕ) (hp : ∀ t, 0 < p t) :
    let w := fun t => (p t : ℝ)
    let N := Fintype.card V
    ∃ (W : ℕ), ∃ j x n Q b, Peak w univ W ∧ 0 < W ∧
      StrongRun (treeGeo h) w univ W 49 j x n Q b ∧
      2^n ≤ 2*(49*N)+1 ∧ (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧
      b ≤ N ∧ StrongGrid (treeGeo h) p univ W 49 x ∧
      Search (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ 17 * OPT h w := by
  let w := fun t => (p t : ℝ)
  have hw (t : V) : 0 < w t := by unfold w; exact_mod_cast hp t
  have hk : 1 < (49 : ℕ) := by decide
  obtain ⟨u,hu,mx⟩ := exists_max_image _ w (tree_nonempty h)
  have top : Peak w univ (p u) := ⟨⟨u,hu,rfl⟩,mx⟩
  obtain ⟨⟨j,x,n,Q,b,run⟩,sound⟩ := strong_weighted_tree_search h hw hk top
  obtain ⟨probes,sweeps,calls,valid,pay⟩ := sound j x n Q b run
  rw [factor_17] at pay
  exact ⟨p u,j,x,n,Q,b,top,hp u,run,probes,sweeps,calls,
    strong_run_grid (tree_nonempty h) hk (hp u) run,valid,pay⟩

omit [Fintype V] in
/-- Apply the grid statement to any of the block runs in the identification
    theorem. The prices used to compute the scale are the block's star prices. -/
theorem strong_block_grid (h : G.IsTree) (p : V → ℕ) (ne : H.Nonempty)
    (hk : 1 < k) (hW : 0 < W)
    (run : StrongRun (treeGeo h) (posStar G (fun t => (p t : ℝ)) H) H W k j x n Q b) :
    StrongGrid (treeGeo h) (posStarNat G p H) H W k x := by
  have eq : (fun t => (posStarNat G p H t : ℝ)) = posStar G (fun t => (p t : ℝ)) H :=
    funext (posStarNat_cast G p H)
  rw [← eq] at run
  exact strong_run_grid ne hk hW run

end TreeSearch

#print axioms TreeSearch.OnGrid.nat_mul
#print axioms TreeSearch.grid_row_cost
#print axioms TreeSearch.maxScale_grid
#print axioms TreeSearch.StrongGrid
#print axioms TreeSearch.strong_run_grid
#print axioms TreeSearch.strong_integer_search_17
#print axioms TreeSearch.strong_block_grid
