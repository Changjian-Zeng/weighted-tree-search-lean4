import Bound
import Delete
import Routing
import Components
import Linear
import Grid
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {G : SimpleGraph V} {W : ℝ} {d k j n : ℕ} {Q : V → Finset V}

/-- Cost of the worst target, including its final successful query. -/
def worst (w : V → ℝ) (H : Finset V) (Q : V → Finset V) (ne : H.Nonempty) : ℝ :=
  H.sup' ne (fun i => ∑ t ∈ Q i, w t)

theorem worst_upper {D : ℝ} (ne : H.Nonempty)
    (h : ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ D) : worst w H Q ne ≤ D :=
  sup'_le _ _ h

theorem worst_target (ne : H.Nonempty) (hi : i ∈ H) :
    (∑ t ∈ Q i, w t) ≤ worst w H Q ne :=
  le_sup' (fun j => ∑ t ∈ Q j, w t) hi

/-- An exact comparison independent of any choice of LP solver. -/
theorem linear_sandwich (cv : Conv g H) (hw : ∀ t, 0 < w t)
    (ne : H.Nonempty) (wd : Width w H d) (D : ℝ) :
    (Can g w H (fun _ => D) →
      ∃ x y, LinearRows g w x H y ∧ ∀ i ∈ H, cost w (x i) H ≤ D) ∧
    (∀ x y, LinearRows g w x H y → (∀ i ∈ H, cost w (x i) H ≤ D) →
      (∃ Q, Trace g w x .enter H Q (H.card*(d+1))) ∧
      ∀ Q n, Trace g w x .enter H Q n → Search g H Q ∧ worst w H Q ne ≤ 16*D) := by
  constructor
  · rintro ⟨P,hs,b⟩
    obtain ⟨f,pay⟩ := lower hw hs
    obtain ⟨y,hy⟩ := linear_iff.mpr f
    exact ⟨_,y,hy,fun i hi => (pay i hi).le.trans (b i hi)⟩
  · intro x y h b
    obtain ⟨total,sound⟩ := bounded_round (linear_iff.mp ⟨y,h⟩) cv ne wd
    refine ⟨total,?_⟩
    intro Q n run
    obtain ⟨s,pay⟩ := sound Q n run
    exact ⟨s,worst_upper ne fun i hi =>
      (pay i hi).trans (mul_le_mul_of_nonneg_left (b i hi) (by norm_num))⟩

variable [Fintype V]

theorem tree_nonempty (h : G.IsTree) : (univ : Finset V).Nonempty := by
  let := h.connected.nonempty
  exact univ_nonempty

theorem tree_conv (h : G.IsTree) : Conv (treeGeo h) univ :=
  fun {_ _} _ _ => subset_univ _

/-- Arbitrary positive vertex prices. One trace constructs a single policy on
    the actual input tree. The universal comparison is outside the construction. -/
theorem weighted_tree_search (h : G.IsTree) (hw : ∀ t, 0 < w t) (hk : 1 < k)
    (top : Peak w univ W) (wd : Width w univ d) :
    (∃ j x n Q, RunTree (treeGeo h) w univ W k d j x n Q) ∧
    ∀ j x n Q, RunTree (treeGeo h) w univ W k d j x n Q →
      2^n ≤ 2*(k*Fintype.card V)+1 ∧ Search (treeGeo h) univ Q ∧
        ∀ P, Search (treeGeo h) univ P →
          worst w univ Q (tree_nonempty h) ≤ factor k * worst w univ P (tree_nonempty h) := by
  have ne := tree_nonempty h
  refine ⟨run_exists (tree_conv h) hw ne top wd hk,?_⟩
  intro j x n Q run
  obtain ⟨count,sound,pay⟩ := run_sound (tree_conv h) hw ne top hk run
  refine ⟨by simpa using count,sound,?_⟩
  intro P hp
  exact worst_upper ne (pay P _ hp (fun _ hi => worst_target ne hi))

theorem tree_search_17 (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    ∃ W d j x n Q, Peak w univ W ∧ Width w univ d ∧
      RunTree (treeGeo h) w univ W 49 d j x n Q ∧ Search (treeGeo h) univ Q ∧
        ∀ P, Search (treeGeo h) univ P →
          worst w univ Q (tree_nonempty h) ≤ 17 * worst w univ P (tree_nonempty h) := by
  obtain ⟨W,d,top,wd⟩ := price_spread hw (tree_nonempty h)
  obtain ⟨⟨j,x,n,Q,run⟩,sound⟩ := weighted_tree_search h hw (by decide : 1 < 49) top wd
  obtain ⟨_,hp,hq⟩ := sound j x n Q run
  rw [factor_17] at hq
  exact ⟨W,d,j,x,n,Q,top,wd,run,hp,hq⟩

/-- For integer costs below 2^L the construction has at most |V|(L+3)
    entry/scale stages per path, represented by the index of Trace. -/
theorem integer_tree (h : G.IsTree) (p : V → ℕ) {L W : ℕ}
    (hw : ∀ t, 0 < p t) (size : ∀ t, p t < 2^L)
    (top : Peak (fun t => (p t : ℝ)) univ W) (hk : 1 < k) :
    let w := fun t => (p t : ℝ)
    (∃ j x n Q, RunTree (treeGeo h) w univ W k (L+2) j x n Q) ∧
    ∀ j x n Q, RunTree (treeGeo h) w univ W k (L+2) j x n Q →
      2^n ≤ 2*(k*Fintype.card V)+1 ∧ Search (treeGeo h) univ Q ∧
      (∀ P, Search (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ factor k * worst w univ P (tree_nonempty h)) ∧
      let den := (k-1)*(k*Fintype.card V*W)
      ∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (den : ℤ) ∧
        inflate x (1/(k:ℝ)) i t = (m : ℝ)/(den:ℝ) := by
  let w := fun t => (p t : ℝ)
  have pos (t : V) : 0 < w t := by unfold w; exact_mod_cast hw t
  have lo : ∀ t ∈ univ, 1 ≤ w t := by
    intro t _
    unfold w
    exact_mod_cast (show 1 ≤ p t from hw t)
  have hi : ∀ t ∈ univ, w t < 2^L := by
    intro t _
    unfold w
    exact_mod_cast size t
  have pw : 0 < W := by exact_mod_cast (top_positive pos top)
  obtain ⟨total,sound⟩ := weighted_tree_search h pos hk top (bit_width lo hi)
  refine ⟨total,?_⟩
  intro j x n Q run
  obtain ⟨a,b,c⟩ := sound j x n Q run
  refine ⟨a,b,c,?_⟩
  simpa only [card_univ] using
    (test_grid (w := p) (tree_nonempty h) hk pw (accepted run.1)).2


/-- Joint bound for both stages of one run, using the *same* matrix and tree.
    The first coordinate counts row/path checks in whole-matrix sweeps.
    The second counts all stage entries across the constructed tree. -/
theorem resource_bounds (h : G.IsTree) (hw : ∀ t, 0 < w t) (hk : 1 < k)
    (run : RunTree (treeGeo h) w univ W k d j x n Q) :
    let N := Fintype.card V
    (n+1)*(k^2*N^3+1) ≤ (2*(k*N)+1)*(k^2*N^3+1) ∧
    ∃ b, Calls (treeGeo h) w (inflate x (1/(k:ℝ))) .enter univ Q (N*(d+1)) b ∧
      b ≤ N * (N*(d+1)+1) := by
  obtain ⟨solve,tr⟩ := run
  have ready : Ready (treeGeo h) w (inflate x (1/(k:ℝ))) univ .enter :=
    ⟨(test_pass hw hk (accepted solve)).1,tree_conv h,tree_nonempty h⟩
  obtain ⟨b,cb⟩ := count_trace tr ready
  have limit := calls_bound cb ready
  have ub := probe_bound solve
  rw [card_univ] at ub limit cb
  exact ⟨Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n:=n)).trans_le ub),b,cb,limit⟩

theorem integer_search_17 (h : G.IsTree) (p : V → ℕ) {L : ℕ}
    (hw : ∀ t, 0 < p t) (size : ∀ t, p t < 2^L) :
    let w := fun t => (p t : ℝ)
    let N := Fintype.card V
    ∃ (W j : ℕ) (x : V → V → ℝ) (n : ℕ) (Q : V → Finset V) (b : ℕ),
      Peak w univ W ∧ RunTree (treeGeo h) w univ W 49 (L+2) j x n Q ∧
      (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧
      Calls (treeGeo h) w (inflate x (1/(49:ℝ))) .enter univ Q (N*(L+3)) b ∧
      b ≤ N*(N*(L+3)+1) ∧ Search (treeGeo h) univ Q ∧
      ∀ P, Search (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 17 * worst w univ P (tree_nonempty h) := by
  let w := fun t => (p t : ℝ)
  have hw' (t : V) : 0 < w t := by unfold w; exact_mod_cast hw t
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ w (tree_nonempty h)
  have top : Peak w univ (p u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  have hk : 1 < (49:ℕ) := by decide
  obtain ⟨⟨j,x,n,Q,run⟩,sound⟩ := integer_tree h p hw size top hk
  obtain ⟨_,search,hq,_⟩ := sound j x n Q run
  obtain ⟨checks,b,cb,lim⟩ := resource_bounds h hw' hk run
  rw [factor_17] at hq
  norm_num only [Nat.cast_ofNat] at cb
  exact ⟨p u,j,x,n,Q,b,top,run,checks,cb,lim,search,hq⟩


/-- All attainable worst prices of one deterministic decision tree on the full graph. -/
def expenses (h : G.IsTree) (w : V → ℝ) : Set ℝ :=
  {D | ∃ P, Search (treeGeo h) univ P ∧ worst w univ P (tree_nonempty h) = D}

def fractional (h : G.IsTree) (w : V → ℝ) : Set ℝ :=
  {D | ∃ x y, LinearRows (treeGeo h) w x univ y ∧
    ∀ i ∈ (univ : Finset V), cost w (x i) univ ≤ D}

def OPT (h : G.IsTree) (w : V → ℝ) : ℝ := sInf (expenses h w)
def LP (h : G.IsTree) (w : V → ℝ) : ℝ := sInf (fractional h w)

theorem optimum_attained (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    ∃ P, Search (treeGeo h) univ P ∧ worst w univ P (tree_nonempty h) = OPT h w := by
  obtain ⟨_,_,_,_,_,Q,_,_,_,hs,_⟩ := tree_search_17 h hw
  let S := (univ : Finset (V → Finset V)).filter (Search (treeGeo h) univ)
  have ne : S.Nonempty := ⟨Q,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨P,hP,least⟩ := exists_min_image S (fun T => worst w univ T (tree_nonempty h)) ne
  have valid := (mem_filter.mp hP).2
  have mem : worst w univ P (tree_nonempty h) ∈ expenses h w := ⟨P,valid,rfl⟩
  have lb : worst w univ P (tree_nonempty h) ∈ lowerBounds (expenses h w) := by
    rintro D ⟨T,ht,rfl⟩
    exact least T (mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact ⟨P,valid,le_antisymm (le_csInf ⟨_,mem⟩ lb) (csInf_le ⟨_,lb⟩ mem)⟩

theorem min_expense (h : G.IsTree) (hw : ∀ t, 0 < w t)
    (valid : Search (treeGeo h) univ Q) :
    OPT h w ≤ worst w univ Q (tree_nonempty h) := by
  obtain ⟨i,hi⟩ := tree_nonempty h
  refine csInf_le (show BddBelow (expenses h w) from ⟨w i,?_⟩) ⟨Q,valid,rfl⟩
  rintro b ⟨P,hp,rfl⟩
  obtain ⟨f,eq⟩ := lower hw hp
  exact (f.billSelf hi).trans ((eq i hi).le.trans (worst_target _ hi))

theorem lp_opt (h : G.IsTree) (hw : ∀ t, 0 < w t) :
    LP h w ≤ OPT h w ∧ OPT h w ≤ 16 * LP h w := by
  have ne := tree_nonempty h
  obtain ⟨d,wd⟩ := width_exists hw ne
  have rel := linear_sandwich (tree_conv h) hw ne wd
  obtain ⟨P,hp,eq⟩ := optimum_attained h hw
  have mem : OPT h w ∈ fractional h w :=
    (rel _).1 ⟨P,hp,fun _ hi => (worst_target ne hi).trans eq.le⟩
  constructor
  · obtain ⟨i,hi⟩ := ne
    refine csInf_le (show BddBelow (fractional h w) from ⟨w i,?_⟩) mem
    rintro b ⟨x,y,hx,cap⟩
    exact ((linear_iff.mp ⟨y,hx⟩).billSelf hi).trans (cap i hi)
  · rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
    refine le_csInf (show (fractional h w).Nonempty from ⟨_,mem⟩) ?_
    rintro b ⟨x,y,hx,cap⟩
    obtain ⟨⟨Q,t⟩,sound⟩ := (rel b).2 x y hx cap
    obtain ⟨hs,bound⟩ := sound Q _ t
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
    exact (min_expense h hw hs).trans bound

/-- With a fixed accuracy parameter this produces one decision tree. Any choices
    made within the stated construction satisfy the same comparison with OPT. -/
theorem tree_search_guarantee (h : G.IsTree) (hw : ∀ t, 0 < w t) (hk : 1 < k) :
    LP h w ≤ OPT h w ∧ OPT h w ≤ 16 * LP h w ∧
    ∃ W d, Peak w univ W ∧ Width w univ d ∧
      (∃ j x n Q, RunTree (treeGeo h) w univ W k d j x n Q) ∧
      ∀ j x n Q, RunTree (treeGeo h) w univ W k d j x n Q →
        Search (treeGeo h) univ Q ∧ worst w univ Q (tree_nonempty h) ≤ factor k * OPT h w := by
  obtain ⟨W,d,top,wd⟩ := price_spread hw (tree_nonempty h)
  obtain ⟨total,sound⟩ := weighted_tree_search h hw hk top wd
  obtain ⟨P,hP,eq⟩ := optimum_attained h hw
  obtain ⟨lo,hi⟩ := lp_opt h hw
  refine ⟨lo,hi,W,d,top,wd,total,?_⟩
  intro j x n Q run
  obtain ⟨_,valid,pay⟩ := sound j x n Q run
  exact ⟨valid,by simpa only [eq] using pay P hP⟩

end TreeSearch

#print axioms TreeSearch.worst
#print axioms TreeSearch.worst_upper
#print axioms TreeSearch.worst_target
#print axioms TreeSearch.linear_sandwich
#print axioms TreeSearch.tree_nonempty
#print axioms TreeSearch.tree_conv
#print axioms TreeSearch.weighted_tree_search
#print axioms TreeSearch.tree_search_17
#print axioms TreeSearch.integer_tree
#print axioms TreeSearch.resource_bounds
#print axioms TreeSearch.integer_search_17
#print axioms TreeSearch.expenses
#print axioms TreeSearch.fractional
#print axioms TreeSearch.OPT
#print axioms TreeSearch.LP
#print axioms TreeSearch.optimum_attained
#print axioms TreeSearch.min_expense
#print axioms TreeSearch.lp_opt
#print axioms TreeSearch.tree_search_guarantee
