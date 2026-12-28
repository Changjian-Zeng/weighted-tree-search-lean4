import FreeLP

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch.P12.UnitEdge

theorem tree : (⊤ : SimpleGraph Bool).IsTree := by
  refine ⟨connected_top,?_⟩
  intro i p cyc
  have no_triangle : ∀ i j k : Bool, i ≠ j → j ≠ k → k ≠ i → False := by decide
  exact no_triangle i p.snd p.penultimate (p.adj_snd cyc.not_nil).ne
    cyc.snd_ne_penultimate (p.adj_penultimate cyc.not_nil).ne

def price (_ : Bool) : ℝ := 1

theorem interval_full {i j : Bool} (ne : i ≠ j) :
    (treeGeo tree).p i j = univ := by
  rw [adj_interval tree ((top_adj i j).mpr ne)]
  ext t
  cases i <;> cases j <;> cases t <;> simp_all

theorem cost_eq (p : Bool → ℝ) : cost price p univ = p true + p false := by
  simp [cost,price]

def half (_ _ : Bool) : ℝ := 1 / 2
def hit (i t : Bool) : ℝ := if i = t then 1 else 1 / 2

theorem free_witness : 1 ∈ fractionalFree tree price := by
  refine ⟨zero_le_one,half,⟨fun _ _ => by norm_num [half],fun _ _ => by norm_num [half],?_⟩,?_⟩
  · intro i _ j _ ne
    rw [interval_full ne]
    norm_num [half,Fintype.sum_bool]
  · intro i _
    rw [cost_eq]
    norm_num [half]

theorem hit_witness : (3 / 2 : ℝ) ∈ fractional tree price := by
  have f : Feasible (treeGeo tree) price hit univ := by
    refine ⟨fun _ => zero_lt_one,?_,fun i _ => by simp [hit],?_⟩
    · intro i t
      unfold hit
      split <;> norm_num
    intro i _ j _ ne
    rw [interval_full ne,Fintype.sum_bool]
    cases i <;> cases j <;> norm_num [hit] at *
  obtain ⟨y,lin⟩ := linear_iff.mpr f
  refine ⟨hit,y,lin,?_⟩
  intro i _
  rw [cost_eq]
  cases i <;> norm_num [hit]

theorem free_lower {D : ℝ} (hd : D ∈ fractionalFree tree price) : 1 ≤ D := by
  obtain ⟨_,x,f,cap⟩ := hd
  have h := f.sep true (mem_univ _) false (mem_univ _) (by decide)
  rw [interval_full (by decide : true ≠ false)] at h
  apply le_trans _ (cap true (mem_univ _))
  apply h.trans
  exact sum_le_sum fun _ _ => by simp [price]

theorem hit_lower {D : ℝ} (hd : D ∈ fractional tree price) : 3 / 2 ≤ D := by
  obtain ⟨x,y,lin,cap⟩ := hd
  have f := linear_iff.mp ⟨y,lin⟩
  have h := f.sep true (mem_univ _) false (mem_univ _) (by decide)
  rw [interval_full (by decide : true ≠ false),Fintype.sum_bool] at h
  have c := cap true (mem_univ _)
  have d := cap false (mem_univ _)
  rw [cost_eq,f.diag true (mem_univ _)] at c
  rw [cost_eq,f.diag false (mem_univ _)] at d
  linarith only [c,d,h,min_le_right (x true true) (x false true),
    min_le_left (x true false) (x false false)]

theorem lp_free : LP_free tree price = 1 :=
  IsLeast.csInf_eq (show IsLeast (fractionalFree tree price) 1 from
    ⟨free_witness,fun _ => free_lower⟩)

theorem lp_hit : LP tree price = 3 / 2 :=
  IsLeast.csInf_eq (show IsLeast (fractional tree price) (3 / 2) from
    ⟨hit_witness,fun _ => hit_lower⟩)

theorem active_iff (A : Finset Bool) :
    A ∈ activeBlocks tree price ↔ A = univ := by
  constructor
  · intro ha
    exact eq_univ_of_card A (le_antisymm (card_le_univ A)
      (by simpa using (activeBlocks_props tree ha).2.1))
  · rintro rfl
    refine mem_filter.mpr ⟨(groups_iff (tree_conv tree)).mpr
      ⟨Subset.rfl,tree_conv tree,tree_nonempty tree,?_,fun _ _ _ ht _ => ht⟩,?_⟩
    · simp [zeroVerts,price]
    · simp

theorem star_eq : posStar (⊤ : SimpleGraph Bool) price univ = price := by
  have n (v : Bool) : nbrs (⊤ : SimpleGraph Bool) univ v = {!v} := by
    ext u
    cases u <;> cases v <;> simp [nbrs,top_adj]
  funext v
  rw [posStar,ite_eq_left (mem_univ _),starCap,n,sum_singleton]
  simp [price]

theorem normalized_iff {D : ℝ} :
    D ∈ fractionalId tree price ↔ 2 * D ∈ fractional tree price := by
  constructor
  · intro h
    have h' := h.2 univ ((active_iff univ).mpr rfl)
    rw [star_eq] at h'
    exact h'
  · intro h
    refine ⟨by linarith only [hit_lower h],?_⟩
    intro A ha
    rw [(active_iff A).mp ha,star_eq]
    exact h

theorem lp_id : LP_id tree price = 3 / 4 := by
  apply IsLeast.csInf_eq
  constructor
  · rw [normalized_iff,show (2:ℝ) * (3 / 4) = 3 / 2 by norm_num]
    exact hit_witness
  · intro D hd
    linarith only [hit_lower (normalized_iff.mp hd)]

theorem comparison :
    LP_id tree price < LP_free tree price ∧ LP_free tree price < LP tree price := by
  rw [lp_id,lp_free,lp_hit]
  norm_num

end TreeSearch.P12.UnitEdge

#print axioms TreeSearch.P12.UnitEdge.tree
#print axioms TreeSearch.P12.UnitEdge.price
#print axioms TreeSearch.P12.UnitEdge.interval_full
#print axioms TreeSearch.P12.UnitEdge.cost_eq
#print axioms TreeSearch.P12.UnitEdge.half
#print axioms TreeSearch.P12.UnitEdge.hit
#print axioms TreeSearch.P12.UnitEdge.free_witness
#print axioms TreeSearch.P12.UnitEdge.hit_witness
#print axioms TreeSearch.P12.UnitEdge.free_lower
#print axioms TreeSearch.P12.UnitEdge.hit_lower
#print axioms TreeSearch.P12.UnitEdge.lp_free
#print axioms TreeSearch.P12.UnitEdge.lp_hit
#print axioms TreeSearch.P12.UnitEdge.active_iff
#print axioms TreeSearch.P12.UnitEdge.star_eq
#print axioms TreeSearch.P12.UnitEdge.normalized_iff
#print axioms TreeSearch.P12.UnitEdge.lp_id
#print axioms TreeSearch.P12.UnitEdge.comparison
