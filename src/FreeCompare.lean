import FreeLift
import FreeBlocks

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

variable {V : Type} {G : SimpleGraph V} {w : V → ℝ} {A : Finset V}
    {x : V → V → ℝ} {D : ℝ}

/-- Raise the diagonal only when comparing to the older fixed-diagonal relaxation. -/
def freeComplete (x : V → V → ℝ) (i t : V) : ℝ := if t = i then 1 else x i t

theorem FreeRows.complete (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (f : FreeRows (treeGeo h) x A) (hp : ∀ t, 0 < posStar G w A t) :
    Feasible (treeGeo h) (posStar G w A) (freeComplete x) A ∧
    ∀ i ∈ A, cost (posStar G w A) (freeComplete x i) A ≤ 2 * cost w (x i) A := by
  have mono (i t : V) : x i t ≤ freeComplete x i t := by
    unfold freeComplete
    split
    · exact f.ub i t
    · exact le_rfl
  refine ⟨⟨hp, fun i t => (f.nn i t).trans (mono i t),fun i _ => ite_eq_left rfl,?_⟩,?_⟩
  · intro i hi j hj ne
    exact (f.sep i hi j hj ne).trans
      (sum_le_sum fun t _ => min_le_min (mono i t) (mono j t))
  · intro i hi
    let p := posStar G w A
    have eq : (∑ t ∈ A, if t = i then p i else 0) = p i := by
      rw [sum_eq_single_of_mem i hi]
      · exact ite_eq_left rfl
      · exact fun _ _ ne => ite_eq_right ne
    calc
      _ ≤ ∑ t ∈ A, (p t * x i t + if t = i then p i else 0) := by
        refine sum_le_sum fun t _ => ?_
        change p t * freeComplete x i t ≤ _
        by_cases he : t = i
        · subst t
          rw [freeComplete, ite_eq_left rfl, ite_eq_left rfl, mul_one]
          exact le_add_of_nonneg_left (mul_nonneg (hp i).le (f.nn i i))
        · rw [freeComplete, ite_eq_right he, ite_eq_right he, add_zero]
      _ = cost p (x i) A + p i := by rw [sum_add_distrib,eq]; rfl
      _ ≤ cost w (x i) A + cost w (x i) A :=
        add_le_add (f.cost_posStar_le G w i) (f.star_bound h hw hi)
      _ = _ := (two_mul _).symm

variable [Fintype V]

theorem fractionalFree_to_id (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (hd : D ∈ fractionalFree h w) : D ∈ fractionalId h w := by
  obtain ⟨hn,blocks⟩ := (fractionalFree_iff h hw).mp hd
  refine ⟨hn,?_⟩
  intro A ha
  obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
  obtain ⟨x,f,cap⟩ := blocks A ha
  obtain ⟨fy,pay⟩ := f.complete h hw (posStar_pos h cv many (pos hw))
  obtain ⟨y,lin⟩ := linear_iff.mpr fy
  exact ⟨_,y,lin,fun i hi => (pay i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) zero_le_two)⟩

theorem fractionalId_to_free (h : G.IsTree) (hw : ∀ t, 0 ≤ w t)
    (hd : D ∈ fractionalId h w) : 2 * D ∈ fractionalFree h w := by
  refine (fractionalFree_iff h hw).mpr ⟨mul_nonneg zero_le_two hd.1,?_⟩
  intro A ha
  have cv := (activeBlocks_props h ha).1
  obtain ⟨x,y,lin,cap⟩ := hd.2 A ha
  have f := linear_iff.mp ⟨y,lin⟩
  refine (free_star_iff h hw cv (fun _ => 2 * D)).mpr ⟨_, free_cap f.nn f.sep, ?_⟩
  intro i hi
  exact le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (f.pos t).le)
    (cap i hi)

/-- Exact comparison of the two global lower bounds, including zero prices. -/
theorem lp_free_compare (h : G.IsTree) (hw : ∀ t, 0 ≤ w t) :
    LP_id h w ≤ LP_free h w ∧ LP_free h w ≤ 2 * LP_id h w := by
  constructor
  · refine le_csInf ⟨_,opt_id_mem_free h hw⟩ ?_
    intro D hd
    exact csInf_le (show BddBelow (fractionalId h w) from ⟨0,fun _ hD => hD.1⟩)
      (fractionalFree_to_id h hw hd)
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine le_csInf ⟨_,fractionalFree_to_id h hw (opt_id_mem_free h hw)⟩ ?_
    intro D hd
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact csInf_le (show BddBelow (fractionalFree h w) from ⟨0,fun _ hD => hD.1⟩)
      (fractionalId_to_free h hw hd)

theorem lp_id_gap_from_free (h : G.IsTree) (r : FreeRounder (treeGeo h)) (hw : ∀ t, 0 ≤ w t) :
    LP_id h w ≤ OPT_id h w ∧ OPT_id h w ≤ (70/3:ℝ) * LP_id h w := by
  obtain ⟨_,lo,hi⟩ := lp_free_gap h r hw
  obtain ⟨a,b⟩ := lp_free_compare h hw
  exact ⟨a.trans lo,by linarith only [hi,b]⟩

end TreeSearch

#print axioms TreeSearch.freeComplete
#print axioms TreeSearch.FreeRows.complete
#print axioms TreeSearch.fractionalFree_to_id
#print axioms TreeSearch.fractionalId_to_free
#print axioms TreeSearch.lp_free_compare
#print axioms TreeSearch.lp_id_gap_from_free
