import Basic
import Walk

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
local instance chargeDec {T : Type} : DecidableEq (Finset T) := fun _ _ => Classical.propDecidable _
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}

def low (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (R : ℝ)
    (z : V) := K.filter fun i =>
  i ≠ z ∧ cost w (x i) (H \ side g K z i) < 2*R

def arrow (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (R : ℝ) (z y : V) : Prop :=
  y ∈ K ∧ Near g z y ∧ ∃ (A : Finset V) (a : V → ℝ),
    A ⊆ low g w x H K R z ∧ (∀ i ∈ A, y ∈ arm g z i) ∧
    Flow A a (arm g z) w ∧ 4*R < ∑ i ∈ A, a i

theorem low_in (h : i ∈ low g w x H K R z) : i ∈ K := (mem_filter.mp h).1
theorem low_ne (h : i ∈ low g w x H K R z) : i ≠ z := (mem_filter.mp h).2.1
theorem low_price (h : i ∈ low g w x H K R z) :
    cost w (x i) (H \ side g K z i) < 2*R := (mem_filter.mp h).2.2

theorem arrow_price (h : arrow g w x H K R z y) : 4*R < w y := by
  obtain ⟨_,_,A,a,_,hm,hf,ht⟩ := h
  refine lt_of_lt_of_le ht (le_trans ?_ (hf.2 y))
  exact le_of_eq (sum_congr rfl fun i hi => (ite_eq_left (hm i hi)).symm)

theorem opposite (f : Feasible g w x H) (hr : 0 < R) (hk : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (hy : y ∈ K) (h : arrow g w x H K R z y)
    (h' : arrow g w x H K R y z) : False := by
  obtain ⟨_,e,A,a,ha,pa,fa,la⟩ := h
  obtain ⟨_,e',B,b,hb,pb,fb,lb⟩ := h'
  refine no_two_arrows (x := x)
    (F := fun i => H \ side g K z i) (G := fun j => H \ side g K y j)
    fa fb hr (fun i hi j hj => edge_cross hk sub (low_in (hb hj)) hy e (pa i hi) (pb j hj))
    (fun j hj i hi => edge_cross hk sub (low_in (ha hi)) hz e' (pb j hj) (pa i hi))
    f.nn (fun _ hi => (low_price (ha hi)).le) (fun _ hj => (low_price (hb hj)).le) ?_ la lb
  intro i hi j hj
  have hn : i ≠ j := by
    rintro rfl
    exact arm_avoid (pa i hi) (mem_erase.mp (pb i hj)).2
  exact (f.sep i (sub (low_in (ha hi))) j (sub (low_in (hb hj))) hn).trans
    (sum_cover _ (fun t => le_min (f.nn i t) (f.nn j t)) (edge_cover (pa i hi)))

theorem find_center (f : Feasible g w x H) (hr : 0 < R) (hk : Conv g K)
    (sub : K ⊆ H) (hc : c ∈ K) (hw : 4*R < w c) :
    ∃ z ∈ K, (∀ t ∈ g.p c z, 4*R < w t) ∧ ∀ y, ¬ arrow g w x H K R z y :=
  walkSink g (fun t => 4*R < w t) (arrow g w x H K R) hk hc hw
    (fun _ _ _ go => ⟨go.1,go.2.1,arrow_price go⟩)
    (fun _ hu _ hv => opposite f hr hk sub hu hv)

theorem first_on_arm (hk : Conv g K) (hz : z ∈ K) (hi : i ∈ K) (hne : i ≠ z) :
    ∃ y ∈ K, Near g z y ∧ y ∈ arm g z i := by
  obtain ⟨y,hy,e⟩ := step g hne.symm
  refine ⟨y,hk hz hi hy,e,mem_erase.mpr ⟨e.1.symm,?_⟩⟩
  rwa [g.symm]

theorem along_side (hi : i ∈ K) (hne : i ≠ z) (near : Near g z y) (py : y ∈ arm g z i)
    (same : side g K z i = side g K z j) : y ∈ arm g z j := by
  have hmem := side_mem (g := g) hi hne
  rw [same] at hmem
  have h : z ∉ g.p j y := notPath (reverseAvoid (mem_filter.mp hmem).2) (arm_avoid py)
  exact mem_erase.mpr ⟨near.1.symm,(g.edge_side j z y near.1 near.2).resolve_right h⟩

theorem local_cap (hk : Conv g K) (hz : z ∈ K) (stop : ∀ y, ¬ arrow g w x H K R z y)
    {a : V → ℝ} (hf : Flow (low g w x H K R z) a (arm g z) w)
    (i : V) (hi : i ∈ low g w x H K R z) :
    (∑ j ∈ low g w x H K R z with side g K z i = side g K z j, a j) ≤ 4*R := by
  obtain ⟨y,hy,e,h⟩ := first_on_arm hk hz (low_in hi) (low_ne hi)
  let A := (low g w x H K R z).filter fun j => side g K z i = side g K z j
  have hd : A ⊆ low g w x H K R z := filter_subset _ _
  exact le_of_not_gt (fun gt => stop y ⟨hy,e,A,a,hd,
    fun _ hj => along_side (low_in hi) (low_ne hi) e h (mem_filter.mp hj).2,
    reduced hf hd (fun _ _ => Subset.rfl),gt⟩)

theorem arm_laminar (g : Geo V) (z : V) (S : Finset V) :
    ∀ i ∈ S, ∀ t ∈ arm g z i, ∀ u ∈ arm g z i,
      (∀ j ∈ S, t ∈ arm g z j → u ∈ arm g z j) ∨
        (∀ j ∈ S, u ∈ arm g z j → t ∈ arm g z j) := by
  intro i _ t ht u hu
  rcases nested g (mem_erase.mp ht).2 (mem_erase.mp hu).2 with a|b
  · exact Or.inr (fun _ _ h => mem_erase.mpr ⟨(mem_erase.mp ht).1,subTail (mem_erase.mp h).2 a⟩)
  · exact Or.inl (fun _ _ h => mem_erase.mpr ⟨(mem_erase.mp hu).1,subTail (mem_erase.mp h).2 b⟩)

end TreeSearch

#print axioms TreeSearch.chargeDec
#print axioms TreeSearch.low
#print axioms TreeSearch.arrow
#print axioms TreeSearch.low_in
#print axioms TreeSearch.low_ne
#print axioms TreeSearch.low_price
#print axioms TreeSearch.arrow_price
#print axioms TreeSearch.opposite
#print axioms TreeSearch.find_center
#print axioms TreeSearch.first_on_arm
#print axioms TreeSearch.along_side
#print axioms TreeSearch.local_cap
#print axioms TreeSearch.arm_laminar
