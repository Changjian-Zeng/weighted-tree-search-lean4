import MixPriceBalance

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


/-- A greedy packing, with one saturated witness on every arm. -/
structure Packed (g : Geo V) (w : V → ℝ) (S : Finset V) (z : V) (a : V → ℝ) : Prop where
  flow : Flow S a (arm g z) w
  full : Tight S (arm g z) w a

theorem packed_exists (g : Geo V) (hw : ∀ t, 0 < w t) (out : z ∉ S) :
    ∃ a, Packed g w S z a := by
  have hn : ∀ i ∈ S, (arm g z i).Nonempty := fun i hi =>
    ⟨i,mem_erase.mpr ⟨fun e => out (e ▸ hi),g.left i z⟩⟩
  obtain ⟨a,hf,ht⟩ := saturate hw hn
  exact ⟨a,hf,ht⟩

/-- Restriction to any union of branches preserves saturation. -/
theorem Packed.restrict (h : Packed g w S z a) (sub : I ⊆ S)
    (closed : ∀ i ∈ I, ∀ j ∈ S, side g K z i = side g K z j → j ∈ I) :
    Packed g w I z a := by
  refine ⟨reduced h.flow sub (fun _ _ => Subset.rfl),?_⟩
  intro i hi
  obtain ⟨t,ht,sat⟩ := h.full i (sub hi)
  refine ⟨t,ht,sat.trans (le_of_eq ?_)⟩
  unfold load
  exact (sum_subset sub fun j hj hn =>
    ite_eq_right (fun hjt => hn (closed i hi j hj (common_arm ht hjt)))).symm

/-- The dual cut lives on the arms actually used. Its value equals the
packing value and is minimum even among cuts allowed to use other vertices. -/
theorem Packed.dual (h : Packed g w S z a) (hw : ∀ t, 0 < w t) :
    ∃ C, C ⊆ S.biUnion (arm g z) ∧ Cuts S (arm g z) C ∧
      (∑ t ∈ C, w t) = ∑ i ∈ S, a i := by
  obtain ⟨C,hit,fee,sat⟩ := cut_of_tight h.full
  have hc : Cuts S (arm g z) C := by
    intro i hi
    obtain ⟨t,ht,onArm⟩ := hit i hi
    exact ⟨t,onArm,ht⟩
  refine ⟨C,?_,hc,le_antisymm fee (lower_cut h.flow hc)⟩
  intro t ht
  by_contra hh
  have zero : load S a (arm g z) t = 0 :=
    sum_eq_zero fun j hj => ite_eq_right (fun h' => hh (mem_biUnion.mpr ⟨j,hj,h'⟩))
  exact (hw t).not_ge ((sat t ht).trans zero.le)

/-- The common packing realizes every individual branch optimum,
including zero on empty branches. -/
theorem Packed.branch_optimal (h : Packed g w S z a)
    (hw : ∀ t, 0 < w t) (cv : Conv g K) (inc : S ⊆ K) (hz : z ∈ K) (l : V) :
    let B := S.filter fun i => side g K z l = side g K z i
    Flow B a (arm g z) w ∧
    ∃ C, C ⊆ side g K z l ∧ Cuts B (arm g z) C ∧
      (∑ t ∈ C, w t) = mass S (side g K z) a l ∧
      (∀ C', Cuts B (arm g z) C' → mass S (side g K z) a l ≤ ∑ t ∈ C', w t) ∧
      (∀ b, Flow B b (arm g z) w → (∑ i ∈ B, b i) ≤ mass S (side g K z) a l) := by
  intro B
  have hB : Packed g w B z a :=
    h.restrict (K := K) (filter_subset _ _) (fun _ hi _ hj eq =>
      mem_filter.mpr ⟨hj, (mem_filter.mp hi).2.trans eq⟩)
  obtain ⟨C,sub,hc,eq⟩ := hB.dual hw
  refine ⟨hB.flow,C,?_,hc,eq,fun _ h' => lower_cut hB.flow h',
    fun _ h' => (lower_cut h' hc).trans eq.le⟩
  intro t ht
  obtain ⟨i,hi,onArm⟩ := mem_biUnion.mp (sub ht)
  rw [(mem_filter.mp hi).2]
  exact arm_home cv (inc (mem_filter.mp hi).1) hz onArm

/-- Paths through z must meet the replacement set. -/
def Replaces (g : Geo V) (I : Finset V) (z : V) (C : Finset V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → z ∈ g.p i j → ∃ t ∈ g.p i j, t ∈ C

theorem replace_of_cut (hit : Cuts S (arm g z) C)
    (pairs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → z ∈ g.p i j → i ∈ S ∨ j ∈ S) :
    Replaces g I z C := by
  intro i hi j hj ne hz
  rcases pairs i hi j hj ne hz with h|h
  · obtain ⟨t,ht,ht'⟩ := hit i h
    exact ⟨t,subPath hz (mem_erase.mp ht).2,ht'⟩
  · obtain ⟨t,ht,ht'⟩ := hit j h
    have htj := (mem_erase.mp ht).2
    rw [g.symm] at htj
    exact ⟨t,subTail hz htj,ht'⟩

theorem replace_all (hit : Cuts (I.erase z) (arm g z) C) : Replaces g I z C := by
  apply replace_of_cut hit
  intro i hi j hj ne _
  by_cases h : i = z
  · exact Or.inr (mem_erase.mpr ⟨h ▸ ne.symm,hj⟩)
  exact Or.inl (mem_erase.mpr ⟨h,hi⟩)

/-- Off the target set, every relevant path reaches two different branches.
Deleting even the largest branch therefore leaves a valid replacement set. -/
theorem replace_except (inc : I ⊆ K) (out : z ∉ I)
    (hit : Cuts (other I (side g K z) l) (arm g z) C) :
    Replaces g I z C := by
  apply replace_of_cut hit
  intro i hi j hj _ hz
  by_cases h : side g K z l = side g K z i
  · refine Or.inr (mem_filter.mpr ⟨hj,fun eq => ?_⟩)
    have hmem : i ∈ side g K z i := side_mem (inc hi) (fun e => out (e ▸ hi))
    rw [← h,eq] at hmem
    exact (mem_filter.mp hmem).2 hz
  exact Or.inl (mem_filter.mpr ⟨hi,h⟩)

theorem without_row_cut (h : Packed g w I z a) (hw : ∀ t, 0 < w t)
    (cv : Conv g K) (inc : I ⊆ K) (hz : z ∈ K) (out : z ∉ I) (l : V) :
    ∃ C, C ⊆ K.erase z ∧ Replaces g I z C ∧
      (∑ t ∈ C, w t) = ∑ j ∈ other I (side g K z) l, a j := by
  have hB : Packed g w (other I (side g K z) l) z a :=
    h.restrict (K := K) (filter_subset _ _) (fun _ hi _ hj eq =>
      mem_filter.mpr ⟨hj, fun e => (mem_filter.mp hi).2 (e.trans eq.symm)⟩)
  obtain ⟨C,sub,hc,eq⟩ := hB.dual hw
  refine ⟨C,?_,replace_except inc out hc,eq⟩
  intro t ht
  obtain ⟨i,hi,onArm⟩ := mem_biUnion.mp (sub ht)
  exact mem_erase.mpr ⟨(mem_erase.mp onArm).1,arm_sub cv (inc (mem_filter.mp hi).1) hz onArm⟩

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.Packed
#print axioms TreeSearch.MixedPrice.packed_exists
#print axioms TreeSearch.MixedPrice.Packed.restrict
#print axioms TreeSearch.MixedPrice.Packed.dual
#print axioms TreeSearch.MixedPrice.Packed.branch_optimal
#print axioms TreeSearch.MixedPrice.Replaces
#print axioms TreeSearch.MixedPrice.replace_of_cut
#print axioms TreeSearch.MixedPrice.replace_all
#print axioms TreeSearch.MixedPrice.replace_except
#print axioms TreeSearch.MixedPrice.without_row_cut
