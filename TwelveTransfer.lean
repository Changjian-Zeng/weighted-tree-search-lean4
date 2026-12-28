import TwelveCharge
import PfxTrial

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

/-- Sources in the branch entered by the directed edge z,y. -/
def fan (g : Geo V) (K : Finset V) (z y : V) :=
  (K.erase z).filter fun i => y ∈ arm g z i

def rest (g : Geo V) (K : Finset V) (z y : V) :=
  (K.erase z).filter fun i => y ∉ arm g z i

theorem fan_sub : fan g K z y ⊆ K.erase z := filter_subset _ _
theorem rest_sub : rest g K z y ⊆ K.erase z := filter_subset _ _

theorem fan_split (g : Geo V) (K : Finset V) (z y : V) (a : V → ℝ) :
    (∑ i ∈ fan g K z y, a i) + (∑ i ∈ rest g K z y, a i) = ∑ i ∈ K.erase z, a i :=
  sum_filter_add_sum_filter_not _ _ _

theorem split_pref (g : Geo V) (K : Finset V) (z y : V) (a q : V → ℝ) (t : ℝ) :
    pref (fan g K z y) q a t + pref (rest g K z y) q a t = pref (K.erase z) q a t := by
  simp only [pref,sum_filter]
  exact fan_split g K z y (fun i => if q i < t then a i else 0)

/-- The same flow is kept for all strictly lower thresholds. -/
structure PStage (g : Geo V) (w : V → ℝ) (K : Finset V) (z : V) (q : V → ℝ)
    (R r : ℝ) (a b : V → ℝ) : Prop where
  full : Flow (K.erase z) a (arm g z) w
  sat : ∀ t, Tight ((K.erase z).filter fun i => q i < t) (arm g z) w a
  tr : TreeFlow.Trial (K.erase z) q a R r b

theorem PStage.kept (s : PStage g w K z q R r a b) :
    Flow (K.erase z) b (arm g z) w := by
  refine ⟨s.tr.nn,fun t => le_trans ?_ (s.full.2 t)⟩
  refine sum_le_sum fun i hi => ?_
  by_cases h : t ∈ arm g z i
  · simp only [ite_eq_left h, s.tr.le i hi]
  · simp only [ite_eq_right h,le_refl]

theorem PStage.price (s : PStage g w K z q R r a b) (y : V) :
    (∑ i ∈ fan g K z y, b i) ≤ w y := by
  unfold fan
  rw [sum_filter]
  exact s.kept.2 y

theorem PStage.best (s : PStage g w K z q R r a b) (near : Near g z y)
    {d : V → ℝ} {u : ℝ} (sub : B ⊆ (K.erase z).filter fun i => q i < u)
    (on : ∀ i ∈ B, y ∈ arm g z i) (hb : Flow B d (arm g z) w) :
    (∑ i ∈ B, d i) ≤ pref (fan g K z y) q a u := by
  obtain ⟨C,hit,fee,_⟩ := cut_of_tight (s.sat u)
  have h := best_branch (filter_subset _ _)
    (reduced s.full (filter_subset _ _) (fun _ _ => Subset.rfl)) hit fee near sub on hb
  unfold pref fan
  refine h.trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem extend_arm (e : Near g z y) (hi : i ∈ rest g K z y) :
    i ∈ K.erase y ∧ z ∈ arm g y i ∧ arm g y i = insert z (arm g z i) ∧
      side g K z i ⊆ side g K y i := by
  obtain ⟨m,h⟩ := mem_filter.mp hi
  have hiy : y ∉ g.p i z := fun h' => h (mem_erase.mpr ⟨e.1.symm,h'⟩)
  have ne : i ≠ y := fun eq => hiy (eq ▸ g.left i z)
  have hm := (g.edge_side i z y e.1 e.2).resolve_left hiy
  refine ⟨mem_erase.mpr ⟨ne,(mem_erase.mp m).2⟩,mem_erase.mpr ⟨e.1,hm⟩,?_,?_⟩
  · ext t
    simp only [arm,mem_erase,mem_insert]
    constructor
    · rintro ⟨nt,ht⟩
      by_cases eq : t = z
      · exact Or.inl eq
      right
      refine ⟨eq,?_⟩
      rcases mem_union.mp (g.tri i y z ht) with hj|hj
      · exact hj
      rw [e.2,mem_insert,mem_singleton] at hj
      exact (nt (hj.resolve_left eq)).elim
    · rintro (rfl|⟨_,ht⟩)
      · exact ⟨e.1,hm⟩
      exact ⟨fun eq => hiy (eq ▸ ht), subPath hm ht⟩
  · intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht,?_⟩
    intro hyt
    have hy' : y ∈ g.p i t := by rwa [g.symm]
    exact hn (by rw [g.symm]; exact subPath hy' hm)

/-- The retained reverse prefix dominates every eligible off-branch packing
    from the first endpoint. Only the price of z is needed for the extra step. -/
theorem transfer (f : Rows g w x H) (near : Near g z y) (back : Near g y z)
    {a' b' : V → ℝ} {r' : ℝ}
    (s : PStage g w K z (outer g w x H K z) R r a b)
    (s' : PStage g w K y (outer g w x H K y) R r' a' b')
    (hf : 10*R/3 < ∑ i ∈ fan g K z y, b i) (hg : 10*R/3 < ∑ i ∈ fan g K y z, b' i)
    (t : ℝ) :
    pref (rest g K z y) (outer g w x H K z) b t ≤
      pref (fan g K y z) (outer g w x H K y) b' t := by
  let B := (rest g K z y).filter fun i => outer g w x H K z i < t
  have hs : B ⊆ rest g K z y := filter_subset _ _
  have le : (∑ i ∈ B, b i) ≤ ∑ i ∈ fan g K y z, b' i := by
    have hsum := sum_le_sum_of_subset_of_nonneg hs (f := b)
      (fun i hi _ => s.tr.nn i (rest_sub hi))
    linarith only [hsum,fan_split g K z y b,hf,hg,s.tr.total,s.tr.hi]
  have fi : Flow B b (arm g z) w :=
    reduced s.kept (hs.trans rest_sub) (fun _ _ => Subset.rfl)
  have fj : Flow B b (arm g y) w :=
    gate_flow fi (fun _ hi => (extend_arm near (hs hi)).2.2.1) (le.trans (s'.price z))
  rw [s'.tr.branch _ fan_sub t]
  refine le_min le (s'.best back ?_ (fun _ hi => (extend_arm near (hs hi)).2.1) fj)
  intro i hi
  obtain ⟨mem,_,_,sub⟩ := extend_arm near (hs hi)
  refine mem_filter.mpr ⟨mem,lt_of_le_of_lt (f.mono i ?_) (mem_filter.mp hi).2⟩
  intro j hj
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun h => (mem_sdiff.mp hj).2 (sub h)⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.fan
#print axioms TreeSearch.P12.rest
#print axioms TreeSearch.P12.fan_sub
#print axioms TreeSearch.P12.rest_sub
#print axioms TreeSearch.P12.fan_split
#print axioms TreeSearch.P12.split_pref
#print axioms TreeSearch.P12.PStage
#print axioms TreeSearch.P12.PStage.kept
#print axioms TreeSearch.P12.PStage.price
#print axioms TreeSearch.P12.PStage.best
#print axioms TreeSearch.P12.extend_arm
#print axioms TreeSearch.P12.transfer
