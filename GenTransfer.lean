import GenScore
import GenTrial

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
open TreeSearch.P12 (Rows outer fan rest fan_sub rest_sub fan_split split_pref
  extend_arm fan_mem Tight cut_of_tight best_branch ordered cross_bills)
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H I A B C S F : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {P : Param}

/-- The same flow is kept for all strictly lower thresholds. -/
structure PStage (P : Param) (g : Geo V) (w : V → ℝ) (K : Finset V) (z : V) (q : V → ℝ)
    (R r : ℝ) (a b : V → ℝ) : Prop where
  full : Flow (K.erase z) a (arm g z) w
  sat : ∀ t, Tight ((K.erase z).filter fun i => q i < t) (arm g z) w a
  tr : Trial P (K.erase z) q a R r b

theorem PStage.kept (s : PStage P g w K z q R r a b) :
    Flow (K.erase z) b (arm g z) w := by
  refine ⟨s.tr.nn,fun t => le_trans ?_ (s.full.2 t)⟩
  refine sum_le_sum fun i hi => ?_
  by_cases h : t ∈ arm g z i
  · simp only [ite_eq_left h, s.tr.le i hi]
  · simp only [ite_eq_right h,le_refl]

theorem PStage.price (s : PStage P g w K z q R r a b) (y : V) :
    (∑ i ∈ fan g K z y, b i) ≤ w y := by
  unfold fan
  rw [sum_filter]
  exact s.kept.2 y

theorem PStage.best (s : PStage P g w K z q R r a b) (near : Near g z y)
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


/-- The same retained stage can be used by the rational grid proofs. -/
theorem rational_stage :
    PStage Param.rational g w K z q R r a b ↔ P12.PStage g w K z q R r a b :=
  ⟨fun h => ⟨h.full,h.sat,Trial.equiv_rational.mp h.tr⟩,
   fun h => ⟨h.full,h.sat,Trial.equiv_rational.mpr h.tr⟩⟩

/-- The retained reverse prefix dominates every eligible off-branch packing
    from the first endpoint. Only the price of z is needed for the extra step. -/
theorem transfer (f : Rows g w x (K ∩ I)) (near : Near g z y) (back : Near g y z)
    {a' b' : V → ℝ} {r' : ℝ}
    (s : PStage P g w (K ∩ I) z (outer g w x H K z) R r a b)
    (s' : PStage P g w (K ∩ I) y (outer g w x H K y) R r' a' b')
    (hf : P.p*R < ∑ i ∈ fan g (K ∩ I) z y, b i) (hg : P.p*R < ∑ i ∈ fan g (K ∩ I) y z, b' i)
    (t : ℝ) :
    pref (rest g (K ∩ I) z y) (outer g w x H K z) b t ≤
      pref (fan g (K ∩ I) y z) (outer g w x H K y) b' t := by
  let B := (rest g (K ∩ I) z y).filter fun i => outer g w x H K z i < t
  have hs : B ⊆ rest g (K ∩ I) z y := filter_subset _ _
  have le : (∑ i ∈ B, b i) ≤ ∑ i ∈ fan g (K ∩ I) y z, b' i := by
    have hsum := sum_le_sum_of_subset_of_nonneg hs (f := b)
      (fun i hi _ => s.tr.nn i (rest_sub hi))
    linarith only [hsum,fan_split g (K ∩ I) z y b,hf,hg,s.tr.cap]
  have fi : Flow B b (arm g z) w :=
    reduced s.kept (hs.trans rest_sub) (fun _ _ => Subset.rfl)
  have fj : Flow B b (arm g y) w :=
    gate_flow fi (fun _ hi => (extend_arm near (hs hi)).2.2.1) (le.trans (s'.price z))
  rw [s'.tr.branch _ fan_sub t]
  refine le_min le (s'.best back ?_ (fun _ hi => (extend_arm near (hs hi)).2.1) fj)
  intro i hi
  obtain ⟨mem,_,_,_⟩ := extend_arm near (hs hi)
  have ri : i ∈ rest g K z y := by
    obtain ⟨hm,hneg⟩ := mem_filter.mp (hs hi)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hm).1,
      (mem_inter.mp (mem_erase.mp hm).2).1⟩,hneg⟩
  have sub := (extend_arm near ri).2.2.2
  refine mem_filter.mpr ⟨mem,lt_of_le_of_lt (f.mono i ?_) (mem_filter.mp hi).2⟩
  intro j hj
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun h => (mem_sdiff.mp hj).2 (sub h)⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.PStage
#print axioms TreeSearch.Parametric.PStage.kept
#print axioms TreeSearch.Parametric.PStage.price
#print axioms TreeSearch.Parametric.PStage.best
#print axioms TreeSearch.Parametric.rational_stage
#print axioms TreeSearch.Parametric.transfer
