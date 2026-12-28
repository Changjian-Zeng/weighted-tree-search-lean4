import GenCut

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

attribute [local instance] TreeSearch.P12.capDec

/-- Test one arbitrary prefix trial at an expensive vertex. If no branch
    overflows in this trial, no other legal choice can point out of it. -/
theorem one_trial_suffices
    (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H) (hz : z ∈ K)
    (exp : P.p*R < w z)
    (s : PStage P g w (K ∩ I) z (outer g w x H K z) R r a b)
    (cap : ∀ y ∈ K, Near g z y → (∑ i ∈ fan g (K ∩ I) z y, b i) ≤ P.p*R) :
    (∀ i ∈ (K ∩ I).erase z, outer g w x H K z i < r → b i = a i) ∧
    ∀ y, ¬direction P g w x H K I R z y := by
  have sides (i) (hi : i ∈ (K ∩ I).erase z) :
      (∑ j ∈ (K ∩ I).erase z with side g K z i = side g K z j, b j) ≤ P.p*R := by
    obtain ⟨hne,hin⟩ := mem_erase.mp hi
    obtain ⟨y,hy,e,hm⟩ := first_on_arm cv hz (mem_inter.mp hin).1 hne
    refine le_trans ?_ (cap y hy e)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => s.tr.nn j (fan_sub hj))
    intro j hj
    obtain ⟨mem,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem,along_side (mem_inter.mp hin).1 hne e hm eq⟩
  rcases s.tr.outcome with good|bad
  case inr =>
    exact (pref_no_stop P bad.1 bad.2
      (MixedPrice.cross_bound f cv sub hz (erase_subset _ _)
        (fun _ ht => mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_inter.mp (mem_erase.mp ht).2).1⟩)
        s.kept (by linarith only [exp,bad.2]) sides)
      (pref_area P s.tr.nn s.tr.zero s.tr.lo s.tr.lower)).elim
  refine ⟨good,?_⟩
  rintro y ⟨hy,e,_,r',a',b',s',over⟩
  let q := outer g w x H K z
  have ord : r' ≤ r := by
    by_contra! lt
    have low := s'.tr.lower_full r s.tr.lo lt
    obtain ⟨C,cut,fee⟩ := P12.tight_mass_eq
      (reduced s.full (filter_subset _ _) (fun _ _ => Subset.rfl)) (s.sat r)
    have le : pref ((K ∩ I).erase z) q a' r ≤ pref ((K ∩ I).erase z) q a r :=
      (lower_cut (reduced s'.full (filter_subset _ _) (fun _ _ => Subset.rfl)) cut).trans fee.ge
    exact low.not_ge (le.trans ((s.tr.full_prefix good).trans s.tr.total).le)
  let B := (fan g (K ∩ I) z y).filter fun i => q i < r
  have inc : B ⊆ fan g (K ∩ I) z y := filter_subset _ _
  have incl : B ⊆ ((K ∩ I).erase z).filter fun i => q i < r := fun i hi =>
    mem_filter.mpr ⟨fan_sub (inc hi),(mem_filter.mp hi).2⟩
  have pack : Flow B b' (arm g z) w :=
    reduced s'.kept (inc.trans fan_sub) (fun _ _ => Subset.rfl)
  have bound := s.best e incl (fun _ hi => (mem_filter.mp (inc hi)).2) pack
  have kept : (∑ i ∈ fan g (K ∩ I) z y, b' i) = ∑ i ∈ B, b' i := by
    refine (sum_subset inc ?_).symm
    intro i hi miss
    exact s'.tr.zero i (fan_sub hi)
      (ord.trans (le_of_not_gt fun h => miss (mem_filter.mpr ⟨hi,h⟩)))
  have paid : pref (fan g (K ∩ I) z y) q a r ≤ ∑ i ∈ fan g (K ∩ I) z y, b i := by
    calc
      _ = ∑ i ∈ B, b i := sum_congr rfl fun i hi =>
        (good i (fan_sub (inc hi)) (mem_filter.mp hi).2).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => s.tr.nn i (fan_sub hi))
  exact over.not_ge (kept.le.trans (bound.trans (paid.trans (cap y hy e))))


/-- For the actual retained stage, a cheap cut hitting all strict-prefix
arms necessarily has the exact minimum price, regardless of tie order. -/
theorem exact_cut (s : PStage P g w S z q R r a b)
    (good : ∀ i ∈ S.erase z, q i < r → b i = a i)
    (hit : Cuts ((S.erase z).filter fun i => q i < r) (arm g z) C)
    (fee : (∑ t ∈ C, w t) ≤ P.b*(r-R)) :
    (∑ t ∈ C, w t) = P.b*(r-R) ∧
    ∀ U, Cuts ((S.erase z).filter fun i => q i < r) (arm g z) U →
      (∑ t ∈ C, w t) ≤ ∑ t ∈ U, w t := by
  have exactFee : (∑ i ∈ (S.erase z).filter (fun i => q i < r), a i) = P.b*(r-R) :=
    (s.tr.full_prefix good).trans s.tr.total
  have lower (U) (cover : Cuts ((S.erase z).filter fun i => q i < r) (arm g z) U) :
      P.b*(r-R) ≤ ∑ t ∈ U, w t :=
    exactFee.ge.trans (lower_cut (reduced s.full (filter_subset _ _) (fun _ _ => Subset.rfl)) cover)
  exact ⟨le_antisymm fee (lower C hit),fun U cover => fee.trans (lower U cover)⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.one_trial_suffices
#print axioms TreeSearch.Parametric.exact_cut
