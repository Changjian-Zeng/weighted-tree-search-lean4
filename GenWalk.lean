import GenTransfer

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

theorem opposite_bill (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hz : z ∈ K) (hy : y ∈ K) (e : Near g z y) (e' : Near g y z)
    (fa : Flow ((K ∩ I).erase z) a (arm g z) w) (fb : Flow ((K ∩ I).erase y) b (arm g y) w) :
    (∑ i ∈ fan g (K ∩ I) z y, a i) * (∑ i ∈ fan g (K ∩ I) y z, b i) ≤
      (∑ i ∈ fan g (K ∩ I) z y, a i * outer g w x H K z i) +
      (∑ i ∈ fan g (K ∩ I) y z, b i * outer g w x H K y i) := by
  have pa (i) (hi : i ∈ fan g (K ∩ I) z y) : y ∈ arm g z i := (mem_filter.mp hi).2
  have pb (i) (hi : i ∈ fan g (K ∩ I) y z) : z ∈ arm g y i := (mem_filter.mp hi).2
  apply cross_bills (F := fun i => H \ side g K z i) (G := fun i => H \ side g K y i)
    (reduced fa fan_sub (fun _ _ => Subset.rfl)) (reduced fb fan_sub (fun _ _ => Subset.rfl))
    (fun i hi j hj => edge_cross cv sub (mem_inter.mp (fan_mem hj)).1 hy e (pa i hi) (pb j hj))
    (fun j hj i hi => edge_cross cv sub (mem_inter.mp (fan_mem hi)).1 hz e' (pb j hj) (pa i hi)) f.nn
  intro i hi j hj
  have ne : i ≠ j := by
    rintro rfl
    exact arm_avoid (pa i hi) (mem_erase.mp (pb i hj)).2
  apply (f.sep i (fan_mem hi) j (fan_mem hj) ne).trans
  apply (sum_cover _ (fun t => le_min (f.nn i t) (f.nn j t)) (edge_cover (pa i hi))).trans
  exact add_le_add (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

theorem no_reverse (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hR : 0 < R) (hz : z ∈ K) (hy : y ∈ K) (e : Near g z y) (e' : Near g y z)
    {a' b' : V → ℝ} {r' : ℝ}
    (s : PStage P g w (K ∩ I) z (outer g w x H K z) R r a b)
    (s' : PStage P g w (K ∩ I) y (outer g w x H K y) R r' a' b')
    (hf : P.p*R < ∑ i ∈ fan g (K ∩ I) z y, b i) (hg : P.p*R < ∑ i ∈ fan g (K ∩ I) y z, b' i)
    (ord : r' ≤ r) : False := by
  refine pref_no_reverse P hR s.tr.hi hf hg
    (opposite_bill f cv sub hz hy e e' s.kept s'.kept)
    (pref_area_pair P (fun i hi => s.tr.nn i (fan_sub hi)) (fun i hi => s'.tr.nn i (fan_sub hi))
      (fun i hi => s.tr.zero i (fan_sub hi))
      (fun i hi ht => s'.tr.zero i (fan_sub hi) (ord.trans ht)) s.tr.lo ?_)
  intro t ht ht'
  have h := s.tr.lower t ht ht'
  rw [← split_pref g (K ∩ I) z y] at h
  exact h.trans_le (add_le_add le_rfl (transfer f e e' s s' hf hg t))

def direction (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V) (R : ℝ)
    (z y : V) : Prop :=
  y ∈ K ∧ Near g z y ∧ (z ∈ I → P.T*R ≤ cost w (x z) H) ∧
  ∃ r a b, PStage P g w (K ∩ I) z (outer g w x H K z) R r a b ∧
    P.p*R < ∑ i ∈ fan g (K ∩ I) z y, b i

theorem stop_exists (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (hc : c ∈ K) (exp : P.p*R < w c) :
    ∃ z ∈ K, (∀ t ∈ g.p c z, P.p*R < w t) ∧ ∀ y, ¬direction P g w x H K I R z y := by
  refine walkSink g (fun t => P.p*R < w t) (direction P g w x H K I R) cv hc exp ?_ ?_
  · rintro u _ v ⟨hv,e,_,r,a,b,s,h⟩
    exact ⟨hv,e,h.trans_le (s.price v)⟩
  · rintro u hu v hv ⟨_,e,_,r,a,b,s,h⟩ ⟨_,e',_,r',a',b',s',h'⟩
    rcases le_total r' r with ord|ord
    · exact no_reverse f cv sub hr hu hv e e' s s' h h' ord
    exact no_reverse f cv sub hr hv hu e' e s' s h' h ord

theorem stage_exists (f : Rows g w x (K ∩ I)) (hr : 0 < R)
    (exp : P.p*R < w z) (fund : z ∈ I → P.T*R ≤ cost w (x z) H)
    (hi : score g w x H K I z ≤ R) :
    ∃ r a b, PStage P g w (K ∩ I) z (outer g w x H K z) R r a b := by
  have low : ∃ i ∈ (K ∩ I).erase z, outer g w x H K z i ≤ R := by
    have hm := score_mem (g := g) (w := w) (x := x) (H := H) (K := K) (I := I) (z := z)
    rcases mem_insert.mp hm with he|hm
    · rw [he,center] at hi
      have lt : R < P.T*R := by nlinarith [P.hT]
      have big : R < P.p*R := by rw [P.hp]; nlinarith
      split at hi
      · next hz => exact ((lt_min (big.trans exp) (lt.trans_le (fund hz))).not_ge hi).elim
      exact ((big.trans exp).not_ge hi).elim
    obtain ⟨i,hm,eq⟩ := mem_image.mp hm
    exact ⟨i,hm,eq.le.trans hi⟩
  obtain ⟨i,hiz,small⟩ := low
  obtain ⟨a,ha,hs⟩ := ordered (S := (K ∩ I).erase z) (P := arm g z) (outer g w x H K z)
    f.pos (fun j hj => ⟨j,mem_erase.mpr ⟨(mem_erase.mp hj).1,g.left _ _⟩⟩)
  have hp : ∀ t, R < t → 0 < pref ((K ∩ I).erase z) (outer g w x H K z) a t := by
    intro t ht
    obtain ⟨v,_,hv⟩ := hs t i (mem_filter.mpr ⟨hiz,small.trans_lt ht⟩)
    refine ((f.pos v).trans_le hv).trans_le (sum_le_sum fun j hj => ?_)
    split
    · exact le_rfl
    exact ha.1 j (mem_filter.mp hj).1
  obtain ⟨r,b,tr⟩ := exists_trial P ha.1 hr hp
  exact ⟨r,a,b,ha,hs,tr⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.opposite_bill
#print axioms TreeSearch.Parametric.no_reverse
#print axioms TreeSearch.Parametric.direction
#print axioms TreeSearch.Parametric.stop_exists
#print axioms TreeSearch.Parametric.stage_exists
