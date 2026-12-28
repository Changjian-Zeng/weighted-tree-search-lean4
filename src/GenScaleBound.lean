import GenScore

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K I H : Finset V} {μ : ℝ}

/-- Two witnesses pointing in opposite directions would charge their
common path to two exterior costs, each less than half the minimum price. -/
theorem scale_lower (f : P12.Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) (pos : 0 < μ) (low : ∀ t ∈ K, μ ≤ w t) :
    μ/2 ≤ scale g w x H K I := by
  let charge := fun i j t => w t * min (x i t) (x j t)
  have path (i j : V) (hi : i ∈ K ∩ I) (hj : j ∈ K ∩ I) (ne : i ≠ j) :
      μ ≤ ∑ t ∈ g.p i j, charge i j t := by
    refine (le_mul_of_one_le_right pos.le (f.sep i hi j hj ne)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
      (low t (cv (mem_inter.mp hi).1 (mem_inter.mp hj).1 ht)) (le_min (f.nn i t) (f.nn j t))
  have row (i j : V) (S : Finset V) :
      (∑ t ∈ S, charge i j t) ≤ cost w (x i) S ∧
      (∑ t ∈ S, charge i j t) ≤ cost w (x j) S :=
    ⟨sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (f.pos t).le,
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (f.pos t).le⟩
  let go := fun z y => y ∈ K ∧ Near g z y ∧
    ∃ i ∈ K ∩ I, y ∈ arm g z i ∧ P12.outer g w x H K z i < μ/2
  have anti : ∀ z ∈ K, ∀ y ∈ K, go z y → go y z → False := by
    rintro z hz y hy ⟨_,e,i,hi,a,small⟩ ⟨_,back,j,hj,b,small'⟩
    have ne : i ≠ j := by
      rintro rfl
      exact arm_avoid a (mem_erase.mp b).2
    have left := (row i j (arm g y j)).1.trans
      (f.mono i (edge_cross cv sub (mem_inter.mp hj).1 hy e a b))
    have right := (row i j (arm g z i)).2.trans
      (f.mono j (edge_cross cv sub (mem_inter.mp hi).1 hz back b a))
    have bound := (path i j hi hj ne).trans ((sum_cover (charge i j)
      (fun t => mul_nonneg (f.pos t).le (le_min (f.nn i t) (f.nn j t))) (edge_cover a)).trans
        (add_le_add left right))
    unfold P12.outer at small small'
    linarith only [bound,small,small']
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (K ∩ I).card by omega)
  obtain ⟨z,hz,_,stop⟩ := walkSink g (fun _ => True) go cv (mem_inter.mp hc).1 trivial
    (fun _ _ _ h => ⟨h.1,h.2.1,trivial⟩) anti
  have half : μ/2 ≤ μ := by linarith
  refine le_trans (le_score.mpr ⟨half.trans (low z hz),?_,?_⟩) (score_le hz)
  · intro h
    obtain ⟨j,hj,ne⟩ := exists_mem_ne many z
    exact half.trans ((path z j (mem_inter.mpr ⟨hz,h⟩) hj ne.symm).trans
      ((row z j _).1.trans (f.mono z ((cv hz (mem_inter.mp hj).1).trans sub))))
  intro i hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  obtain ⟨y,hy,e⟩ := step g ne.symm
  have a : y ∈ arm g z i := mem_erase.mpr ⟨e.1.symm,by rwa [g.symm]⟩
  exact le_of_not_gt fun h => stop y ⟨cv hz (mem_inter.mp hi).1 hy,e,i,hi,a,h⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.scale_lower
