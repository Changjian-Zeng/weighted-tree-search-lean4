import StrongSearch

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

structure Rows (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H : Finset V) : Prop where
  pos : ∀ t, 0 < w t
  nn : ∀ i t, 0 ≤ x i t
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

theorem Rows.mono (f : Rows g w x H) (i : V) (h : A ⊆ B) :
    cost w (x i) A ≤ cost w (x i) B :=
  sum_le_sum_of_subset_of_nonneg h (fun t _ _ => mul_nonneg (f.pos _).le (f.nn i t))

theorem Rows.restrict (f : Rows g w x H) (sub : A ⊆ H) : Rows g w x A :=
  ⟨f.pos,f.nn,fun i hi j hj => f.sep i (sub hi) j (sub hj)⟩

def outer (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (z i : V) :=
  cost w (x i) (H \ side g K z i)

def score (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (z : V) :=
  min (anchorScore g w x H K z) (cost w (x z) H)

theorem le_score : R ≤ score g w x H K z ↔
    R ≤ w z ∧ R ≤ cost w (x z) H ∧ ∀ i ∈ K.erase z, R ≤ outer g w x H K z i := by
  unfold score
  rw [le_min_iff]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha.trans (Finset.min'_le _ _ (mem_insert_self _ _)),hb,?_⟩
    exact fun i hi => ha.trans (Finset.min'_le _ _ (mem_insert_of_mem
      (mem_image.mpr ⟨i,hi,rfl⟩)))
  · rintro ⟨ha,hb,h⟩
    refine ⟨?_,hb⟩
    have hm : anchorScore g w x H K z ∈ anchorTerms g w x H K z := anchorScore_mem
    rcases mem_insert.mp hm with he|hm
    · exact ha.trans he.ge
    obtain ⟨i,hi,e⟩ := mem_image.mp hm
    exact (h i hi).trans e.le

theorem score_fund (f : Rows g w x H) (hs : R ≤ score g w x H K z)
    (hi : i ∈ K) : R ≤ cost w (x i) H := by
  obtain ⟨_,hz,out⟩ := le_score.mp hs
  by_cases h : i = z
  · exact h.symm ▸ hz
  exact (out i (mem_erase.mpr ⟨h,hi⟩)).trans (f.mono i sdiff_subset)

theorem score_avoid (f : Rows g w x H) (hs : R ≤ score g w x H K z)
    (sub : K ⊆ H) (sa : A ⊆ K) (cv : Conv g A) (miss : z ∉ A) (hi : i ∈ A) :
    cost w (x i) A + R ≤ cost w (x i) H := by
  have ho := (le_score.mp hs).2.2 i (mem_erase.mpr ⟨fun e => miss (e ▸ hi),sa hi⟩)
  apply (add_le_add (f.mono i (side_contains cv sa miss hi)) ho).trans
  unfold outer cost
  rw [add_comm,sum_sdiff ((side_sub g K z i).trans sub)]

theorem row_pos (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) (hi : i ∈ K) : 0 < cost w (x i) H := by
  obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
  have hsep := f.sep i (sub hi) j (sub hj) ne.symm
  have aux : ∃ t ∈ g.p i j, 0 < x i t := by
    by_contra! h
    have hn : (∑ t ∈ g.p i j, min (x i t) (x j t)) ≤ 0 :=
      sum_nonpos fun t ht => (min_le_left _ _).trans (h t ht)
    linarith
  obtain ⟨t,ht,hpos⟩ := aux
  exact sum_pos' (fun v _ => mul_nonneg (f.pos v).le (f.nn i v))
    ⟨t,sub (cv hi hj ht),mul_pos (f.pos t) hpos⟩

/-- Completing the diagonal does not affect any noncentral outside charge.
    It is used only to obtain a strictly positive starting score. -/
theorem exists_positive (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) : ∃ c ∈ K, 0 < score g w x H K c := by
  let X := fun i t => if i = t then (1:ℝ) else x i t
  have fx : Feasible g w X H := by
    refine ⟨f.pos,fun i t => by unfold X; split <;> [norm_num; exact f.nn i t],
      fun i _ => by simp [X],?_⟩
    intro i hi j hj hn
    by_cases full : ∃ t ∈ g.p i j, 1 ≤ min (x i t) (x j t)
    · obtain ⟨t,ht,hh⟩ := full
      have n : ∀ u t, 0 ≤ X u t := by
        intro u t
        unfold X
        split <;> [norm_num; exact f.nn u t]
      apply le_trans _ (single_le_sum (f := fun t => min (X i t) (X j t))
        (fun t _ => le_min (n i t) (n j t)) ht)
      rw [le_min_iff] at hh ⊢
      constructor
      · unfold X; split <;> [exact le_rfl; exact hh.1]
      · unfold X; split <;> [exact le_rfl; exact hh.2]
    · have full : ∀ t ∈ g.p i j, min (x i t) (x j t) < 1 := fun t ht => lt_of_not_ge (fun h => full ⟨t,ht,h⟩)
      apply (f.sep i hi j hj hn).trans
      refine sum_le_sum fun t ht => le_min ?_ ?_
      · unfold X; split <;> [exact (full t ht).le; exact min_le_left _ _]
      · unfold X; split <;> [exact (full t ht).le; exact min_le_right _ _]
  have ne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := maxScale_credit fx cv sub ne
  have s := (credit_iff_le_anchorScore fx cv sub hz.anchor hz.pos).mp hz
  have he : anchorTerms g w X H K z = anchorTerms g w x H K z := by
    unfold anchorTerms
    apply congrArg (insert (w z))
    apply image_congr
    intro i hi
    refine sum_congr rfl fun t ht => ?_
    have nt : i ≠ t := by
      rintro rfl
      exact (mem_sdiff.mp ht).2 (side_mem (mem_erase.mp hi).2 (mem_erase.mp hi).1)
    simp [X,nt]
  have ee : anchorScore g w X H K z = anchorScore g w x H K z := by
    unfold anchorScore
    simp only [he]
  rw [ee] at s
  exact ⟨z,hz.anchor,lt_min (hz.pos.trans_le s) (row_pos f cv sub many hz.anchor)⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.Rows
#print axioms TreeSearch.P12.Rows.mono
#print axioms TreeSearch.P12.Rows.restrict
#print axioms TreeSearch.P12.outer
#print axioms TreeSearch.P12.score
#print axioms TreeSearch.P12.le_score
#print axioms TreeSearch.P12.score_fund
#print axioms TreeSearch.P12.score_avoid
#print axioms TreeSearch.P12.row_pos
#print axioms TreeSearch.P12.exists_positive
