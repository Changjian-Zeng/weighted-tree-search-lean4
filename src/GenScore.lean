import PrefixSearch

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

/-- A missing target row contributes no constraint. All branch complements
are taken in the ambient region, including vertices that cannot be targets. -/
def center (w : V → ℝ) (x : V → V → ℝ) (H I : Finset V) (z : V) :=
  if z ∈ I then min (w z) (cost w (x z) H) else w z

def terms (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V) (z : V) :=
  insert (center w x H I z) (((K ∩ I).erase z).image (outer g w x H K z))

def score (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V) (z : V) :=
  (terms g w x H K I z).min' ⟨_,mem_insert_self _ _⟩

theorem score_mem : score g w x H K I z ∈ terms g w x H K I z := min'_mem _ _

theorem le_score : R ≤ score g w x H K I z ↔
    R ≤ w z ∧ (z ∈ I → R ≤ cost w (x z) H) ∧
    ∀ i ∈ (K ∩ I).erase z, R ≤ outer g w x H K z i := by
  have e : R ≤ center w x H I z ↔ R ≤ w z ∧ (z ∈ I → R ≤ cost w (x z) H) := by
    by_cases h : z ∈ I <;> simp [center,h,le_min_iff]
  constructor
  · intro small
    have h (v : ℝ) (hv : v ∈ terms g w x H K I z) : R ≤ v := small.trans (min'_le _ _ hv)
    unfold terms at h
    obtain ⟨ha,hb⟩ := e.mp (h _ (mem_insert_self _ _))
    exact ⟨ha,hb,fun i hi => h _ (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))⟩
  rintro ⟨ha,hb,hc⟩
  have ht := score_mem (g := g) (w := w) (x := x) (H := H) (K := K) (I := I) (z := z)
  rcases mem_insert.mp ht with he|h
  · exact (e.mpr ⟨ha,hb⟩).trans_eq he.symm
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact (hc i hi).trans_eq he

theorem score_fund (f : Rows g w x (K ∩ I)) (hs : R ≤ score g w x H K I z)
    (hi : i ∈ K ∩ I) : R ≤ cost w (x i) H := by
  obtain ⟨_,hz,out⟩ := le_score.mp hs
  by_cases h : i = z
  · subst i
    exact hz (mem_inter.mp hi).2
  exact (out i (mem_erase.mpr ⟨h,hi⟩)).trans (f.mono i sdiff_subset)

theorem score_avoid (f : Rows g w x (K ∩ I)) (hs : R ≤ score g w x H K I z)
    (sub : K ⊆ H) (sa : A ⊆ K) (cv : Conv g A) (miss : z ∉ A) (hi : i ∈ A ∩ I) :
    cost w (x i) A + R ≤ cost w (x i) H := by
  obtain ⟨hia,hii⟩ := mem_inter.mp hi
  have ho := (le_score.mp hs).2.2 i
    (mem_erase.mpr ⟨fun e => miss (e ▸ hia),mem_inter.mpr ⟨sa hia,hii⟩⟩)
  apply (add_le_add (f.mono i (side_contains cv sa miss hia)) ho).trans
  unfold outer cost
  rw [add_comm,sum_sdiff ((side_sub g K z i).trans sub)]

theorem row_pos (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) (hi : i ∈ K ∩ I) : 0 < cost w (x i) H := by
  obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
  have hsep := f.sep i hi j hj ne.symm
  have aux : ∃ t ∈ g.p i j, 0 < x i t := by
    by_contra! h
    have hn : (∑ t ∈ g.p i j, min (x i t) (x j t)) ≤ 0 :=
      sum_nonpos fun t ht => (min_le_left _ _).trans (h t ht)
    linarith
  obtain ⟨t,ht,hpos⟩ := aux
  exact sum_pos' (fun v _ => mul_nonneg (f.pos v).le (f.nn i v))
    ⟨t,sub (cv (mem_inter.mp hi).1 (mem_inter.mp hj).1 ht),mul_pos (f.pos t) hpos⟩

/-- Complete missing rows only to borrow the positive-center lemma. The
extra mass on a target's diagonal lies in its own branch and is invisible
to every noncentral charge. No auxiliary row is used in the packing. -/
theorem exists_positive (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) : ∃ c ∈ K, 0 < score g w x H K I c := by
  let X := fun i t => if i ∈ I ∧ i ≠ t then x i t else x i t + 1
  have nn (i t) : 0 ≤ X i t := by unfold X; split <;> linarith [f.nn i t]
  have fx : Rows g w X K := by
    refine ⟨f.pos,nn,?_⟩
    intro i hi j hj ne
    have single (t) (ht : t ∈ g.p i j) (h : 1 ≤ X i t) (h' : 1 ≤ X j t) :
        1 ≤ ∑ u ∈ g.p i j, min (X i u) (X j u) :=
      (le_min h h').trans (single_le_sum
        (f := fun u => min (X i u) (X j u)) (fun u _ => le_min (nn i u) (nn j u)) ht)
    by_cases ii : i ∈ I
    · by_cases jj : j ∈ I
      · refine (f.sep i (mem_inter.mpr ⟨hi,ii⟩) j (mem_inter.mpr ⟨hj,jj⟩) ne).trans ?_
        refine sum_le_sum fun u _ => min_le_min ?_ ?_ <;> unfold X <;> split <;> linarith
      · exact single i (g.left i j) (by simp [X,f.nn]) (by simp [X,jj,f.nn])
    · exact single j (endMem g i j) (by simp [X,ii,f.nn]) (by simp [X,f.nn])
  have big := many.trans_le (card_le_card (show K ∩ I ⊆ K from inter_subset_left))
  obtain ⟨z,hz,hs⟩ := P12.exists_positive fx cv Subset.rfl big
  obtain ⟨hw,_,h⟩ := P12.le_score.mp (le_refl (P12.score g w X K K z))
  refine ⟨z,hz,?_⟩
  have m := score_mem (g := g) (w := w) (x := x) (H := H) (K := K) (I := I) (z := z)
  rcases mem_insert.mp m with e|hm
  · rw [e,center]
    split
    · next hi => exact lt_min (hs.trans_le hw) (row_pos f cv sub many (mem_inter.mpr ⟨hz,hi⟩))
    exact hs.trans_le hw
  obtain ⟨i,hi,e⟩ := mem_image.mp hm
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  obtain ⟨hk,hi⟩ := mem_inter.mp hi
  rw [← e]
  have he : outer g w X K K z i = outer g w x K K z i := by
    refine sum_congr rfl fun t ht => ?_
    have nt : i ≠ t := fun et => (mem_sdiff.mp ht).2 (et ▸ side_mem hk ne)
    rw [show X i t = x i t from ite_eq_left ⟨hi,nt⟩]
  exact ((hs.trans_le (h i (mem_erase.mpr ⟨ne,hk⟩))).trans_eq he).trans_le
    (f.mono i (sdiff_subset_sdiff sub Subset.rfl))

def scale (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V) :=
  if h : K.Nonempty then K.sup' h (score g w x H K I) else 0

theorem winner (h : K.Nonempty) :
    ∃ c ∈ K, score g w x H K I c = scale g w x H K I := by
  unfold scale
  rw [dite_eq_left h]
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h (score g w x H K I)
  exact ⟨i,hi,he.symm⟩

theorem score_le (hz : z ∈ K) : score g w x H K I z ≤ scale g w x H K I := by
  unfold scale
  rw [dite_eq_left (show K.Nonempty from ⟨z,hz⟩)]
  exact le_sup' _ hz


theorem scale_pos (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) : 0 < scale g w x H K I := by
  obtain ⟨z,hz,hs⟩ := exists_positive f cv sub many
  exact hs.trans_le (score_le hz)

theorem scale_nn (f : Rows g w x (K ∩ I)) (ne : K.Nonempty) :
    0 ≤ scale g w x H K I := by
  obtain ⟨z,hz⟩ := ne
  refine le_trans (le_score.mpr ⟨(f.pos z).le,fun _ => ?_,?_⟩) (score_le hz)
  · exact sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn z t)
  · exact fun i _ => sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn i t)

theorem scale_fund (f : Rows g w x (K ∩ I)) (hi : i ∈ K ∩ I) :
    scale g w x H K I ≤ cost w (x i) H := by
  obtain ⟨_,_,e⟩ := winner (g := g) (w := w) (x := x) (H := H) (I := I)
    (show K.Nonempty from ⟨i,(mem_inter.mp hi).1⟩)
  exact score_fund f e.ge hi

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.center
#print axioms TreeSearch.Parametric.terms
#print axioms TreeSearch.Parametric.score
#print axioms TreeSearch.Parametric.score_mem
#print axioms TreeSearch.Parametric.le_score
#print axioms TreeSearch.Parametric.score_fund
#print axioms TreeSearch.Parametric.score_avoid
#print axioms TreeSearch.Parametric.row_pos
#print axioms TreeSearch.Parametric.exists_positive
#print axioms TreeSearch.Parametric.scale
#print axioms TreeSearch.Parametric.winner
#print axioms TreeSearch.Parametric.score_le
#print axioms TreeSearch.Parametric.scale_pos
#print axioms TreeSearch.Parametric.scale_nn
#print axioms TreeSearch.Parametric.scale_fund
