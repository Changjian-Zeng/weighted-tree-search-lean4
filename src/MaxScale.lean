import Components

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H C : Finset V} {z c : V} {R : ℝ}

/-- The anchor price and one outside cost for every other active row. -/
def anchorTerms (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K : Finset V) (c : V) : Finset ℝ :=
  insert (w c) ((K.erase c).image fun i => cost w (x i) (H \ side g K c i))

/-- In a singleton the only term is its price. -/
def anchorScore (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K : Finset V) (c : V) : ℝ :=
  (anchorTerms g w x H K c).min' ⟨w c,mem_insert_self _ _⟩

/-- Recompute the largest score over all active anchors at each call. -/
def maxScale (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) : ℝ :=
  if ne : K.Nonempty then
    (K.image (anchorScore g w x H K)).max' (ne.image _)
  else 0

theorem anchorScore_mem : anchorScore g w x H K c ∈ anchorTerms g w x H K c :=
  Finset.min'_mem _ _

theorem maxScale_attained (ne : K.Nonempty) :
    ∃ c ∈ K, anchorScore g w x H K c = maxScale g w x H K := by
  unfold maxScale
  rw [dite_eq_left ne]
  exact mem_image.mp (Finset.max'_mem _ _)

theorem anchorScore_le_maxScale (hc : c ∈ K) :
    anchorScore g w x H K c ≤ maxScale g w x H K := by
  unfold maxScale
  rw [dite_eq_left (show K.Nonempty from ⟨c,hc⟩)]
  exact Finset.le_max' _ _ (mem_image_of_mem (anchorScore g w x H K) hc)

/-- Only original prices and sums of original row terms can appear as scales. -/
theorem maxScale_eq_term (ne : K.Nonempty) :
    (∃ c ∈ K, maxScale g w x H K = w c) ∨
    ∃ c ∈ K, ∃ i ∈ K, i ≠ c ∧
      maxScale g w x H K = cost w (x i) (H \ side g K c i) := by
  obtain ⟨c,hc,e⟩ := maxScale_attained (g := g) (w := w) (x := x) (H := H) ne
  have h : maxScale g w x H K ∈ anchorTerms g w x H K c := e ▸ anchorScore_mem
  rcases mem_insert.mp h with he|hm
  · exact Or.inl ⟨c,hc,he⟩
  · obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    exact Or.inr ⟨c,hc,i,(mem_erase.mp hi).2,(mem_erase.mp hi).1,eq.symm⟩

/-- Testing whole branches is equivalent to testing every convex set avoiding c. -/
theorem credit_iff_le_anchorScore (f : Feasible g w x H) (cv : Conv g K)
    (sub : K ⊆ H) (hc : c ∈ K) (hr : 0 < R) :
    Credit g w x H K R c ↔ R ≤ anchorScore g w x H K c := by
  constructor
  · intro r
    have h : anchorScore g w x H K c ∈ anchorTerms g w x H K c := anchorScore_mem
    rcases mem_insert.mp h with he|hm
    · exact r.witness.trans he.ge
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    have a := r.avoid _ (side_sub g K c i) (side_conv cv) (side_miss _ _ _ _)
      i (side_mem (mem_erase.mp hi).2 (mem_erase.mp hi).1)
    have b : cost w (x i) (H \ side g K c i) + cost w (x i) (side g K c i) =
        cost w (x i) H := sum_sdiff ((side_sub g K c i).trans sub)
    linarith
  · intro h
    have le_term (t : ℝ) (ht : t ∈ anchorTerms g w x H K c) : R ≤ t :=
      h.trans (Finset.min'_le _ _ ht)
    have hw : R ≤ w c := le_term _ (mem_insert_self _ _)
    have outside (i : V) (hi : i ∈ K) (hn : i ≠ c) :
        R ≤ cost w (x i) (H \ side g K c i) :=
      le_term _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_erase.mpr ⟨hn,hi⟩,rfl⟩))
    refine ⟨cv,sub,hc,hr,hw,?_,?_⟩
    · intro i hi
      by_cases he : i = c
      · subst i
        exact hw.trans (f.billSelf (sub hc))
      · exact (outside i hi he).trans (f.mono i sdiff_subset)
    · intro A sa ca miss i hi
      have a := outside i (sa hi) (fun e => miss (e ▸ hi))
      apply (add_le_add (f.mono i (side_contains ca sa miss hi)) a).trans
      unfold cost
      rw [add_comm,sum_sdiff ((side_sub g K c i).trans sub)]

theorem Credit.le_maxScale (f : Feasible g w x H) (r : Credit g w x H K R c) :
    R ≤ maxScale g w x H K :=
  ((credit_iff_le_anchorScore f r.active r.small r.anchor r.pos).mp r).trans
    (anchorScore_le_maxScale r.anchor)

/-- A positive credit on K stays valid when its reference set grows to H. -/
theorem Credit.enlarge (f : Feasible g w x H) (sub : K ⊆ H)
    (r : Credit g w x K K R c) : Credit g w x H K R c :=
  ⟨r.active,sub,r.anchor,r.pos,r.witness,
    fun i hi => (r.fund i hi).trans (f.mono i sub),
    fun A sa ca miss i hi => (r.avoid A sa ca miss i hi).trans (f.mono i sub)⟩

theorem maxScale_credit (f : Feasible g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (ne : K.Nonempty) : ∃ c, Credit g w x H K (maxScale g w x H K) c := by
  obtain ⟨u,_,mn⟩ := exists_min_image K w ne
  have hr : 0 < w u/8 := by linarith [f.pos u]
  obtain ⟨z,r⟩ := start_credit (f.restrict sub) cv ne hr
    (fun t ht => by linarith [mn t ht])
  have pos := r.pos.trans_le ((r.enlarge f sub).le_maxScale f)
  obtain ⟨c,hc,e⟩ := maxScale_attained (g := g) (w := w) (x := x) (H := H) ne
  exact ⟨c,(credit_iff_le_anchorScore f cv sub hc pos).mpr e.ge⟩

/-- A cut missing all of K would certify twice the maximal scale on K itself. -/
theorem maxScale_progress (f : Feasible g w x H)
    (r : Credit g w x H K (maxScale g w x H K) c)
    (a : Act g w x H K (maxScale g w x H K) c z C) : ∃ t ∈ K, t ∈ C := by
  rcases a with ⟨_,_,rfl⟩|a
  · exact ⟨c,r.anchor,mem_singleton_self _⟩
  · by_contra h
    have dis : Disjoint K C := disjoint_left.mpr fun t ht ht' => h ⟨t,ht,ht'⟩
    have whole : Whole g K C K := fun _ _ _ hv _ => hv
    have doubled := a.upgrade f r Subset.rfl r.active dis whole r.anchor
    linarith [r.pos,doubled.le_maxScale f]

end TreeSearch

#print axioms TreeSearch.anchorTerms
#print axioms TreeSearch.anchorScore
#print axioms TreeSearch.maxScale
#print axioms TreeSearch.anchorScore_mem
#print axioms TreeSearch.maxScale_attained
#print axioms TreeSearch.anchorScore_le_maxScale
#print axioms TreeSearch.maxScale_eq_term
#print axioms TreeSearch.credit_iff_le_anchorScore
#print axioms TreeSearch.Credit.le_maxScale
#print axioms TreeSearch.Credit.enlarge
#print axioms TreeSearch.maxScale_credit
#print axioms TreeSearch.maxScale_progress
