import MaxScale

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H S : Finset V} {c i : V}

/-! The counters below charge one visit for a product w(t) x(i,t) and one
comparison for a real minimum or an anchor comparison. They exclude building
the index sets, path membership tests, list conversions and other bookkeeping. -/

/-- For each c in K and i in K.erase c, the column indices of the row scan. -/
def scoreColumns (g : Geo V) (H K : Finset V) (c i : V) : Finset V :=
  H.filter fun t => t ∉ K ∨ c ∈ g.p t i

theorem scoreColumns_eq (g : Geo V) (H K : Finset V) (c i : V) :
    scoreColumns g H K c i = H \ side g K c i := by
  ext t
  by_cases ht : t ∈ K <;> simp [scoreColumns,side,ht]

/-- Number of triples (candidate, row, column), counting repeated coordinates
in different candidates separately. -/
def scoreVisits (g : Geo V) (H K : Finset V) : ℕ :=
  ∑ c ∈ K, ∑ i ∈ K.erase c, (scoreColumns g H K c i).card

/-- One minimum per row and one comparison per candidate after the first. -/
def scoreComparisons (K : Finset V) : ℕ :=
  (∑ c ∈ K, ((K.erase c).card + 1)) - 1

theorem scoreVisits_bound (g : Geo V) (H K : Finset V) :
    scoreVisits g H K ≤ K.card^2 * H.card := by
  calc
    _ ≤ ∑ c ∈ K, ∑ _i ∈ K.erase c, H.card := by
      exact sum_le_sum fun c _ => sum_le_sum fun i _ => card_le_card (filter_subset _ _)
    _ ≤ ∑ _c ∈ K, K.card * H.card := by
      apply sum_le_sum
      intro c _
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    _ = _ := by rw [sum_const,smul_eq_mul,pow_two,mul_assoc]

theorem scoreComparisons_eq (K : Finset V) : scoreComparisons K = K.card^2 - 1 := by
  have h : (∑ c ∈ K, ((K.erase c).card + 1)) = ∑ _c ∈ K, K.card :=
    sum_congr rfl fun _ hc => card_erase_add_one hc
  unfold scoreComparisons
  rw [h,sum_const,smul_eq_mul,pow_two]

theorem scoreComparisons_bound (K : Finset V) : scoreComparisons K ≤ K.card^2 := by
  rw [scoreComparisons_eq]
  exact Nat.sub_le _ _

/-- A loop invariant for a fold in the enumeration order of a finite set. -/
theorem scoreFold_induction {B : Type} (S : Finset V) (step : V → B → B) (init : B)
    (P : Finset V → B → Prop) (base : P ∅ init)
    (next : ∀ t T b, t ∉ T → P T b → P (insert t T) (step t b)) :
    P S (S.toList.foldr step init) := by
  have aux (l : List V) (hn : l.Nodup) : P l.toFinset (l.foldr step init) := by
    induction l with
    | nil => simpa using base
    | cons t l ih =>
      obtain ⟨ht,hl⟩ := List.nodup_cons.mp hn
      rw [List.toFinset_cons,List.foldr_cons]
      exact next _ _ _ (by simpa using ht) (ih hl)
  simpa using aux S.toList S.nodup_toList

/-- Each step reads exactly one matrix coordinate in this candidate's row. -/
def scoreRow (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (c i : V) :
    ℝ × ℕ :=
  (scoreColumns g H K c i).toList.foldr
    (fun t p => (w t * x i t + p.1,p.2 + 1)) (0,0)

theorem scoreRow_eq (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (c i : V) :
    scoreRow g w x H K c i =
      (cost w (x i) (H \ side g K c i),(scoreColumns g H K c i).card) := by
  unfold scoreRow
  rw [← scoreColumns_eq]
  apply scoreFold_induction (P := fun T p => p = (cost w (x i) T,T.card))
  · simp [cost]
  · intro t T p ht hp
    subst p
    simp only [cost,sum_insert ht,card_insert_of_notMem ht]

structure ScoreItem where
  value : ℝ
  visits : ℕ
  comparisons : ℕ

/-- Start with the price and take a minimum with each outside cost. -/
def scoreCandidate (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (c : V) :
    ScoreItem :=
  (K.erase c).toList.foldr (fun i p =>
    let row := scoreRow g w x H K c i
    ⟨min row.1 p.value,row.2 + p.visits,p.comparisons + 1⟩) ⟨w c,0,0⟩

theorem le_anchorScore_iff (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K : Finset V) (c : V) (a : ℝ) :
    a ≤ anchorScore g w x H K c ↔ a ≤ w c ∧
      ∀ i ∈ K.erase c, a ≤ cost w (x i) (H \ side g K c i) := by
  constructor
  · intro h
    have le_term (t : ℝ) (ht : t ∈ anchorTerms g w x H K c) : a ≤ t :=
      h.trans (Finset.min'_le _ _ ht)
    exact ⟨le_term _ (mem_insert_self _ _),fun i hi =>
      le_term _ (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))⟩
  · rintro ⟨hw,hr⟩
    have h : anchorScore g w x H K c ∈ anchorTerms g w x H K c := anchorScore_mem
    rcases mem_insert.mp h with he|hm
    · exact hw.trans he.ge
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    exact (hr i hi).trans eq.le

theorem scoreCandidate_eq (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K : Finset V) (c : V) :
    scoreCandidate g w x H K c =
      ⟨anchorScore g w x H K c,∑ i ∈ K.erase c, (scoreColumns g H K c i).card,
        (K.erase c).card⟩ := by
  let P : Finset V → ScoreItem → Prop := fun S p =>
    (∀ a : ℝ, a ≤ p.value ↔ a ≤ w c ∧
      ∀ i ∈ S, a ≤ cost w (x i) (H \ side g K c i)) ∧
    p.visits = ∑ i ∈ S, (scoreColumns g H K c i).card ∧ p.comparisons = S.card
  have aux : P (K.erase c) (scoreCandidate g w x H K c) := by
    unfold scoreCandidate
    apply scoreFold_induction (P := P)
    · simp [P]
    · intro i S p hi hp
      obtain ⟨val,vis,cmp⟩ := hp
      simp only [P,scoreRow_eq]
      refine ⟨?_,by rw [sum_insert hi,vis],by rw [card_insert_of_notMem hi,cmp]⟩
      intro a
      rw [le_min_iff,val,Finset.forall_mem_insert]
      exact and_left_comm
  obtain ⟨val,vis,cmp⟩ := aux
  have e : (scoreCandidate g w x H K c).value = anchorScore g w x H K c := by
    apply le_antisymm
    · exact (le_anchorScore_iff g w x H K c _).mpr ((val _).mp le_rfl)
    · exact (val _).mpr ((le_anchorScore_iff g w x H K c _).mp le_rfl)
  rw [← e,← vis,← cmp]

/-- Keep the winning vertex alongside its score. Ties keep the previous winner.
The first candidate needs no comparison against another anchor. -/
def scorePick (c : V) (r : ScoreItem) : Option (V × ScoreItem) → Option (V × ScoreItem)
  | none => some (c,r)
  | some (d,p) =>
    let best := if r.value ≤ p.value then (d,p.value) else (c,r.value)
    some (best.1,⟨best.2,r.visits + p.visits,r.comparisons + 1 + p.comparisons⟩)

def scoreFold (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) :
    Option (V × ScoreItem) :=
  K.toList.foldr (fun c => scorePick c (scoreCandidate g w x H K c)) none

/-- Intermediate scans use the original K to score every candidate, including
the rows of vertices not yet considered as anchors. -/
def ScoreBest (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K S : Finset V) :
    Option (V × ScoreItem) → Prop
  | none => S = ∅
  | some (d,p) =>
    d ∈ S ∧ p.value = anchorScore g w x H K d ∧
    (∀ c ∈ S, anchorScore g w x H K c ≤ p.value) ∧
    p.visits = ∑ c ∈ S, ∑ i ∈ K.erase c, (scoreColumns g H K c i).card ∧
    p.comparisons + 1 = ∑ c ∈ S, ((K.erase c).card + 1)

theorem scorePick_best {s : Option (V × ScoreItem)} (hc : c ∉ S)
    (hs : ScoreBest g w x H K S s) :
    ScoreBest g w x H K (insert c S) (scorePick c (scoreCandidate g w x H K c) s) := by
  rw [scoreCandidate_eq]
  cases s with
  | none =>
    have he : S = ∅ := hs
    simp [he,scorePick,ScoreBest]
  | some v =>
    obtain ⟨d,p⟩ := v
    obtain ⟨hd,val,all,vis,cmp⟩ := hs
    by_cases h : anchorScore g w x H K c ≤ p.value
    · simp only [scorePick,ite_eq_left h,ScoreBest]
      refine ⟨mem_insert_of_mem hd,val,?_,?_,?_⟩
      · rw [Finset.forall_mem_insert]
        exact ⟨h,all⟩
      · rw [sum_insert hc,vis]
      · rw [sum_insert hc,Nat.add_assoc,cmp]
    · simp only [scorePick,ite_eq_right h,ScoreBest]
      refine ⟨mem_insert_self _ _,trivial,?_,?_,?_⟩
      · rw [Finset.forall_mem_insert]
        exact ⟨le_rfl,fun t ht => (all t ht).trans (lt_of_not_ge h).le⟩
      · rw [sum_insert hc,vis]
      · rw [sum_insert hc,Nat.add_assoc,cmp]

/-- The three nested folds return a maximizing anchor, the scale, and both
exact counters in one traversal. -/
theorem scoreFold_correct (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H : Finset V)
    (ne : K.Nonempty) :
    ∃ c ∈ K, scoreFold g w x H K =
      some (c,⟨maxScale g w x H K,scoreVisits g H K,scoreComparisons K⟩) ∧
      anchorScore g w x H K c = maxScale g w x H K := by
  have aux : ScoreBest g w x H K K (scoreFold g w x H K) := by
    unfold scoreFold
    apply scoreFold_induction (P := ScoreBest g w x H K)
    · rfl
    · exact fun _ _ _ h hs => scorePick_best h hs
  cases e : scoreFold g w x H K with
  | none =>
    rw [e] at aux
    exact (ne.ne_empty aux).elim
  | some v =>
    obtain ⟨c,p⟩ := v
    rw [e] at aux
    obtain ⟨hc,val,all,vis,cmp⟩ := aux
    obtain ⟨d,hd,eq⟩ := maxScale_attained (g := g) (w := w) (x := x) (H := H) ne
    have hv : p.value = maxScale g w x H K :=
      le_antisymm (val.le.trans (anchorScore_le_maxScale hc)) (eq.ge.trans (all d hd))
    refine ⟨c,hc,?_,val.symm.trans hv⟩
    unfold scoreVisits scoreComparisons
    rw [← hv,← vis,← cmp,Nat.add_sub_cancel]

/-- The actual winner can serve as the anchor of the combined rounding call. -/
theorem scoreFold_credit (f : Feasible g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (ne : K.Nonempty) :
    ∃ c, Credit g w x H K (maxScale g w x H K) c ∧ scoreFold g w x H K =
      some (c,⟨maxScale g w x H K,scoreVisits g H K,scoreComparisons K⟩) := by
  obtain ⟨_,r⟩ := maxScale_credit f cv sub ne
  obtain ⟨c,hc,run,win⟩ := scoreFold_correct g w x H ne
  exact ⟨c,(credit_iff_le_anchorScore f cv sub hc r.pos).mpr win.ge,run⟩

end TreeSearch

#print axioms TreeSearch.scoreColumns
#print axioms TreeSearch.scoreColumns_eq
#print axioms TreeSearch.scoreVisits
#print axioms TreeSearch.scoreComparisons
#print axioms TreeSearch.scoreVisits_bound
#print axioms TreeSearch.scoreComparisons_eq
#print axioms TreeSearch.scoreComparisons_bound
#print axioms TreeSearch.scoreFold_induction
#print axioms TreeSearch.scoreRow
#print axioms TreeSearch.scoreRow_eq
#print axioms TreeSearch.ScoreItem
#print axioms TreeSearch.scoreCandidate
#print axioms TreeSearch.le_anchorScore_iff
#print axioms TreeSearch.scoreCandidate_eq
#print axioms TreeSearch.scorePick
#print axioms TreeSearch.scoreFold
#print axioms TreeSearch.ScoreBest
#print axioms TreeSearch.scorePick_best
#print axioms TreeSearch.scoreFold_correct
#print axioms TreeSearch.scoreFold_credit
