import PfxArea

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical
namespace TreeFlow
variable {V : Type} {A : Finset V} {q a b : V → ℝ} {R r T s u : ℝ}

/-- A trial in the original price units. Its full flow is `a`, its retained
flow is `b`, and the branch identity holds even for arbitrary subsets. -/
structure Trial (A : Finset V) (q a : V → ℝ) (R r : ℝ) (b : V → ℝ) : Prop where
  lo : R < r
  hi : r ≤ 7*R/3
  nn : ∀ i ∈ A, 0 ≤ b i
  le : ∀ i ∈ A, b i ≤ a i
  zero : ∀ i ∈ A, r ≤ q i → b i = 0
  total : (∑ i ∈ A, b i) = 5*(r-R)
  lower : ∀ t, R < t → t < r → 5*(t-R) < pref A q b t
  branch : ∀ B ⊆ A, ∀ t, pref B q b t = min (∑ i ∈ B, b i) (pref B q a t)
  outcome : (∀ i ∈ A, q i < r → b i = a i) ∨
    (r = 7*R/3 ∧ (∑ i ∈ A, b i) = 20*R/3)

/-- For a strict threshold, moving up to the next label preserves its mass.
The right endpoint provides a final breakpoint even if no label remains. -/
theorem pref_breakpoint (A : Finset V) (q a : V → ℝ) {t : ℝ} (ht : t ≤ T) :
    ∃ v ∈ insert T (A.image q), t ≤ v ∧ v ≤ T ∧ pref A q a v = pref A q a t := by
  let D := (insert T (A.image q)).filter (fun v => t ≤ v)
  have hm : T ∈ D := mem_filter.mpr ⟨mem_insert_self _ _, ht⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image D id ⟨T,hm⟩
  obtain ⟨hmem, htv⟩ := mem_filter.mp hv
  refine ⟨v,hmem,htv,hmin T hm,?_⟩
  unfold pref
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter]
  refine and_congr_right fun hi => ⟨fun h => ?_, fun h => h.trans_le htv⟩
  by_contra! hn
  exact h.not_ge (hmin (q i)
    (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem q hi), hn⟩))

/-- Choose the least affordable breakpoint, then move back along its
constant interval to the exact crossing. This uses only finitely many tests. -/
theorem first_pref (ha : ∀ i ∈ A, 0 ≤ a i)
    (hp : ∀ t, R < t → 0 < pref A q a t)
    (h : ∃ t, R < t ∧ t ≤ T ∧ pref A q a t ≤ 5*(t-R)) :
    ∃ r, R < r ∧ r ≤ T ∧ pref A q a r = 5*(r-R) ∧
      ∀ t, R < t → t < r → 5*(t-R) < pref A q a t := by
  let D := (insert T (A.image q)).filter
    (fun v => R < v ∧ v ≤ T ∧ pref A q a v ≤ 5*(v-R))
  have witness (t : ℝ) (ht : R < t) (ht' : t ≤ T) (hb : pref A q a t ≤ 5*(t-R)) :
      ∃ v ∈ D, pref A q a v = pref A q a t := by
    obtain ⟨v,hv,hv₁,hv₂,he⟩ := pref_breakpoint A q a ht'
    exact ⟨v,mem_filter.mpr ⟨hv,ht.trans_le hv₁,hv₂,by linarith⟩,he⟩
  have ne : D.Nonempty := by
    obtain ⟨t,ht,ht',hb⟩ := h
    obtain ⟨v,hv,_⟩ := witness t ht ht' hb
    exact ⟨v,hv⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image D id ne
  obtain ⟨hv₁,hv₂,hv₃⟩ := (mem_filter.mp hv).2
  let r := R + pref A q a v / 5
  have hr : R < r := by unfold r; linarith [hp v hv₁]
  have hrv : r ≤ v := by unfold r; linarith
  have he : pref A q a v = 5*(r-R) := by unfold r; ring
  have least (t : ℝ) (ht : R < t) (ht' : t ≤ T) (hb : pref A q a t ≤ 5*(t-R)) :
      5*(r-R) ≤ pref A q a t := by
    obtain ⟨u,hu,he'⟩ := witness t ht ht' hb
    rw [← he, ← he']
    exact pref_mono ha (hmin u hu)
  have hrt := hrv.trans hv₂
  have hle := (pref_mono (q := q) ha hrv).trans he.le
  refine ⟨r,hr,hrt,le_antisymm hle (least r hr hrt hle),?_⟩
  intro t ht ht'
  by_contra! hn
  linarith [least t ht (ht'.le.trans hrt) hn]

/-- Delete a largest label while the remaining mass is still above the
requested amount. Only the last source may be partially retained. -/
theorem pref_cut (q : V → ℝ) (ha : ∀ i ∈ A, 0 ≤ a i)
    (hs : 0 ≤ s) (hm : s < ∑ i ∈ A, a i) :
    ∃ j ∈ A, ∃ b : V → ℝ, (∀ i ∈ A, 0 ≤ b i) ∧ (∀ i ∈ A, b i ≤ a i) ∧
      (∀ i ∈ A, q i < q j → b i = a i) ∧ (∀ i ∈ A, q j < q i → b i = 0) ∧
      (∀ i, i ∉ A → b i = 0) ∧ (∑ i ∈ A, b i) = s := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hm
      exact hm.not_ge hs
    obtain ⟨j,hj,hmax⟩ := exists_max_image A q hne
    let D := A.erase j
    have sub : D ⊆ A := erase_subset _ _
    by_cases hD : s < ∑ i ∈ D, a i
    · obtain ⟨k,hk,b,hn,hb,hfull,hzero,hout,he⟩ :=
        ih D (erase_ssubset hj) (fun i hi => ha i (sub hi)) hD
      have hz := hout j (notMem_erase _ _)
      refine ⟨k,sub hk,b,?_,?_,?_,?_,fun i hi => hout i (fun h => hi (sub h)),?_⟩
      · intro i hi
        by_cases e : i = j
        · rw [e,hz]
        · exact hn i (mem_erase.mpr ⟨e,hi⟩)
      · intro i hi
        by_cases e : i = j
        · rw [e,hz]
          exact ha j hj
        · exact hb i (mem_erase.mpr ⟨e,hi⟩)
      · intro i hi hl
        have hne : i ≠ j := fun e => hl.not_ge (e.symm ▸ hmax k (sub hk))
        exact hfull i (mem_erase.mpr ⟨hne,hi⟩) hl
      · intro i hi hl
        by_cases e : i = j
        · exact e.symm ▸ hz
        · exact hzero i (mem_erase.mpr ⟨e,hi⟩) hl
      · rw [← sum_erase_add _ _ hj, hz, add_zero]
        exact he
    · let d := s - ∑ i ∈ D, a i
      have hd : 0 ≤ d := sub_nonneg.mpr (le_of_not_gt hD)
      have hd' : d ≤ a j := by
        have he : (∑ i ∈ D, a i) + a j = ∑ i ∈ A, a i := sum_erase_add _ _ hj
        unfold d
        linarith
      let b := fun i => if i = j then d else if i ∈ A then a i else 0
      have he (i : V) (hi : i ∈ D) : b i = a i := by
        simp only [b, ite_eq_right (mem_erase.mp hi).1, ite_eq_left (sub hi)]
      have hj' : b j = d := ite_eq_left rfl
      refine ⟨j,hj,b,?_,?_,?_,?_,?_,?_⟩
      · intro i hi
        by_cases e : i = j
        · rwa [e,hj']
        · rw [he i (mem_erase.mpr ⟨e,hi⟩)]
          exact ha i hi
      · intro i hi
        by_cases e : i = j
        · rwa [e,hj']
        · exact (he i (mem_erase.mpr ⟨e,hi⟩)).le
      · intro i hi hl
        exact he i (mem_erase.mpr ⟨fun e => hl.ne (congrArg q e),hi⟩)
      · intro i hi hl
        exact (hl.not_ge (hmax i hi)).elim
      · intro i hi
        have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
        simp only [b, ite_eq_right hn, ite_eq_right hi]
      · have he' : (∑ i ∈ D, b i) = ∑ i ∈ D, a i := sum_congr rfl he
        rw [← sum_erase_add _ _ hj, hj', he']
        exact add_sub_cancel _ _

/-- Any restriction of an initial segment is itself an initial segment.
The mass retained at the threshold may be split in any way among ties. -/
theorem pref_branch (hn : ∀ i ∈ A, 0 ≤ b i) (hb : ∀ i ∈ A, b i ≤ a i)
    (hfull : ∀ i ∈ A, q i < u → b i = a i) (hzero : ∀ i ∈ A, u < q i → b i = 0)
    (B : Finset V) (sub : B ⊆ A) (t : ℝ) :
    pref B q b t = min (∑ i ∈ B, b i) (pref B q a t) := by
  have h₁ : pref B q b t ≤ ∑ i ∈ B, b i := pref_le_total fun i hi => hn i (sub hi)
  have h₂ : pref B q b t ≤ pref B q a t :=
    sum_le_sum fun i hi => hb i (sub (mem_filter.mp hi).1)
  refine le_antisymm (le_min h₁ h₂) ?_
  rcases le_or_gt t u with ht | ht
  · refine (min_le_right _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact (hfull i (sub hi) (hl.trans_le ht)).symm
  · refine (min_le_left _ _).trans (pref_total ?_).ge
    exact fun i hi h => hzero i (sub hi) (ht.trans_le h)

/-- Select the first affordable prefix if it exists. Otherwise the direction
test uses a truncated flow of mass 20R/3. The full allocation may include
sources beyond the largest threshold, which never affect the trial. -/
theorem exists_trial (ha : ∀ i ∈ A, 0 ≤ a i) (hR : 0 < R)
    (hp : ∀ t, R < t → 0 < pref A q a t) :
    ∃ (r : ℝ) (b : V → ℝ), Trial A q a R r b := by
  let T := 7*R/3
  have hT : R < T := by unfold T; linarith
  by_cases h : ∃ t, R < t ∧ t ≤ T ∧ pref A q a t ≤ 5*(t-R)
  · obtain ⟨r,hr,hr',he,hl⟩ := first_pref ha hp h
    let b := fun i => if q i < r then a i else 0
    have hn (i : V) (hi : i ∈ A) : 0 ≤ b i := by
      unfold b
      split
      · exact ha i hi
      · exact le_rfl
    have hb (i : V) (hi : i ∈ A) : b i ≤ a i := by
      unfold b
      split
      · exact le_rfl
      · exact ha i hi
    have hf (i : V) (_ : i ∈ A) (h : q i < r) : b i = a i := ite_eq_left h
    have hz (i : V) (_ : i ∈ A) (h : r ≤ q i) : b i = 0 := ite_eq_right h.not_gt
    refine ⟨r,b,hr,hr',hn,hb,hz,?_,?_,pref_branch hn hb hf
      (fun i hi h => hz i hi h.le),Or.inl hf⟩
    · simpa only [pref, sum_filter, b] using he
    · intro t ht ht'
      refine (hl t ht ht').trans_eq (sum_congr rfl ?_)
      intro i hi
      obtain ⟨hi,hle⟩ := mem_filter.mp hi
      exact (hf i hi (hle.trans ht')).symm
  · have hbad (t : ℝ) (ht : R < t) (ht' : t ≤ T) : 5*(t-R) < pref A q a t :=
      lt_of_not_ge fun e => h ⟨t,ht,ht',e⟩
    have hs : 5*(T-R) = 20*R/3 := by unfold T; ring
    let D := A.filter (fun i => q i < T)
    obtain ⟨j,hj,b,hn,hb,hf,hz,hout,he⟩ :=
      pref_cut (A := D) (a := a) q (fun i hi => ha i (mem_filter.mp hi).1)
        (by linarith : 0 ≤ 5*(T-R)) (hbad T hT le_rfl)
    have hj' : q j < T := (mem_filter.mp hj).2
    have hn' (i : V) (_ : i ∈ A) : 0 ≤ b i := by
      by_cases hi : i ∈ D
      · exact hn i hi
      · exact (hout i hi).ge
    have hb' (i : V) (hi : i ∈ A) : b i ≤ a i := by
      by_cases hd : i ∈ D
      · exact hb i hd
      · rw [hout i hd]
        exact ha i hi
    have hf' (i : V) (hi : i ∈ A) (hl : q i < q j) : b i = a i :=
      hf i (mem_filter.mpr ⟨hi,hl.trans hj'⟩) hl
    have hz' (i : V) (_ : i ∈ A) (hl : q j < q i) : b i = 0 := by
      by_cases hd : i ∈ D
      · exact hz i hd hl
      · exact hout i hd
    have hsum : (∑ i ∈ A, b i) = 5*(T-R) := by
      rw [← sum_subset (show D ⊆ A from filter_subset _ _) (fun i _ h => hout i h)]
      exact he
    have hbranch := pref_branch hn' hb' hf' hz'
    refine ⟨T,b,hT,le_rfl,hn',hb',fun i hi h => hz' i hi (hj'.trans_le h),
      hsum,?_,hbranch,Or.inr ⟨rfl,hsum.trans hs⟩⟩
    intro t ht ht'
    rw [hbranch A Subset.rfl, hsum]
    exact lt_min (by linarith) (hbad t ht ht'.le)

theorem Trial.cap (h : Trial A q a R r b) : (∑ i ∈ A, b i) ≤ 20*R/3 := by
  rw [h.total]
  linarith [h.hi]

theorem Trial.positive (h : Trial A q a R r b) : 0 < ∑ i ∈ A, b i := by
  rw [h.total]
  linarith [h.lo]

theorem Trial.full_prefix (h : Trial A q a R r b)
    (hf : ∀ i ∈ A, q i < r → b i = a i) : pref A q a r = ∑ i ∈ A, b i := by
  refine Eq.trans ?_ (pref_total h.zero)
  refine sum_congr rfl fun i hi => ?_
  exact (hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2).symm

theorem Trial.lower_full (h : Trial A q a R r b) :
    ∀ t, R < t → t < r → 5*(t-R) < pref A q a t := by
  intro t ht ht'
  have hl := h.lower t ht ht'
  rw [h.branch A Subset.rfl] at hl
  exact hl.trans_le (min_le_right _ _)

end TreeFlow

#print axioms TreeFlow.Trial
#print axioms TreeFlow.pref_breakpoint
#print axioms TreeFlow.first_pref
#print axioms TreeFlow.pref_cut
#print axioms TreeFlow.pref_branch
#print axioms TreeFlow.exists_trial
#print axioms TreeFlow.Trial.cap
#print axioms TreeFlow.Trial.positive
#print axioms TreeFlow.Trial.full_prefix
#print axioms TreeFlow.Trial.lower_full
