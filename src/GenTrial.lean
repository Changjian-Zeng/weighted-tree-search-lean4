import GenArea

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
variable {V : Type} {A : Finset V} {q a b : V → ℝ} {R r T s u : ℝ}

/-- A trial in the original price units. Its full flow is `a`, its retained
flow is `b`, and the branch identity holds even for arbitrary subsets. -/
structure Trial (P : Param) (A : Finset V) (q a : V → ℝ) (R r : ℝ) (b : V → ℝ) : Prop where
  lo : R < r
  hi : r ≤ P.T*R
  nn : ∀ i ∈ A, 0 ≤ b i
  le : ∀ i ∈ A, b i ≤ a i
  zero : ∀ i ∈ A, r ≤ q i → b i = 0
  total : (∑ i ∈ A, b i) = P.b*(r-R)
  lower : ∀ t, R < t → t < r → P.b*(t-R) < pref A q b t
  branch : ∀ B ⊆ A, ∀ t, pref B q b t = min (∑ i ∈ B, b i) (pref B q a t)
  outcome : (∀ i ∈ A, q i < r → b i = a i) ∨
    (r = P.T*R ∧ (∑ i ∈ A, b i) = 2*P.p*R)

/-- Normalization of the slope preserves the order of the breakpoints
and the exact crossing. In particular, the minimum crossing exists without
any restriction on the real parameter. -/
theorem first_pref (P : Param) (ha : ∀ i ∈ A, 0 ≤ a i)
    (hp : ∀ t, R < t → 0 < pref A q a t)
    (h : ∃ t, R < t ∧ t ≤ T ∧ pref A q a t ≤ P.b*(t-R)) :
    ∃ r, R < r ∧ r ≤ T ∧ pref A q a r = P.b*(r-R) ∧
      ∀ t, R < t → t < r → P.b*(t-R) < pref A q a t := by
  obtain ⟨v,hv,hv',hv''⟩ := h
  obtain ⟨r,hr,hr',he,hl⟩ := TreeFlow.first_pref (q := q) (A := A) (T := T) (R := R)
    (a := fun i => 5 / P.b * a i) (fun i hi => mul_nonneg P.scale_pos.le (ha i hi))
    (fun t ht => by rw [pref_scale]; exact mul_pos P.scale_pos (hp t ht))
    ⟨v,hv,hv',by rw [pref_scale, ← P.scale_slope]; exact mul_le_mul_of_nonneg_left hv'' P.scale_pos.le⟩
  rw [pref_scale, ← P.scale_slope] at he
  refine ⟨r,hr,hr',mul_left_cancel₀ P.scale_pos.ne' he,?_⟩
  intro t ht ht'
  have h' := hl t ht ht'
  rw [pref_scale, ← P.scale_slope] at h'
  exact lt_of_mul_lt_mul_left h' P.scale_pos.le

/-- Select the first affordable prefix if it exists. Otherwise the direction
test uses a truncated flow of mass 2pR. The full allocation may include
sources beyond the largest threshold, which never affect the trial. -/
theorem exists_trial (P : Param) (ha : ∀ i ∈ A, 0 ≤ a i) (hR : 0 < R)
    (hp : ∀ t, R < t → 0 < pref A q a t) :
    ∃ (r : ℝ) (b : V → ℝ), Trial P A q a R r b := by
  let T := P.T*R
  have hT : R < T := by simpa only [one_mul] using mul_lt_mul_of_pos_right P.hT hR
  by_cases h : ∃ t, R < t ∧ t ≤ T ∧ pref A q a t ≤ P.b*(t-R)
  · obtain ⟨r,hr,hr',he,hl⟩ := first_pref P ha hp h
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
  · have hbad (t : ℝ) (ht : R < t) (ht' : t ≤ T) : P.b*(t-R) < pref A q a t :=
      lt_of_not_ge fun e => h ⟨t,ht,ht',e⟩
    have hs : P.b*(T-R) = 2*P.p*R := P.max_mass R
    let D := A.filter (fun i => q i < T)
    obtain ⟨j,hj,b,hn,hb,hf,hz,hout,he⟩ :=
      pref_cut (A := D) (a := a) q (fun i hi => ha i (mem_filter.mp hi).1)
        (mul_nonneg P.bpos.le (sub_nonneg.mpr hT.le) : 0 ≤ P.b*(T-R)) (hbad T hT le_rfl)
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
    have hsum : (∑ i ∈ A, b i) = P.b*(T-R) := by
      rw [← sum_subset (show D ⊆ A from filter_subset _ _) (fun i _ h => hout i h)]
      exact he
    have hbranch := pref_branch hn' hb' hf' hz'
    refine ⟨T,b,hT,le_rfl,hn',hb',fun i hi h => hz' i hi (hj'.trans_le h),
      hsum,?_,hbranch,Or.inr ⟨rfl,hsum.trans hs⟩⟩
    intro t ht ht'
    rw [hbranch A Subset.rfl, hsum]
    exact lt_min (mul_lt_mul_of_pos_left (sub_lt_sub_right ht' R) P.bpos) (hbad t ht ht'.le)

variable {P : Param}

theorem Trial.cap (h : Trial P A q a R r b) : (∑ i ∈ A, b i) ≤ 2*P.p*R := by
  rw [h.total]
  exact P.mass_le h.hi

theorem Trial.positive (h : Trial P A q a R r b) : 0 < ∑ i ∈ A, b i := by
  rw [h.total]
  exact mul_pos P.bpos (sub_pos.mpr h.lo)

theorem Trial.full_prefix (h : Trial P A q a R r b)
    (hf : ∀ i ∈ A, q i < r → b i = a i) : pref A q a r = ∑ i ∈ A, b i := by
  refine Eq.trans ?_ (pref_total h.zero)
  refine sum_congr rfl fun i hi => ?_
  exact (hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2).symm

theorem Trial.lower_full (h : Trial P A q a R r b) :
    ∀ t, R < t → t < r → P.b*(t-R) < pref A q a t := by
  intro t ht ht'
  have hl := h.lower t ht ht'
  rw [h.branch A Subset.rfl] at hl
  exact hl.trans_le (min_le_right _ _)


/-- At the rational parameter the two specifications of retained prefixes
agree for every possible split among tied labels. -/
theorem Trial.equiv_rational :
    Trial Param.rational A q a R r b ↔ TreeFlow.Trial A q a R r b := by
  have ht : Param.rational.T*R = 7*R/3 := by
    change (7/3:ℝ)*R = 7*R/3
    ring
  have he : 2*Param.rational.p*R = 20*R/3 := by
    change 2*(10/3:ℝ)*R = 20*R/3
    ring
  constructor
  · intro h
    refine ⟨h.lo,ht ▸ h.hi,h.nn,h.le,h.zero,h.total,h.lower,h.branch,?_⟩
    rw [← ht, ← he]
    exact h.outcome
  · intro h
    refine ⟨h.lo,by rw [ht]; exact h.hi,h.nn,h.le,h.zero,h.total,h.lower,h.branch,?_⟩
    rw [ht,he]
    exact h.outcome

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Trial
#print axioms TreeSearch.Parametric.first_pref
#print axioms TreeSearch.Parametric.exists_trial
#print axioms TreeSearch.Parametric.Trial.cap
#print axioms TreeSearch.Parametric.Trial.positive
#print axioms TreeSearch.Parametric.Trial.full_prefix
#print axioms TreeSearch.Parametric.Trial.lower_full
#print axioms TreeSearch.Parametric.Trial.equiv_rational
