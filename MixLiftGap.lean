import MixLift

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {K I L F : Finset V}
    {w : V → ℝ} {Q : V → Finset V} {x : V → V → ℝ} {α : ℝ}

/-- These conditions allow arbitrary legal columns, with arbitrary
    compulsory final hits among the targets, including none or all. -/
structure Legal (g : Geo V) (I L F : Finset V) : Prop where
  targets : F ⊆ I
  allowed : F ⊆ L
  path : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ t ∈ g.p i j, t ∈ L

theorem Legal.rows (h : Legal g I L F) : Rows g I L F (incidence (fun _ => L)) := by
  refine ⟨fun i t => (incidence_box (fun _ => L) i t).1,
    fun i t => (incidence_box (fun _ => L) i t).2,fun i _ t ht => ite_eq_right ht,
    fun i _ hf => ite_eq_left (h.allowed hf),?_⟩
  intro i hi j hj ne
  obtain ⟨t,ht,hl⟩ := h.path i hi j hj ne
  refine le_trans ?_ (single_le_sum
    (f := fun v => min (incidence (fun _ => L) i v) (incidence (fun _ => L) j v))
    (fun v _ => le_min (incidence_box _ _ _).1 (incidence_box _ _ _).1) ht)
  simp [incidence,hl]

theorem Rows.legal (f : Rows g I L F x) (sub : F ⊆ I) : Legal g I L F := by
  refine ⟨sub,?_,?_⟩
  · intro i hi
    by_contra hn
    exact zero_ne_one ((f.off i (sub hi) i hn).symm.trans (f.diag i (sub hi) hi))
  intro i hi j hj ne
  by_contra! bad
  have h : (∑ t ∈ g.p i j, min (x i t) (x j t)) ≤ 0 :=
    sum_nonpos fun t ht => (min_le_left _ _).trans (f.off i hi t (bad t ht)).le
  exact not_lt_of_ge ((f.sep i hi j hj ne).trans h) zero_lt_one

theorem Policy.common (h : Policy g I L F K Q) :
    ∀ i ∈ K ∩ I, ∀ j ∈ K ∩ I, i ≠ j → ∃ t ∈ g.p i j, t ∈ Q i ∧ t ∈ Q j := by
  induction h with
  | stop _ hc _ _ =>
    intro i hi j hj hij
    exact (hij (card_le_one.mp hc i hi j hj)).elim
  | @ask K Q q _ _ hit T _ bills ih =>
    intro i hi j hj hij
    by_cases hp : q ∈ g.p i j
    · have first (v : V) (hv : v ∈ K ∩ I) : q ∈ Q v := by
        obtain ⟨h1,h2⟩ := mem_inter.mp hv
        by_cases hvq : v = q
        · subst v
          rw [hit h2]
          exact mem_singleton_self _
        rw [bills v h1 hvq v (mem_inter.mpr ⟨side_mem h1 hvq,h2⟩)]
        exact mem_insert_self _ _
      exact ⟨q,hp,first i hi,first j hj⟩
    obtain ⟨ik,iI⟩ := mem_inter.mp hi
    obtain ⟨jk,jI⟩ := mem_inter.mp hj
    have hjq : j ≠ q := fun he => hp (he ▸ endMem g i j)
    have ha : i ∈ side g K q j ∩ I := mem_inter.mpr ⟨mem_filter.mpr ⟨ik,hp⟩,iI⟩
    have hb : j ∈ side g K q j ∩ I := mem_inter.mpr ⟨side_mem jk hjq,jI⟩
    obtain ⟨t,ht,ht1,ht2⟩ := ih j jk hjq i ha j hb hij
    rw [bills j jk hjq i ha,bills j jk hjq j hb]
    exact ⟨t,ht,mem_insert_of_mem ht1,mem_insert_of_mem ht2⟩

theorem Policy.lower (h : Policy g I L F K Q) (w : V → ℝ) :
    Rows g (K ∩ I) L F (incidence Q) ∧
      ∀ i ∈ K ∩ I, cost w (incidence Q i) K = ∑ t ∈ Q i, w t := by
  refine ⟨⟨fun i t => (incidence_box Q i t).1,fun i t => (incidence_box Q i t).2,
    fun i hi t ht => ite_eq_right (fun hm => ht (mem_inter.mp ((h.support i hi).1 hm)).2),
    fun i hi hf => ite_eq_left ((h.support i hi).2 hf),?_⟩,?_⟩
  · intro i hi j hj hij
    obtain ⟨t,ht,hi',hj'⟩ := h.common i hi j hj hij
    calc
      1 = min (incidence Q i t) (incidence Q j t) := by simp [incidence,hi',hj']
      _ ≤ _ := single_le_sum (f := fun u => min (incidence Q i u) (incidence Q j u))
        (fun u _ => le_min (incidence_box Q i u).1 (incidence_box Q j u).1) ht
  intro i hi
  have hf : K.filter (fun t => t ∈ Q i) = Q i := by
    ext t
    rw [mem_filter]
    exact ⟨fun ht => ht.2,fun ht => ⟨(mem_inter.mp ((h.support i hi).1 ht)).1,ht⟩⟩
  unfold cost incidence
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,hf]

variable [Fintype V]

/-- Budget descriptions cover the empty target set with optimum zero. -/
def fractional (g : Geo V) (I L F : Finset V) (w : V → ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∃ x, Rows g I L F x ∧ ∀ i ∈ I, cost w (x i) univ ≤ D}

def integral (g : Geo V) (I L F : Finset V) (w : V → ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∃ Q, Policy g I L F univ Q ∧ ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ D}

def LP (g : Geo V) (I L F : Finset V) (w : V → ℝ) : ℝ := sInf (fractional g I L F w)

def OPT (g : Geo V) (I L F : Finset V) (w : V → ℝ) : ℝ := sInf (integral g I L F w)

theorem integral_subset : integral g I L F w ⊆ fractional g I L F w := by
  rintro D ⟨nn,Q,h,cap⟩
  obtain ⟨f,he⟩ := h.lower w
  rw [univ_inter] at f he
  exact ⟨nn,_,f,fun i hi => (he i hi).le.trans (cap i hi)⟩

theorem fractional_nonempty (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F) :
    (fractional g I L F w).Nonempty := by
  refine ⟨∑ t, w t,sum_nonneg fun t _ => hw t,_,leg.rows,?_⟩
  intro i _
  exact sum_le_sum fun t _ => mul_le_of_le_one_right (hw t) (leg.rows.ub i t)

theorem scaled {D : ℝ} (r : PositiveRounder g I F α) (ha : 1 ≤ α)
    (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (h : D ∈ fractional g I L F w) :
    α * D ∈ integral g I L F w := by
  obtain ⟨nn,x,f,cap⟩ := h
  obtain ⟨Q,hp,hb⟩ := round r ha cv hw f
  rw [univ_inter] at hb
  have an : 0 ≤ α := zero_le_one.trans ha
  exact ⟨mul_nonneg an nn,Q,hp,fun i hi =>
    (hb i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) an)⟩

/-- The order of quantifiers in the rounder yields a gap at the
    infimum, without choosing a policy separately for each input. -/
theorem gap (r : PositiveRounder g I F α) (ha : 1 ≤ α) (cv : Conv g univ)
    (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F) :
    0 ≤ LP g I L F w ∧ LP g I L F w ≤ OPT g I L F w ∧ OPT g I L F w ≤ α * LP g I L F w := by
  have ne := fractional_nonempty hw leg
  obtain ⟨D,hd⟩ := ne
  have lb : BddBelow (fractional g I L F w) := ⟨0,fun _ h => h.1⟩
  have lb' : BddBelow (integral g I L F w) := ⟨0,fun _ h => h.1⟩
  refine ⟨le_csInf ⟨D,hd⟩ (fun _ h => h.1),le_csInf ⟨_,scaled r ha cv hw hd⟩
    (fun _ h => csInf_le lb (integral_subset h)),?_⟩
  have ap : 0 < α := zero_lt_one.trans_le ha
  rw [mul_comm,← div_le_iff₀ ap]
  refine le_csInf ⟨D,hd⟩ ?_
  intro d h
  rw [div_le_iff₀ ap,mul_comm]
  exact csInf_le lb' (scaled r ha cv hw h)

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.Legal
#print axioms TreeSearch.Mixed.Legal.rows
#print axioms TreeSearch.Mixed.Rows.legal
#print axioms TreeSearch.Mixed.Policy.common
#print axioms TreeSearch.Mixed.Policy.lower
#print axioms TreeSearch.Mixed.fractional
#print axioms TreeSearch.Mixed.integral
#print axioms TreeSearch.Mixed.LP
#print axioms TreeSearch.Mixed.OPT
#print axioms TreeSearch.Mixed.integral_subset
#print axioms TreeSearch.Mixed.fractional_nonempty
#print axioms TreeSearch.Mixed.scaled
#print axioms TreeSearch.Mixed.gap
