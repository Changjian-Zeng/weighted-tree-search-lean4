import MixLiftBlocks

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {I L F K A Z : Finset V}
    {w b : V → ℝ} {D : ℝ}

def withinLP (g : Geo V) (I L F : Finset V) (w : V → ℝ) (K : Finset V) (b : V → ℝ) : Prop :=
  ∃ x, Rows g (K ∩ I) L F x ∧ ∀ i ∈ K ∩ I, cost w (x i) K ≤ b i

def withinOPT (g : Geo V) (I L F : Finset V) (w : V → ℝ) (K : Finset V) (b : V → ℝ) : Prop :=
  ∃ Q, Policy g I L F K Q ∧ ∀ i ∈ K ∩ I, (∑ t ∈ Q i, w t) ≤ b i

/-- The identity works for any subset of the legal zero-price columns
    and for a vector of per-target budgets, including zero budgets. -/
theorem fractional_blocks (cv : Conv g K) (hw : ∀ t, 0 ≤ w t)
    (leg : Z ⊆ L) (hz : ∀ t ∈ Z, w t = 0) (hb : ∀ i ∈ K ∩ I, 0 ≤ b i) :
    withinLP g I L F w K b ↔ ∀ A ∈ groups g K Z, withinLP g I L F w A b := by
  constructor
  · rintro ⟨x,f,pay⟩ A ha
    have sub := ((groups_iff cv).mp ha).1
    have inc : A ∩ I ⊆ K ∩ I := inter_subset_inter sub Subset.rfl
    exact ⟨x,f.restrict inc,fun i hi =>
      (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hw t) (f.nn i t))).trans
        (pay i (inc hi))⟩
  intro blocks
  have pick (A : Finset V) : ∃ x : V → V → ℝ, (∀ i t, 0 ≤ x i t ∧ x i t ≤ 1) ∧
      (A ∈ groups g K Z → Rows g (A ∩ I) L F x ∧ ∀ i ∈ A ∩ I, cost w (x i) A ≤ b i) := by
    by_cases ha : A ∈ groups g K Z
    · obtain ⟨x,f,pay⟩ := blocks A ha
      exact ⟨x,fun i t => ⟨f.nn i t,f.ub i t⟩,fun _ => ⟨f,pay⟩⟩
    exact ⟨fun _ _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩,fun h => (ha h).elim⟩
  let X := fun A => (pick A).choose
  refine ⟨join g K Z X, join_rows cv leg (fun A => (pick A).choose_spec.1)
    (fun A ha => ((pick A).choose_spec.2 ha).1), ?_⟩
  intro i hi
  rw [join_cost _ _ _ hz]
  let A := block g K Z i
  by_cases h : i ∈ Z
  · have e : A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      disjoint_left.mp (mem_filter.mp ht).2 (g.left i t) h
    change cost w (X A i) A ≤ b i
    rw [e]
    simpa [cost] using hb i hi
  have hs : i ∈ K \ Z := mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h⟩
  have grp : A ∈ groups g K Z := mem_image_of_mem (block g K Z) hs
  exact ((pick A).choose_spec.2 grp).2 i (mem_inter.mpr ⟨survivor hs,(mem_inter.mp hi).2⟩)

theorem integral_blocks (cv : Conv g K) (hw : ∀ t, 0 ≤ w t)
    (leg : Z ⊆ L) (hz : ∀ t ∈ Z, w t = 0) (hb : ∀ i ∈ K ∩ I, 0 ≤ b i) :
    withinOPT g I L F w K b ↔ ∀ A ∈ groups g K Z, withinOPT g I L F w A b := by
  constructor
  · rintro ⟨Q,h,pay⟩ A ha
    obtain ⟨sub,ca,_⟩ := (groups_iff cv).mp ha
    obtain ⟨P,hp,ss⟩ := h.restrict ca sub
    exact ⟨P,hp,fun i hi => (sum_le_sum_of_subset_of_nonneg (ss i hi) (fun t _ _ => hw t)).trans
      (pay i (inter_subset_inter sub Subset.rfl hi))⟩
  intro blocks
  have pick (A : Finset V) : ∃ Q, A ∈ groups g K Z →
      Policy g I L F A Q ∧ ∀ i ∈ A ∩ I, (∑ t ∈ Q i, w t) ≤ b i := by
    by_cases ha : A ∈ groups g K Z
    · obtain ⟨Q,hp⟩ := blocks A ha
      exact ⟨Q,fun _ => hp⟩
    exact ⟨fun _ => ∅,fun h => (ha h).elim⟩
  let T := fun A => (pick A).choose
  obtain ⟨Q,run⟩ := scan_total g T K Z
  have eq : (∑ t ∈ Z, w t) = 0 := sum_eq_zero hz
  refine ⟨Q,scan_sound (b := b) hw cv leg run (fun i hi => eq.le.trans (hb i hi)) ?_⟩
  intro A sub ca ne dis wh
  rw [eq]
  simp only [sub_zero]
  exact (pick A).choose_spec ((groups_iff cv).mpr ⟨sub,ca,ne,dis,wh⟩)

/-- Local budgets charge only vertices of the region. The zero lower
    bound gives both empty and target-free regions value zero. -/
def budgets (p : Finset V → (V → ℝ) → Prop) (K : Finset V) : Set ℝ :=
  {D | 0 ≤ D ∧ p K (fun _ => D)}

def blockMax (p : Finset V → (V → ℝ) → Prop) (U : Finset (Finset V)) : ℝ :=
  (insert 0 (U.image (fun A => sInf (budgets p A)))).max' (insert_nonempty _ _)

/-- The minimax form of either budget decomposition. -/
theorem decompose {p : Finset V → (V → ℝ) → Prop} {U : Finset (Finset V)}
    (ne : (budgets p K).Nonempty)
    (pieces : ∀ D : ℝ, 0 ≤ D → (p K (fun _ => D) ↔ ∀ A ∈ U, p A (fun _ => D)))
    (mono : ∀ A ∈ U, ∀ a b : ℝ, a ≤ b → p A (fun _ => a) → p A (fun _ => b)) :
    sInf (budgets p K) = blockMax p U := by
  have ch (D : ℝ) : blockMax p U ≤ D ↔ 0 ≤ D ∧ ∀ A ∈ U, sInf (budgets p A) ≤ D := by
    unfold blockMax
    simp only [max'_le_iff,forall_mem_insert,forall_mem_image]
  have bb (A : Finset V) : BddBelow (budgets p A) := ⟨0,fun _ h => h.1⟩
  apply le_antisymm
  · obtain ⟨hn,cap⟩ := (ch _).mp le_rfl
    by_contra! bad
    obtain ⟨d,lo,hi⟩ := exists_between bad
    have nd := hn.trans lo.le
    have hd : d ∈ budgets p K := by
      refine ⟨nd,(pieces d nd).mpr ?_⟩
      intro A ha
      have hnA : (budgets p A).Nonempty := by
        obtain ⟨m,nm,hm⟩ := ne
        exact ⟨m,nm,(pieces m nm).mp hm A ha⟩
      obtain ⟨a,ha',lt⟩ := exists_lt_of_csInf_lt hnA ((cap A ha).trans_lt lo)
      exact mono A ha a d lt.le ha'.2
    exact hi.not_ge (csInf_le (bb K) hd)
  refine le_csInf ne ?_
  rintro d ⟨nd,hd⟩
  exact (ch d).mpr ⟨nd,fun A ha => csInf_le (bb A) ⟨nd,(pieces d nd).mp hd A ha⟩⟩

variable [Fintype V]

theorem lp_blocks (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (sub : Z ⊆ L) (hz : ∀ t ∈ Z, w t = 0) :
    LP g I L F w = blockMax (withinLP g I L F w) (groups g univ Z) := by
  have eq : fractional g I L F w = budgets (withinLP g I L F w) univ := by
    simp only [fractional,budgets,withinLP,univ_inter]
  rw [LP,eq]
  refine decompose (eq ▸ fractional_nonempty hw leg)
    (fun _ hn => fractional_blocks cv hw sub hz (fun _ _ => hn)) ?_
  rintro A _ a d le ⟨x,f,pay⟩
  exact ⟨x,f,fun i hi => (pay i hi).trans le⟩

theorem opt_blocks (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (sub : Z ⊆ L) (hz : ∀ t ∈ Z, w t = 0) :
    OPT g I L F w = blockMax (withinOPT g I L F w) (groups g univ Z) := by
  have eq : integral g I L F w = budgets (withinOPT g I L F w) univ := by
    simp only [integral,budgets,withinOPT,univ_inter]
  have ne : (integral g I L F w).Nonempty := ⟨_,opt_attained leg cv⟩
  rw [OPT,eq]
  refine decompose (eq ▸ ne)
    (fun _ hn => integral_blocks cv hw sub hz (fun _ _ => hn)) ?_
  rintro A _ a d le ⟨Q,h,pay⟩
  exact ⟨Q,h,fun i hi => (pay i hi).trans le⟩

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.withinLP
#print axioms TreeSearch.Mixed.withinOPT
#print axioms TreeSearch.Mixed.fractional_blocks
#print axioms TreeSearch.Mixed.integral_blocks
#print axioms TreeSearch.Mixed.budgets
#print axioms TreeSearch.Mixed.blockMax
#print axioms TreeSearch.Mixed.decompose
#print axioms TreeSearch.Mixed.lp_blocks
#print axioms TreeSearch.Mixed.opt_blocks
