import MixPolicy

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {K I L F B : Finset V}
    {w : V → ℝ} {Q : V → Finset V} {x : V → V → ℝ} {α : ℝ}

/-- A feasible input for mixed hitting and identification. Non-target
    rows are unused and can always be set to zero. -/
structure Rows (g : Geo V) (I L F : Finset V) (x : V → V → ℝ) : Prop where
  nn : ∀ i t, 0 ≤ x i t
  ub : ∀ i t, x i t ≤ 1
  off : ∀ i ∈ I, ∀ t, t ∉ L → x i t = 0
  diag : ∀ i ∈ I, i ∈ F → x i i = 1
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

theorem Policy.support (h : Policy g I L F K Q) :
    ∀ i ∈ K ∩ I, Q i ⊆ K ∩ L ∧ (i ∈ F → i ∈ Q i) := by
  induction h with
  | stop _ _ free eq =>
    intro i hi
    rw [eq i hi]
    exact ⟨empty_subset _,fun hf => (free i hi hf).elim⟩
  | @ask K Q q hq leg hit T _ bill ih =>
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    by_cases he : i = q
    · subst i
      rw [hit b]
      exact ⟨singleton_subset_iff.mpr (mem_inter.mpr ⟨hq,leg⟩),fun _ => mem_singleton_self _⟩
    have hs : i ∈ side g K q i ∩ I := mem_inter.mpr ⟨side_mem a he,b⟩
    obtain ⟨sub,forced⟩ := ih i a he i hs
    rw [bill i a he i hs]
    exact ⟨insert_subset (mem_inter.mpr ⟨hq,leg⟩)
      (sub.trans (inter_subset_inter (side_sub g K q i) Subset.rfl)),
      fun hf => mem_insert_of_mem (forced hf)⟩

/-- Remove illegal questions on unreachable histories. On a nonempty
    target set the first question belongs to every target's query set. -/
theorem Policy.legalize {L' : Finset V} (h : Policy g I L F K Q)
    (ok : ∀ i ∈ K ∩ I, Q i ⊆ L') : Policy g I L' F K Q := by
  induction h with
  | stop Q one free eq => exact Policy.stop Q one free eq
  | @ask K Q q hq _ hit T _ bill ih =>
    rcases (K ∩ I).eq_empty_or_nonempty with he | ⟨i,hi⟩
    · exact Policy.empty _ he
    have leg : q ∈ L' := by
      apply ok i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      by_cases e : i = q
      · subst i
        rw [hit b]
        exact mem_singleton_self _
      rw [bill i a e i (mem_inter.mpr ⟨side_mem a e,b⟩)]
      exact mem_insert_self _ _
    refine Policy.ask q hq leg hit T ?_ bill
    intro v hv ne
    refine ih v hv ne ?_
    intro j hj
    obtain ⟨a,b⟩ := mem_inter.mp hj
    have good := ok j (mem_inter.mpr ⟨side_sub _ _ _ _ a,b⟩)
    rw [bill v hv ne j hj] at good
    exact (subset_insert _ _).trans good

variable [Fintype V]

/-- All legal zero-price questions are deferred to the outer scan.
    Inside each positive block the rounding theorem only needs this
    unrestricted positive-price interface. -/
def PositiveRounder (g : Geo V) (I F : Finset V) (α : ℝ) : Prop :=
  ∀ (K : Finset V) (w : V → ℝ) (x : V → V → ℝ), Conv g K →
    P12.Rows g w x (K ∩ I) → (∀ i ∈ K ∩ I, i ∈ F → x i i = 1) →
    ∃ Q, Policy g I univ F K Q ∧
      ∀ i ∈ K ∩ I, (∑ t ∈ Q i, w t) ≤ α * cost w (x i) K

/-- Give illegal columns a penalty exceeding every possible rounded
    row cost. Zero illegal prices do not have to be scanned. -/
theorem penalty (r : PositiveRounder g I F α) (ha : 1 ≤ α)
    (cv : Conv g B) (hw : ∀ t, 0 ≤ w t)
    (pos : ∀ t ∈ B, t ∈ L → 0 < w t) (f : Rows g I L F x) :
    ∃ Q, Policy g I L F B Q ∧
      ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * cost w (x i) B := by
  have an : 0 ≤ α := zero_le_one.trans ha
  let M := α * (∑ t ∈ B, w t) + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg an (sum_nonneg fun t _ => hw t)) zero_lt_one
  let u := fun t => if t ∈ B ∧ t ∈ L then w t else M
  have hu : ∀ t, 0 < u t := by
    intro t
    unfold u
    split
    · next h => exact pos t h.1 h.2
    exact hm
  have hurows : P12.Rows g u x (B ∩ I) :=
    ⟨hu,f.nn,fun i hi j hj => f.sep i (mem_inter.mp hi).2 j (mem_inter.mp hj).2⟩
  obtain ⟨Q,hp,hb⟩ := r B u x cv hurows (fun i hi => f.diag i (mem_inter.mp hi).2)
  have eq (i) (hi : i ∈ B ∩ I) : cost u (x i) B = cost w (x i) B := by
    refine sum_congr rfl fun t ht => ?_
    by_cases hl : t ∈ L
    · simp [u,ht,hl]
    simp [f.off i (mem_inter.mp hi).2 t hl]
  have leg (i) (hi : i ∈ B ∩ I) : Q i ⊆ L := by
    have cap : cost w (x i) B ≤ ∑ t ∈ B, w t :=
      sum_le_sum fun t _ => mul_le_of_le_one_right (hw t) (f.ub i t)
    have le := hb i hi
    rw [eq i hi] at le
    have lt : (∑ t ∈ Q i, u t) < M :=
      (le.trans (mul_le_mul_of_nonneg_left cap an)).trans_lt (lt_add_one _)
    intro t ht
    by_contra bad
    have hh := single_le_sum (f := u) (fun j _ => (hu j).le) ht
    have e : u t = M := by simp [u,bad]
    exact lt.not_ge (e ▸ hh)
  refine ⟨Q,hp.legalize leg,fun i hi => ?_⟩
  have e : (∑ t ∈ Q i, u t) = ∑ t ∈ Q i, w t := by
    refine sum_congr rfl fun t ht => ?_
    exact ite_eq_left ⟨(mem_inter.mp ((hp.support i hi).1 ht)).1,leg i hi ht⟩
  rw [← e,← eq i hi]
  exact hb i hi

/-- One initial zero scan supports any mix of legal questions,
    non-target Steiner vertices and compulsory final hits. -/
theorem round (r : PositiveRounder g I F α) (ha : 1 ≤ α) (cv : Conv g K)
    (hw : ∀ t, 0 ≤ w t) (f : Rows g I L F x) :
    ∃ Q, Policy g I L F K Q ∧
      ∀ i ∈ K ∩ I, (∑ t ∈ Q i, w t) ≤ α * cost w (x i) K := by
  let Z := L.filter fun t => w t = 0
  have hz : (∑ t ∈ Z, w t) = 0 := sum_eq_zero fun t ht => (mem_filter.mp ht).2
  have rep (B : Finset V) : ∃ Q, Conv g B → Disjoint B Z →
      Policy g I L F B Q ∧
      ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * cost w (x i) B := by
    by_cases h : Conv g B ∧ Disjoint B Z
    · have pos : ∀ t ∈ B, t ∈ L → 0 < w t := by
        intro t ht hl
        exact lt_of_le_of_ne (hw t) (fun eq => disjoint_left.mp h.2 ht
          (mem_filter.mpr ⟨hl,eq.symm⟩))
      obtain ⟨Q,hq⟩ := penalty r ha h.1 hw pos f
      exact ⟨Q,fun _ _ => hq⟩
    exact ⟨fun _ => ∅,fun a b => (h ⟨a,b⟩).elim⟩
  let T := fun B => (rep B).choose
  obtain ⟨Q,run⟩ := scan_total g T K Z
  refine ⟨Q,scan_sound (b := fun i => α * cost w (x i) K) hw cv
    (filter_subset _ _) run ?_ ?_⟩
  · intro i _
    rw [hz]
    exact mul_nonneg (zero_le_one.trans ha) (sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn i t))
  intro A sub ca _ dis _
  obtain ⟨hp,hb⟩ := (rep A).choose_spec ca dis
  refine ⟨hp,fun i hi => ?_⟩
  rw [hz,sub_zero]
  exact (hb i hi).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hw t) (f.nn i t)))
    (zero_le_one.trans ha))

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.Rows
#print axioms TreeSearch.Mixed.Policy.support
#print axioms TreeSearch.Mixed.Policy.legalize
#print axioms TreeSearch.Mixed.PositiveRounder
#print axioms TreeSearch.Mixed.penalty
#print axioms TreeSearch.Mixed.round
