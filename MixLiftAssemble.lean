import MixLiftLP

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {I L F B : Finset V}
    {w : V → ℝ} {α : ℝ}

theorem Rows.forced_bill {x : V → V → ℝ} {i : V} (f : Rows g (B ∩ I) L F x)
    (hw : ∀ t, 0 ≤ w t) (hi : i ∈ B ∩ I) (hf : i ∈ F) :
    w i ≤ cost w (x i) B := by
  have p := single_le_sum (f := fun t => w t * x i t)
    (fun t _ => mul_nonneg (hw t) (f.nn i t)) (mem_inter.mp hi).1
  rw [f.diag i hi hf,mul_one] at p
  exact p

/-- A block with a single possible target needs at most its own query.
    Its payment is bounded by the corresponding row even when compulsory. -/
theorem trivial_block (ha : 1 ≤ α) (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (few : (B ∩ I).card ≤ 1) :
    ∃ Q, Policy g I L F B Q ∧ ∀ x, Rows g (B ∩ I) L F x → ∀ D : ℝ,
      (∀ i ∈ B ∩ I, cost w (x i) B ≤ D) → ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * D := by
  rcases (B ∩ I).eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => ∅,Policy.empty _ h,fun _ _ _ _ i hi => (notMem_empty i (h ▸ hi)).elim⟩
  obtain ⟨i,one⟩ := card_eq_one.mp (le_antisymm few (card_pos.mpr h))
  let Q := fun j => if j ∈ F then ({j} : Finset V) else ∅
  refine ⟨Q,Policy.singleton one (fun hf => leg.allowed hf) rfl,?_⟩
  intro x f D cap j hj
  have nn : 0 ≤ cost w (x j) B := sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn j t)
  have d := cap j hj
  refine le_trans ?_ (d.trans (le_mul_of_one_le_left (nn.trans d) ha))
  unfold Q
  split
  · next hf => simpa using f.forced_bill hw hj hf
  simpa using nn

variable [Fintype V]

/-- The choices of solver witnesses, scan branches and final policy
    all precede the choice of a feasible comparison matrix. -/
theorem assemble_forall (R : Finset V → (V → Finset V) → Prop)
    (ha : 1 ≤ α) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (solve : ∀ B : Finset V, Conv g B → Disjoint B (L.filter fun t => w t = 0) →
      1 < (B ∩ I).card →
      ∃ Q, R B Q ∧ Policy g I L F B Q ∧ ∀ x, Rows g (B ∩ I) L F x → ∀ D : ℝ,
        (∀ i ∈ B ∩ I, cost w (x i) B ≤ D) → ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * D) :
    ∃ Q T, Scan g T univ (L.filter fun t => w t = 0) Q ∧
      (∀ B ∈ groups g univ (L.filter fun t => w t = 0), 1 < (B ∩ I).card → R B (T B)) ∧
      Policy g I L F univ Q ∧ ∀ x, Rows g I L F x → ∀ D : ℝ,
        (∀ i ∈ I, cost w (x i) univ ≤ D) → ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ α * D := by
  let Z := L.filter fun t => w t = 0
  have hz : (∑ t ∈ Z, w t) = 0 := sum_eq_zero fun t ht => (mem_filter.mp ht).2
  have pick (B : Finset V) : ∃ Q, B ∈ groups g univ Z →
      (1 < (B ∩ I).card → R B Q) ∧ Policy g I L F B Q ∧
      ∀ x, Rows g (B ∩ I) L F x → ∀ D : ℝ, (∀ i ∈ B ∩ I, cost w (x i) B ≤ D) →
        ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * D := by
    by_cases h : B ∈ groups g univ Z
    · obtain ⟨_,cb,_,dis,_⟩ := (groups_iff cv).mp h
      by_cases many : 1 < (B ∩ I).card
      · obtain ⟨Q,recQ,ok⟩ := solve B cb dis many
        exact ⟨Q,fun _ => ⟨fun _ => recQ,ok⟩⟩
      obtain ⟨Q,ok⟩ := trivial_block ha hw leg (le_of_not_gt many)
      exact ⟨Q,fun _ => ⟨fun hm => (many hm).elim,ok⟩⟩
    exact ⟨fun _ => ∅,fun hb => (h hb).elim⟩
  let T := fun B => (pick B).choose
  obtain ⟨Q,run⟩ := scan_total g T univ Z
  have go (x) (f : Rows g I L F x) (D : ℝ) (cap : ∀ i ∈ I, cost w (x i) univ ≤ D) :
      Policy g I L F univ Q ∧ ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ α * D := by
    have out : Policy g I L F univ Q ∧ ∀ i ∈ univ ∩ I, (∑ t ∈ Q i, w t) ≤ α * D := by
      refine scan_sound (b := fun _ => α * D) hw cv (filter_subset _ _) run ?_ ?_
      · intro i hi
        rw [hz]
        have nn : 0 ≤ cost w (x i) univ :=
          sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn i t)
        exact mul_nonneg (zero_le_one.trans ha) (nn.trans (cap i (mem_inter.mp hi).2))
      intro A sub ca ne dis wh
      have hA := (groups_iff cv).mpr ⟨sub,ca,ne,dis,wh⟩
      obtain ⟨_,hp,hpays⟩ := (pick A).choose_spec hA
      refine ⟨hp,?_⟩
      rw [hz,sub_zero]
      refine hpays x (f.restrict inter_subset_right) D ?_
      intro i hi
      exact (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hw t) (f.nn i t))).trans
        (cap i (mem_inter.mp hi).2)
    rwa [univ_inter] at out
  obtain ⟨D,_,x,f,cap⟩ := fractional_nonempty hw leg
  exact ⟨Q,T,run,fun B hb => ((pick B).choose_spec hb).1,
    (go x f D cap).1,fun y fy d cy => (go y fy d cy).2⟩

theorem assemble (R : Finset V → (V → Finset V) → Prop)
    (ha : 1 ≤ α) (cv : Conv g univ) (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F)
    (solve : ∀ B : Finset V, Conv g B → Disjoint B (L.filter fun t => w t = 0) →
      1 < (B ∩ I).card →
      ∃ Q, R B Q ∧ Policy g I L F B Q ∧ ∀ x, Rows g (B ∩ I) L F x → ∀ D : ℝ,
        (∀ i ∈ B ∩ I, cost w (x i) B ≤ D) → ∀ i ∈ B ∩ I, (∑ t ∈ Q i, w t) ≤ α * D) :
    ∃ Q T, Scan g T univ (L.filter fun t => w t = 0) Q ∧
      (∀ B ∈ groups g univ (L.filter fun t => w t = 0), 1 < (B ∩ I).card → R B (T B)) ∧
      Policy g I L F univ Q ∧ ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ α * LP g I L F w := by
  obtain ⟨Q,T,run,recT,hp,all⟩ := assemble_forall R ha cv hw leg solve
  obtain ⟨_,x,f,cap⟩ := lp_attained hw leg
  exact ⟨Q,T,run,recT,hp,all x f _ cap⟩

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.Rows.forced_bill
#print axioms TreeSearch.Mixed.trivial_block
#print axioms TreeSearch.Mixed.assemble_forall
#print axioms TreeSearch.Mixed.assemble
