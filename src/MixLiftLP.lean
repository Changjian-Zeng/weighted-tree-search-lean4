import MixLiftGap
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {K I L F : Finset V}
    {w : V → ℝ} {x : V → V → ℝ} {Q : V → Finset V} {α : ℝ}

/-- The auxiliary matrix has one coordinate per ordered pair and vertex. -/
theorem linear_iff :
    ((∃ y, FreeLinearRows g x I y) ∧
      (∀ i ∈ I, ∀ t, t ∉ L → x i t = 0) ∧
      (∀ i ∈ I, i ∈ F → x i i = 1)) ↔ Rows g I L F x := by
  rw [free_linear_iff]
  exact ⟨fun ⟨h,u,v⟩ => ⟨h.nn,h.ub,u,v,h.sep⟩,
    fun h => ⟨⟨h.nn,h.ub,h.sep⟩,h.off,h.diag⟩⟩

theorem Rows.restrict {A : Finset V} (f : Rows g I L F x) (h : A ⊆ I) :
    Rows g A L F x :=
  ⟨f.nn,f.ub,fun i hi => f.off i (h hi),fun i hi => f.diag i (h hi),
    fun i hi j hj => f.sep i (h hi) j (h hj)⟩

theorem closed_all {Y : Type} [TopologicalSpace Y] {ι : Sort*} {p : Y → ι → Prop}
    (c : ∀ i, IsClosed {a : Y | p a i}) : IsClosed {a : Y | ∀ i, p a i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter c

theorem closed_pair {Y : Type} [TopologicalSpace Y] {p q : Y → Prop}
    (h : IsClosed {a : Y | p a}) (k : IsClosed {a : Y | q a}) :
    IsClosed {a : Y | p a ∧ q a} := h.inter k


/-- Compact epigraph truncated at a feasible budget. This formulation
    also covers the empty set of possible targets. -/
theorem compact_budgets [Fintype V] (g : Geo V) (I L F : Finset V) (w : V → ℝ) (U : ℝ) :
    IsCompact {a : ℝ × (V → V → ℝ) |
      (0 ≤ a.1 ∧ a.1 ≤ U) ∧ Rows g I L F a.2 ∧
      ∀ i ∈ I, cost w (a.2 i) univ ≤ a.1} := by
  let S : Set (ℝ × (V → V → ℝ)) := {a |
    (∀ i ∈ I, ∀ t, t ∉ L → a.2 i t = 0) ∧
    (∀ i ∈ I, i ∈ F → a.2 i i = 1) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (a.2 i t) (a.2 j t)) ∧
    (∀ i ∈ I, cost w (a.2 i) univ ≤ a.1)}
  have eval (i t : V) : Continuous (fun a : ℝ × (V → V → ℝ) => a.2 i t) :=
    (continuous_apply t).comp ((continuous_apply i).comp continuous_snd)
  have closed : IsClosed S := by
    refine closed_pair ?_ (closed_pair ?_ (closed_pair ?_ ?_))
    · exact closed_all fun i => closed_all fun _ => closed_all fun t => closed_all fun _ =>
        isClosed_eq (eval i t) continuous_const
    · exact closed_all fun i => closed_all fun _ => closed_all fun _ =>
        isClosed_eq (eval i i) continuous_const
    · refine closed_all fun i => closed_all fun _ => closed_all fun j =>
        closed_all fun _ => closed_all fun _ => isClosed_le continuous_const ?_
      exact continuous_finsetSum _ fun t _ => (eval i t).min (eval j t)
    · refine closed_all fun i => closed_all fun _ => isClosed_le ?_ continuous_fst
      exact continuous_finsetSum _ fun t _ => continuous_const.mul (eval i t)
  let B : Set (ℝ × (V → V → ℝ)) := Set.Icc (0,0) (U,1)
  have eq : {a : ℝ × (V → V → ℝ) |
      (0 ≤ a.1 ∧ a.1 ≤ U) ∧ Rows g I L F a.2 ∧
      ∀ i ∈ I, cost w (a.2 i) univ ≤ a.1} = B ∩ S := by
    ext a
    exact ⟨fun ⟨h,f,p⟩ => ⟨⟨⟨h.1,f.nn⟩,⟨h.2,f.ub⟩⟩,f.off,f.diag,f.sep,p⟩,
      fun ⟨⟨⟨nn,lo⟩,⟨ub,hi⟩⟩,off,d,sep,p⟩ => ⟨⟨nn,ub⟩,⟨lo,hi,off,d,sep⟩,p⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right closed

theorem lp_attained [Fintype V] (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F) :
    LP g I L F w ∈ fractional g I L F w := by
  obtain ⟨U,nn,x,f,cap⟩ := fractional_nonempty hw leg
  obtain ⟨⟨D,y⟩,⟨⟨lo,hi⟩,fy,cy⟩,least⟩ := (compact_budgets g I L F w U).exists_isMinOn
    ⟨(U,x),⟨nn,le_rfl⟩,f,cap⟩ continuous_fst.continuousOn
  have mem : D ∈ fractional g I L F w := ⟨lo,y,fy,cy⟩
  have low : D ∈ lowerBounds (fractional g I L F w) := by
    rintro E ⟨en,z,fz,cz⟩
    rcases le_total E U with le|ge
    · exact least (a := (E,z)) ⟨⟨en,le⟩,fz,cz⟩
    exact hi.trans ge
  have e : D = LP g I L F w := le_antisymm (le_csInf ⟨_,mem⟩ low) (csInf_le ⟨_,low⟩ mem)
  exact e ▸ mem

/-- Asking all legal questions is sufficient. After the scan no
    surviving component contains a compulsory hit or a target pair. -/
theorem Legal.policy (leg : Legal g I L F) (cv : Conv g K) : ∃ Q, Policy g I L F K Q := by
  obtain ⟨Q,run⟩ := scan_total g (fun _ _ => ∅) K L
  have hs : Policy g I L F K Q ∧ ∀ i ∈ K ∩ I, (∑ _t ∈ Q i, (0:ℝ)) ≤ 0 := by
    refine scan_sound (w := fun _ => 0) (b := fun _ => 0) (fun _ => le_rfl) cv
      Subset.rfl run (by simp) ?_
    intro A _ ca _ dis _
    refine ⟨Policy.stop _ ?_ ?_ (fun _ _ => rfl),by simp⟩
    · refine card_le_one.mpr ?_
      intro i hi j hj
      by_contra ne
      obtain ⟨t,ht,hl⟩ := leg.path i (mem_inter.mp hi).2 j (mem_inter.mp hj).2 ne
      exact disjoint_left.mp dis (ca (mem_inter.mp hi).1 (mem_inter.mp hj).1 ht) hl
    exact fun _ hi hf => disjoint_left.mp dis (mem_inter.mp hi).1 (leg.allowed hf)
  exact ⟨Q,hs.1⟩

def peak (I : Finset V) (w : V → ℝ) (Q : V → Finset V) : ℝ :=
  (insert 0 (I.image fun i => ∑ t ∈ Q i, w t)).max' (insert_nonempty _ _)

theorem peak_le {D : ℝ} : peak I w Q ≤ D ↔ 0 ≤ D ∧ ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ D := by
  unfold peak
  simp only [max'_le_iff,forall_mem_insert,forall_mem_image]

theorem opt_attained [Fintype V] (leg : Legal g I L F) (cv : Conv g univ) :
    OPT g I L F w ∈ integral g I L F w := by
  let S := (univ : Finset (V → Finset V)).filter (Policy g I L F univ)
  obtain ⟨Q,hQ⟩ := leg.policy cv
  have ne : S.Nonempty := ⟨Q,mem_filter.mpr ⟨mem_univ _,hQ⟩⟩
  obtain ⟨P,hP,least⟩ := exists_min_image S (peak I w) ne
  obtain ⟨nn,cap⟩ := peak_le.mp (le_refl (peak I w P))
  have mem : peak I w P ∈ integral g I L F w := ⟨nn,P,(mem_filter.mp hP).2,cap⟩
  have low : peak I w P ∈ lowerBounds (integral g I L F w) := by
    rintro d ⟨hd,T,ht,ct⟩
    exact (least T (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans (peak_le.mpr ⟨hd,ct⟩)
  have e : peak I w P = OPT g I L F w :=
    le_antisymm (le_csInf ⟨_,mem⟩ low) (csInf_le ⟨_,low⟩ mem)
  exact e ▸ mem

/-- Rounding a single optimal matrix produces one deterministic
    policy with both the simultaneous and the minimax guarantees. -/
theorem at_optimum [Fintype V] (r : PositiveRounder g I F α) (ha : 1 ≤ α) (cv : Conv g univ)
    (hw : ∀ t, 0 ≤ w t) (leg : Legal g I L F) :
    ∃ x Q, Rows g I L F x ∧ Policy g I L F univ Q ∧
      (∀ i ∈ I, cost w (x i) univ ≤ LP g I L F w) ∧
      (∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ α * cost w (x i) univ) ∧
      peak I w Q ≤ α * LP g I L F w ∧ peak I w Q ≤ α * OPT g I L F w := by
  obtain ⟨nn,x,f,cap⟩ := lp_attained hw leg
  obtain ⟨Q,hp,hb⟩ := round r ha cv hw f
  rw [univ_inter] at hb
  have an : 0 ≤ α := zero_le_one.trans ha
  have le : peak I w Q ≤ α * LP g I L F w := peak_le.mpr ⟨mul_nonneg an nn,fun i hi =>
    (hb i hi).trans (mul_le_mul_of_nonneg_left (cap i hi) an)⟩
  exact ⟨x,Q,f,hp,cap,hb,le,le.trans (mul_le_mul_of_nonneg_left (gap r ha cv hw leg).2.1 an)⟩

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.linear_iff
#print axioms TreeSearch.Mixed.Rows.restrict
#print axioms TreeSearch.Mixed.closed_all
#print axioms TreeSearch.Mixed.closed_pair
#print axioms TreeSearch.Mixed.compact_budgets
#print axioms TreeSearch.Mixed.lp_attained
#print axioms TreeSearch.Mixed.Legal.policy
#print axioms TreeSearch.Mixed.peak
#print axioms TreeSearch.Mixed.peak_le
#print axioms TreeSearch.Mixed.opt_attained
#print axioms TreeSearch.Mixed.at_optimum
