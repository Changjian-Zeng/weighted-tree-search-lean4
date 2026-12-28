import GenBudget
import MixLift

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

variable {P : Param} {Q : V → Finset V} {n : ℕ}

/-- The trace is indexed by the reference region and the live region.
Only actual targets contribute bills. Empty branches have zero calls. -/
inductive Trace (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (I F : Finset V) :
    Finset V → Finset V → (V → Finset V) → ℕ → Prop where
  | empty {H K : Finset V} {Q : V → Finset V} (eq : K ∩ I = ∅) : Trace P g w x I F H K Q 0
  | last {H K : Finset V} {i : V} {Q : V → Finset V}
      (one : K ∩ I = {i}) (eq : Q i = if i ∈ F then {i} else ∅) : Trace P g w x I F H K Q 1
  | ask {H K C : Finset V} {Q : V → Finset V} {c : V}
      (T : Finset V → V → Finset V) (bill : Finset V → ℕ)
      (many : 1 < (K ∩ I).card) (hc : c ∈ K) (best : score g w x H K I c = scale g w x H K I)
      (bat : Batch P g w x H K I (scale g w x H K I) c C)
      (sc : Scan g T K C Q)
      (next : ∀ A ∈ groups g K C, Trace P g w x I F (maxRunRef H c A) A (T A) (bill A)) :
      Trace P g w x I F H K Q ((∑ A ∈ groups g K C, bill A)+1)

theorem trace_total (P : Param) (F : Finset V) (f : Rows g w x (K ∩ I))
    (cv : Conv g K) (sub : K ⊆ H) : ∃ Q n, Trace P g w x I F H K Q n := by
  induction K using Finset.strongInductionOn generalizing H with
  | _ K ih =>
    rcases (K ∩ I).eq_empty_or_nonempty with he|ne
    · exact ⟨fun _ => ∅,0,.empty he⟩
    by_cases one : (K ∩ I).card = 1
    · obtain ⟨i,eq⟩ := card_eq_one.mp one
      exact ⟨fun _ => if i ∈ F then {i} else ∅,1,.last eq rfl⟩
    have many : 1 < (K ∩ I).card := by
      have h := card_pos.mpr ne
      omega
    obtain ⟨c,hc,best⟩ := winner (g := g) (w := w) (x := x) (H := H) (I := I)
      (K := K) (ne.mono inter_subset_left)
    obtain ⟨C,bat⟩ := batch (P := P) f cv sub many hc rfl
    obtain ⟨t,ht⟩ := bat.nonempty
    have rep (A : Finset V) : ∃ Q n, A ∈ groups g K C →
        Trace P g w x I F (maxRunRef H c A) A Q n := by
      by_cases h : A ∈ groups g K C
      · obtain ⟨sa,ca,_,dis,_⟩ := (groups_iff cv).mp h
        have ss : A ⊂ K := ⟨sa,fun back => disjoint_left.mp dis (back (bat.sub ht)) ht⟩
        obtain ⟨Q,n,run⟩ := ih A ss (f.restrict (inter_subset_inter sa Subset.rfl))
          ca (P12.sub_ref c sub sa).1
        exact ⟨Q,n,fun _ => run⟩
      exact ⟨fun _ => ∅,0,fun ha => (h ha).elim⟩
    let T := fun A => (rep A).choose
    let bill := fun A => (rep A).choose_spec.choose
    obtain ⟨Q,sc⟩ := scan_total g T K C
    exact ⟨Q,_,.ask T bill many hc best bat sc (fun A => (rep A).choose_spec.choose_spec)⟩

variable [Fintype V]

theorem trace_sound (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (diag : ∀ i ∈ K ∩ I, i ∈ F → x i i = 1)
    (run : Trace P g w x I F H K Q n) :
    Mixed.Policy g I univ F K Q ∧ n ≤ K.card ∧
    ∀ i ∈ K ∩ I, (∑ t ∈ Q i, w t) ≤ budget P g w x H K I F i := by
  induction run with
  | @empty H K Q eq =>
    exact ⟨Mixed.Policy.empty Q eq,Nat.zero_le _,by simp [eq]⟩
  | @last H K i Q one eq =>
    have hi : i ∈ K ∩ I := by rw [one]; exact mem_singleton_self _
    refine ⟨Mixed.Policy.singleton one (fun _ => mem_univ i) eq,
      card_pos.mpr ⟨i,(mem_inter.mp hi).1⟩,?_⟩
    intro j hj
    have e : j = i := mem_singleton.mp (one ▸ hj : j ∈ ({i} : Finset V))
    subst j
    by_cases hf : i ∈ F
    · rw [eq,ite_eq_left hf,sum_singleton,budget,ite_eq_right (fun h => h.1 hf)]
      exact (self_charge f sub hi (diag i hi hf)).trans
        ((le_mul_of_one_le_left
          (sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn i t))
          (show 1 ≤ 2*P.p by linarith only [P.hp,P.hT])).trans (reserve P f hi))
    simp [budget,one,hf,eq]
  | @ask H K C Q c T bill many _ best bat sc _ ih =>
    have child (A : Finset V) (ha : A ∈ groups g K C) :
        Mixed.Policy g I univ F A (T A) ∧ bill A ≤ A.card ∧ ∀ i ∈ A ∩ I,
          (∑ t ∈ T A i, w t) ≤ budget P g w x H K I F i - ∑ t ∈ C, w t := by
      obtain ⟨sa,ca,_,dis,wh⟩ := (groups_iff cv).mp ha
      have si : A ∩ I ⊆ K ∩ I := inter_subset_inter sa Subset.rfl
      obtain ⟨valid,count,costA⟩ := ih A ha (f.restrict si) ca (P12.sub_ref c sub sa).1
        (fun i hi => diag i (si hi))
      exact ⟨valid,count,fun i hi => (costA i hi).trans
        (next_paid f sub diag many best bat sa ca dis wh hi)⟩
    have count : (∑ A ∈ groups g K C, bill A) + 1 ≤ K.card := by
      obtain ⟨t,ht⟩ := bat.nonempty
      have ss : K \ C ⊂ K := ⟨sdiff_subset,fun back => (mem_sdiff.mp (back (bat.sub ht))).2 ht⟩
      have small : (∑ A ∈ groups g K C, bill A) ≤ ∑ A ∈ groups g K C, A.card :=
        sum_le_sum fun A ha => (child A ha).2.1
      rw [groups_total cv] at small
      exact Nat.succ_le_of_lt (small.trans_lt (card_lt_card ss))
    have ok := Mixed.scan_sound (I := I) (F := F) (b := budget P g w x H K I F)
      (fun t => (f.pos t).le) cv (subset_univ _) sc (fun _ hi => paid f many bat hi)
      (fun A sa ca na dis wh => by
        obtain ⟨hp,_,hb⟩ := child A ((groups_iff cv).mpr ⟨sa,ca,na,dis,wh⟩)
        exact ⟨hp,hb⟩)
    exact ⟨ok.1,count,ok.2⟩

theorem positive_rounder (P : Param) (g : Geo V) (I F : Finset V) :
    Mixed.PositiveRounder g I F P.factor := by
  intro K w x cv f diag
  obtain ⟨Q,n,run⟩ := trace_total P F f cv Subset.rfl
  obtain ⟨valid,_,bill⟩ := trace_sound f cv Subset.rfl diag run
  refine ⟨Q,valid,fun i hi => (bill i hi).trans ((budget_le P F f hi).trans (sub_le_self _ ?_))⟩
  exact mul_nonneg P.bpos.le (scale_nn f ⟨i,(mem_inter.mp hi).1⟩)

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Trace
#print axioms TreeSearch.Parametric.trace_total
#print axioms TreeSearch.Parametric.trace_sound
#print axioms TreeSearch.Parametric.positive_rounder
