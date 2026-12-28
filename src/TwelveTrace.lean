import TwelveBatch
import FreeLP
import PfxHit

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {force : Bool} {Q : V → Finset V} {n : ℕ}

/-- A single recursive strategy with all surviving components stored once.
The last index counts calls on the whole tree, including singleton leaves. -/
inductive Trace (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (force : Bool) :
    Finset V → Finset V → (V → Finset V) → ℕ → Prop where
  | last {H : Finset V} {i : V} {Q : V → Finset V}
      (eq : Q i = if force then {i} else ∅) : Trace g w x force H {i} Q 1
  | ask {H K C : Finset V} {Q : V → Finset V} {c : V}
      (T : Finset V → V → Finset V) (bill : Finset V → ℕ)
      (many : 1 < K.card) (hc : c ∈ K) (best : score g w x H K c = scale g w x H K)
      (bat : Batch g w x H K (scale g w x H K) c C)
      (sc : Scan g T K C Q)
      (next : ∀ A ∈ groups g K C, Trace g w x force (maxRunRef H c A) A (T A) (bill A)) :
      Trace g w x force H K Q ((∑ A ∈ groups g K C, bill A)+1)

theorem sub_ref (c : V) (sub : K ⊆ H) (sa : A ⊆ K) :
    A ⊆ maxRunRef H c A ∧ maxRunRef H c A ⊆ H := by
  unfold maxRunRef
  split
  · exact ⟨sa.trans sub,Subset.rfl⟩
  exact ⟨Subset.rfl,sa.trans sub⟩

theorem trace_total (force : Bool) (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (ne : K.Nonempty) : ∃ Q n, Trace g w x force H K Q n := by
  induction K using Finset.strongInductionOn generalizing H with
  | _ K ih =>
    by_cases one : K.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact ⟨fun _ => if force then {i} else ∅,1,.last rfl⟩
    have many : 1 < K.card := by
      have h := card_pos.mpr ne
      omega
    obtain ⟨c,hc,best⟩ := winner (g := g) (w := w) (x := x) (H := H) ne
    obtain ⟨C,bat⟩ := batch f cv sub many hc rfl
    obtain ⟨t,ht⟩ := bat.nonempty
    have rep (A : Finset V) : ∃ Q n, A ∈ groups g K C →
        Trace g w x force (maxRunRef H c A) A Q n := by
      by_cases h : A ∈ groups g K C
      · obtain ⟨sa,ca,na,dis,_⟩ := (groups_iff cv).mp h
        have ss : A ⊂ K := ⟨sa,fun back => disjoint_left.mp dis (back (bat.sub ht)) ht⟩
        obtain ⟨asub,sref⟩ := sub_ref c sub sa
        obtain ⟨Q,n,run⟩ := ih A ss (f.restrict sref) ca asub na
        exact ⟨Q,n,fun _ => run⟩
      exact ⟨fun _ => ∅,0,fun ha => (h ha).elim⟩
    let T := fun A => (rep A).choose
    let bill := fun A => (rep A).choose_spec.choose
    obtain ⟨Q,sc⟩ := scan_total g T K C
    exact ⟨Q,_,.ask T bill many hc best bat sc (fun A => (rep A).choose_spec.choose_spec)⟩

def budget (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (force : Bool) (i : V) :=
  if force = false ∧ K.card = 1 then (0:ℝ)
  else 35/3 * cost w (x i) H - 5 * scale g w x H K

def Policy (force : Bool) (g : Geo V) (A : Finset V) (Q : V → Finset V) : Prop :=
  if force then Search g A Q else SearchId g A Q

theorem budget_le (force : Bool) (f : Rows g w x H) (hi : i ∈ K) :
    budget g w x H K force i ≤ 35/3 * cost w (x i) H - 5*scale g w x H K := by
  have nn := scale_nn (K := K) f ⟨i,hi⟩
  unfold budget
  split
  · linarith only [nn,scale_fund f hi]
  exact le_rfl

theorem budget_many (force : Bool) (many : 1 < K.card) (i : V) :
    budget g w x H K force i = 35/3 * cost w (x i) H - 5*scale g w x H K := by
  rw [budget,ite_eq_right (fun h => many.ne h.2.symm)]

theorem paid (f : Rows g w x H) (many : 1 < K.card)
    (bat : Batch g w x H K (scale g w x H K) c C) (hi : i ∈ K) :
    (∑ t ∈ C, w t) ≤ budget g w x H K force i := by
  rw [budget_many force many]
  linarith only [bat.bound,scale_fund f hi]

theorem next_paid (f : Rows g w x H) (sub : K ⊆ H)
    (diag : force = true → ∀ i ∈ H, x i i = 1)
    (many : 1 < K.card) (best : score g w x H K c = scale g w x H K)
    (bat : Batch g w x H K (scale g w x H K) c C)
    (sa : A ⊆ K) (ca : Conv g A) (dis : Disjoint A C) (wh : Whole g K C A)
    (hi : i ∈ A) :
    budget g w x (maxRunRef H c A) A force i ≤
      budget g w x H K force i - ∑ t ∈ C, w t := by
  unfold maxRunRef
  split
  · next hc =>
    rcases bat.advance A sa ca dis wh hc with ⟨one,z,hz,lt⟩ | step
    · have no : force = false := by
        cases force
        · rfl
        have F : Feasible g w x H := ⟨f.pos,f.nn,diag rfl,f.sep⟩
        exact (lt.not_ge (F.billSelf (sub (sa hz)))).elim
      rw [budget,ite_eq_left ⟨no,one⟩]
      exact sub_nonneg.mpr (paid f many bat (sa hi))
    · rw [budget_many force many]
      linarith only [budget_le force f hi,step]
  · next miss =>
    have fa := f.restrict (sa.trans sub)
    have low := score_avoid f best.ge sub sa ca miss hi
    rw [budget_many force many]
    linarith only [budget_le force fa hi,scale_nn fa (show A.Nonempty from ⟨i,hi⟩),bat.bound,low]

theorem trace_sound (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (diag : force = true → ∀ i ∈ H, x i i = 1)
    (run : Trace g w x force H K Q n) :
    Policy force g K Q ∧ n ≤ K.card ∧
    ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ budget g w x H K force i := by
  induction run with
  | @last H i Q eq =>
    cases force
    · refine ⟨SearchId.stop Q (by simp) (fun j hj => ?_),by simp,?_⟩
      · obtain rfl := mem_singleton.mp hj
        simpa using eq
      · intro j hj
        obtain rfl := mem_singleton.mp hj
        simp [budget,eq]
    · refine ⟨Search.ask i (mem_singleton_self _) eq (fun _ _ => ∅) ?_ ?_,by simp,?_⟩
      · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
      · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
      intro j hj
      have he : j = i := mem_singleton.mp hj
      subst j
      have F : Feasible g w x H := ⟨f.pos,f.nn,diag rfl,f.sep⟩
      simp only [budget,eq, Bool.true_eq_false, false_and, ite_false,ite_true,sum_singleton]
      linarith only [F.billSelf (sub hj),scale_fund f hj,f.pos i]
  | @ask H K C Q c T bill many _ best bat sc _ ih =>
    have child (A : Finset V) (ha : A ∈ groups g K C) :
        Policy force g A (T A) ∧ bill A ≤ A.card ∧ ∀ i ∈ A,
          (∑ t ∈ T A i, w t) ≤ budget g w x H K force i - ∑ t ∈ C, w t := by
      obtain ⟨sa,ca,_,dis,wh⟩ := (groups_iff cv).mp ha
      obtain ⟨asub,sref⟩ := sub_ref c sub sa
      obtain ⟨valid,count,costA⟩ := ih A ha (f.restrict sref) ca asub
        (fun h i hi => diag h i (sref hi))
      exact ⟨valid,count,fun i hi => (costA i hi).trans
        (next_paid f sub diag many best bat sa ca dis wh hi)⟩
    have count : (∑ A ∈ groups g K C, bill A) + 1 ≤ K.card := by
      obtain ⟨t,ht⟩ := bat.nonempty
      have ss : K \ C ⊂ K := ⟨sdiff_subset,fun back => (mem_sdiff.mp (back (bat.sub ht))).2 ht⟩
      have small : (∑ A ∈ groups g K C, bill A) ≤ ∑ A ∈ groups g K C, A.card :=
        sum_le_sum fun A ha => (child A ha).2.1
      rw [groups_total cv] at small
      exact Nat.succ_le_of_lt (small.trans_lt (card_lt_card ss))
    have ok : Policy force g K Q ∧
        ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ budget g w x H K force i := by
      have nxt (A) (sa : A ⊆ K) (ca : Conv g A) (na : A.Nonempty)
          (dis : Disjoint A C) (wh : Whole g K C A) := child A
            ((groups_iff cv).mpr ⟨sa,ca,na,dis,wh⟩)
      cases force
      · refine scan_sound_id (fun t => (f.pos t).le) cv sc
          (fun i hi => paid f many bat hi) ?_
        intro A sa ca na dis wh
        exact ⟨(nxt A sa ca na dis wh).1,(nxt A sa ca na dis wh).2.2⟩
      · refine scan_sound f.pos cv sc (fun i hi => paid f many bat hi) ?_
        intro A sa ca na dis wh
        exact ⟨(nxt A sa ca na dis wh).1,(nxt A sa ca na dis wh).2.2⟩
    exact ⟨ok.1,count,ok.2⟩

theorem rounded (force : Bool) (f : Rows g w x H) (cv : Conv g H) (ne : H.Nonempty)
    (diag : force = true → ∀ i ∈ H, x i i = 1) :
    ∃ Q n, Trace g w x force H H Q n ∧ n ≤ H.card ∧ Policy force g H Q ∧
      ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ 35/3 * cost w (x i) H := by
  obtain ⟨Q,n,run⟩ := trace_total force f cv Subset.rfl ne
  obtain ⟨valid,num,cap⟩ := trace_sound f cv Subset.rfl diag run
  refine ⟨Q,n,run,num,valid,fun i hi => ?_⟩
  linarith only [cap i hi, budget_le force f hi,scale_nn f ne]

theorem mandatory (g : Geo V) : HitRounder g := by
  intro w x H f cv ne
  have rows : Rows g w x H := ⟨f.pos,f.nn,f.sep⟩
  obtain ⟨Q,_,_,_,valid,pay⟩ := rounded true rows cv ne (fun _ => f.diag)
  exact ⟨Q,valid,pay⟩

theorem optional (g : Geo V) : FreeRounder g := by
  intro w x H hw cv many nn _ sep
  have rows : Rows g w x H := ⟨hw,nn,sep⟩
  obtain ⟨Q,_,_,_,valid,pay⟩ := rounded false rows cv (card_pos.mp (by omega)) (by simp)
  exact ⟨Q,valid,pay⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.Trace
#print axioms TreeSearch.P12.sub_ref
#print axioms TreeSearch.P12.trace_total
#print axioms TreeSearch.P12.budget
#print axioms TreeSearch.P12.Policy
#print axioms TreeSearch.P12.budget_le
#print axioms TreeSearch.P12.budget_many
#print axioms TreeSearch.P12.paid
#print axioms TreeSearch.P12.next_paid
#print axioms TreeSearch.P12.trace_sound
#print axioms TreeSearch.P12.rounded
#print axioms TreeSearch.P12.mandatory
#print axioms TreeSearch.P12.optional
