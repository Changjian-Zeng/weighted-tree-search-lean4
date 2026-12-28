import ScoreWork

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A C : Finset V} {z c : V} {R : ℝ} {Q : V → Finset V} {b : ℕ}

/-- The parent anchor determines which reference set the child keeps.
    The child chooses its own anchor on that reference set. -/
def maxRunRef (H : Finset V) (c : V) (A : Finset V) : Finset V :=
  if c ∈ A then H else A

/-- Recomputing the maximum scale preserves the payment for the parent batch.
    On a retained component, the upgraded anchor witnesses a doubled scale.
    On a restart, positivity of the new scale suffices. -/
theorem maxRun_step (f : Feasible g w x H) (r : Credit g w x H K R c)
    (a : Act g w x H K R c z C) (sub : A ⊆ K) (cv : Conv g A) (ne : A.Nonempty)
    (dis : Disjoint A C) (whole : Whole g K C A) :
    Feasible g w x (maxRunRef H c A) ∧ A ⊆ maxRunRef H c A ∧
    ∀ i ∈ A, account w x (maxRunRef H c A) (maxScale g w x (maxRunRef H c A) A) i ≤
      account w x H R i - ∑ t ∈ C, w t := by
  obtain ⟨ready,pay⟩ := next_valid f r a sub cv ne dis whole
  by_cases hc : c ∈ A
  · simp only [dest,ite_eq_left hc,Ready,Limit] at ready pay
    simp only [maxRunRef,ite_eq_left hc]
    refine ⟨f,ready.2.small,?_⟩
    intro i hi
    refine le_trans ?_ (pay i hi)
    unfold account
    linarith only [ready.2.le_maxScale f]
  · simp only [dest,ite_eq_right hc,Ready,Limit] at ready pay
    simp only [maxRunRef,ite_eq_right hc]
    obtain ⟨_,rA⟩ := maxScale_credit ready.1 cv Subset.rfl ne
    refine ⟨ready.1,Subset.rfl,?_⟩
    intro i hi
    refine le_trans ?_ (pay i hi)
    unfold account
    linarith only [rA.pos]

/-- A combined rounding call. The last index counts the whole recursion tree,
    with one child per distinct surviving component and one call per singleton. -/
inductive MaxRun (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) :
    Finset V → Finset V → (V → Finset V) → ℕ → Prop where
  | hit {H : Finset V} {i : V} {Q : V → Finset V}
      (eq : Q i = {i}) : MaxRun g w x H {i} Q 1
  | query {H K C : Finset V} {Q : V → Finset V} {c z : V}
      (T : Finset V → V → Finset V) (bill : Finset V → ℕ)
      (many : 1 < K.card)
      (winner : scoreFold g w x H K =
        some (c,⟨maxScale g w x H K,scoreVisits g H K,scoreComparisons K⟩))
      (r : Credit g w x H K (maxScale g w x H K) c)
      (a : Act g w x H K (maxScale g w x H K) c z C)
      (sc : Scan g T K C Q)
      (next : ∀ A ∈ groups g K C, MaxRun g w x (maxRunRef H c A) A (T A) (bill A)) :
      MaxRun g w x H K Q ((∑ A ∈ groups g K C, bill A)+1)

theorem maxRun_total (f : Feasible g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (ne : K.Nonempty) : ∃ Q b, MaxRun g w x H K Q b := by
  induction K using Finset.strongInductionOn generalizing H with
  | _ K ih =>
    by_cases one : K.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact ⟨fun _ => {i},1,.hit rfl⟩
    have many : 1 < K.card := by
      have h := card_pos.mpr ne
      omega
    obtain ⟨c,r,winner⟩ := scoreFold_credit f cv sub ne
    obtain ⟨z,C,a⟩ := act_exists f r
    obtain ⟨t,ht,hC⟩ := maxScale_progress f r a
    have rep (A : Finset V) : ∃ Q b, A ∈ groups g K C →
        MaxRun g w x (maxRunRef H c A) A Q b := by
      by_cases h : A ∈ groups g K C
      · obtain ⟨sa,ca,na,dis,wh⟩ := (groups_iff cv).mp h
        have ss : A ⊂ K := ⟨sa,fun back => disjoint_left.mp dis (back ht) hC⟩
        obtain ⟨fa,subA,_⟩ := maxRun_step f r a sa ca na dis wh
        obtain ⟨Q,b,run⟩ := ih A ss fa ca subA na
        exact ⟨Q,b,fun _ => run⟩
      · exact ⟨fun _ => ∅,0,fun ha => (h ha).elim⟩
    let T := fun A => (rep A).choose
    let bill := fun A => (rep A).choose_spec.choose
    obtain ⟨Q,sc⟩ := scan_total g T K C
    exact ⟨Q,_,.query T bill many winner r a sc (fun A => (rep A).choose_spec.choose_spec)⟩

theorem maxRun_sound (f : Feasible g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (run : MaxRun g w x H K Q b) :
    Search g K Q ∧ b ≤ K.card ∧
    ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ account w x H (maxScale g w x H K) i := by
  induction run with
  | @hit H i Q eq =>
    refine ⟨Search.ask i (mem_singleton_self _) eq (fun _ _ => ∅) ?_ ?_,by simp,?_⟩
    · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
    · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
    · intro v hv
      have he : v = i := mem_singleton.mp hv
      subst v
      obtain ⟨_,r⟩ := maxScale_credit f cv sub ⟨_,hv⟩
      rw [eq,sum_singleton]
      unfold account
      linarith only [f.billSelf (sub hv),r.fund i hv,f.pos i]
  | @query H K C Q c z T bill _ _ r a sc _ ih =>
    have child (A : Finset V) (ha : A ∈ groups g K C) :
        Search g A (T A) ∧ bill A ≤ A.card ∧ ∀ i ∈ A,
          (∑ t ∈ T A i, w t) ≤ account w x H (maxScale g w x H K) i - ∑ t ∈ C, w t := by
      obtain ⟨sa,ca,na,dis,wh⟩ := (groups_iff cv).mp ha
      obtain ⟨fa,subA,pay⟩ := maxRun_step f r a sa ca na dis wh
      obtain ⟨search,count,costA⟩ := ih A ha fa ca subA
      exact ⟨search,count,fun i hi => (costA i hi).trans (pay i hi)⟩
    have count : (∑ A ∈ groups g K C, bill A) + 1 ≤ K.card := by
      obtain ⟨t,ht,hC⟩ := maxScale_progress f r a
      have ss : K \ C ⊂ K := ⟨sdiff_subset,fun back => (mem_sdiff.mp (back ht)).2 hC⟩
      have small : (∑ A ∈ groups g K C, bill A) ≤ ∑ A ∈ groups g K C, A.card :=
        sum_le_sum fun A ha => (child A ha).2.1
      rw [groups_total cv] at small
      exact Nat.succ_le_of_lt (small.trans_lt (card_lt_card ss))
    have ok : Search g K Q ∧
        ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ account w x H (maxScale g w x H K) i := by
      refine scan_sound f.pos cv sc ?_ ?_
      · intro i hi
        unfold account
        linarith only [r.fund i hi,a.priceCap r]
      · intro A sa ca na dis wh
        obtain ⟨search,_,costA⟩ := child A ((groups_iff cv).mpr ⟨sa,ca,na,dis,wh⟩)
        exact ⟨search,costA⟩
    exact ⟨ok.1,count,ok.2⟩

end TreeSearch

#print axioms TreeSearch.maxRunRef
#print axioms TreeSearch.maxRun_step
#print axioms TreeSearch.MaxRun
#print axioms TreeSearch.maxRun_total
#print axioms TreeSearch.maxRun_sound
