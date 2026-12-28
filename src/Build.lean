import Extra
import Sink
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}

/-- The reference row is charged against the same H until a restart. -/
structure Credit (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K : Finset V) (R : ℝ) (c : V) : Prop where
  active : Conv g K
  small : K ⊆ H
  anchor : c ∈ K
  pos : 0 < R
  witness : R ≤ w c
  fund : ∀ i ∈ K, R ≤ cost w (x i) H
  avoid : ∀ A : Finset V, A ⊆ K → Conv g A → c ∉ A →
    ∀ i ∈ A, cost w (x i) A + R ≤ cost w (x i) H

theorem low_excluded (f : Feasible g w x H) (sub : K ⊆ H) (hi : i ∈ K) (ne : i ≠ z)
    (dry : i ∉ low g w x H K R z) (hA : A ⊆ side g K z i) :
    cost w (x i) A + 2*R ≤ cost w (x i) H := by
  have hb : 2*R ≤ cost w (x i) (H \ side g K z i) :=
    le_of_not_gt fun h => dry (mem_filter.mpr ⟨hi,ne,h⟩)
  apply (add_le_add (f.mono i hA) hb).trans
  unfold cost
  rw [add_comm, sum_sdiff (side_sub g K z i |>.trans sub)]

theorem start_credit (f : Feasible g w x H) (hc : Conv g H) (ne : H.Nonempty)
    (hr : 0 < R) (hl : ∀ t ∈ H, 4*R < w t) :
    ∃ z, Credit g w x H H (2*R) z := by
  obtain ⟨c,h⟩ := ne
  obtain ⟨z,C,a⟩ := get_gate f hr hc Subset.rfl h (hl _ h)
  have h0 (t : V) (ht : t ∈ H) : 2*R ≤ w t := by linarith [hl t ht]
  refine ⟨z,hc,Subset.rfl,a.center,by linarith,h0 z a.center,
    fun i hi => (h0 i hi).trans (f.billSelf hi),?_⟩
  intro A sub conv miss i hi
  have dry : i ∉ low g w x H H R z := by
    intro hlow
    obtain ⟨t,ht,_⟩ := a.hits i hlow
    exact (hl _ (a.cheap t ht).1).not_ge (a.cheap t ht).2
  have hne : i ≠ z := fun e => miss (e ▸ hi)
  exact low_excluded f Subset.rfl (sub hi) hne dry (side_contains conv sub miss hi)

theorem Gate.upgrade (f : Feasible g w x H) (r : Credit g w x H K R c)
    (a : Gate g w x H K R c z C)
    (sub : A ⊆ K) (conv : Conv g A) (dis : Disjoint A C)
    (whole : Whole g K C A) (hc : c ∈ A) :
    Credit g w x H A (2*R) z := by
  have hz : z ∈ A := whole c hc z a.center
    (disjoint_left.mpr fun t ht ht' => (a.high t ht).not_ge (a.cheap t ht').2)
  have hw : 2*R ≤ w z := by linarith [a.high z (endMem g _ _),r.pos]
  have dry (i : V) (hi : i ∈ A) : i ∉ low g w x H K R z := by
    intro hlow
    obtain ⟨t,ht,hp⟩ := a.hits i hlow
    exact disjoint_left.mp dis (conv hi hz (mem_erase.mp hp).2) ht
  refine ⟨conv,sub.trans r.small,hz,by linarith [r.pos],hw,?_,?_⟩
  · intro i hi
    by_cases e : i = z
    · subst i
      exact hw.trans (f.billSelf (r.small a.center))
    have h1 := low_excluded f r.small (sub hi) e (dry i hi) (empty_subset _)
    simpa [cost] using h1
  · intro B subB cv miss i hi
    have hne : i ≠ z := fun e => miss (e ▸ hi)
    exact low_excluded f r.small (sub (subB hi)) hne (dry i (subB hi))
      (side_contains cv (subB.trans sub) miss hi)

def account (w : V → ℝ) (x : V → V → ℝ) (H : Finset V) (R : ℝ) (i : V) :=
  16 * cost w (x i) H - 8*R

def Restart (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H : Finset V) : Prop :=
  ∀ A : Finset V, A ⊂ H → Conv g A → Can g w A (fun i => 16 * cost w (x i) A)

theorem restart_bill (r : Credit g w x H K R c) (ih : Restart g w x H)
    (sub : A ⊆ K) (cv : Conv g A) (miss : c ∉ A) {p : ℝ} (hp : p ≤ 8*R) :
    Can g w A (fun i => account w x H R i - p) := by
  have ss : A ⊂ H := ⟨sub.trans r.small,fun e => miss (e (r.small r.anchor))⟩
  refine can_weaken (ih A ss cv) ?_
  intro i hi
  unfold account
  linarith [r.avoid A sub cv miss i hi]

theorem spend (f : Feasible g w x H) (ih : Restart g w x H) (n : ℕ)
    (r : Credit g w x H K R c) (fuel : ∀ t ∈ K, w t < 2^n * R) :
    Can g w K (account w x H R) := by
  induction n generalizing K R c with
  | zero =>
    have h := fuel c r.anchor
    rw [pow_zero, one_mul] at h
    exact (r.witness.not_gt h).elim
  | succ n ind =>
    by_cases cheap : w c ≤ 4*R
    · refine can_ask f.pos r.anchor ?_ ?_
      · unfold account
        linarith [r.fund c r.anchor,r.pos]
      · intro v _ _
        exact restart_bill r ih (side_sub g K c v) (side_conv r.active) (side_miss _ _ _ _)
          (by linarith [r.pos])
    obtain ⟨z,C,a⟩ := get_gate f r.pos r.active r.small r.anchor (lt_of_not_ge cheap)
    refine component_batch (C := C) f.pos r.active ?_ ?_
    · intro i hi
      unfold account
      linarith [r.fund i hi,a.pay]
    intro A sub cv _ dis whole
    by_cases hc : c ∈ A
    · have h' := a.upgrade f r sub cv dis whole hc
      have fuel' (t : V) (ht : t ∈ A) : w t < 2^n * (2*R) := by
        rw [← mul_assoc, ← pow_succ]
        exact fuel t (sub ht)
      refine can_weaken (ind h' fuel') ?_
      intro i _
      unfold account
      linarith [a.pay]
    · exact restart_bill r ih sub cv hc a.pay

theorem rounding (f : Feasible g w x H) (hc : Conv g H) :
    Can g w H (fun i => 16 * cost w (x i) H) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with e|ne
    · subst H
      exact can_empty _ _ _
    obtain ⟨u,_,hmin⟩ := exists_min_image H w ne
    obtain ⟨v,_,hmax⟩ := exists_max_image H w ne
    let r := w u / 8
    have hr : 0 < r := div_pos (f.pos u) (by norm_num)
    obtain ⟨c,h⟩ := start_credit f hc ne hr (fun t ht => by
      unfold r
      linarith [f.pos u,hmin t ht])
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w v / (2*r)) (by norm_num : (1:ℝ) < 2)
    have fuel : ∀ t ∈ H, w t < 2^n * (2*r) :=
      fun t ht => (hmax t ht).trans_lt ((div_lt_iff₀ (by linarith : 0 < 2*r)).mp hn)
    have restart : Restart g w x H :=
      fun A ss cv => ih A ss (f.restrict ss.1) cv
    exact can_weaken (spend f restart n h fuel)
      (fun _ _ => sub_le_self _ (by linarith [h.pos]))

end TreeSearch

#print axioms TreeSearch.Credit
#print axioms TreeSearch.low_excluded
#print axioms TreeSearch.start_credit
#print axioms TreeSearch.Gate.upgrade
#print axioms TreeSearch.account
#print axioms TreeSearch.Restart
#print axioms TreeSearch.restart_bill
#print axioms TreeSearch.spend
#print axioms TreeSearch.rounding
