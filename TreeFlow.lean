import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical
namespace TreeFlow
variable {V E I : Type}
variable {A B S : Finset V} {P Q F G : V → Finset E}
    {a b : V → ℝ} {x : V → E → ℝ} {w : E → ℝ} {R : ℝ}

def cost (w x : E → ℝ) (U : Finset E) := ∑ e ∈ U, w e * x e

def load (A : Finset V) (a : V → ℝ) (P : V → Finset E) (e : E) :=
  ∑ i ∈ A, if e ∈ P i then a i else 0

def Flow (A : Finset V) (a : V → ℝ) (P : V → Finset E) (w : E → ℝ) : Prop :=
  (∀ i ∈ A, 0 ≤ a i) ∧ (∀ e, load A a P e ≤ w e)

theorem reduced (ha : Flow A a P w) (hb : B ⊆ A) (hp : ∀ i ∈ B, Q i ⊆ P i) :
    Flow B a Q w := by
  refine ⟨fun i hi => ha.1 _ (hb hi),fun e => le_trans ?_ (ha.2 e)⟩
  unfold load
  calc
    _ ≤ ∑ i ∈ B, if e ∈ P i then a i else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases h : e ∈ Q i
      · simp [h,hp i hi h]
      · simp only [ite_eq_right h]
        split <;> first | exact ha.1 _ (hb hi) | exact le_rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb
      (fun i hi _ => by split <;> first | exact ha.1 _ hi | exact le_rfl)

theorem pay (ha : Flow A a P w) {U : Finset E} {p : E → ℝ}
    (hs : ∀ i ∈ A, P i ⊆ U) (hn : ∀ e ∈ U, 0 ≤ p e) :
    (∑ i ∈ A, a i * ∑ e ∈ P i, p e) ≤ cost w p U := by
  have h : ∀ i ∈ A, a i * (∑ e ∈ P i, p e) =
      ∑ e ∈ U, (if e ∈ P i then a i else 0) * p e := by
    intro i hi
    have hf : U.filter (fun e => e ∈ P i) = P i := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hs i hi h,h⟩⟩
    rw [mul_sum]
    simp only [ite_mul,zero_mul]
    rw [← sum_filter,hf]
  rw [sum_congr rfl h,sum_comm]
  apply sum_le_sum
  intro e he
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (ha.2 e) (hn e he)

theorem total_ge_zero (ha : Flow A a P w) : 0 ≤ ∑ i ∈ A, a i :=
  sum_nonneg ha.1

/-- All sources in B are paid for out of the outside budget of each source in A. -/
theorem bill (ha : Flow A a P w) (hb : Flow B b Q w)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (hx : ∀ i ∈ A, ∀ e, 0 ≤ x i e)
    (hc : ∀ i ∈ A, cost w (x i) (F i) ≤ 2*R) :
    (∑ i ∈ A, ∑ j ∈ B, a i * b j * (∑ e ∈ Q j, x i e)) ≤
      (∑ i ∈ A, a i) * (2*R) := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  simp only [mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((pay hb (hs i hi) (fun e _ => hx i hi e)).trans (hc i hi)) (ha.1 i hi)

/-- Cut the witness path at the chosen anchor. One family can have its last
interface removed first by reduced. No pooling of both streams on that interface. -/
theorem opposite_bound (ha : Flow A a P w) (hb : Flow B b Q w)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (ht : ∀ j ∈ B, ∀ i ∈ A, P i ⊆ G j)
    (hx : ∀ i, ∀ e, 0 ≤ x i e)
    (hc : ∀ i ∈ A, cost w (x i) (F i) ≤ 2*R)
    (hd : ∀ j ∈ B, cost w (x j) (G j) ≤ 2*R)
    (hp : ∀ i ∈ A, ∀ j ∈ B, 1 ≤ (∑ e ∈ Q j, x i e) + ∑ e ∈ P i, x j e) :
    (∑ i ∈ A, a i) * (∑ j ∈ B, b j) ≤ 2*R * ((∑ i ∈ A, a i) + ∑ j ∈ B, b j) := by
  have h : ∀ i ∈ A, ∀ j ∈ B, a i * b j ≤
      a i * b j * (∑ e ∈ Q j, x i e) + b j * a i * (∑ e ∈ P i, x j e) := by
    intro i hi j hj
    have h := mul_le_mul_of_nonneg_left (hp i hi j hj)
      (mul_nonneg (ha.1 i hi) (hb.1 j hj))
    rw [mul_one,mul_add] at h
    simpa only [mul_comm (b j) (a i)] using h
  have htot := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at htot
  have ha₁ := bill ha hb hs (fun i _ => hx i) hc
  have hb₁ := bill hb ha ht (fun i _ => hx i) hd
  rw [sum_comm] at hb₁
  linarith

theorem not_opposite {f g : ℝ} (hr : 0 < R) (hf : 4*R < f) (hg : 4*R < g)
    (h : f*g ≤ 2*R*(f+g)) : False := by
  have h' := mul_pos (sub_pos.mpr hf) (sub_pos.mpr hg)
  nlinarith [mul_pos hr (sub_pos.mpr hf),mul_pos hr (sub_pos.mpr hg)]


variable {tag : V → I} {y : V → ℝ}

def other (S : Finset V) (tag : V → I) (i : V) :=
  S.filter (fun j => tag i ≠ tag j)

def share (x : V → E → ℝ) (P : V → Finset E) (y : V → ℝ) (i j : V) :=
  (∑ e ∈ P j, x i e) + y i / 2

theorem half_row {C s y : ℝ} (hr : 0 < R) (hbig : 8*R < s) (hc : 0 ≤ C)
    (h : C + 4*R*y ≤ 2*R) : C + s * (y / 2) ≤ s/4 := by
  have hh : y ≤ 1/2 := by
    by_contra! hg
    nlinarith [mul_pos hr (sub_pos.mpr hg)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbig.le) (sub_nonneg.mpr hh)]

theorem one_row (ha : Flow S a P w) (hr : 0 < R) (hbig : 8*R < ∑ i ∈ S, a i)
    (hw : ∀ e, 0 ≤ w e) (i : V)
    (hs : ∀ j ∈ other S tag i, P j ⊆ F i)
    (hx : ∀ e, 0 ≤ x i e) (hy : 0 ≤ y i)
    (hc : cost w (x i) (F i) + 4*R*y i ≤ 2*R) :
    (∑ j ∈ other S tag i, a j * share x P y i j) ≤ (∑ j ∈ S, a j) / 4 := by
  have sub : other S tag i ⊆ S := filter_subset _ _
  have hr' : Flow (other S tag i) a P w := reduced ha sub (fun _ _ => Subset.rfl)
  have H := pay hr' hs (fun e _ => hx e)
  have t : (∑ j ∈ other S tag i, a j) ≤ ∑ j ∈ S, a j :=
    sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => ha.1 _ hj)
  have hn : 0 ≤ cost w (x i) (F i) :=
    sum_nonneg (fun e _ => mul_nonneg (hw e) (hx e))
  simp only [share,mul_add,sum_add_distrib]
  rw [← sum_mul]
  exact (add_le_add H (mul_le_mul_of_nonneg_right t (by positivity))).trans
    (half_row hr hbig hn hc)

def pair (tag : V → I) (a : V → ℝ) (t : V → V → ℝ) (i j : V) :=
  if tag i ≠ tag j then a i * (a j * t i j) else 0

theorem pair_row (tag : V → I) (a : V → ℝ) (t : V → V → ℝ) (S : Finset V) (i : V) :
    (∑ j ∈ S, pair tag a t i j) = a i * ∑ j ∈ other S tag i, a j * t i j := by
  unfold pair other
  rw [← sum_filter,mul_sum]

theorem total_pairs {t : V → V → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    (hcap : ∀ i ∈ S, (∑ j ∈ S with tag i = tag j, a j) ≤ 4*R)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j → 1 ≤ t i j + t j i)
    (hrow : ∀ i ∈ S, (∑ j ∈ other S tag i, a j * t i j) ≤ (∑ j ∈ S, a j)/4) :
    (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) - 4*R) ≤
      2 * ((∑ i ∈ S, a i) * ((∑ i ∈ S, a i) / 4)) := by
  have hl : (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) - 4*R) ≤
      ∑ i ∈ S, ∑ j ∈ S, pair tag a (fun _ _ => 1) i j := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [pair_row]
    simp only [mul_one]
    apply mul_le_mul_of_nonneg_left _ (ha i hi)
    have h := sum_filter_add_sum_filter_not S (fun j => tag i = tag j) a
    unfold other
    change (∑ i ∈ S, a i) - 4*R ≤ ∑ j ∈ S with ¬tag i = tag j, a j
    linarith [hcap i hi]
  have hu : (∑ i ∈ S, ∑ j ∈ S, pair tag a t i j) ≤
      (∑ i ∈ S, a i) * ((∑ i ∈ S, a i) / 4) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [pair_row]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (ha i hi)
  have hm : ∀ i ∈ S, ∀ j ∈ S,
      pair tag a (fun _ _ => 1) i j ≤ pair tag a t i j + pair tag a t j i := by
    intro i hi j hj
    by_cases h : tag i = tag j
    · simp [pair,h]
    simp only [pair, ite_eq_left h, ite_eq_left (Ne.symm h)]
    have hp := mul_le_mul_of_nonneg_left (hpair i hi j hj h) (mul_nonneg (ha i hi) (ha j hj))
    nlinarith only [hp]
  have h := sum_le_sum (fun i hi => sum_le_sum (hm i hi))
  simp only [sum_add_distrib] at h
  have hu' := hu
  rw [sum_comm] at hu'
  linarith

theorem sink (ha : Flow S a P w) (hr : 0 < R) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ i ∈ S, ∀ j ∈ other S tag i, P j ⊆ F i)
    (hx : ∀ i ∈ S, ∀ e, 0 ≤ x i e) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ i ∈ S, cost w (x i) (F i) + 4*R*y i ≤ 2*R)
    (hcap : ∀ i ∈ S, (∑ j ∈ S with tag i = tag j, a j) ≤ 4*R)
    (hp : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j →
      1 ≤ share x P y i j + share x P y j i) :
    (∑ i ∈ S, a i) ≤ 8*R := by
  by_contra! h
  have t := total_pairs ha.1 hcap hp
    (fun i hi => one_row ha hr h hw i (hs i hi) (hx i hi) (hy i hi) (hc i hi))
  have p : 0 < ∑ i ∈ S, a i := by linarith
  nlinarith [mul_pos p (sub_pos.mpr h)]

/-- An anchor term is counted only once on the original path. -/
theorem from_min {i j : V}
    (hp : 1 ≤ (∑ e ∈ P j, min (x i e) (x j e)) +
      (∑ e ∈ P i, min (x i e) (x j e)) + min (y i) (y j)) :
    1 ≤ share x P y i j + share x P y j i := by
  have h₁ : (∑ e ∈ P j, min (x i e) (x j e)) ≤ ∑ e ∈ P j, x i e :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  have h₂ : (∑ e ∈ P i, min (x i e) (x j e)) ≤ ∑ e ∈ P i, x j e :=
    sum_le_sum (fun _ _ => min_le_right _ _)
  unfold share
  linarith [min_le_left (y i) (y j), min_le_right (y i) (y j)]

theorem sink_from_min (ha : Flow S a P w) (hr : 0 < R) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ i ∈ S, ∀ j ∈ other S tag i, P j ⊆ F i)
    (hx : ∀ i ∈ S, ∀ e, 0 ≤ x i e) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ i ∈ S, cost w (x i) (F i) + 4*R*y i ≤ 2*R)
    (hcap : ∀ i ∈ S, (∑ j ∈ S with tag i = tag j, a j) ≤ 4*R)
    (hp : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j →
      1 ≤ (∑ e ∈ P j, min (x i e) (x j e)) +
        (∑ e ∈ P i, min (x i e) (x j e)) + min (y i) (y j)) :
    (∑ i ∈ S, a i) ≤ 8*R :=
  sink ha hr hw hs hx hy hc hcap (fun i hi j hj h => from_min (hp i hi j hj h))

/-- The two sides can exclude the same edge endpoint from only one path family.
The theorem assumes the resulting two resource lists already cover the split path. -/
theorem no_two_arrows (ha : Flow A a P w) (hb : Flow B b Q w) (hr : 0 < R)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (ht : ∀ j ∈ B, ∀ i ∈ A, P i ⊆ G j)
    (hx : ∀ i, ∀ e, 0 ≤ x i e)
    (hc : ∀ i ∈ A, cost w (x i) (F i) ≤ 2*R)
    (hd : ∀ j ∈ B, cost w (x j) (G j) ≤ 2*R)
    (hp : ∀ i ∈ A, ∀ j ∈ B, 1 ≤
      (∑ e ∈ Q j, min (x i e) (x j e)) + ∑ e ∈ P i, min (x i e) (x j e))
    (hf : 4*R < ∑ i ∈ A, a i) (hg : 4*R < ∑ j ∈ B, b j) : False := by
  apply not_opposite hr hf hg
  apply opposite_bound ha hb hs ht hx hc hd
  intro i hi j hj
  exact (hp i hi j hj).trans (add_le_add
    (sum_le_sum (fun _ _ => min_le_left _ _))
    (sum_le_sum (fun _ _ => min_le_right _ _)))

/-- No capacity needs to be assigned to a forbidden anchor. -/
theorem anchor_charge {C z y : ℝ} (hy : 0 ≤ y)
    (hh : 4*R ≤ z ∨ y = 0) (h : C + z*y ≤ 2*R) : C + 4*R*y ≤ 2*R := by
  rcases hh with h'|h'
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h' hy)) h
  · simpa only [h',mul_zero] using h

/-- The prefix before a batch has its current scale and cost already paid. Empty batches are allowed. -/
inductive Prefix (M : ℝ) : ℝ → ℝ → Prop where
  | start {r : ℝ} (h : 0 < r) (hm : r ≤ M) : Prefix M r 0
  | grow {r r' p c : ℝ} (prev : Prefix M r p) (h : 2*r ≤ r') (hm : r' ≤ M)
      (hc : c ≤ 8*r) : Prefix M r' (p+c)

theorem Prefix.bound {M r p : ℝ} (h : Prefix M r p) :
    0 < r ∧ r ≤ M ∧ p < 8*r := by
  induction h with
  | start h hm => exact ⟨h,hm,by linarith⟩
  | grow _ h hm hc ih =>
    rcases ih with ⟨hp,_,hb⟩
    exact ⟨by linarith,hm,by linarith⟩

theorem drop {M N : ℝ} {q q' : V → ℝ}
    (hb : ∀ v ∈ A, q v ≤ M)
    (hl : ∀ v ∈ A, R ≤ q v - q' v)
    (hn : ∃ v ∈ A, N = q' v) :
    N ≤ M - R := by
  rcases hn with ⟨v,hv,rfl⟩
  linarith [hb v hv,hl v hv]

/-- A survivor t different from z was not disconnected, hence outside the cheap
source set. A forced target at the anchor must itself have paid the anchor price. -/
theorem terminal_scale {M b z : ℝ} (hr : 0 < R)
    (h : (4*R < z ∧ z ≤ M) ∨ (2*R ≤ b ∧ b ≤ M)) : 2*R ≤ M := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith

/-- The bound is on each target path. The admissibility of a batch is an input
to this arithmetic statement, not a formalization of the geometric construction. -/
inductive Run : ℝ → ℝ → Prop where
  | singleton {M t : ℝ} (hm : 0 ≤ M) (ht : t ≤ M) : Run M t
  | stopped {M r p c : ℝ} (h : Prefix M r p) (hc : c ≤ 8*r) : Run M (p+c)
  | confirm {M r p c t : ℝ} (h : Prefix M r p) (hc : c ≤ 8*r)
      (hr : 2*r ≤ M) (ht : t ≤ M) : Run M (p+c+t)
  | restart {M N r p c t : ℝ} (h : Prefix M r p) (hc : c ≤ 8*r)
      (hn : N ≤ M-r) (sub : Run N t) : Run M (p+c+t)

theorem Run.bound {M t : ℝ} (h : Run M t) : t ≤ 16*M := by
  induction h with
  | singleton hm ht => linarith
  | stopped h hc => rcases h.bound with ⟨_,hm,hp⟩; linarith
  | confirm h hc hr ht => rcases h.bound with ⟨_,hm,hp⟩; linarith
  | restart h hc hn _ ih => rcases h.bound with ⟨_,hm,hp⟩; linarith

/-- Recursive path family of a branch. A source at the head of a branch
uses just its own gate. If the head is not a source, add the gate in series
to the forest of its children. The labels outside each source set are ignored. -/
inductive Branch : Finset V → (V → Finset E) → Finset E → Prop where
  | empty (P : V → Finset E) (U : Finset E) : Branch ∅ P U
  | source {A : Finset V} {P : V → Finset E} {U : Finset E} {e : E} {s : V}
      (sm : s ∈ A) (ps : P s = {e})
      (he : ∀ i ∈ A, e ∈ P i) (sub : ∀ i ∈ A, P i ⊆ U) : Branch A P U
  | parallel {A B : Finset V} {P : V → Finset E} {U W : Finset E}
      (src : Disjoint A B) (sep : Disjoint U W)
      (left : Branch A P U) (right : Branch B P W) : Branch (A ∪ B) P (U ∪ W)
  | gate {A : Finset V} {P Q : V → Finset E} {U : Finset E} {e : E}
      (fresh : e ∉ U) (below : Branch A Q U)
      (ins : ∀ i ∈ A, P i = insert e (Q i)) : Branch A P (insert e U)

def Cuts (A : Finset V) (P : V → Finset E) (C : Finset E) : Prop :=
  ∀ i ∈ A, ∃ e ∈ P i, e ∈ C

def Dual (A : Finset V) (P : V → Finset E) (U : Finset E) (w : E → ℝ) : Prop :=
  (∀ i ∈ A, P i ⊆ U) ∧ ∃ a C, Flow A a P w ∧ C ⊆ U ∧ Cuts A P C ∧
    (∑ e ∈ C, w e) = ∑ i ∈ A, a i

variable {U W : Finset E} {e : E}

theorem lower_cut {C : Finset E} (ha : Flow A a P w) (hc : Cuts A P C) :
    (∑ i ∈ A, a i) ≤ ∑ e ∈ C, w e := by
  let p := fun e => if e ∈ C then (1:ℝ) else 0
  have hp : ∀ e, 0 ≤ p e := fun e => by unfold p; split <;> norm_num
  have h : ∀ i ∈ A, a i ≤ a i * ∑ e ∈ P i, p e := by
    intro i hi
    rcases hc i hi with ⟨e,he,hec⟩
    have ht : (1:ℝ) ≤ ∑ e ∈ P i, p e := by
      have hh := single_le_sum (f := p) (fun u _ => hp u) he
      simpa [p,hec] using hh
    simpa using mul_le_mul_of_nonneg_left ht (ha.1 _ hi)
  let T := A.biUnion P
  have hs : ∀ i ∈ A, P i ⊆ T ∪ C := by
    intro i hi u hu
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hu⟩)
  refine (sum_le_sum h).trans ((pay ha hs (fun u _ => hp u)).trans ?_)
  unfold cost p
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  have he : (T ∪ C).filter (fun e => e ∈ C) = C := by ext u; simp
  exact le_of_eq (by rw [he])

theorem source_dual {s : V} (hw : ∀ e, 0 < w e) (sm : s ∈ A) (ps : P s = {e})
    (he : ∀ i ∈ A, e ∈ P i) (sub : ∀ i ∈ A, P i ⊆ U) :
    Dual A P U w := by
  let f := fun i => if i = s then w e else 0
  have h : ∀ i ∈ A, 0 ≤ f i := by
    intro i _
    unfold f
    split <;> first | exact (hw _).le | exact le_rfl
  have hp : Flow A f P w := by
    refine ⟨h,fun t => ?_⟩
    unfold load
    rw [sum_eq_single_of_mem s sm]
    · by_cases ht : t=e
      · subst t
        simp [f,ps]
      · simpa [ps,ht] using (hw t).le
    · intro j _ hj
      simp [f,hj]
  refine ⟨sub,f,{e},hp,singleton_subset_iff.mpr (sub s sm (he s sm)),
    (fun i hi => ⟨e,he i hi,mem_singleton_self e⟩),?_⟩
  simp [f,sm]

theorem parallel_dual (src : Disjoint A B) (sep : Disjoint U W)
    (left : Dual A P U w) (right : Dual B P W w) :
    Dual (A ∪ B) P (U ∪ W) w := by
  rcases left with ⟨hs,a,C,ha,hc,ca,ea⟩
  rcases right with ⟨ht,b,D,hb,hd,cb,eb⟩
  let f := fun i => if i ∈ A then a i else b i
  have fa : ∀ i ∈ A, f i = a i := fun i hi => by simp [f,hi]
  have fb : ∀ i ∈ B, f i = b i := by
    intro i hi
    have h : i ∉ A := fun h => disjoint_left.mp src h hi
    simp [f,h]
  have hp : Flow (A ∪ B) f P w := by
    constructor
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [fa i h]; exact ha.1 i h
      · rw [fb i h]; exact hb.1 i h
    intro t
    unfold load
    rw [sum_union src]
    have hl : (∑ i ∈ A, if t ∈ P i then f i else 0) = load A a P t := by
      apply sum_congr rfl
      intro i hi
      rw [fa i hi]
    have hr : (∑ i ∈ B, if t ∈ P i then f i else 0) = load B b P t := by
      apply sum_congr rfl
      intro i hi
      rw [fb i hi]
    rw [hl,hr]
    by_cases h : t ∈ U
    · have h₀ : load B b P t = 0 := by
        apply sum_eq_zero
        intro i hi
        exact ite_eq_right (fun h' => disjoint_left.mp sep h (ht i hi h'))
      rw [h₀,add_zero]
      exact ha.2 t
    · have h₀ : load A a P t = 0 := by
        apply sum_eq_zero
        intro i hi
        exact ite_eq_right (fun h' => h (hs i hi h'))
      rw [h₀,zero_add]
      exact hb.2 t
  refine ⟨?_,f,C ∪ D,hp,union_subset_union hc hd,?_,?_⟩
  · intro i hi t h
    rcases mem_union.mp hi with h'|h'
    · exact mem_union_left _ (hs i h' h)
    · exact mem_union_right _ (ht i h' h)
  · intro i hi
    rcases mem_union.mp hi with h|h
    · rcases ca i h with ⟨t,ht,hh⟩; exact ⟨t,ht,mem_union_left _ hh⟩
    · rcases cb i h with ⟨t,ht,hh⟩; exact ⟨t,ht,mem_union_right _ hh⟩
  · rw [sum_union (Disjoint.mono hc hd sep),ea,eb,sum_union src,
        sum_congr rfl fa,sum_congr rfl fb]

theorem shrink_flow (ha : Flow A a P w) {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    Flow A (fun i => r * a i) P w := by
  refine ⟨(fun i hi => mul_nonneg h (ha.1 i hi)),fun t => le_trans ?_ (ha.2 t)⟩
  apply sum_le_sum
  intro i hi
  by_cases hx : t ∈ P i
  · simp only [ite_eq_left hx]
    simpa using mul_le_mul_of_nonneg_right h' (ha.1 i hi)
  · simp [hx]

theorem gate_flow (ha : Flow A a Q w) (ins : ∀ i ∈ A, P i = insert e (Q i))
    (hm : (∑ i ∈ A, a i) ≤ w e) : Flow A a P w := by
  refine ⟨ha.1,fun t => ?_⟩
  by_cases h : t=e
  · subst t
    refine le_trans ?_ hm
    apply sum_le_sum
    intro i hi
    simp [ins i hi]
  · refine le_trans ?_ (ha.2 t)
    apply sum_le_sum
    intro i hi
    simp [ins i hi,h]

theorem gate_dual (hw : ∀ e, 0 < w e) (below : Dual A Q U w)
    (ins : ∀ i ∈ A, P i = insert e (Q i)) :
    Dual A P (insert e U) w := by
  rcases below with ⟨sub,a,C,ha,hc,ca,ea⟩
  have sup : ∀ i ∈ A, P i ⊆ insert e U := by
    intro i hi
    rw [ins i hi]
    intro t ht
    rcases mem_insert.mp ht with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (sub i hi h))
  by_cases h : (∑ i ∈ A, a i) ≤ w e
  · refine ⟨sup,a,C,gate_flow ha ins h,hc.trans (subset_insert _ _),?_,ea⟩
    intro i hi
    rcases ca i hi with ⟨t,ht,hh⟩
    rw [ins i hi]
    exact ⟨t,mem_insert_of_mem ht,hh⟩
  · let s := ∑ i ∈ A, a i
    have hs : 0 < s := lt_trans (hw e) (lt_of_not_ge h)
    let r := w e / s
    have hr : 0 ≤ r := div_nonneg (hw e).le hs.le
    have ht : r ≤ 1 := (div_le_one hs).mpr (lt_of_not_ge h).le
    have eq : (∑ i ∈ A, r*a i) = w e := by
      rw [← mul_sum]
      exact div_mul_cancel₀ _ hs.ne'
    have f := gate_flow (shrink_flow ha hr ht) ins eq.le
    refine ⟨sup,_,{e},f,singleton_subset_iff.mpr (mem_insert_self _ _),?_,?_⟩
    · intro i hi
      rw [ins i hi]
      exact ⟨e,mem_insert_self _ _,mem_singleton_self _⟩
    · rw [eq,sum_singleton]

theorem Branch.dual (hw : ∀ e, 0 < w e) (h : Branch A P U) : Dual A P U w := by
  induction h with
  | empty P U =>
    refine ⟨by simp,(fun _ => 0),∅,⟨by simp,?_⟩,empty_subset _,by simp [Cuts],by simp⟩
    intro t
    simpa [load] using (hw t).le
  | source sm ps he sub => exact source_dual hw sm ps he sub
  | parallel src sep _ _ h₁ h₂ => exact parallel_dual src sep h₁ h₂
  | gate _ _ ins h₁ => exact gate_dual hw h₁ ins

theorem Branch.optimum (hw : ∀ e, 0 < w e) (h : Branch A P U) :
    ∃ a C, Flow A a P w ∧ C ⊆ U ∧ Cuts A P C ∧
      (∑ e ∈ C, w e) = (∑ i ∈ A, a i) ∧
      (∀ b, Flow A b P w → (∑ i ∈ A, b i) ≤ ∑ i ∈ A, a i) ∧
      (∀ D, Cuts A P D → (∑ e ∈ C, w e) ≤ ∑ e ∈ D, w e) := by
  rcases h.dual hw with ⟨_,a,C,ha,hc,ca,ea⟩
  refine ⟨a,C,ha,hc,ca,ea,?_,?_⟩
  · intro b hb
    exact (lower_cut hb ca).trans ea.le
  · intro D hd
    exact ea.le.trans (lower_cut ha hd)

/-- A tight global cut inherits each individual branch limit. Removing a
resource from this cut still separates every source of the other branches. -/
theorem tight_cut_small {C : Finset E} (ha : Flow S a P w)
    (hc : Cuts S P C) (heq : (∑ e ∈ C, w e) = ∑ i ∈ S, a i)
    (hcap : ∀ t, (∑ j ∈ S with tag j = t, a j) ≤ 4*R)
    (e : E) (he : e ∈ C) (t : I) (uniq : ∀ i ∈ S, e ∈ P i → tag i = t) :
    w e ≤ 4*R := by
  let B := S.filter (fun i => ¬tag i=t)
  have hb : Flow B a P w := reduced ha (filter_subset _ _) (fun _ _ => Subset.rfl)
  have hcut : Cuts B P (C.erase e) := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hi,ht⟩
    rcases hc i hi with ⟨u,hu,hm⟩
    have h : u ≠ e := fun h => ht (uniq i hi (h ▸ hu))
    exact ⟨u,hu,mem_erase.mpr ⟨h,hm⟩⟩
  have h := lower_cut hb hcut
  have h₁ := sum_erase_add _ w he
  have h₂ := sum_filter_add_sum_filter_not S (fun j => tag j = t) a
  unfold B at h
  linarith [hcap t]

theorem branch_batch (hb : Branch S P U) (hr : 0 < R) (hw : ∀ e, 0 < w e)
    (hs : ∀ i ∈ S, ∀ j ∈ other S tag i, P j ⊆ F i)
    (hx : ∀ i ∈ S, ∀ e, 0 ≤ x i e) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ i ∈ S, cost w (x i) (F i) + 4*R*y i ≤ 2*R)
    (hp : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j →
      1 ≤ share x P y i j + share x P y j i)
    (uniq : ∀ e ∈ U, ∃ t, ∀ i ∈ S, e ∈ P i → tag i = t)
    (noHeavy : ∀ (t : I) (b : V → ℝ), Flow (S.filter (fun i => tag i = t)) b P w →
      (∑ i ∈ S with tag i = t, b i) ≤ 4*R) :
    ∃ C, C ⊆ U ∧ Cuts S P C ∧ (∑ e ∈ C, w e) ≤ 8*R ∧
      ∀ e ∈ C, w e ≤ 4*R := by
  rcases hb.dual hw with ⟨_,a,C,ha,sub,ca,eq⟩
  have cap : ∀ t, (∑ j ∈ S with tag j = t, a j) ≤ 4*R :=
    fun t => noHeavy t a (reduced ha (filter_subset _ _) (fun _ _ => Subset.rfl))
  have cap' : ∀ i ∈ S, (∑ j ∈ S with tag i = tag j, a j) ≤ 4*R := by
    intro i _
    have h : S.filter (fun j => tag i = tag j) = S.filter (fun j => tag j = tag i) := by
      ext j
      simp only [mem_filter]
      exact and_congr Iff.rfl eq_comm
    rw [h]
    exact cap (tag i)
  have total := sink ha hr (fun e => (hw e).le) hs hx hy hc cap' hp
  refine ⟨C,sub,ca,eq.le.trans total,?_⟩
  intro e he
  rcases uniq e (sub he) with ⟨t,h⟩
  exact tight_cut_small ha ca eq cap e he t h

/-- A bridge path can be paid by two rows on the union of their outside resources. -/
theorem outside_union (hw : ∀ e, 0 ≤ w e) {p q : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hq : ∀ e, 0 ≤ q e) :
    cost w (fun e => min (p e) (q e)) (U ∪ W) ≤ cost w p U + cost w q W := by
  have f : ∀ r : E → ℝ, ∀ T : Finset E, T ⊆ U ∪ W →
      (∑ e ∈ U ∪ W, if e ∈ T then w e * r e else 0) = cost w r T := by
    intro r T h
    have h' : (U ∪ W).filter (fun e => e ∈ T) = T := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun hm => ⟨h hm,hm⟩⟩
    rw [← sum_filter,h']
    rfl
  rw [← f p U subset_union_left,← f q W subset_union_right,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rcases mem_union.mp he with h|h
  · rw [ite_eq_left h]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hw e))
    exact le_add_of_nonneg_right (by split <;> first | exact mul_nonneg (hw e) (hq e) | exact le_rfl)
  · rw [ite_eq_left h]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw e))
    exact le_add_of_nonneg_left (by split <;> first | exact mul_nonneg (hw e) (hp e) | exact le_rfl)

theorem connector {T : Type} {D : Finset T} {t : T → ℝ} {L : T → Finset E}
    {p q : E → ℝ} {c : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hc : cost w p U ≤ 2*R) (hd : cost w q W ≤ 2*R)
    (hr : 0 < R) (ht : Flow D t L w) (hs : 8*R ≤ ∑ k ∈ D, t k)
    (sub : ∀ k ∈ D, L k ⊆ U ∪ W)
    (hpath : ∀ k ∈ D, 1 ≤ c + ∑ e ∈ L k, min (p e) (q e)) : 1/2 ≤ c := by
  have hl : (∑ k ∈ D, t k) * (1-c) ≤ ∑ k ∈ D, t k * ∑ e ∈ L k, min (p e) (q e) := by
    rw [sum_mul]
    apply sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (ht.1 k hk)
    linarith [hpath k hk]
  have hu := (pay ht sub (fun e _ => le_min (hp e) (hq e))).trans
    (outside_union hw hp hq)
  by_contra! hg
  have ht' : 0 < ∑ k ∈ D, t k := by linarith
  nlinarith [mul_pos ht' (sub_pos.mpr hg)]

theorem cost_twice {p : E → ℝ} :
    cost w (fun e => 2*p e) U = 2 * cost w p U := by
  unfold cost
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

/-- Two large streams cannot have endpoints joined by a sufficiently large flow.
The connecting distribution is allowed to depend on both selected streams. -/
theorem no_two_anchors {T : Type} (ha : Flow A a P w) (hb : Flow B b Q w)
    (hr : 0 < R) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ i ∈ A, ∀ j ∈ B, Q j ⊆ F i) (ht : ∀ j ∈ B, ∀ i ∈ A, P i ⊆ G j)
    (hx : ∀ i, ∀ e, 0 ≤ x i e)
    (hc : ∀ i ∈ A, cost w (x i) (F i) ≤ 2*R)
    (hd : ∀ j ∈ B, cost w (x j) (G j) ≤ 2*R)
    (join : ∀ i ∈ A, ∀ j ∈ B, ∃ (D : Finset T) (t : T → ℝ) (L : T → Finset E),
        Flow D t L w ∧ 8*R ≤ (∑ k ∈ D, t k) ∧ (∀ k ∈ D, L k ⊆ F i ∪ G j) ∧
        ∀ k ∈ D, 1 ≤ ((∑ e ∈ Q j, x i e) + ∑ e ∈ P i, x j e)
          + ∑ e ∈ L k, min (x i e) (x j e))
    (hf : 8*R < ∑ i ∈ A, a i) (hg : 8*R < ∑ j ∈ B, b j) : False := by
  apply not_opposite (R := 2*R) (f := ∑ i ∈ A, a i) (g := ∑ j ∈ B, b j)
    (by linarith) (by linarith) (by linarith)
  apply opposite_bound (x := fun i e => 2 * x i e) ha hb hs ht
  · intro i e; linarith [hx i e]
  · intro i hi; rw [cost_twice]; linarith [hc i hi]
  · intro j hj; rw [cost_twice]; linarith [hd j hj]
  · intro i hi j hj
    rcases join i hi j hj with ⟨D,t,L,flow,vol,sub,hp⟩
    have h := connector hw (hx i) (hx j) (hc i hi) (hd j hj) hr flow vol sub hp
    rw [← mul_sum,← mul_sum]
    linarith

end TreeFlow

#print axioms TreeFlow.cost
#print axioms TreeFlow.load
#print axioms TreeFlow.Flow
#print axioms TreeFlow.reduced
#print axioms TreeFlow.pay
#print axioms TreeFlow.total_ge_zero
#print axioms TreeFlow.bill
#print axioms TreeFlow.opposite_bound
#print axioms TreeFlow.not_opposite
#print axioms TreeFlow.other
#print axioms TreeFlow.share
#print axioms TreeFlow.half_row
#print axioms TreeFlow.one_row
#print axioms TreeFlow.pair
#print axioms TreeFlow.pair_row
#print axioms TreeFlow.total_pairs
#print axioms TreeFlow.sink
#print axioms TreeFlow.from_min
#print axioms TreeFlow.sink_from_min
#print axioms TreeFlow.no_two_arrows
#print axioms TreeFlow.anchor_charge
#print axioms TreeFlow.Prefix
#print axioms TreeFlow.Prefix.bound
#print axioms TreeFlow.drop
#print axioms TreeFlow.terminal_scale
#print axioms TreeFlow.Run
#print axioms TreeFlow.Run.bound
#print axioms TreeFlow.Branch
#print axioms TreeFlow.Cuts
#print axioms TreeFlow.Dual
#print axioms TreeFlow.lower_cut
#print axioms TreeFlow.source_dual
#print axioms TreeFlow.parallel_dual
#print axioms TreeFlow.shrink_flow
#print axioms TreeFlow.gate_flow
#print axioms TreeFlow.gate_dual
#print axioms TreeFlow.Branch.dual
#print axioms TreeFlow.Branch.optimum
#print axioms TreeFlow.tight_cut_small
#print axioms TreeFlow.branch_batch
#print axioms TreeFlow.outside_union
#print axioms TreeFlow.connector
#print axioms TreeFlow.cost_twice
#print axioms TreeFlow.no_two_anchors
