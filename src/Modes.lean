import Build

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}

inductive Stage (V : Type) where
  | enter
  | work (H : Finset V) (R : ℝ) (c : V)

def dest (H : Finset V) (R : ℝ) (c z : V) (A : Finset V) : Stage V :=
  if c ∈ A then .work H (2*R) z else .enter

def Limit (w : V → ℝ) (x : V → V → ℝ) (K : Finset V) : Stage V → V → ℝ
  | .enter => fun i => 16 * cost w (x i) K
  | .work H R _ => account w x H R

def Ready (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (K : Finset V) : Stage V → Prop
  | .enter => Feasible g w x K ∧ Conv g K ∧ K.Nonempty
  | .work H R c => Feasible g w x H ∧ Credit g w x H K R c

def Act (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (R : ℝ) (c z : V) (C : Finset V) : Prop :=
  (w c ≤ 4*R ∧ z = c ∧ C = {c}) ∨ Gate g w x H K R c z C

def Launch (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (K : Finset V)
    (R : ℝ) (c : V) : Prop :=
  (∃ u ∈ K, w u = 4*R) ∧ (∀ t ∈ K, 4*R ≤ w t) ∧
    c ∈ K ∧ ∀ i ∈ K, i ≠ c → R ≤ cost w (x i) (K \ side g K c i)

theorem launch_exists (f : Feasible g w x K) (cv : Conv g K) (hne : K.Nonempty) :
    ∃ R c, Launch g w x K R c := by
  obtain ⟨u,hu,mn⟩ := exists_min_image K w hne
  have hr : 0 < w u/8 := by linarith [f.pos u]
  obtain ⟨c,r⟩ := start_credit f cv hne hr (fun t ht => by linarith [mn t ht])
  refine ⟨2*(w u/8),c,⟨u,hu,by ring⟩,fun t ht => by linarith [mn t ht],r.anchor,?_⟩
  intro i hi ne
  have a := r.avoid _ (side_sub g K c i) (side_conv cv) (side_miss _ _ _ _)
    i (side_mem hi ne)
  have b : cost w (x i) (K \ side g K c i) + cost w (x i) (side g K c i) =
      cost w (x i) K := sum_sdiff (side_sub g K c i)
  linarith

theorem launch_credit (f : Feasible g w x K) (cv : Conv g K)
    (l : Launch g w x K R c) : Credit g w x K K R c := by
  obtain ⟨⟨u,_,hu⟩,mn,hc,h⟩ := l
  have hr : 0 < R := by linarith [f.pos u]
  have m (i : V) (hi : i ∈ K) : R ≤ w i := by linarith [mn i hi]
  refine ⟨cv,Subset.rfl,hc,hr,m c hc,fun i hi => (m i hi).trans (f.billSelf hi),?_⟩
  intro A sub conv miss i hi
  have a := h i (sub hi) (fun he => miss (he ▸ hi))
  apply (add_le_add (f.mono i (side_contains conv sub miss hi)) a).trans
  unfold cost
  rw [add_comm,sum_sdiff (side_sub g K c i)]

theorem act_exists (f : Feasible g w x H) (r : Credit g w x H K R c) :
    ∃ z C, Act g w x H K R c z C := by
  rcases le_or_gt (w c) (4*R) with h|h
  · exact ⟨c,{c},Or.inl ⟨h,rfl,rfl⟩⟩
  obtain ⟨z,C,a⟩ := get_gate f r.pos r.active r.small r.anchor h
  exact ⟨z,C,Or.inr a⟩

theorem Act.priceCap (r : Credit g w x H K R c) (a : Act g w x H K R c z C) :
    (∑ t ∈ C, w t) ≤ 8*R := by
  rcases a with ⟨h,_,rfl⟩|a
  · rw [sum_singleton]
    linarith [r.pos]
  · exact a.pay

theorem next_valid (f : Feasible g w x H) (r : Credit g w x H K R c)
    (a : Act g w x H K R c z C) (sub : A ⊆ K) (cv : Conv g A) (ne : A.Nonempty)
    (dis : Disjoint A C) (whole : Whole g K C A) :
    Ready g w x A (dest H R c z A) ∧
    ∀ i ∈ A, Limit w x A (dest H R c z A) i ≤ account w x H R i - ∑ t ∈ C, w t := by
  have fee := a.priceCap r
  unfold dest
  split
  · next hc =>
    have gate : Gate g w x H K R c z C := by
      rcases a with ⟨_,_,rfl⟩|ha
      · exact (disjoint_left.mp dis hc (mem_singleton_self _)).elim
      · exact ha
    refine ⟨⟨f,gate.upgrade f r sub cv dis whole hc⟩,?_⟩
    intro i _
    simp only [Limit,account]
    linarith
  · next miss =>
    refine ⟨⟨f.restrict (sub.trans r.small),cv,ne⟩,?_⟩
    intro i hi
    simp only [Limit,account]
    linarith [r.avoid A sub cv miss i hi]

/-- A uniform horizon for one root-to-hit path. The low-order term counts
    the remaining doublings in the current entry. -/
def Enough (w : V → ℝ) (K : Finset V) (d n : ℕ) : Stage V → Prop
  | .enter => K.card * (d+1) ≤ n
  | .work H R _ => ∃ m : ℕ, (H.card - 1) * (d+1) + m ≤ n ∧ ∀ t ∈ K, w t < 2^m * R

theorem next_fuel {d n : ℕ} (r : Credit g w x H K R c)
    (fuel : Enough w K d (n+1) (.work H R c)) (sub : A ⊆ K) :
    Enough w A d n (dest H R c z A) := by
  obtain ⟨m,h,cap⟩ := fuel
  cases m with
  | zero =>
    have bad := cap c r.anchor
    rw [pow_zero,one_mul] at bad
    exact (r.witness.not_gt bad).elim
  | succ m =>
    unfold dest
    split
    · refine ⟨m,by omega,?_⟩
      intro t ht
      rw [← mul_assoc, ← pow_succ]
      exact cap t (sub ht)
    · next miss =>
      have lt := card_lt_card (show A ⊂ H from
        ⟨sub.trans r.small,fun he => miss (he (r.small r.anchor))⟩)
      have aux := Nat.mul_le_mul_right (d+1) (show A.card ≤ H.card - 1 by omega)
      unfold Enough
      omega

end TreeSearch

#print axioms TreeSearch.Stage
#print axioms TreeSearch.dest
#print axioms TreeSearch.Limit
#print axioms TreeSearch.Ready
#print axioms TreeSearch.Act
#print axioms TreeSearch.Launch
#print axioms TreeSearch.launch_exists
#print axioms TreeSearch.launch_credit
#print axioms TreeSearch.act_exists
#print axioms TreeSearch.Act.priceCap
#print axioms TreeSearch.next_valid
#print axioms TreeSearch.Enough
#print axioms TreeSearch.next_fuel
