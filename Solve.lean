import Iterate
import Lower

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {W D : ℝ} {k l h j n : ℕ} {best y : V → V → ℝ}

def price (W : ℝ) (k j : ℕ) := (j : ℝ) * W / k

/-- The lower coordinate is one plus the last rejected index, initially zero.
    A successful probe only lowers the right endpoint. -/
inductive Bisect (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k : ℕ) :
    ℕ → ℕ → (V → V → ℝ) → ℕ → (V → V → ℝ) → ℕ → Prop where
  | done (j : ℕ) (x : V → V → ℝ) : Bisect g w H W k j j x j x 0
  | left {l h j n : ℕ} {best y x : V → V → ℝ} (lt : l < h)
      (probe : Test g w H W (price W k ((l+h)/2)) k (some y))
      (next : Bisect g w H W k l ((l+h)/2) y j x n) :
      Bisect g w H W k l h best j x (n+1)
  | right {l h j n : ℕ} {best x : V → V → ℝ} (lt : l < h)
      (probe : Test g w H W (price W k ((l+h)/2)) k none)
      (next : Bisect g w H W k ((l+h)/2+1) h best j x n) :
      Bisect g w H W k l h best j x (n+1)

theorem test_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W D : ℝ) (k : ℕ) :
    ∃ out, Test g w H W D k out :=
  trial_total _ _ _ _ _ _ _ _ _

theorem bisect_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k : ℕ)
    (interval : l ≤ h) (best : V → V → ℝ) (fuel : ℕ) (width : h-l < 2^fuel) :
    ∃ j x n, Bisect g w H W k l h best j x n := by
  induction fuel generalizing l h best with
  | zero =>
    rw [pow_zero] at width
    obtain rfl : l = h := by omega
    exact ⟨_,_,_,.done l best⟩
  | succ fuel ih =>
    rcases interval.eq_or_lt with eq|lt
    · subst h
      exact ⟨_,_,_,.done l best⟩
    rw [pow_succ] at width
    obtain ⟨o,ho⟩ := test_total g w H W (price W k ((l+h)/2)) k
    cases o with
    | some y =>
      obtain ⟨j,x,n,z⟩ := ih (l:=l) (h:=(l+h)/2) (by omega) y (by omega)
      exact ⟨_,_,_,.left lt ho z⟩
    | none =>
      obtain ⟨j,x,n,z⟩ := ih (l:=(l+h)/2+1) (h:=h) (by omega) best (by omega)
      exact ⟨_,_,_,.right lt ho z⟩

theorem bisect_count (b : Bisect g w H W k l h best j x n) :
    2^n = 1 ∨ 2^n ≤ 2*(h-l) := by
  induction b with
  | done => simp
  | left lt _ _ ih => rw [pow_succ]; omega
  | right lt _ _ ih => rw [pow_succ]; omega

theorem bracket (b : Bisect g w H W k l h best j x n)
    (ok : Test g w H W (price W k h) k (some best))
    (bad : l = 0 ∨ Test g w H W (price W k (l-1)) k none) :
    Test g w H W (price W k j) k (some x) ∧
    (j = 0 ∨ Test g w H W (price W k (j-1)) k none) := by
  induction b with
  | done => exact ⟨ok,bad⟩
  | left _ probe _ ih => exact ih probe bad
  | right _ probe _ ih => exact ih ok (Or.inr (by simpa only [Nat.add_sub_cancel] using probe))

def Solve (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k j : ℕ)
    (x : V → V → ℝ) (n : ℕ) : Prop :=
  ∃ best, Test g w H W (price W k (k*H.card)) k (some best) ∧
    Bisect g w H W k 0 (k*H.card) best j x n

theorem ones_rows (g : Geo V) (hw : ∀ t, 0 < w t) (H : Finset V) :
    Feasible g w (fun _ _ => 1) H := by
  refine ⟨hw,fun _ _ => zero_le_one,fun _ _ => rfl,?_⟩
  intro i _ j _ _
  simpa using single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (g.left i j)

theorem solve_total (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k) :
    ∃ j x n, Solve g w H W k j x n := by
  obtain ⟨o,p⟩ := test_total g w H W (price W k (k*H.card)) k
  cases o with
  | none =>
    exfalso
    refine test_fail hc hw hp hm ne hk (ones_rows g hw H)
      (fun _ _ => ⟨zero_le_one,le_rfl⟩) ?_ p
    intro i _
    have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
    calc
      _ ≤ ∑ _t ∈ H, W := sum_le_sum fun t ht => by simpa using hm t ht
      _ = _ := by simp [price]; field_simp
  | some best =>
    obtain ⟨j,x,n,b⟩ := bisect_total g w H W k (Nat.zero_le (k*H.card)) best (k*H.card)
      (by simpa using Nat.lt_two_pow_self (n:=k*H.card))
    exact ⟨j,x,n,best,p,b⟩

theorem probe_bound (s : Solve g w H W k j x n) : 2^n ≤ 2*(k*H.card)+1 := by
  obtain ⟨_,_,b⟩ := s
  have := bisect_count b
  omega

theorem price_upper (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (s : Solve g w H W k j x n)
    (fy : Feasible g w y H) (box : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ D) (maxD : W ≤ D) :
    price W k j ≤ D + 1/(k:ℝ) * W := by
  obtain ⟨best,high,run⟩ := s
  have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  rcases (bracket run high (Or.inl rfl)).2 with rfl|lo
  · have h : 0 < 1/(k:ℝ) * W := by positivity
    simp only [price,Nat.cast_zero,zero_mul,zero_div]
    linarith
  · have h : price W k (j-1) < D :=
      lt_of_not_ge fun bad => test_fail hc hw hp hm ne hk fy box
        (fun i hi => (cap i hi).trans bad) lo
    have hle : (j:ℝ) ≤ ((j-1:ℕ):ℝ) + 1 := by
      exact_mod_cast (by omega : j ≤ (j-1)+1)
    refine le_trans ?_ (add_le_add h.le le_rfl)
    unfold price
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hle hp.le]) kn.le

end TreeSearch

#print axioms TreeSearch.price
#print axioms TreeSearch.Bisect
#print axioms TreeSearch.test_total
#print axioms TreeSearch.bisect_total
#print axioms TreeSearch.bisect_count
#print axioms TreeSearch.bracket
#print axioms TreeSearch.Solve
#print axioms TreeSearch.ones_rows
#print axioms TreeSearch.solve_total
#print axioms TreeSearch.probe_bound
#print axioms TreeSearch.price_upper
