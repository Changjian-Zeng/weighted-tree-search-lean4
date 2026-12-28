import MixProbe

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

/-- The lower coordinate is one plus the last rejected index, initially zero.
    A successful probe only lowers the right endpoint. -/
inductive Halve (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W : ℝ) (k : ℕ) :
    ℕ → ℕ → (V → V → ℝ) → ℕ → (V → V → ℝ) → ℕ → Prop where
  | done (j : ℕ) (x : V → V → ℝ) : Halve g w H I J F W k j j x j x 0
  | left {l h j n : ℕ} {best y x : V → V → ℝ} (lt : l < h)
      (probe : Check g w H I J F W (price W k ((l+h)/2)) k (some y))
      (next : Halve g w H I J F W k l ((l+h)/2) y j x n) :
      Halve g w H I J F W k l h best j x (n+1)
  | right {l h j n : ℕ} {best x : V → V → ℝ} (lt : l < h)
      (probe : Check g w H I J F W (price W k ((l+h)/2)) k none)
      (next : Halve g w H I J F W k ((l+h)/2+1) h best j x n) :
      Halve g w H I J F W k l h best j x (n+1)

theorem check_total (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W D : ℝ) (k : ℕ) :
    ∃ out, Check g w H I J F W D k out :=
  probe_total _ _ _ _ _ _ _ _ _ _ _ _

theorem halve_total (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W : ℝ) (k : ℕ)
    (interval : l ≤ h) (best : V → V → ℝ) (fuel : ℕ) (width : h-l < 2^fuel) :
    ∃ j x n, Halve g w H I J F W k l h best j x n := by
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
    obtain ⟨o,ho⟩ := check_total g w H I J F W (price W k ((l+h)/2)) k
    cases o with
    | some y =>
      obtain ⟨j,x,n,z⟩ := ih (l:=l) (h:=(l+h)/2) (by omega) y (by omega)
      exact ⟨_,_,_,.left lt ho z⟩
    | none =>
      obtain ⟨j,x,n,z⟩ := ih (l:=(l+h)/2+1) (h:=h) (by omega) best (by omega)
      exact ⟨_,_,_,.right lt ho z⟩

theorem halve_count (b : Halve g w H I J F W k l h best j x n) :
    2^n = 1 ∨ 2^n ≤ 2*(h-l) := by
  induction b with
  | done => simp
  | left lt _ _ ih => rw [pow_succ]; omega
  | right lt _ _ ih => rw [pow_succ]; omega

theorem bracket (b : Halve g w H I J F W k l h best j x n)
    (ok : Check g w H I J F W (price W k h) k (some best))
    (bad : l = 0 ∨ Check g w H I J F W (price W k (l-1)) k none) :
    Check g w H I J F W (price W k j) k (some x) ∧
    (j = 0 ∨ Check g w H I J F W (price W k (j-1)) k none) := by
  induction b with
  | done => exact ⟨ok,bad⟩
  | left _ probe _ ih => exact ih probe bad
  | right _ probe _ ih => exact ih ok (Or.inr (by simpa only [Nat.add_sub_cancel] using probe))

def Solve (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W : ℝ) (k j : ℕ)
    (x : V → V → ℝ) (n : ℕ) : Prop :=
  ∃ best, Check g w H I J F W (price W k (k*H.card)) k (some best) ∧
    Halve g w H I J F W k 0 (k*H.card) best j x n

theorem solve_total (fy : Mixed.Rows g I J F y) (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k) :
    ∃ j x n, Solve g w H I J F W k j x n := by
  obtain ⟨o,p⟩ := check_total g w H I J F W (price W k (k*H.card)) k
  cases o with
  | none =>
    exfalso
    refine check_fail hc si hw hp hm ne hk fy ?_ p
    intro i _
    have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
    calc
      _ ≤ ∑ _t ∈ H, W := sum_le_sum fun t ht =>
        (mul_le_of_le_one_right (hw t) (fy.ub i t)).trans (hm t ht)
      _ = _ := by simp [price]; field_simp
  | some best =>
    obtain ⟨j,x,n,b⟩ := halve_total g w H I J F W k (Nat.zero_le (k*H.card)) best (k*H.card)
      (by simpa using Nat.lt_two_pow_self (n:=k*H.card))
    exact ⟨j,x,n,best,p,b⟩

theorem probe_bound (s : Solve g w H I J F W k j x n) : 2^n ≤ 2*(k*H.card)+1 := by
  obtain ⟨_,_,b⟩ := s
  have := halve_count b
  omega

theorem price_upper (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (s : Solve g w H I J F W k j x n)
    (fy : Mixed.Rows g I J F y)
    (cap : ∀ i ∈ I, cost w (y i) H ≤ D) (maxD : W ≤ 2*D) :
    price W k j ≤ D + 1/(k:ℝ) * W := by
  obtain ⟨best,high,run⟩ := s
  have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  rcases (bracket run high (Or.inl rfl)).2 with rfl|lo
  · have h : 0 < 1/(k:ℝ) * W := by positivity
    simp only [price,Nat.cast_zero,zero_mul,zero_div]
    linarith
  · have h : price W k (j-1) < D :=
      lt_of_not_ge fun bad => check_fail hc si hw hp hm ne hk fy
        (fun i hi => (cap i hi).trans bad) lo
    have hle : (j:ℝ) ≤ ((j-1:ℕ):ℝ) + 1 := by
      exact_mod_cast (by omega : j ≤ (j-1)+1)
    refine le_trans ?_ (add_le_add h.le le_rfl)
    unfold price
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hle hp.le]) kn.le

theorem accepted (s : Solve g w H I J F W k j x n) :
    Check g w H I J F W (price W k j) k (some x) := by
  obtain ⟨_,high,b⟩ := s
  exact (bracket b high (Or.inl rfl)).1


theorem double_accuracy (hk : 1 < k) (hp : 0 < W) (bound : W ≤ 2*D)
    (upper : B ≤ D + 1/((2*k:ℕ):ℝ)*W) :
    (B + 1/((2*k:ℕ):ℝ)*W)/(1-1/((2*k:ℕ):ℝ)) ≤ matrixFactor k * D := by
  have a : 1 < (k:ℝ) := by exact_mod_cast hk
  push_cast at upper ⊢
  have hpos : 0 < 2*(k:ℝ) := by linarith
  have hD : 0 ≤ D := by linarith
  have u : 1 / (2*(k:ℝ)) * W ≤ 1 / (k:ℝ) * D := by
    field_simp
    linarith
  have e : 0 < 1 - 1 / (2*(k:ℝ)) := sub_pos.mpr
    ((div_lt_one hpos).mpr (by linarith))
  have e' : 0 < 1 - 1 / (k:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : 0 < (k:ℝ))).mpr a)
  have v : 1 / (2*(k:ℝ)) ≤ 1 / (k:ℝ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  calc
    _ ≤ (D + 2 * (1/(k:ℝ) * D))/(1-1/(k:ℝ)) := by
      exact (div_le_div_of_nonneg_right (by linarith only [u,upper] : B + 1 / (2*(k:ℝ)) * W ≤ D + 2 * (1/(k:ℝ) * D)) e.le).trans
        (div_le_div_of_nonneg_left (by positivity) e' (by linarith only [v]))
    _ = _ := by
      unfold matrixFactor
      have hh : 0 < (k:ℝ) - 1 := by linarith
      field_simp

/-- The same saved matrix competes with every feasible comparator. -/
theorem approximation (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (keep : I ∩ F ⊆ J) (s : Solve g w H I J F W (2*k) j x n)
    (fy : Mixed.Rows g I J F y) (cap : ∀ i ∈ I, cost w (y i) H ≤ D) (maxD : W ≤ 2*D) :
    ∀ i ∈ I, cost w (inflate x (1/((2*k:ℕ):ℝ)) i) H ≤ matrixFactor k * D := by
  have twice : 1 < 2*k := by omega
  have up := price_upper hc si hw hp hm ne twice s fy cap maxD
  exact fun i hi => ((check_pass keep hw twice (accepted s)).2 i hi).trans
    (double_accuracy hk hp maxD up)

end TreeSearch.Projected

#print axioms TreeSearch.Projected.Halve
#print axioms TreeSearch.Projected.check_total
#print axioms TreeSearch.Projected.halve_total
#print axioms TreeSearch.Projected.halve_count
#print axioms TreeSearch.Projected.bracket
#print axioms TreeSearch.Projected.Solve
#print axioms TreeSearch.Projected.solve_total
#print axioms TreeSearch.Projected.probe_bound
#print axioms TreeSearch.Projected.price_upper
#print axioms TreeSearch.Projected.accepted
#print axioms TreeSearch.Projected.double_accuracy
#print axioms TreeSearch.Projected.approximation
