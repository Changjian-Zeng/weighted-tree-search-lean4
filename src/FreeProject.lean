import FreeLP

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {H : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

/-- The direction argument only needs the path constraints of the comparator. -/
theorem freeDirection (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (move : OnlyMove g w H W B δ x d) :
    (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) ≤ (H.card : ℝ) ∧
    ∀ y, FreeRows g y H → (∀ i ∈ H, cost w (y i) H ≤ B) →
      δ ≤ ∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t) := by
  rcases move with ⟨i, hi, bad, rfl⟩ | ⟨i, hi, j, hj, hne, bad, rfl⟩
  · constructor
    · unfold moveRow
      refine moveOne_norm (fun _ _ => hi) ?_
      intro t ht
      rw [neg_sq, sq]
      have h1 := (div_le_one hp).mpr (hm t ht)
      exact (mul_le_of_le_one_right (div_nonneg (hw t).le hp.le) h1).trans h1
    · intro y _ hy
      unfold moveRow
      rw [moveOne_eval (fun _ _ => hi)]
      calc
        δ ≤ (cost w (x i) H - cost w (y i) H) / W :=
          (le_div_iff₀ hp).mpr (by linarith only [bad, hy i hi])
        _ = _ := by
          unfold cost
          rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun t _ => ?_
          rw [div_eq_mul_inv]
          ring
  · have ho : ∀ t ∈ H, moveMin x i j t ∈ H := fun t _ => moveMin_mem hi hj x t
    constructor
    · unfold movePath
      refine moveOne_norm ho ?_
      intro t _
      split <;> norm_num
    · intro y hy _
      unfold movePath
      rw [moveOne_eval ho]
      calc
        δ ≤ ∑ t ∈ g.p i j, (min (y i t) (y j t) - min (x i t) (x j t)) := by
          rw [sum_sub_distrib]
          linarith only [bad, hy.sep i hi j hj hne]
        _ ≤ ∑ t ∈ g.p i j, (if t ∈ g.p i j then (1 : ℝ) else 0) *
            (y (moveMin x i j t) t - x (moveMin x i j t) t) := by
          refine sum_le_sum fun t ht => ?_
          rw [ite_eq_left ht, one_mul]
          exact moveMin_gain x y i j t
        _ = _ := by
          refine sum_subset (hc hi hj) fun t _ ht => ?_
          rw [ite_eq_right ht, zero_mul]

/-- All entries, including the diagonal, are clipped to the same unit interval. -/
def freeUpdate (x d : V → V → ℝ) (η : ℝ) (i t : V) :=
  max 0 (min 1 (x i t + η * d i t))

theorem freeUpdate_box (x d : V → V → ℝ) (η : ℝ) (i t : V) :
    0 ≤ freeUpdate x d η i t ∧ freeUpdate x d η i t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem freeClamp_square (a b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) :
    (max 0 (min 1 a) - b)^2 ≤ (a - b)^2 := by
  simpa [clamp] using clamp_square false true a b hb (by simp)

theorem freeDescent {H : Finset V} {x y d : V → V → ℝ} {η δ : ℝ}
    (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1) (pos : 0 < η)
    (norm : η * (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) ≤ δ)
    (sep : δ ≤ ∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t)) :
    energy H (freeUpdate x d η) y + η * δ ≤ energy H x y := by
  have hs : energy H (freeUpdate x d η) y ≤ energy H x y +
      η^2 * (∑ i ∈ H, ∑ t ∈ H, (d i t)^2) -
      (2*η) * (∑ i ∈ H, ∑ t ∈ H, d i t * (y i t - x i t)) := by
    unfold energy
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun t _ => ?_
    refine (freeClamp_square (x i t + η * d i t) (y i t) (hy i t)).trans ?_
    apply le_of_eq
    ring
  linarith only [hs, mul_le_mul_of_nonneg_left norm pos.le,
    mul_le_mul_of_nonneg_left sep pos.le]

theorem freeInflate_ok (hw : ∀ t, 0 < w t) (hl : δ < 1)
    (nn : ∀ i t, 0 ≤ x i t)
    (h : Loose g w H W B δ x) :
    FreeRows g (inflate x δ) H ∧
      ∀ i ∈ H, cost w (inflate x δ i) H ≤ (B + δ * W) / (1-δ) := by
  have hd : 0 < 1-δ := sub_pos.mpr hl
  have hn (i t : V) : 0 ≤ inflate x δ i t :=
    le_min zero_le_one (div_nonneg (nn i t) hd.le)
  have hs (i t : V) (hi : 1-δ ≤ x i t) : inflate x δ i t = 1 :=
    min_eq_left ((one_le_div hd).mpr hi)
  refine ⟨⟨hn, fun _ _ => min_le_left _ _, ?_⟩, ?_⟩
  · intro i hi j hj hij
    by_cases hit : ∃ t ∈ g.p i j, 1-δ ≤ min (x i t) (x j t)
    · obtain ⟨t, ht, hmin⟩ := hit
      have hi' := hs i t (hmin.trans (min_le_left _ _))
      have hj' := hs j t (hmin.trans (min_le_right _ _))
      calc
        1 = min (inflate x δ i t) (inflate x δ j t) := by rw [hi', hj', min_self]
        _ ≤ _ := single_le_sum (f := fun a => min (inflate x δ i a) (inflate x δ j a))
          (fun a _ => le_min (hn i a) (hn j a)) ht
    · calc
        1 ≤ (∑ t ∈ g.p i j, min (x i t) (x j t)) / (1-δ) :=
          (one_le_div hd).mpr (h.2 i hi j hj hij)
        _ ≤ _ := by
          rw [div_eq_mul_inv, sum_mul]
          refine sum_le_sum fun t ht => ?_
          rw [← div_eq_mul_inv]
          have hmin : min (x i t) (x j t) < 1-δ := lt_of_not_ge (fun he => hit ⟨t, ht, he⟩)
          have hu := (div_le_one hd).mpr hmin.le
          exact le_min (le_min hu (div_le_div_of_nonneg_right (min_le_left _ _) hd.le))
            (le_min hu (div_le_div_of_nonneg_right (min_le_right _ _) hd.le))
  · intro i hi
    refine le_trans ?_ (div_le_div_of_nonneg_right (h.1 i hi) hd.le)
    unfold cost
    rw [div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun t _ => ?_
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw t).le

/-- A failed test still checks the last iterate. No access to a comparator row is allowed. -/
inductive FreeTrial (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ δ η : ℝ) :
    ℕ → (V → V → ℝ) → Option (V → V → ℝ) → Prop where
  | accept {n : ℕ} {x : V → V → ℝ} (ok : Loose g w H W B₀ δ x) : FreeTrial g w H W B₀ δ η n x (some x)
  | reject {x : V → V → ℝ} (bad : ¬ Loose g w H W B₀ δ x) : FreeTrial g w H W B₀ δ η 0 x none
  | advance {n : ℕ} {x d : V → V → ℝ} {out : Option (V → V → ℝ)} (step : OnlyMove g w H W B₀ δ x d)
      (tail : FreeTrial g w H W B₀ δ η n (freeUpdate x d η) out) :
      FreeTrial g w H W B₀ δ η (n+1) x out

theorem freeTrial_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ δ η : ℝ)
    (n : ℕ) (x : V → V → ℝ) : ∃ out, FreeTrial g w H W B₀ δ η n x out := by
  induction n generalizing x with
  | zero =>
    by_cases ok : Loose g w H W B₀ δ x
    · exact ⟨_,FreeTrial.accept ok⟩
    · exact ⟨_,FreeTrial.reject ok⟩
  | succ n ih =>
    by_cases ok : Loose g w H W B₀ δ x
    · exact ⟨_,FreeTrial.accept ok⟩
    obtain ⟨d,hd⟩ := move_exists ok
    obtain ⟨out,h⟩ := ih (freeUpdate x d η)
    exact ⟨out,FreeTrial.advance hd h⟩

theorem freeTrial_pass (run : FreeTrial g w H W B₀ δ η n x (some y))
    (hx : ∀ i t, 0 ≤ x i t) :
    Loose g w H W B₀ δ y ∧ (∀ i t, 0 ≤ y i t) := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept ok => exact ⟨ok,hx⟩
  | succ n ih =>
    cases run with
    | accept ok => exact ⟨ok,hx⟩
    | advance _ tail =>
      exact ih tail (fun i t => (freeUpdate_box _ _ _ i t).1)

theorem freeProgress_cost (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W)
    (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : FreeRows g y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (step : OnlyMove g w H W B₀ δ x d) :
    energy H (freeUpdate x d η) y + η * δ ≤ energy H x y := by
  obtain ⟨size,gain⟩ := freeDirection hc hw hp hm step
  exact freeDescent (fun i t => ⟨fy.nn i t,fy.ub i t⟩) he ((mul_le_mul_of_nonneg_left size he.le).trans hn)
    (gain y fy cap)

theorem freeTrial_fail (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W)
    (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : FreeRows g y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (run : FreeTrial g w H W B₀ δ η n x none) :
    ((n : ℝ) + 1) * (η * δ) ≤ energy H x y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | reject bad =>
      obtain ⟨d,hd⟩ := move_exists bad
      have h := freeProgress_cost hc hw hp hm he hn fy cap hd
      have nn : 0 ≤ energy H (freeUpdate x d η) y :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      push_cast
      linarith only [h,nn]
  | succ n ih =>
    cases run with
    | advance step tail =>
      have h := freeProgress_cost hc hw hp hm he hn fy cap step
      push_cast
      linarith only [h,ih tail]

def freeSeed (_i _t : V) : ℝ := 0

theorem freeSeed_energy (H : Finset V) (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1) :
    energy H freeSeed y ≤ (H.card : ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ H, ∑ _t ∈ H, (1:ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
      obtain ⟨a,b⟩ := hy i t
      unfold freeSeed
      nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
    _ = _ := by simp [sq]

def FreeTest (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ : ℝ) (k : ℕ)
    (out : Option (V → V → ℝ)) : Prop :=
  FreeTrial g w H W B₀ (1 / (k:ℝ)) (1 / ((k:ℝ)*H.card)) (k^2 * H.card^3) freeSeed out

theorem freeTest_pass (hw : ∀ t, 0 < w t) (hk : 1 < k)
    (run : FreeTest g w H W B₀ k (some x)) :
    FreeRows g (inflate x (1/(k:ℝ))) H ∧
    ∀ i ∈ H, cost w (inflate x (1/(k:ℝ)) i) H ≤ (B₀ + 1/(k:ℝ)*W) / (1-1/(k:ℝ)) := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  obtain ⟨ok,nn⟩ := freeTrial_pass run (fun _ _ => le_rfl)
  exact freeInflate_ok hw (by rwa [div_lt_iff₀ (by linarith : 0 < (k:ℝ)),one_mul]) nn ok

theorem freeTest_fail (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (fy : FreeRows g y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (run : FreeTest g w H W B₀ k none) : False := by
  have kn : 0 < (k:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  have cn : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have norm : 1/((k:ℝ)*H.card) * H.card ≤ 1/(k:ℝ) := by
    exact le_of_eq (by field_simp)
  have h := (freeTrial_fail hc hw hp hm (by positivity) norm fy cap run).trans (freeSeed_energy H (fun i t => ⟨fy.nn i t,fy.ub i t⟩))
  push_cast at h
  have he : ((k:ℝ)^2 * H.card^3) * (1/((k:ℝ)*H.card) * (1/(k:ℝ))) = (H.card:ℝ)^2 := by
    field_simp
  have ht : (0:ℝ) < 1/((k:ℝ)*H.card) * (1/(k:ℝ)) := by positivity
  linarith only [he,ht,h]

/-- The lower coordinate is one plus the last rejected index, initially zero.
    A successful probe only lowers the right endpoint. -/
inductive FreeBisect (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k : ℕ) :
    ℕ → ℕ → (V → V → ℝ) → ℕ → (V → V → ℝ) → ℕ → Prop where
  | done (j : ℕ) (x : V → V → ℝ) : FreeBisect g w H W k j j x j x 0
  | left {l h j n : ℕ} {best y x : V → V → ℝ} (lt : l < h)
      (probe : FreeTest g w H W (price W k ((l+h)/2)) k (some y))
      (next : FreeBisect g w H W k l ((l+h)/2) y j x n) :
      FreeBisect g w H W k l h best j x (n+1)
  | right {l h j n : ℕ} {best x : V → V → ℝ} (lt : l < h)
      (probe : FreeTest g w H W (price W k ((l+h)/2)) k none)
      (next : FreeBisect g w H W k ((l+h)/2+1) h best j x n) :
      FreeBisect g w H W k l h best j x (n+1)

theorem freeTest_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W D : ℝ) (k : ℕ) :
    ∃ out, FreeTest g w H W D k out :=
  freeTrial_total _ _ _ _ _ _ _ _ _

theorem freeBisect_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k : ℕ)
    (interval : l ≤ h) (best : V → V → ℝ) (fuel : ℕ) (width : h-l < 2^fuel) :
    ∃ j x n, FreeBisect g w H W k l h best j x n := by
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
    obtain ⟨o,ho⟩ := freeTest_total g w H W (price W k ((l+h)/2)) k
    cases o with
    | some y =>
      obtain ⟨j,x,n,z⟩ := ih (l:=l) (h:=(l+h)/2) (by omega) y (by omega)
      exact ⟨_,_,_,.left lt ho z⟩
    | none =>
      obtain ⟨j,x,n,z⟩ := ih (l:=(l+h)/2+1) (h:=h) (by omega) best (by omega)
      exact ⟨_,_,_,.right lt ho z⟩

theorem freeBisect_count (b : FreeBisect g w H W k l h best j x n) :
    2^n = 1 ∨ 2^n ≤ 2*(h-l) := by
  induction b with
  | done => simp
  | left lt _ _ ih => rw [pow_succ]; omega
  | right lt _ _ ih => rw [pow_succ]; omega

theorem freeBracket (b : FreeBisect g w H W k l h best j x n)
    (ok : FreeTest g w H W (price W k h) k (some best))
    (bad : l = 0 ∨ FreeTest g w H W (price W k (l-1)) k none) :
    FreeTest g w H W (price W k j) k (some x) ∧
    (j = 0 ∨ FreeTest g w H W (price W k (j-1)) k none) := by
  induction b with
  | done => exact ⟨ok,bad⟩
  | left _ probe _ ih => exact ih probe bad
  | right _ probe _ ih => exact ih ok (Or.inr (by simpa only [Nat.add_sub_cancel] using probe))

def FreeSolve (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ) (k j : ℕ)
    (x : V → V → ℝ) (n : ℕ) : Prop :=
  ∃ best, FreeTest g w H W (price W k (k*H.card)) k (some best) ∧
    FreeBisect g w H W k 0 (k*H.card) best j x n

theorem freeSolve_total (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k) :
    ∃ j x n, FreeSolve g w H W k j x n := by
  obtain ⟨o,p⟩ := freeTest_total g w H W (price W k (k*H.card)) k
  cases o with
  | none =>
    exfalso
    refine freeTest_fail hc hw hp hm ne hk (y := fun _ _ => 1)
      ⟨fun _ _ => zero_le_one,fun _ _ => le_rfl,(ones_rows g hw H).sep⟩ ?_ p
    intro i _
    have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
    calc
      _ ≤ ∑ _t ∈ H, W := sum_le_sum fun t ht => by simpa using hm t ht
      _ = _ := by simp [price]; field_simp
  | some best =>
    obtain ⟨j,x,n,b⟩ := freeBisect_total g w H W k (Nat.zero_le (k*H.card)) best (k*H.card)
      (by simpa using Nat.lt_two_pow_self (n:=k*H.card))
    exact ⟨j,x,n,best,p,b⟩

theorem freeProbe_bound (s : FreeSolve g w H W k j x n) : 2^n ≤ 2*(k*H.card)+1 := by
  obtain ⟨_,_,b⟩ := s
  have := freeBisect_count b
  omega

theorem freePrice_upper (hc : Conv g H) (hw : ∀ t, 0 < w t) (hp : 0 < W)
    (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (s : FreeSolve g w H W k j x n)
    (fy : FreeRows g y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ D) (maxD : W ≤ D) :
    price W k j ≤ D + 1/(k:ℝ) * W := by
  obtain ⟨best,high,run⟩ := s
  have kn : (0:ℝ) < k := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  rcases (freeBracket run high (Or.inl rfl)).2 with rfl|lo
  · have h : 0 < 1/(k:ℝ) * W := by positivity
    simp only [price,Nat.cast_zero,zero_mul,zero_div]
    linarith
  · have h : price W k (j-1) < D :=
      lt_of_not_ge fun bad => freeTest_fail hc hw hp hm ne hk fy
        (fun i hi => (cap i hi).trans bad) lo
    have hle : (j:ℝ) ≤ ((j-1:ℕ):ℝ) + 1 := by
      exact_mod_cast (by omega : j ≤ (j-1)+1)
    refine le_trans ?_ (add_le_add h.le le_rfl)
    unfold price
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hle hp.le]) kn.le

theorem freeAccepted (s : FreeSolve g w H W k j x n) :
    FreeTest g w H W (price W k j) k (some x) := by
  obtain ⟨_,high,b⟩ := s
  exact (freeBracket b high (Or.inl rfl)).1

def matrixFactor (k : ℕ) : ℝ := ((k : ℝ) + 2) / ((k : ℝ) - 1)

theorem matrixFactor_pos (hk : 1 < k) : 0 < matrixFactor k := by
  have kp : (1:ℝ) < k := by exact_mod_cast hk
  unfold matrixFactor
  positivity

/-- Accepted and inflated rows compete against every feasible budget with W ≤ D. -/
theorem freeSolve_bound (cv : Conv g H) (hw : ∀ t, 0 < w t)
    (ne : H.Nonempty) (top : Peak w H W) (hk : 1 < k)
    (s : FreeSolve g w H W k j x n) (fy : FreeRows g y H)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ D) (hd : W ≤ D) :
    ∀ i ∈ H, cost w (inflate x (1/(k:ℝ)) i) H ≤ matrixFactor k * D := by
  intro i hi
  have h := freePrice_upper cv hw (top_positive hw top) top.2 ne hk s fy cap hd
  have bill := (freeTest_pass hw hk (freeAccepted s)).2 i hi
  have ratio := ratio_arith hk hd h
  have eq : factor k = 16 * matrixFactor k := by unfold factor matrixFactor; ring
  rw [eq] at ratio
  linarith only [bill, ratio]

end TreeSearch

#print axioms TreeSearch.freeDirection
#print axioms TreeSearch.freeUpdate
#print axioms TreeSearch.freeUpdate_box
#print axioms TreeSearch.freeClamp_square
#print axioms TreeSearch.freeDescent
#print axioms TreeSearch.freeInflate_ok
#print axioms TreeSearch.FreeTrial
#print axioms TreeSearch.freeTrial_total
#print axioms TreeSearch.freeTrial_pass
#print axioms TreeSearch.freeProgress_cost
#print axioms TreeSearch.freeTrial_fail
#print axioms TreeSearch.freeSeed
#print axioms TreeSearch.freeSeed_energy
#print axioms TreeSearch.FreeTest
#print axioms TreeSearch.freeTest_pass
#print axioms TreeSearch.freeTest_fail
#print axioms TreeSearch.FreeBisect
#print axioms TreeSearch.freeTest_total
#print axioms TreeSearch.freeBisect_total
#print axioms TreeSearch.freeBisect_count
#print axioms TreeSearch.freeBracket
#print axioms TreeSearch.FreeSolve
#print axioms TreeSearch.freeSolve_total
#print axioms TreeSearch.freeProbe_bound
#print axioms TreeSearch.freePrice_upper
#print axioms TreeSearch.freeAccepted
#print axioms TreeSearch.matrixFactor
#print axioms TreeSearch.matrixFactor_pos
#print axioms TreeSearch.freeSolve_bound
