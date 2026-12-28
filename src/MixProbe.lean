import MixDirection

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

theorem inflate_ok (hw : ∀ t, 0 ≤ w t) (hl : δ < 1)
    (fix : Fixed I J F x) (dd : 0 ≤ δ)
    (h : Pass g w H I W B δ x) :
    Mixed.Rows g I J F (inflate x δ) ∧
      ∀ i ∈ I, cost w (inflate x δ i) H ≤ (B + δ * W) / (1-δ) := by
  have hd : 0 < 1-δ := sub_pos.mpr hl
  have hn (i t : V) : 0 ≤ inflate x δ i t :=
    le_min zero_le_one (div_nonneg (fix.nn i t) hd.le)
  have hs (i t : V) (hi : 1-δ ≤ x i t) : inflate x δ i t = 1 :=
    min_eq_left ((one_le_div hd).mpr hi)
  refine ⟨⟨hn, fun _ _ => min_le_left _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi t ht
    simp [inflate,fix.off i hi t ht]
  · intro i hi hf
    exact hs i i (by rw [fix.diag i hi hf]; linarith)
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
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw t)

/-- A failed test still checks the last iterate. No access to a comparator row is allowed. -/
inductive Probe (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W B₀ δ η : ℝ) :
    ℕ → (V → V → ℝ) → Option (V → V → ℝ) → Prop where
  | accept {n : ℕ} {x : V → V → ℝ} (ok : Pass g w H I W B₀ δ x) : Probe g w H I J F W B₀ δ η n x (some x)
  | reject {x : V → V → ℝ} (bad : ¬ Pass g w H I W B₀ δ x) : Probe g w H I J F W B₀ δ η 0 x none
  | advance {n : ℕ} {x d : V → V → ℝ} {out : Option (V → V → ℝ)} (step : Move g w H I W B₀ δ x d)
      (tail : Probe g w H I J F W B₀ δ η n (update I J F x d η) out) :
      Probe g w H I J F W B₀ δ η (n+1) x out

theorem probe_total (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W B₀ δ η : ℝ)
    (n : ℕ) (x : V → V → ℝ) : ∃ out, Probe g w H I J F W B₀ δ η n x out := by
  induction n generalizing x with
  | zero =>
    by_cases ok : Pass g w H I W B₀ δ x
    · exact ⟨_,Probe.accept ok⟩
    · exact ⟨_,Probe.reject ok⟩
  | succ n ih =>
    by_cases ok : Pass g w H I W B₀ δ x
    · exact ⟨_,Probe.accept ok⟩
    obtain ⟨d,hd⟩ := move_exists ok
    obtain ⟨out,h⟩ := ih (update I J F x d η)
    exact ⟨out,Probe.advance hd h⟩

theorem probe_pass (run : Probe g w H I J F W B₀ δ η n x (some y))
    (keep : I ∩ F ⊆ J) (hx : Fixed I J F x) :
    Pass g w H I W B₀ δ y ∧ Fixed I J F y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept ok => exact ⟨ok,hx⟩
  | succ n ih =>
    cases run with
    | accept ok => exact ⟨ok,hx⟩
    | advance _ tail =>
      exact ih tail (update_fixed keep)

theorem probe_fail (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W)
    (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : Mixed.Rows g I J F y)
    (cap : ∀ i ∈ I, cost w (y i) H ≤ B₀)
    (run : Probe g w H I J F W B₀ δ η n x none) :
    ((n : ℝ) + 1) * (η * δ) ≤ energy H x y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | reject bad =>
      obtain ⟨d,hd⟩ := move_exists bad
      have h := progress hc si hw hp hm he hn fy cap hd
      have nn : 0 ≤ energy H (update I J F x d η) y :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      push_cast
      linarith only [h,nn]
  | succ n ih =>
    cases run with
    | advance step tail =>
      have h := progress hc si hw hp hm he hn fy cap step
      push_cast
      linarith only [h,ih tail]


theorem seed_energy (H : Finset V) (fy : Mixed.Rows g I J F y) :
    energy H (seed I F) y ≤ (H.card : ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ H, ∑ _t ∈ H, (1:ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
      unfold seed
      split <;> nlinarith [fy.nn i t,fy.ub i t,mul_nonneg (fy.nn i t) (sub_nonneg.mpr (fy.ub i t))]
    _ = _ := by simp [sq]

def Check (g : Geo V) (w : V → ℝ) (H I J F : Finset V) (W B₀ : ℝ) (k : ℕ)
    (out : Option (V → V → ℝ)) : Prop :=
  Probe g w H I J F W B₀ (1 / (k:ℝ)) (1 / ((k:ℝ)*H.card)) (k^2 * H.card^3) (seed I F) out

theorem check_pass (keep : I ∩ F ⊆ J) (hw : ∀ t, 0 ≤ w t) (hk : 1 < k)
    (run : Check g w H I J F W B₀ k (some x)) :
    Mixed.Rows g I J F (inflate x (1/(k:ℝ))) ∧
    ∀ i ∈ I, cost w (inflate x (1/(k:ℝ)) i) H ≤ (B₀ + 1/(k:ℝ)*W) / (1-1/(k:ℝ)) := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  obtain ⟨ok,nn⟩ := probe_pass run keep (seed_fixed keep)
  exact inflate_ok hw (by rwa [div_lt_iff₀ (by linarith : 0 < (k:ℝ)),one_mul]) nn (by positivity) ok

theorem check_fail (hc : Conv g H) (si : I ⊆ H) (hw : ∀ t, 0 ≤ w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (fy : Mixed.Rows g I J F y)
    (cap : ∀ i ∈ I, cost w (y i) H ≤ B₀)
    (run : Check g w H I J F W B₀ k none) : False := by
  have kn : 0 < (k:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  have cn : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have norm : 1/((k:ℝ)*H.card) * H.card ≤ 1/(k:ℝ) := by
    exact le_of_eq (by field_simp)
  have h := (probe_fail hc si hw hp hm (by positivity) norm fy cap run).trans (seed_energy H fy)
  push_cast at h
  have he : ((k:ℝ)^2 * H.card^3) * (1/((k:ℝ)*H.card) * (1/(k:ℝ))) = (H.card:ℝ)^2 := by
    field_simp
  have ht : (0:ℝ) < 1/((k:ℝ)*H.card) * (1/(k:ℝ)) := by positivity
  linarith only [he,ht,h]

end TreeSearch.Projected

#print axioms TreeSearch.Projected.inflate_ok
#print axioms TreeSearch.Projected.Probe
#print axioms TreeSearch.Projected.probe_total
#print axioms TreeSearch.Projected.probe_pass
#print axioms TreeSearch.Projected.probe_fail
#print axioms TreeSearch.Projected.seed_energy
#print axioms TreeSearch.Projected.Check
#print axioms TreeSearch.Projected.check_pass
#print axioms TreeSearch.Projected.check_fail
