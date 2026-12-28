import Potential
import Scale
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {B₀ W δ η : ℝ} {y d : V → V → ℝ} {n k : ℕ}

/-- A failed test still checks the last iterate. No access to a comparator row is allowed. -/
inductive Trial (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ δ η : ℝ) :
    ℕ → (V → V → ℝ) → Option (V → V → ℝ) → Prop where
  | accept {n : ℕ} {x : V → V → ℝ} (ok : Loose g w H W B₀ δ x) : Trial g w H W B₀ δ η n x (some x)
  | reject {x : V → V → ℝ} (bad : ¬ Loose g w H W B₀ δ x) : Trial g w H W B₀ δ η 0 x none
  | advance {n : ℕ} {x d : V → V → ℝ} {out : Option (V → V → ℝ)} (step : OnlyMove g w H W B₀ δ x d)
      (tail : Trial g w H W B₀ δ η n (update x d η) out) :
      Trial g w H W B₀ δ η (n+1) x out

theorem trial_total (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ δ η : ℝ)
    (n : ℕ) (x : V → V → ℝ) : ∃ out, Trial g w H W B₀ δ η n x out := by
  induction n generalizing x with
  | zero =>
    by_cases ok : Loose g w H W B₀ δ x
    · exact ⟨_,Trial.accept ok⟩
    · exact ⟨_,Trial.reject ok⟩
  | succ n ih =>
    by_cases ok : Loose g w H W B₀ δ x
    · exact ⟨_,Trial.accept ok⟩
    obtain ⟨d,hd⟩ := move_exists ok
    obtain ⟨out,h⟩ := ih (update x d η)
    exact ⟨out,Trial.advance hd h⟩

theorem trial_pass (run : Trial g w H W B₀ δ η n x (some y))
    (hx : ∀ i t, 0 ≤ x i t) (diag : ∀ i ∈ H, x i i = 1) :
    Loose g w H W B₀ δ y ∧ (∀ i t, 0 ≤ y i t) ∧ ∀ i ∈ H, y i i = 1 := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept ok => exact ⟨ok,hx,diag⟩
  | succ n ih =>
    cases run with
    | accept ok => exact ⟨ok,hx,diag⟩
    | advance _ tail =>
      exact ih tail (fun i t => (update_box _ _ _ i t).1) (fun i _ => update_diag _ _ _ i)

theorem progress_cost (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W)
    (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : Feasible g w y H) (box : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (step : OnlyMove g w H W B₀ δ x d) :
    energy H (update x d η) y + η * δ ≤ energy H x y := by
  obtain ⟨size,gain⟩ := direction hc hw hp hm step
  exact descent box fy.diag he ((mul_le_mul_of_nonneg_left size he.le).trans hn)
    (gain y fy cap)

theorem trial_fail (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W)
    (he : 0 < η) (hn : η * H.card ≤ δ)
    (fy : Feasible g w y H) (box : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (run : Trial g w H W B₀ δ η n x none) :
    ((n : ℝ) + 1) * (η * δ) ≤ energy H x y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | reject bad =>
      obtain ⟨d,hd⟩ := move_exists bad
      have h := progress_cost hc hw hp hm he hn fy box cap hd
      have nn : 0 ≤ energy H (update x d η) y :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      push_cast
      linarith only [h,nn]
  | succ n ih =>
    cases run with
    | advance step tail =>
      have h := progress_cost hc hw hp hm he hn fy box cap step
      push_cast
      linarith only [h,ih tail]

def seed (i t : V) : ℝ := if i = t then 1 else 0

theorem seed_energy (H : Finset V) (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1) :
    energy H seed y ≤ (H.card : ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ H, ∑ _t ∈ H, (1:ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
      obtain ⟨a,b⟩ := hy i t
      unfold seed
      split <;> nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
    _ = _ := by simp [sq]

def Test (g : Geo V) (w : V → ℝ) (H : Finset V) (W B₀ : ℝ) (k : ℕ)
    (out : Option (V → V → ℝ)) : Prop :=
  Trial g w H W B₀ (1 / (k:ℝ)) (1 / ((k:ℝ)*H.card)) (k^2 * H.card^3) seed out

theorem test_pass (hw : ∀ t, 0 < w t) (hk : 1 < k)
    (run : Test g w H W B₀ k (some x)) :
    Feasible g w (inflate x (1/(k:ℝ))) H ∧
    ∀ i ∈ H, cost w (inflate x (1/(k:ℝ)) i) H ≤ (B₀ + 1/(k:ℝ)*W) / (1-1/(k:ℝ)) := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  obtain ⟨ok,nn,diag⟩ := trial_pass run (fun i t => by unfold seed; split <;> norm_num)
    (fun i _ => by simp [seed])
  exact inflate_ok hw (by positivity) (by rwa [div_lt_iff₀ (by linarith : 0 < (k:ℝ)),one_mul])
    nn diag ok

theorem test_fail (hc : Conv g H) (hw : ∀ t, 0 < w t)
    (hp : 0 < W) (hm : ∀ t ∈ H, w t ≤ W) (ne : H.Nonempty) (hk : 1 < k)
    (fy : Feasible g w y H) (box : ∀ i t, 0 ≤ y i t ∧ y i t ≤ 1)
    (cap : ∀ i ∈ H, cost w (y i) H ≤ B₀)
    (run : Test g w H W B₀ k none) : False := by
  have kn : 0 < (k:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  have cn : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have norm : 1/((k:ℝ)*H.card) * H.card ≤ 1/(k:ℝ) := by
    exact le_of_eq (by field_simp)
  have h := (trial_fail hc hw hp hm (by positivity) norm fy box cap run).trans (seed_energy H box)
  push_cast at h
  have he : ((k:ℝ)^2 * H.card^3) * (1/((k:ℝ)*H.card) * (1/(k:ℝ))) = (H.card:ℝ)^2 := by
    field_simp
  have ht : (0:ℝ) < 1/((k:ℝ)*H.card) * (1/(k:ℝ)) := by positivity
  linarith only [he,ht,h]

end TreeSearch

#print axioms TreeSearch.Trial
#print axioms TreeSearch.trial_total
#print axioms TreeSearch.trial_pass
#print axioms TreeSearch.progress_cost
#print axioms TreeSearch.trial_fail
#print axioms TreeSearch.seed
#print axioms TreeSearch.seed_energy
#print axioms TreeSearch.Test
#print axioms TreeSearch.test_pass
#print axioms TreeSearch.test_fail
