import Iterate

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type}

def OnGrid (D : ℕ) (a : ℝ) : Prop := ∃ m : ℤ, (D : ℝ) * a = m

def GridBox (D : ℕ) (x : V → V → ℝ) : Prop :=
  ∀ i t, 0 ≤ x i t ∧ x i t ≤ 1 ∧ OnGrid D (x i t)

variable {D k W n : ℕ} {a b : ℝ} {g : Geo V} {w : V → ℕ} {H : Finset V}
  {B δ : ℝ} {x y d : V → V → ℝ}

theorem grid_zero (D : ℕ) : OnGrid D 0 := ⟨0, by simp⟩
theorem grid_one (D : ℕ) : OnGrid D 1 := ⟨D, by simp⟩

theorem grid_add (ha : OnGrid D a) (hb : OnGrid D b) : OnGrid D (a+b) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  exact ⟨r+s, by rw [mul_add, hr, hs, Int.cast_add]⟩

theorem grid_clamp (i t : V) (ha : OnGrid D a) : OnGrid D (clamp i t a) := by
  unfold clamp
  split
  · exact grid_one D
  · rcases le_total a 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      exact grid_zero D
    · rcases le_total a 1 with h' | h'
      · rw [min_eq_right h', max_eq_right h]
        exact ha
      · rw [min_eq_left h', max_eq_right zero_le_one]
        exact grid_one D

theorem grid_seed (D : ℕ) : GridBox D (seed (V := V)) := by
  intro i t
  unfold seed
  split
  · exact ⟨zero_le_one, le_rfl, grid_one D⟩
  · exact ⟨le_rfl, zero_le_one, grid_zero D⟩

/-- Before clipping, the signed increment in grid units is either
    zero, minus the column price, or the maximum price. -/
theorem grid_increment (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (move : OnlyMove g (fun t => (w t : ℝ)) H (W : ℝ) B δ x d) (i t : V) :
    OnGrid (k * H.card * W) (1 / ((k : ℝ) * H.card) * d i t) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hk
  have wp : 0 < (W : ℝ) := by exact_mod_cast hW
  have np : 0 < (H.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have he : ((k * H.card * W : ℕ) : ℝ) * (1 / ((k : ℝ) * H.card)) = W := by
    push_cast
    field_simp
  unfold OnGrid
  rw [← mul_assoc, he]
  rcases move with ⟨j, _, _, rfl⟩ | ⟨j, _, l, _, _, _, rfl⟩
  · unfold moveRow moveOne
    split
    · refine ⟨-(w t : ℤ), ?_⟩
      rw [mul_neg, mul_div_cancel₀ _ wp.ne']
      simp
    · exact ⟨0, by simp⟩
  · unfold movePath moveOne
    split
    · by_cases ht : t ∈ g.p j l
      · exact ⟨W, by simp [ht]⟩
      · exact ⟨0, by simp [ht]⟩
    · exact ⟨0, by simp⟩

theorem grid_update (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (move : OnlyMove g (fun t => (w t : ℝ)) H (W : ℝ) B δ x d)
    (hx : GridBox (k*H.card*W) x) :
    GridBox (k*H.card*W) (update x d (1 / ((k : ℝ)*H.card))) := by
  intro i t
  have hb := update_box x d (1 / ((k : ℝ)*H.card)) i t
  exact ⟨hb.1, hb.2, grid_clamp i t (grid_add (hx i t).2.2 (grid_increment ne hk hW move i t))⟩

theorem grid_trial (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (run : Trial g (fun t => (w t : ℝ)) H (W : ℝ) B δ (1 / ((k : ℝ)*H.card)) n x (some y))
    (hx : GridBox (k*H.card*W) x) : GridBox (k*H.card*W) y := by
  induction n generalizing x with
  | zero =>
    cases run with
    | accept _ => exact hx
  | succ n ih =>
    cases run with
    | accept _ => exact hx
    | advance step tail => exact ih tail (grid_update ne hk hW step hx)

theorem grid_inflate (hk : 1 < k) (hx : GridBox D x) :
    GridBox ((k-1)*D) (inflate x (1/(k : ℝ))) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := zero_lt_one.trans hk'
  have hd : 0 < 1 - 1/(k : ℝ) := sub_pos.mpr ((div_lt_one kp).mpr hk')
  have hid : 1 - 1/(k : ℝ) = ((k : ℝ)-1)/k := by
    field_simp
  intro i t
  obtain ⟨hn, _, m, hm⟩ := hx i t
  unfold inflate
  refine ⟨le_min zero_le_one (div_nonneg hn hd.le), min_le_left _ _, ?_⟩
  rcases le_total 1 (x i t / (1 - 1/(k : ℝ))) with h | h
  · rw [min_eq_left h]
    exact grid_one _
  · rw [min_eq_right h]
    refine ⟨(k : ℤ) * m, ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_one, Int.cast_mul,
      Int.cast_natCast, ← hm, hid, div_div_eq_mul_div]
    have hm1 := sub_pos.mpr hk'
    field_simp

theorem grid_fraction (hD : 0 < D) (hx : GridBox D x) (i t : V) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ (D : ℤ) ∧ x i t = (m : ℝ) / D := by
  obtain ⟨hn, hu, m, hm⟩ := hx i t
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  have h₀ : 0 ≤ (m : ℝ) := hm ▸ mul_nonneg hp.le hn
  have h₁ : (m : ℝ) ≤ (D : ℝ) := hm ▸ mul_le_of_le_one_right hp.le hu
  refine ⟨m, by exact_mod_cast h₀, by exact_mod_cast h₁, ?_⟩
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hm)

/-- Fixed denominators for all entries, with no dependence on the number of updates. -/
theorem test_grid (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (run : Test g (fun t => (w t : ℝ)) H (W : ℝ) B k (some x)) :
    let D := k * H.card * W
    (∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (D : ℤ) ∧ x i t = (m : ℝ) / D) ∧
    ∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (((k-1)*D : ℕ) : ℤ) ∧
      inflate x (1/(k : ℝ)) i t = (m : ℝ) / (((k-1)*D : ℕ) : ℝ) := by
  have hD : 0 < k * H.card * W :=
    Nat.mul_pos (Nat.mul_pos (lt_trans Nat.zero_lt_one hk) (card_pos.mpr ne)) hW
  have hb : GridBox (k*H.card*W) x := grid_trial ne hk hW run (grid_seed _)
  exact ⟨grid_fraction hD hb, grid_fraction (Nat.mul_pos (Nat.sub_pos_of_lt hk) hD)
    (grid_inflate hk hb)⟩

end TreeSearch

#print axioms TreeSearch.OnGrid
#print axioms TreeSearch.GridBox
#print axioms TreeSearch.grid_zero
#print axioms TreeSearch.grid_one
#print axioms TreeSearch.grid_add
#print axioms TreeSearch.grid_clamp
#print axioms TreeSearch.grid_seed
#print axioms TreeSearch.grid_increment
#print axioms TreeSearch.grid_update
#print axioms TreeSearch.grid_trial
#print axioms TreeSearch.grid_inflate
#print axioms TreeSearch.grid_fraction
#print axioms TreeSearch.test_grid
