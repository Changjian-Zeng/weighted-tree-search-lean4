import Direction

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type}

def inflate (x : V → V → ℝ) (δ : ℝ) (i t : V) : ℝ :=
  min 1 (x i t / (1-δ))

variable {g : Geo V} {w : V → ℝ} {H : Finset V} {W B δ : ℝ} {x : V → V → ℝ}

theorem inflate_ok (hw : ∀ t, 0 < w t) (hp : 0 < δ) (hl : δ < 1)
    (nn : ∀ i t, 0 ≤ x i t) (diag : ∀ i ∈ H, x i i = 1)
    (h : Loose g w H W B δ x) :
    Feasible g w (inflate x δ) H ∧
      ∀ i ∈ H, cost w (inflate x δ i) H ≤ (B + δ * W) / (1-δ) := by
  have hd : 0 < 1-δ := sub_pos.mpr hl
  have hn (i t : V) : 0 ≤ inflate x δ i t :=
    le_min zero_le_one (div_nonneg (nn i t) hd.le)
  have hs (i t : V) (hi : 1-δ ≤ x i t) : inflate x δ i t = 1 :=
    min_eq_left ((one_le_div hd).mpr hi)
  refine ⟨⟨hw, hn, ?_, ?_⟩, ?_⟩
  · intro i hi
    exact hs i i ((sub_le_self _ hp.le).trans_eq (diag i hi).symm)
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

end TreeSearch

#print axioms TreeSearch.inflate
#print axioms TreeSearch.inflate_ok
