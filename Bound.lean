import Trace
import Solve

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {W D : ℝ} {k j n d : ℕ} {Q : V → Finset V}

def Peak (w : V → ℝ) (H : Finset V) (W : ℝ) : Prop :=
  (∃ u ∈ H, w u = W) ∧ ∀ u ∈ H, w u ≤ W

def factor (k : ℕ) := 16 * ((k:ℝ)+2) / ((k:ℝ)-1)

def RunTree (g : Geo V) (w : V → ℝ) (H : Finset V) (W : ℝ)
    (k d j : ℕ) (x : V → V → ℝ) (n : ℕ) (Q : V → Finset V) : Prop :=
  Solve g w H W k j x n ∧ Trace g w (inflate x (1/(k:ℝ))) .enter H Q (H.card*(d+1))

theorem top_positive (hw : ∀ t, 0 < w t) (top : Peak w H W) : 0 < W := by
  obtain ⟨u,_,rfl⟩ := top.1
  exact hw u

theorem accepted (s : Solve g w H W k j x n) :
    Test g w H W (price W k j) k (some x) := by
  obtain ⟨_,high,b⟩ := s
  exact (bracket b high (Or.inl rfl)).1

theorem run_exists (cv : Conv g H) (hw : ∀ t, 0 < w t) (ne : H.Nonempty)
    (top : Peak w H W) (wd : Width w H d) (hk : 1 < k) :
    ∃ j x n Q, RunTree g w H W k d j x n Q := by
  obtain ⟨j,x,n,s⟩ := solve_total cv hw (top_positive hw top) top.2 ne hk
  have f := (test_pass hw hk (accepted s)).1
  obtain ⟨Q,tr⟩ := (bounded_round f cv ne wd).1
  exact ⟨j,x,n,Q,s,tr⟩

theorem ratio_arith (hk : 1 < k) (hd : W ≤ D)
    {B₀ : ℝ} (h : B₀ ≤ D + 1/(k:ℝ)*W) :
    16 * ((B₀ + 1/(k:ℝ)*W) / (1-1/(k:ℝ))) ≤ factor k * D := by
  have kp : (1:ℝ) < k := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by linarith
  have hp : 0 < 1 - 1/(k:ℝ) :=
    sub_pos.mpr (by rwa [div_lt_iff₀ kp',one_mul])
  have extra := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/(k:ℝ))
  calc
    _ ≤ 16 * ((D + 1/(k:ℝ)*D + 1/(k:ℝ)*D) / (1-1/(k:ℝ))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp.le) (by norm_num)
    _ = factor k * D := by
      unfold factor
      have h1 : (k:ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring

/-- One output strategy works against every comparison strategy, with no optimum
    or LP witness as an input. -/
theorem run_sound (cv : Conv g H) (hw : ∀ t, 0 < w t) (ne : H.Nonempty)
    (top : Peak w H W) (hk : 1 < k) (run : RunTree g w H W k d j x n Q) :
    2^n ≤ 2*(k*H.card)+1 ∧ Search g H Q ∧
    ∀ (P : V → Finset V) (D : ℝ), Search g H P →
      (∀ i ∈ H, (∑ t ∈ P i, w t) ≤ D) → ∀ i ∈ H, (∑ t ∈ Q i, w t) ≤ factor k * D := by
  obtain ⟨s,tr⟩ := run
  obtain ⟨f,bill⟩ := test_pass hw hk (accepted s)
  obtain ⟨search,pay⟩ := trace_sound tr ⟨f,cv,ne⟩
  refine ⟨probe_bound s,search,?_⟩
  intro P D hs upper i hi
  obtain ⟨fy,eq⟩ := lower hw hs
  have cap (u : V) (hu : u ∈ H) : cost w (incidence P u) H ≤ D := by
    rw [eq u hu]
    exact upper u hu
  have hd : W ≤ D := by
    obtain ⟨u,hu,h⟩ := top.1
    exact h.ge.trans ((fy.billSelf hu).trans (cap u hu))
  have hb := price_upper cv hw (top_positive hw top) top.2 ne hk s fy (incidence_box P) cap hd
  exact (pay i hi).trans ((mul_le_mul_of_nonneg_left (bill i hi) (by norm_num : (0:ℝ) ≤ 16)).trans
    (ratio_arith hk hd hb))

theorem factor_default : factor 8 = 160/7 := by norm_num [factor]
theorem factor_17 : factor 49 = 17 := by norm_num [factor]

theorem price_spread (hw : ∀ t, 0 < w t) (ne : H.Nonempty) :
    ∃ W d, Peak w H W ∧ Width w H d := by
  obtain ⟨u,hu,hmax⟩ := exists_max_image H w ne
  obtain ⟨e,width⟩ := width_exists hw ne
  exact ⟨w u,e,⟨⟨u,hu,rfl⟩,hmax⟩,width⟩

end TreeSearch

#print axioms TreeSearch.Peak
#print axioms TreeSearch.factor
#print axioms TreeSearch.RunTree
#print axioms TreeSearch.top_positive
#print axioms TreeSearch.accepted
#print axioms TreeSearch.run_exists
#print axioms TreeSearch.ratio_arith
#print axioms TreeSearch.run_sound
#print axioms TreeSearch.factor_default
#print axioms TreeSearch.factor_17
#print axioms TreeSearch.price_spread
