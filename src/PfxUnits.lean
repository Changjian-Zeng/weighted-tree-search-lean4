import TwelveTrace
import PfxGrid

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {p : V → ℕ} {w v : V → ℝ} {x : V → V → ℝ}
    {H : Finset V} {A : ℝ}

/-- An integer computation with one saved matrix and one rounded policy.
The indices n and b count bisection probes and recursive calls respectively.
The sweep budget also accounts for the initial solver probe. -/
structure HitCertificate (g : Geo V) (p : V → ℕ) (H : Finset V)
    (W j : ℕ) (x : V → V → ℝ) (n : ℕ) (Q : V → Finset V) (b : ℕ) : Prop where
  top : Peak (fun t => (p t : ℝ)) H W
  positive : 0 < W
  solver : Solve g (fun t => (p t : ℝ)) H W 106 j x n
  trace : Trace g (fun t => (p t : ℝ)) (inflate x (1/(106:ℝ))) true H H Q b
  saved : GridBox (106*H.card*W) x
  inflated : GridBox (105*(106*H.card*W)) (inflate x (1/(106:ℝ)))
  grid : PrefixGrid g p (105*(106*H.card*W)) (inflate x (1/(106:ℝ)))
  probes : 2^n ≤ 2*(106*H.card)+1
  sweeps : (n+1)*(106^2*H.card^3+1) ≤ (2*(106*H.card)+1)*(106^2*H.card^3+1)
  calls : b ≤ H.card
  valid : Search g H Q
  pay : ∀ i ∈ H, (∑ t ∈ Q i, (p t : ℝ)) ≤
    35/3 * cost (fun t => (p t : ℝ)) (inflate x (1/(106:ℝ)) i) H

theorem hit_certificate (cv : Conv g H) (ne : H.Nonempty) (hp : ∀ t, 0 < p t) :
    ∃ W j x n Q b, HitCertificate g p H W j x n Q b := by
  let w := fun t => (p t : ℝ)
  have hw (t : V) : 0 < w t := by unfold w; exact_mod_cast hp t
  obtain ⟨u,hu,hmax⟩ := exists_max_image H w ne
  have top : Peak w H (p u) := ⟨⟨u,hu,rfl⟩,hmax⟩
  have hk : 1 < (106:ℕ) := by decide
  obtain ⟨j,x,n,run⟩ := solve_total cv hw (hw u) hmax ne hk
  have f := (test_pass hw hk (accepted run)).1
  have grid := solve_prefix_grid (p := p) ne hk (hp u) run
  norm_num only [Nat.cast_ofNat] at f grid
  have rows : Rows g w (inflate x (1/(106:ℝ))) H := ⟨f.pos,f.nn,f.sep⟩
  obtain ⟨Q,b,tr,calls,valid,pay⟩ := rounded true rows cv ne (fun _ => f.diag)
  have probes := probe_bound run
  exact ⟨p u,j,x,n,Q,b,top,hp u,run,tr,grid.1,grid.2.1,grid.2.2,probes,
    Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).trans_le probes),calls,valid,pay⟩

theorem cost_reprice (eq : ∀ t, v t = A*w t) (x : V → ℝ) (H : Finset V) :
    cost v x H = A * cost w x H := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by rw [eq t, mul_assoc]

variable [Fintype V] {G : SimpleGraph V}

/-- Every certificate, including ones obtained with other legal tie
choices, yields the two comparisons for its own policy. -/
theorem HitCertificate.bound (h : G.IsTree) (hp : ∀ i, 0 < p i)
    {W j n b : ℕ} {Q : V → Finset V}
    (cert : HitCertificate (treeGeo h) p univ W j x n Q b) :
    let w := fun t => (p t : ℝ)
    worst w univ Q (tree_nonempty h) ≤ 12 * LP h w ∧
    worst w univ Q (tree_nonempty h) ≤ 12 * OPT h w := by
  have hw (t : V) : 0 < (p t : ℝ) := by exact_mod_cast hp t
  have bound := pref_solve_12 h hw cert.top cert.solver cert.pay
  exact ⟨bound,bound.trans (mul_le_mul_of_nonneg_left (lp_opt h hw).1 (by norm_num))⟩

theorem integer_hit_12 (h : G.IsTree) (p : V → ℕ) (hp : ∀ i, 0 < p i) :
    let w := fun t => (p t : ℝ)
    ∃ W j x n Q b, HitCertificate (treeGeo h) p univ W j x n Q b ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT h w := by
  obtain ⟨W,j,x,n,Q,b,cert⟩ := hit_certificate (tree_conv h) (tree_nonempty h) hp
  exact ⟨W,j,x,n,Q,b,cert,cert.bound h hp⟩

/-- A change of currency sends every admissible row budget to an admissible
budget for the same fractional matrix. -/
theorem hit_lp_reprice_le (h : G.IsTree) (hw : ∀ i, 0 < w i) (ha : 0 < A)
    (eq : ∀ t, v t = A*w t) : LP h v ≤ A * LP h w := by
  have hv (i : V) : 0 < v i := by rw [eq i]; exact mul_pos ha (hw i)
  obtain ⟨i,hi⟩ := tree_nonempty h
  have lb : BddBelow (fractional h v) := by
    refine ⟨v i,?_⟩
    rintro D ⟨y,z,f,cap⟩
    exact ((linear_iff.mp ⟨z,f⟩).billSelf hi).trans (cap i hi)
  refine pref_hit_inf h hw ha ?_
  intro y D f cap
  have fy : Feasible (treeGeo h) v y univ := ⟨hv,f.nn,f.diag,f.sep⟩
  obtain ⟨z,hz⟩ := linear_iff.mpr fy
  refine csInf_le lb ⟨y,z,hz,?_⟩
  intro l hl
  rw [cost_reprice eq]
  exact mul_le_mul_of_nonneg_left (cap l hl) ha.le

theorem clearedPrice_lp (h : G.IsTree) (p d : V → ℕ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    LP h (fun t => (clearedPrice p d t : ℝ)) =
      (priceDenominator d : ℝ) * LP h (rationalPrice p d) := by
  have hw (i : V) : 0 < rationalPrice p d i :=
    div_pos (by exact_mod_cast hp i) (by exact_mod_cast hd i)
  have hD : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have hu (i : V) : 0 < (clearedPrice p d i : ℝ) := by
    rw [clearedPrice_eq p d hd i]
    exact mul_pos hD (hw i)
  refine le_antisymm (hit_lp_reprice_le h hw hD (clearedPrice_eq p d hd)) ?_
  have he (i : V) : rationalPrice p d i =
      (priceDenominator d : ℝ)⁻¹ * (clearedPrice p d i : ℝ) := by
    rw [clearedPrice_eq p d hd i, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  have hb := mul_le_mul_of_nonneg_left (hit_lp_reprice_le h hu (inv_pos.mpr hD) he) hD.le
  rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at hb

/-- The integer certificate pays for a policy evaluated in the original
rational units. The row guarantee and both comparisons use this same policy. -/
theorem rational_hit_12 (h : G.IsTree) (p d : V → ℕ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    let w := rationalPrice p d
    ∃ W j x n Q b, HitCertificate (treeGeo h) (clearedPrice p d) univ W j x n Q b ∧
      (∀ i ∈ (univ : Finset V), (∑ t ∈ Q i, w t) ≤
        35/3 * cost w (inflate x (1/(106:ℝ)) i) univ) ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT h w := by
  have hw (i : V) : 0 < rationalPrice p d i :=
    div_pos (by exact_mod_cast hp i) (by exact_mod_cast hd i)
  have hD : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have hu (i : V) : 0 < clearedPrice p d i := Nat.mul_pos (hp i) (prod_pos fun t _ => hd t)
  obtain ⟨W,j,x,n,Q,b,cert,bound,_⟩ := integer_hit_12 h (clearedPrice p d) hu
  rw [clearedPrice_worst p d hd, clearedPrice_lp h p d hp hd, mul_left_comm (12:ℝ)] at bound
  have pay := le_of_mul_le_mul_left bound hD
  refine ⟨W,j,x,n,Q,b,cert,?_,pay,pay.trans
    (mul_le_mul_of_nonneg_left (lp_opt h hw).1 (by norm_num))⟩
  intro i hi
  have row := cert.pay i hi
  rw [clearedPrice_sum p d hd, cost_reprice (clearedPrice_eq p d hd),
    mul_left_comm (35/3:ℝ)] at row
  exact le_of_mul_le_mul_left row hD

end TreeSearch.P12

#print axioms TreeSearch.P12.HitCertificate
#print axioms TreeSearch.P12.hit_certificate
#print axioms TreeSearch.P12.cost_reprice
#print axioms TreeSearch.P12.HitCertificate.bound
#print axioms TreeSearch.P12.integer_hit_12
#print axioms TreeSearch.P12.hit_lp_reprice_le
#print axioms TreeSearch.P12.clearedPrice_lp
#print axioms TreeSearch.P12.rational_hit_12
