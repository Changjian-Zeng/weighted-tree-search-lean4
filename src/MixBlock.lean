import MixSolve
import GenMixed
import MixPriceInt
import MixLiftAssemble

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

open TreeSearch.Parametric (Param)
open TreeSearch.MixedPrice (retained penalized PeakPrice)
variable {P : Param} {Q : V → Finset V} {b : ℕ}

/-- A positive block run records only operations and choices. Its peak is
computed from cuts, with no comparison solution supplied to the procedure. -/
def Block (P : Param) (g : Geo V) (w : V → ℝ) (I L F : Finset V)
    (k : ℕ) (H : Finset V) (Q : V → Finset V) : Prop :=
  ∃ p W j x n b,
    let J := retained w H L W
    let u := penalized w H L
    PeakPrice g u H (H ∩ I) F p W ∧
    Solve g (masked w J) H (H ∩ I) J F W (2*k) j x n ∧
    Parametric.Trace P g u (inflate x (1/((2*k:ℕ):ℝ))) I F H H Q b

theorem same_cost (f : Mixed.Rows g I J F x) {i : V} (hi : i ∈ I) (H : Finset V) :
    cost (masked w J) (x i) H = cost w (x i) H := by
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ J
  · rw [masked,ite_eq_left ht]
  rw [f.off i hi t ht,mul_zero,mul_zero]

theorem mask_nn (J : Finset V) (hw : ∀ t, 0 ≤ w t) : ∀ t, 0 ≤ masked w J t := by
  intro t
  unfold masked
  split <;> first | exact hw t | exact le_rfl

theorem mask_top (hp : 0 < W) (cap : ∀ t ∈ J, w t ≤ W) :
    ∀ t ∈ H, masked w J t ≤ W := by
  intro t _
  unfold masked
  split
  · next ht => exact cap t ht
  exact hp.le

theorem block_total (P : Param) (hk : 1 < k) (cv : Conv g H)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal g I L F)
    (pos : ∀ t ∈ H, t ∈ L → 0 < w t) (many : 1 < (H ∩ I).card) :
    ∃ Q, Block P g w I L F k H Q := by
  have inc : H ∩ I ⊆ H := inter_subset_left
  have ne : H.Nonempty := (card_pos.mp (show 0 < (H ∩ I).card by omega)).mono inc
  have legal : (H ∩ I) ∩ F ⊆ L := inter_subset_right.trans leg.allowed
  obtain ⟨p,W,J,peak,eq,_,keep,cap,trans⟩ :=
    MixedPrice.prepare_peak cv inc many legal pos
  subst J
  obtain ⟨y,fy,_⟩ := (trans _ (leg.rows.restrict inter_subset_right)).2
  have hk' : 1 < 2*k := by omega
  obtain ⟨j,x,n,sol⟩ := solve_total fy cv inc (mask_nn _ hw) peak.pos (mask_top peak.pos cap) ne hk'
  have f := (check_pass keep (mask_nn _ hw) hk' (accepted sol)).1
  have rows : P12.Rows g (penalized w H L) (inflate x (1/((2*k:ℕ):ℝ))) (H ∩ I) :=
    ⟨MixedPrice.penalized_pos pos,f.nn,f.sep⟩
  obtain ⟨Q,b,tr⟩ := Parametric.trace_total P F rows cv Subset.rfl
  exact ⟨Q,p,W,j,x,n,b,peak,sol,tr⟩

variable [Fintype V]

/-- A single application of the large penalty excludes every illegal
query on every reachable path, before correctness at original prices. -/
theorem restore (small : P.factor < 17) (cv : Conv g H)
    (pos : ∀ t ∈ H, t ∈ L → 0 < w t) (f : Mixed.Rows g (H ∩ I) L F x)
    (tr : Parametric.Trace P g (penalized w H L) x I F H H Q b) :
    Mixed.Policy g I L F H Q ∧ b ≤ H.card ∧
      ∀ i ∈ H ∩ I, (∑ t ∈ Q i, w t) ≤ P.factor * cost w (x i) H := by
  let u := penalized w H L
  have hu := MixedPrice.penalized_pos pos
  have rows : P12.Rows g u x (H ∩ I) := ⟨hu,f.nn,f.sep⟩
  obtain ⟨pol,count,bill⟩ := Parametric.trace_sound rows cv Subset.rfl f.diag tr
  have pay (i) (hi : i ∈ H ∩ I) : (∑ t ∈ Q i, u t) ≤ P.factor * cost w (x i) H := by
    have eq : cost u (x i) H = cost w (x i) H := by
      refine sum_congr rfl fun t ht => ?_
      by_cases hl : t ∈ L
      · rw [show u t = w t from ite_eq_left (mem_inter.mpr ⟨ht,hl⟩)]
      rw [f.off i hi t hl,mul_zero,mul_zero]
    rw [← eq]
    exact ((bill i hi).trans (Parametric.budget_le P F rows hi)).trans
      (sub_le_self _ (mul_nonneg P.bpos.le (Parametric.scale_nn rows ⟨i,(mem_inter.mp hi).1⟩)))
  have support (i) (hi : i ∈ H ∩ I) : Q i ⊆ H ∩ L := by
    intro t ht
    by_contra bad
    let U := ∑ s ∈ H ∩ L, w s
    have hU : P.factor * U < u t := by
      unfold u penalized
      rw [ite_eq_right bad]
      change P.factor * U < if 0 < U then 17*U else 1
      split
      · next a => exact mul_lt_mul_of_pos_right small a
      · next a => exact (mul_nonpos_of_nonneg_of_nonpos P.pos.le (le_of_not_gt a)).trans_lt zero_lt_one
    exact hU.not_ge (((single_le_sum (f := u) (fun s _ => (hu s).le) ht).trans (pay i hi)).trans
      (mul_le_mul_of_nonneg_left (MixedPrice.legal_budget pos f hi) P.pos.le))
  refine ⟨pol.legalize (fun i hi => (support i hi).trans inter_subset_right),count,fun i hi => ?_⟩
  have eq : (∑ t ∈ Q i, u t) = ∑ t ∈ Q i, w t :=
    sum_congr rfl fun t ht => ite_eq_left (support i hi ht)
  exact eq.ge.trans (pay i hi)

theorem block_sound (small : P.factor < 17) (hk : 1 < k) (cv : Conv g H)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal g I L F)
    (pos : ∀ t ∈ H, t ∈ L → 0 < w t) (many : 1 < (H ∩ I).card)
    (run : Block P g w I L F k H Q) :
    Mixed.Policy g I L F H Q ∧
    ∀ y, Mixed.Rows g (H ∩ I) L F y → ∀ D : ℝ, (∀ i ∈ H ∩ I, cost w (y i) H ≤ D) →
      ∀ i ∈ H ∩ I, (∑ t ∈ Q i, w t) ≤ (P.factor * matrixFactor k) * D := by
  obtain ⟨p,W,j,x,n,b,peak,sol,tr⟩ := run
  have inc : H ∩ I ⊆ H := inter_subset_left
  have ne : H.Nonempty := (card_pos.mp (show 0 < (H ∩ I).card by omega)).mono inc
  have legal : (H ∩ I) ∩ F ⊆ L := inter_subset_right.trans leg.allowed
  obtain ⟨p',W',J,peak',eq,sj,keep,cap,trans⟩ := MixedPrice.prepare_peak cv inc many legal pos
  have same := (peak.unique peak' (MixedPrice.penalized_pos pos) cv inc).2
  subst W'
  subst J
  have hk' : 1 < 2*k := by omega
  have f := (check_pass keep (mask_nn _ hw) hk' (accepted sol)).1
  have origin : Mixed.Rows g (H ∩ I) L F (inflate x (1/((2*k:ℕ):ℝ))) :=
    ⟨f.nn,f.ub,fun i hi t ht => f.off i hi t (fun h => ht (mem_inter.mp (sj h)).2),f.diag,f.sep⟩
  obtain ⟨pol,_,pay⟩ := restore small cv pos origin tr
  refine ⟨pol,?_⟩
  intro y fy D bound i hi
  obtain ⟨maxD,z,fz,_,cheaper⟩ := trans y fy
  have cb (j) (hj : j ∈ H ∩ I) : cost (masked w (retained w H L W)) (z j) H ≤ D :=
    (same_cost fz hj H).le.trans ((cheaper j hj).trans (bound j hj))
  have costBound := approximation cv inc (mask_nn _ hw) peak.pos
    (mask_top peak.pos cap) ne hk keep sol fz cb (maxD D bound) i hi
  rw [same_cost f hi H] at costBound
  rw [mul_assoc]
  exact (pay i hi).trans (mul_le_mul_of_nonneg_left costBound P.pos.le)

end TreeSearch.Projected

#print axioms TreeSearch.Projected.Block
#print axioms TreeSearch.Projected.same_cost
#print axioms TreeSearch.Projected.mask_nn
#print axioms TreeSearch.Projected.mask_top
#print axioms TreeSearch.Projected.block_total
#print axioms TreeSearch.Projected.restore
#print axioms TreeSearch.Projected.block_sound
