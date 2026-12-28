import MixRun
import GenSolverGrid
import GenRescale

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

open TreeSearch.Parametric (Param GridParam PrefixGrid)
open TreeSearch.MixedPrice (penalized retained PeakPrice)
variable {P : Param} {Q : V → Finset V} {u : V → ℕ} {m : ℕ}

def penaltyUnits (u : V → ℕ) (H L : Finset V) (t : V) :=
  if t ∈ H ∩ L then u t else
    let U := ∑ i ∈ H ∩ L, u i
    if 0 < U then 17*U else 1

theorem penaltyUnits_cast (u : V → ℕ) (H L : Finset V) :
    penalized (fun t => (u t : ℝ)) H L = (fun t => (penaltyUnits u H L t : ℝ)) := by
  funext t
  simp only [penalized,penaltyUnits,Nat.cast_ite,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sum,← Nat.cast_pos (α := ℝ),Nat.cast_sum]

/-- A shared grid for the projection, inflation and actual price-extended
rounding trace of one block. The recorded depth excludes the first probe. -/
def GridBlock (P : Param) (m : ℕ) (g : Geo V) (u : V → ℕ) (I L F : Finset V)
    (k : ℕ) (H : Finset V) (Q : V → Finset V) : Prop :=
  let w := fun t => (u t : ℝ)
  let v := penaltyUnits u H L
  let h := 2*k
  ∃ W : ℕ, ∃ p j x n b,
    let J := retained w H L W
    let D := h*H.card*W
    let E := (h-1)*D
    let y := inflate x (1/(h:ℝ))
    0 < W ∧ PeakPrice g (penalized w H L) H (H ∩ I) F p W ∧
    Solve g (masked w J) H (H ∩ I) J F W h j x n ∧
    GridBox D x ∧ GridBox E y ∧ PrefixGrid P g v m E y ∧
    Parametric.Trace P g (fun t => (v t : ℝ)) y I F H H Q b ∧
    2^n ≤ 2*(h*H.card)+1 ∧ b ≤ H.card

theorem block_grid [Fintype V] (gp : GridParam P m)
    (hk : 1 < k) (cv : Conv g H) (many : 1 < (H ∩ I).card)
    (leg : Mixed.Legal g I L F) (pos : ∀ t ∈ H, t ∈ L → 0 < u t)
    (run : Block P g (fun t => (u t : ℝ)) I L F k H Q) :
    GridBlock P m g u I L F k H Q := by
  obtain ⟨p,W,j,x,n,b,peak,sol,tr⟩ := run
  have inc : H ∩ I ⊆ H := inter_subset_left
  have ne : H.Nonempty := (card_pos.mp (show 0 < (H ∩ I).card by omega)).mono inc
  obtain ⟨U,hU⟩ := (MixedPrice.integer_peak peak cv inc pos).2
  subst W
  have hu : 0 < U := Nat.cast_pos.mp peak.pos
  have hh : 1 < 2*k := by omega
  obtain ⟨box,infl,grid⟩ := solve_grid gp ne inc hh hu sol
  have hp : ∀ t ∈ H, t ∈ L → (0:ℝ) < (u t:ℝ) := fun t ht hl => Nat.cast_pos.mpr (pos t ht hl)
  have keep := peak.keep inc (show (H ∩ I) ∩ F ⊆ L from inter_subset_right.trans leg.allowed)
    (fun t ht hl => show penalized (fun v => (u v:ℝ)) H L t = (u t:ℝ) from
      ite_eq_left (mem_inter.mpr ⟨ht,hl⟩))
  have fy := (check_pass keep (mask_nn _ (fun t => Nat.cast_nonneg (u t))) hh (accepted sol)).1
  have f : P12.Rows g (penalized (fun t => (u t:ℝ)) H L)
      (inflate x (1/((2*k:ℕ):ℝ))) (H ∩ I) :=
    ⟨MixedPrice.penalized_pos hp,fy.nn,fy.sep⟩
  have count := (Parametric.trace_sound f cv Subset.rfl fy.diag tr).2.1
  rw [penaltyUnits_cast] at tr
  exact ⟨U,p,j,x,n,b,hu,peak,sol,box,infl,grid _,tr,probe_bound sol,count⟩

variable [Fintype V]

/-- The grid certificates use the same continuation family and the same
path queries as the run on integer units. -/
def IntegerRun (P : Param) (m : ℕ) (g : Geo V) (u : V → ℕ) (I L F : Finset V)
    (k : ℕ) (Q : V → Finset V) : Prop :=
  let w := fun t => (u t : ℝ)
  let Z := L.filter fun t => w t = 0
  ∃ T, Scan g T univ Z Q ∧ ∀ H ∈ groups g univ Z,
    if 1 < (H ∩ I).card then GridBlock P m g u I L F k H (T H)
    else ∀ i ∈ H ∩ I, T H i = if i ∈ F then {i} else ∅

theorem integer_grid (gp : GridParam P m) (hk : 1 < k) (cv : Conv g univ)
    (leg : Mixed.Legal g I L F) (run : Run P g (fun t => (u t : ℝ)) I L F k Q) :
    IntegerRun P m g u I L F k Q := by
  obtain ⟨T,sc,h⟩ := run
  refine ⟨T,sc,fun H hH => ?_⟩
  obtain ⟨_,ch,_,dis,_⟩ := (groups_iff cv).mp hH
  have record := h H hH
  have hp := block_pos (fun t => Nat.cast_nonneg (u t)) dis
  split
  · next many =>
    rw [ite_eq_left many] at record
    exact block_grid gp hk ch many leg (fun t ht hl => Nat.cast_pos.mp (hp t ht hl)) record
  · next few => rwa [ite_eq_right few] at record

theorem rational_param {G : SimpleGraph V} (h : G.IsTree)
    (p d : V → ℕ) (hd : ∀ t, 0 < d t) (leg : Mixed.Legal (treeGeo h) I L F)
    (hk : 1 < k) (small : P.factor < 17) (gp : GridParam P m) :
    ∃ Q, IntegerRun P m (treeGeo h) (clearedPrice p d) I L F k Q ∧
      Mixed.Policy (treeGeo h) I L F univ Q ∧
      Mixed.peak I (rationalPrice p d) Q ≤ (P.factor * matrixFactor k) *
        Mixed.LP (treeGeo h) I L F (rationalPrice p d) ∧
      Mixed.peak I (rationalPrice p d) Q ≤ (P.factor * matrixFactor k) *
        Mixed.OPT (treeGeo h) I L F (rationalPrice p d) := by
  have hn (t : V) : 0 ≤ rationalPrice p d t := by unfold rationalPrice; positivity
  let u := fun t => (clearedPrice p d t : ℝ)
  have hu : ∀ t, 0 ≤ u t := fun t => Nat.cast_nonneg _
  have hc : 0 < (priceDenominator d : ℝ) := Nat.cast_pos.mpr (priceDenominator_pos d hd)
  have eq : ∀ t, u t = (priceDenominator d:ℝ) * rationalPrice p d t := clearedPrice_eq p d hd
  obtain ⟨Q,run⟩ := run_total P hk (tree_conv h) hu leg
  obtain ⟨pol,bound,fee⟩ := run_cost small hk (tree_conv h) hu leg run
  rw [Mixed.scale_peak I Q hc eq,Mixed.scale_lp hn leg hc eq,mul_left_comm (P.factor * matrixFactor k)] at bound
  rw [Mixed.scale_peak I Q hc eq,Mixed.scale_opt (tree_conv h) leg hc eq,
    mul_left_comm (P.factor * matrixFactor k)] at fee
  exact ⟨Q,integer_grid gp hk (tree_conv h) leg run,pol,
    le_of_mul_le_mul_left bound hc,le_of_mul_le_mul_left fee hc⟩

end TreeSearch.Projected

#print axioms TreeSearch.Projected.penaltyUnits
#print axioms TreeSearch.Projected.penaltyUnits_cast
#print axioms TreeSearch.Projected.GridBlock
#print axioms TreeSearch.Projected.block_grid
#print axioms TreeSearch.Projected.IntegerRun
#print axioms TreeSearch.Projected.integer_grid
#print axioms TreeSearch.Projected.rational_param
