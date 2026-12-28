import MixBlock
import GenTuning
import MixLiftScan

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Projected
variable {V : Type} {g : Geo V} {w : V → ℝ} {H I J F L : Finset V} {W B δ η : ℝ}
    {x y d : V → V → ℝ} {B₀ D : ℝ} {k j n l h : ℕ} {best : V → V → ℝ}

open TreeSearch.Parametric (Param)
variable [Fintype V] {P : Param} {Q : V → Finset V}

/-- A trace records the initial zero scan, the terminal action on every
singleton and the complete local solver relation on every active block. -/
def Run (P : Param) (g : Geo V) (w : V → ℝ) (I L F : Finset V)
    (k : ℕ) (Q : V → Finset V) : Prop :=
  let Z := L.filter fun t => w t = 0
  ∃ T, Scan g T univ Z Q ∧ ∀ H ∈ groups g univ Z,
    if 1 < (H ∩ I).card then Block P g w I L F k H (T H)
    else ∀ i ∈ H ∩ I, T H i = if i ∈ F then {i} else ∅

omit [Fintype V] in
theorem block_pos (hw : ∀ t, 0 ≤ w t) (dis : Disjoint H (L.filter fun t => w t = 0)) :
    ∀ t ∈ H, t ∈ L → 0 < w t := fun t ht hl =>
  lt_of_le_of_ne (hw t) (fun e => disjoint_left.mp dis ht (mem_filter.mpr ⟨hl,e.symm⟩))

theorem run_total (P : Param) (hk : 1 < k) (cv : Conv g univ)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal g I L F) :
    ∃ Q, Run P g w I L F k Q := by
  let Z := L.filter fun t => w t = 0
  have rep (H : Finset V) : ∃ U, H ∈ groups g univ Z →
      if 1 < (H ∩ I).card then Block P g w I L F k H U
      else ∀ i ∈ H ∩ I, U i = if i ∈ F then {i} else ∅ := by
    by_cases h : H ∈ groups g univ Z
    · obtain ⟨_,ch,_,dis,_⟩ := (groups_iff cv).mp h
      by_cases many : 1 < (H ∩ I).card
      · obtain ⟨Q,b⟩ := block_total P hk ch hw leg (block_pos hw dis) many
        exact ⟨Q,fun _ => by rw [ite_eq_left many]; exact b⟩
      exact ⟨fun i => if i ∈ F then {i} else ∅,fun _ => by rw [ite_eq_right many]; exact fun _ _ => rfl⟩
    exact ⟨fun _ => ∅,fun hh => (h hh).elim⟩
  let T := fun H => (rep H).choose
  obtain ⟨Q,sc⟩ := scan_total g T univ Z
  exact ⟨Q,T,sc,fun H => (rep H).choose_spec⟩

theorem one_le_ratio (P : Param) (hk : 1 < k) : 1 ≤ P.factor * matrixFactor k := by
  have a : (1:ℝ) < k := by exact_mod_cast hk
  apply one_le_mul_of_one_le_of_one_le P.one_le
  rw [matrixFactor,le_div_iff₀ (sub_pos.mpr a)]
  linarith

/-- Every admissible run works, independently of the comparison matrix
and of the choice of a violation at a projection step. -/
theorem run_sound (small : P.factor < 17) (hk : 1 < k) (cv : Conv g univ)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal g I L F)
    (run : Run P g w I L F k Q) (f : Mixed.Rows g I L F x)
    (cap : ∀ i ∈ I, cost w (x i) univ ≤ D) :
    Mixed.Policy g I L F univ Q ∧
      ∀ i ∈ I, (∑ t ∈ Q i, w t) ≤ (P.factor * matrixFactor k) * D := by
  obtain ⟨T,sc,cert⟩ := run
  let Z := L.filter fun t => w t = 0
  have hz : (∑ t ∈ Z, w t) = 0 := sum_eq_zero fun t ht => (mem_filter.mp ht).2
  have ha := one_le_ratio P hk
  have nn (i) (hi : i ∈ I) : 0 ≤ D :=
    (sum_nonneg fun t _ => mul_nonneg (hw t) (f.nn i t)).trans (cap i hi)
  suffices goal : Mixed.Policy g I L F univ Q ∧
      ∀ i ∈ univ ∩ I, (∑ t ∈ Q i, w t) ≤ (P.factor * matrixFactor k) * D by
    rwa [univ_inter] at goal
  refine Mixed.scan_sound (b := fun _ => (P.factor * matrixFactor k) * D)
    hw cv (filter_subset _ _) sc ?_ ?_
  · intro i hi
    rw [hz]
    exact mul_nonneg (zero_le_one.trans ha) (nn i (mem_inter.mp hi).2)
  intro A sa ca ne dis wh
  have record := cert A ((groups_iff cv).mpr ⟨sa,ca,ne,dis,wh⟩)
  have fa : Mixed.Rows g (A ∩ I) L F x := f.restrict inter_subset_right
  have cb (i) (hi : i ∈ A ∩ I) : cost w (x i) A ≤ D :=
    (sum_le_sum_of_subset_of_nonneg sa (fun t _ _ => mul_nonneg (hw t) (f.nn i t))).trans
      (cap i (mem_inter.mp hi).2)
  rw [hz,sub_zero]
  split at record
  · next many =>
    obtain ⟨pol,fee⟩ := block_sound small hk ca hw leg (block_pos hw dis) many record
    exact ⟨pol,fee x fa D cb⟩
  · next few =>
    rcases (A ∩ I).eq_empty_or_nonempty with he|he
    · exact ⟨Mixed.Policy.empty _ he,by simp [he]⟩
    have one := card_eq_one.mp (le_antisymm (le_of_not_gt few) (card_pos.mpr he))
    obtain ⟨z,hz'⟩ := one
    have hzi : z ∈ A ∩ I := by rw [hz']; exact mem_singleton_self _
    refine ⟨Mixed.Policy.singleton hz' (fun hf => leg.allowed hf) (record z hzi),?_⟩
    intro i hi
    rw [record i hi]
    refine le_trans ?_ (le_mul_of_one_le_left (nn i (mem_inter.mp hi).2) ha)
    split
    · next hf => rw [sum_singleton]; exact (fa.forced_bill hw hi hf).trans (cb i hi)
    rw [sum_empty]
    exact nn i (mem_inter.mp hi).2

theorem run_cost (small : P.factor < 17) (hk : 1 < k) (cv : Conv g univ)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal g I L F) (run : Run P g w I L F k Q) :
    Mixed.Policy g I L F univ Q ∧
    Mixed.peak I w Q ≤ (P.factor * matrixFactor k) * Mixed.LP g I L F w ∧
    Mixed.peak I w Q ≤ (P.factor * matrixFactor k) * Mixed.OPT g I L F w := by
  obtain ⟨hn,x,f,c⟩ := Mixed.lp_attained hw leg
  obtain ⟨pol,bill⟩ := run_sound small hk cv hw leg run f c
  have an := zero_le_one.trans (one_le_ratio P hk)
  have fee := Mixed.peak_le.mpr ⟨mul_nonneg an hn,bill⟩
  have lower := (Parametric.mixed_gap P cv hw leg).2.1
  exact ⟨pol,fee,fee.trans (mul_le_mul_of_nonneg_left lower an)⟩

/-- One fixed rational rounding parameter for all integer accuracy indices.
The local accuracy is 2*k, which permits a peak up to twice the LP value. -/
theorem mixed_param {G : SimpleGraph V} (h : G.IsTree)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal (treeGeo h) I L F) (hk : 1 < k) :
    ∃ Q, Run Param.rational (treeGeo h) w I L F k Q ∧
      Mixed.Policy (treeGeo h) I L F univ Q ∧
      Mixed.peak I w Q ≤ freeFactor k * Mixed.LP (treeGeo h) I L F w ∧
      Mixed.peak I w Q ≤ freeFactor k * Mixed.OPT (treeGeo h) I L F w := by
  obtain ⟨Q,r⟩ := run_total Param.rational hk (tree_conv h) hw leg
  have cost := run_cost (by rw [Param.rational_factor]; norm_num) hk (tree_conv h) hw leg r
  rw [Param.rational_factor] at cost
  exact ⟨Q,r,cost⟩

theorem mixed_12 {G : SimpleGraph V} (h : G.IsTree)
    (hw : ∀ t, 0 ≤ w t) (leg : Mixed.Legal (treeGeo h) I L F) :
    ∃ Q, Run Param.rational (treeGeo h) w I L F 106 Q ∧
      Mixed.Policy (treeGeo h) I L F univ Q ∧
      Mixed.peak I w Q ≤ 12 * Mixed.LP (treeGeo h) I L F w ∧
      Mixed.peak I w Q ≤ 12 * Mixed.OPT (treeGeo h) I L F w := by
  simpa only [freeFactor_12] using mixed_param h hw leg (show 1 < 106 by decide)

end TreeSearch.Projected

#print axioms TreeSearch.Projected.Run
#print axioms TreeSearch.Projected.block_pos
#print axioms TreeSearch.Projected.run_total
#print axioms TreeSearch.Projected.one_le_ratio
#print axioms TreeSearch.Projected.run_sound
#print axioms TreeSearch.Projected.run_cost
#print axioms TreeSearch.Projected.mixed_param
#print axioms TreeSearch.Projected.mixed_12
