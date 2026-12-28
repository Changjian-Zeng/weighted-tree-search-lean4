import TwelveBatch
import StrongGrid
import ScaleSize

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {p : V → ℕ} {w : V → ℝ} {x : V → V → ℝ}
    {K H S : Finset V} {z y : V} {R r : ℝ} {a b q : V → ℝ}
    {D W k j n : ℕ}

theorem outer_grid (hx : ∀ i t, OnGrid D (x i t)) (H K : Finset V) (z i : V) :
    OnGrid D (outer g (fun t => (p t : ℝ)) x H K z i) :=
  grid_row_cost hx i _

/-- The center score is a price, an outside cost or the center's whole row.
This only uses the input denominator. -/
theorem score_grid (hx : ∀ i t, OnGrid D (x i t)) (H K : Finset V) (z : V) :
    OnGrid D (score g (fun t => (p t : ℝ)) x H K z) := by
  let w := fun t => (p t : ℝ)
  have ha : OnGrid D (anchorScore g w x H K z) := by
    have hm : anchorScore g w x H K z ∈ anchorTerms g w x H K z := anchorScore_mem
    rcases mem_insert.mp hm with he|hm
    · rw [he]
      simpa only [mul_one] using (grid_one D).nat_mul (p z)
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    rw [← he]
    exact grid_row_cost hx i _
  unfold score
  rcases le_total (anchorScore g w x H K z) (cost w (x z) H) with h|h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact grid_row_cost hx z _

theorem scale_grid (hx : ∀ i t, OnGrid D (x i t)) (H K : Finset V) :
    OnGrid D (scale g (fun t => (p t : ℝ)) x H K) := by
  by_cases ne : K.Nonempty
  · obtain ⟨c,_,he⟩ := winner (g := g) (w := fun t => (p t : ℝ)) (x := x) (H := H) ne
    rw [← he]
    exact score_grid hx H K c
  · rw [scale,dite_eq_right ne]
    exact grid_zero D

theorem scale_price_cap (g : Geo V) (x : V → V → ℝ) (H : Finset V)
    (ne : K.Nonempty) (top : ∀ t ∈ K, (p t : ℝ) ≤ W) :
    scale g (fun t => (p t : ℝ)) x H K ≤ W := by
  obtain ⟨c,hc,he⟩ := winner (g := g) (w := fun t => (p t : ℝ)) (x := x) (H := H) ne
  exact (le_score.mp he.ge).1.trans (top c hc)

theorem scale_fraction (hx : ∀ i t, OnGrid D (x i t)) (hD : 0 < D)
    (top : ∀ t ∈ K, (p t : ℝ) ≤ W) (f : Rows g (fun t => (p t : ℝ)) x H)
    (cv : Conv g K) (sub : K ⊆ H) (many : 1 < K.card) :
    ∃ m : ℤ, 0 < m ∧ m ≤ ((D*W : ℕ) : ℤ) ∧
      scale g (fun t => (p t : ℝ)) x H K = (m : ℝ) / D := by
  have hp := scale_pos f cv sub many
  have ne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨m,lo,hi,he⟩ := (scale_grid hx H K).bounded_fraction hD hp.le
    (scale_price_cap g x H ne top)
  refine ⟨m,lt_of_le_of_ne lo ?_,hi,he⟩
  intro e
  rw [← e,Int.cast_zero,zero_div] at he
  exact hp.ne' he

theorem third_grid (hR : OnGrid D R) (k : ℕ) : OnGrid (15*D) ((k:ℝ)*R/3) := by
  obtain ⟨m,hm⟩ := hR
  refine ⟨5*(k:ℤ)*m,?_⟩
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← hm]
  norm_num
  ring

theorem price_grid (hR : OnGrid D R) :
    OnGrid (15*D) (7*R/3) ∧ OnGrid (15*D) (10*R/3) ∧ OnGrid (15*D) (20*R/3) := by
  exact ⟨by simpa only [Nat.cast_ofNat] using third_grid hR 7,
    by simpa only [Nat.cast_ofNat] using third_grid hR 10,
    by simpa only [Nat.cast_ofNat] using third_grid hR 20⟩

/-- Saturation supplies one inequality. Feasibility on the same source set
supplies the reverse one for this particular cut. -/
theorem tight_mass_eq (f : Flow S a (arm g z) w) (ht : Tight S (arm g z) w a) :
    ∃ C, Cuts S (arm g z) C ∧ (∑ i ∈ S, a i) = ∑ t ∈ C, w t := by
  obtain ⟨C,hit,fee,_⟩ := cut_of_tight ht
  have cut : Cuts S (arm g z) C := by
    intro i hi
    obtain ⟨t,ht,hm⟩ := hit i hi
    exact ⟨t,hm,ht⟩
  exact ⟨C,cut,le_antisymm (lower_cut f cut) fee⟩

theorem tight_mass_nat (f : Flow S a (arm g z) (fun t => (p t : ℝ)))
    (ht : Tight S (arm g z) (fun t => (p t : ℝ)) a) :
    ∃ m : ℕ, (∑ i ∈ S, a i) = (m : ℝ) := by
  obtain ⟨C,_,he⟩ := tight_mass_eq f ht
  exact ⟨∑ t ∈ C, p t, by rw [he, Nat.cast_sum]⟩

/-- Integer prices force the entire mass below any strict threshold to be
integral. Neither the individual flow entries nor the labels need be integral. -/
theorem PStage.prefix_nat
    (s : PStage g (fun t => (p t : ℝ)) K z q R r a b) (t : ℝ) :
    ∃ m : ℕ, pref (K.erase z) q a t = (m : ℝ) :=
  tight_mass_nat (reduced s.full (filter_subset _ _) (fun _ _ => Subset.rfl)) (s.sat t)

/-- Restricting to a branch preserves saturation because every arm that
uses the saturation witness lies in the same branch. -/
theorem PStage.fan_prefix_nat
    (s : PStage g (fun t => (p t : ℝ)) K z q R r a b) (near : Near g z y) (t : ℝ) :
    ∃ m : ℕ, pref (fan g K z y) q a t = (m : ℝ) := by
  let A := (fan g K z y).filter fun i => q i < t
  let B := (K.erase z).filter fun i => q i < t
  have sub : A ⊆ B := fun _ h =>
    mem_filter.mpr ⟨fan_sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have f : Flow A a (arm g z) (fun t => (p t : ℝ)) :=
    reduced s.full (sub.trans (filter_subset _ _)) (fun _ _ => Subset.rfl)
  refine tight_mass_nat f ?_
  intro i hi
  obtain ⟨v,hv,hs⟩ := s.sat t i (sub hi)
  obtain ⟨him,hiy⟩ := mem_filter.mp (mem_filter.mp hi).1
  obtain ⟨hne,hik⟩ := mem_erase.mp him
  refine ⟨v,hv,hs.trans (le_of_eq (sum_subset sub ?_).symm)⟩
  intro l hl hn
  obtain ⟨hlm,hlt⟩ := mem_filter.mp hl
  exact ite_eq_right fun hv' => hn (mem_filter.mpr
    ⟨mem_filter.mpr ⟨hlm,along_side hik hne near hiy (common_arm hv hv')⟩,hlt⟩)

theorem PStage.success_threshold
    (s : PStage g (fun t => (p t : ℝ)) K z q R r a b)
    (good : ∀ i ∈ K.erase z, q i < r → b i = a i) :
    ∃ m : ℕ, 0 < m ∧ (∑ i ∈ K.erase z, b i) = (m : ℝ) ∧ r = R + (m : ℝ)/5 := by
  obtain ⟨m,hm⟩ := s.prefix_nat r
  rw [s.tr.full_prefix good] at hm
  have hp : 0 < (m : ℝ) := s.tr.positive.trans_eq hm
  exact ⟨m,by exact_mod_cast hp,hm,by linarith [s.tr.total]⟩

/-- The two possible thresholds give one common grid for a stage, even
when the full allocation has irrational splits within equal labels. -/
theorem PStage.grid (s : PStage g (fun t => (p t : ℝ)) K z q R r a b)
    (hR : OnGrid D R) : OnGrid (15*D) r := by
  rcases s.tr.outcome with good|bad
  · obtain ⟨m,_,_,he⟩ := s.success_threshold good
    obtain ⟨u,hu⟩ := hR
    refine ⟨15*u + 3*(D:ℤ)*m,?_⟩
    rw [he, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, ← hu]
    norm_num
    ring
  · rw [bad.1]
    exact (price_grid hR).1

theorem PStage.mass_grid (s : PStage g (fun t => (p t : ℝ)) K z q R r a b)
    (hR : OnGrid D R) : OnGrid (15*D) (∑ i ∈ K.erase z, b i) := by
  rcases s.tr.outcome with good|bad
  · obtain ⟨m,_,he,_⟩ := s.success_threshold good
    rw [he]
    simpa only [mul_one] using (grid_one (15*D)).nat_mul m
  · rw [bad.2]
    exact (price_grid hR).2.2

/-- A positive threshold has a numerator at most 35DW at denominator 15D
when the original scale is at most W. -/
theorem PStage.fraction (s : PStage g (fun t => (p t : ℝ)) K z q R r a b)
    (hR : OnGrid D R) (hD : 0 < D) (hr : 0 < R) (top : R ≤ (W : ℝ)) :
    ∃ m : ℤ, 0 < m ∧ m ≤ ((35*D*W : ℕ) : ℤ) ∧
      r = (m : ℝ) / ((15*D : ℕ) : ℝ) := by
  obtain ⟨m,hm⟩ := s.grid hR
  have hd : 0 < ((15*D : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 15) hD
  have hp : 0 < (m : ℝ) := (mul_pos hd (hr.trans s.tr.lo)).trans_eq hm
  have hu : (m : ℝ) ≤ ((35*D*W : ℕ) : ℝ) := by
    rw [← hm]
    refine (mul_le_mul_of_nonneg_left
      (s.tr.hi.trans (by linarith : 7*R/3 ≤ 7*(W:ℝ)/3)) hd.le).trans ?_
    push_cast
    exact le_of_eq (by ring)
  exact ⟨m,by exact_mod_cast hp,by exact_mod_cast hu,
    (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans hm)⟩

/-- Apply the numerator estimate directly at the recomputed maximum score. -/
theorem PStage.scale_fraction (hx : ∀ i t, OnGrid D (x i t)) (hD : 0 < D)
    (top : ∀ t ∈ K, (p t : ℝ) ≤ W) (f : Rows g (fun t => (p t : ℝ)) x H)
    (cv : Conv g K) (sub : K ⊆ H) (many : 1 < K.card)
    (s : PStage g (fun t => (p t : ℝ)) K z q
      (scale g (fun t => (p t : ℝ)) x H K) r a b) :
    ∃ m : ℤ, 0 < m ∧ m ≤ ((35*D*W : ℕ) : ℤ) ∧
      r = (m : ℝ) / ((15*D : ℕ) : ℝ) :=
  s.fraction (scale_grid hx H K) hD (scale_pos f cv sub many)
    (scale_price_cap g x H (card_pos.mp (by omega)) top)

/-- A single denominator serves every reference set and every active set
of the rounding phase, including every stage of a walk. -/
structure PrefixGrid (g : Geo V) (p : V → ℕ) (D : ℕ) (x : V → V → ℝ) : Prop where
  pos : 0 < D
  rows : ∀ i S, OnGrid D (cost (fun t => (p t : ℝ)) (x i) S)
  labels : ∀ H K z i, OnGrid D (outer g (fun t => (p t : ℝ)) x H K z i)
  scores : ∀ H K z, OnGrid D (score g (fun t => (p t : ℝ)) x H K z)
  scales : ∀ H K, OnGrid D (scale g (fun t => (p t : ℝ)) x H K)
  prices : ∀ H K,
    let R := scale g (fun t => (p t : ℝ)) x H K
    OnGrid (15*D) (7*R/3) ∧ OnGrid (15*D) (10*R/3) ∧ OnGrid (15*D) (20*R/3)
  stages : ∀ H K z r a b,
    let w := fun t => (p t : ℝ)
    PStage g w K z (outer g w x H K z) (scale g w x H K) r a b →
      OnGrid (15*D) r ∧ OnGrid (15*D) (∑ i ∈ K.erase z, b i)

theorem prefix_grid (hx : ∀ i t, OnGrid D (x i t)) (hD : 0 < D) : PrefixGrid g p D x := by
  refine ⟨hD,grid_row_cost hx,outer_grid hx,score_grid hx,scale_grid hx,?_,?_⟩
  · exact fun H K => price_grid (scale_grid hx H K)
  · intro H K z r a b w s
    have hR := scale_grid (g := g) (p := p) hx H K
    exact ⟨s.grid hR,s.mass_grid hR⟩

/-- The solver's saved matrix, its inflation and every subsequent threshold
have fixed denominators. No hypothesis about the number of calls is needed. -/
theorem solve_prefix_grid (ne : H.Nonempty) (hk : 1 < k) (hW : 0 < W)
    (run : Solve g (fun t => (p t : ℝ)) H W k j x n) :
    let D := k*H.card*W
    let D' := (k-1)*D
    let y := inflate x (1/(k:ℝ))
    GridBox D x ∧ GridBox D' y ∧ PrefixGrid g p D' y := by
  have hx := grid_trial ne hk hW (accepted run) (grid_seed _)
  have hy := grid_inflate hk hx
  have hd := Nat.mul_pos (Nat.sub_pos_of_lt hk)
    (Nat.mul_pos (Nat.mul_pos (lt_trans Nat.zero_lt_one hk) (card_pos.mpr ne)) hW)
  exact ⟨hx,hy,prefix_grid (fun i t => (hy i t).2.2) hd⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.outer_grid
#print axioms TreeSearch.P12.score_grid
#print axioms TreeSearch.P12.scale_grid
#print axioms TreeSearch.P12.scale_price_cap
#print axioms TreeSearch.P12.scale_fraction
#print axioms TreeSearch.P12.third_grid
#print axioms TreeSearch.P12.price_grid
#print axioms TreeSearch.P12.tight_mass_eq
#print axioms TreeSearch.P12.tight_mass_nat
#print axioms TreeSearch.P12.PStage.prefix_nat
#print axioms TreeSearch.P12.PStage.fan_prefix_nat
#print axioms TreeSearch.P12.PStage.success_threshold
#print axioms TreeSearch.P12.PStage.grid
#print axioms TreeSearch.P12.PStage.mass_grid
#print axioms TreeSearch.P12.PStage.fraction
#print axioms TreeSearch.P12.PStage.scale_fraction
#print axioms TreeSearch.P12.PrefixGrid
#print axioms TreeSearch.P12.prefix_grid
#print axioms TreeSearch.P12.solve_prefix_grid
