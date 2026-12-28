import MixPriceUnique

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.MixedPrice
open TreeSearch.P12
attribute [local instance] TreeSearch.P12.capDec
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {I K H F S C : Finset V} {z i j l : V} {a : V → ℝ} {D P U : ℝ}


variable {J L : Finset V} {u : V → ℕ} {p : V → ℝ} {W : ℝ}

/-- With integral input, every price label is an integer. Equality to
the cost of a cut suffices, regardless of the individual packed amounts. -/
theorem Price.natural (h : Price g w K I F z P)
    (hw : ∀ t, 0 < w t) (integer : ∀ t ∈ K, ∃ m : ℕ, w t = (m : ℝ))
    (cv : Conv g K) (inc : I ⊆ K) (hz : z ∈ K) :
    ∃ m : ℕ, P = (m : ℝ) := by
  rcases lt_or_eq_of_le h.no_larger with exp|eq
  · obtain ⟨C,sub,_,fee⟩ := h.replace hw cv inc hz exp
    let m := fun t => if ht : t ∈ K then (integer t ht).choose else 0
    refine ⟨∑ t ∈ C, m t,?_⟩
    rw [← fee,Nat.cast_sum]
    refine sum_congr rfl fun t ht => ?_
    have hK := (mem_erase.mp (sub ht)).2
    unfold m
    rw [dite_eq_left hK]
    exact (integer t hK).choose_spec
  rw [eq]
  exact integer z hz

theorem integer_peak
    (h : PeakPrice g (penalized (fun t => (u t : ℝ)) K L) K I F p W)
    (cv : Conv g K) (inc : I ⊆ K) (pos : ∀ t ∈ K, t ∈ L → 0 < u t) :
    (∀ t ∈ K, ∃ m : ℕ, p t = (m : ℝ)) ∧ ∃ m : ℕ, W = (m : ℝ) := by
  let w := penalized (fun t => (u t : ℝ)) K L
  have hw : ∀ t, 0 < w t :=
    penalized_pos fun t ht hl => Nat.cast_pos.mpr (pos t ht hl)
  have integer : ∀ t ∈ K, ∃ m : ℕ, w t = (m : ℝ) := by
    intro t _
    unfold w penalized
    split
    · exact ⟨u t,rfl⟩
    · dsimp only
      split
      · exact ⟨17 * ∑ z ∈ K ∩ L, u z, by push_cast; rfl⟩
      · exact ⟨1,by simp⟩
  have hp := fun t ht => (h.labels t ht).natural hw integer cv inc ht
  obtain ⟨z,hz,eq⟩ := h.attains
  exact ⟨hp,eq ▸ hp z hz⟩

/-- Integral instance of the same peak construction. No approximation
or rounding of the chosen peak is needed for the projection grid. -/
theorem prepare_nat (cv : Conv g K) (inc : I ⊆ K) (many : 1 < I.card)
    (legal : I ∩ F ⊆ L) (pos : ∀ t ∈ K, t ∈ L → 0 < u t) :
    ∃ (W : ℕ) (J : Finset V), 0 < W ∧ J ⊆ K ∩ L ∧ I ∩ F ⊆ J ∧
      (∀ t ∈ J, u t ≤ W) ∧ ∀ x, Mixed.Rows g I L F x →
        (∀ D, (∀ i ∈ I, cost (fun t => (u t : ℝ)) (x i) K ≤ D) → (W : ℝ) ≤ 2*D) ∧
        ∃ y, Mixed.Rows g I J F y ∧ (∀ i t, t ∉ J → y i t = 0) ∧
          (∀ i ∈ I, cost (fun t => (u t : ℝ)) (y i) K ≤ cost (fun t => (u t : ℝ)) (x i) K) := by
  have hw : ∀ t ∈ K, t ∈ L → (0:ℝ) < (u t:ℝ) := fun t ht hl => by exact_mod_cast pos t ht hl
  obtain ⟨_,W,J,h,_,hJ,keep,cap,rest⟩ := prepare_peak cv inc many legal hw
  obtain ⟨m,eq⟩ := (integer_peak h cv inc pos).2
  subst W
  exact ⟨m,J,by exact_mod_cast h.pos,hJ,keep,fun t ht => by exact_mod_cast cap t ht,rest⟩

/-- The retained instance preserves all feasible budget vectors,
not just one optimum value. -/
theorem budget_equivalence (cv : Conv g K) (inc : I ⊆ K) (many : 1 < I.card)
    (legal : I ∩ F ⊆ L) (pos : ∀ t ∈ K, t ∈ L → 0 < w t) :
    ∃ (p : V → ℝ) (W : ℝ), PeakPrice g (penalized w K L) K I F p W ∧
      ∀ b : V → ℝ,
        (∃ x, Mixed.Rows g I L F x ∧ ∀ i ∈ I, cost w (x i) K ≤ b i) ↔
        (∃ y, Mixed.Rows g I (retained w K L W) F y ∧ ∀ i ∈ I, cost w (y i) K ≤ b i) := by
  obtain ⟨p,W,J,h,eq,hJ,_,_,rest⟩ := prepare_peak cv inc many legal pos
  refine ⟨p,W,h,fun b => ?_⟩
  rw [← eq]
  constructor
  · rintro ⟨x,f,cap⟩
    obtain ⟨y,hy,_,bill⟩ := (rest x f).2
    exact ⟨y,hy,fun i hi => (bill i hi).trans (cap i hi)⟩
  · rintro ⟨y,f,cap⟩
    refine ⟨y,⟨f.nn,f.ub,?_,f.diag,f.sep⟩,cap⟩
    exact fun i hi t ht => f.off i hi t (fun hj => ht (mem_inter.mp (hJ hj)).2)

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.Price.natural
#print axioms TreeSearch.MixedPrice.integer_peak
#print axioms TreeSearch.MixedPrice.prepare_nat
#print axioms TreeSearch.MixedPrice.budget_equivalence
