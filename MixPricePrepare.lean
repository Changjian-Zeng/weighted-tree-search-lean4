import MixPriceTransfer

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


variable {L J : Finset V} {u p : V → ℝ} {W M : ℝ}

/-- A peak and its labels, chosen from prices alone before any matrix. -/
structure PeakPrice (g : Geo V) (w : V → ℝ) (K I F : Finset V)
    (p : V → ℝ) (W : ℝ) : Prop where
  pos : 0 < W
  labels : ∀ z ∈ K, Price g w K I F z (p z)
  max : ∀ z ∈ K, p z ≤ W
  attains : ∃ z ∈ K, p z = W

theorem peak_exists (cv : Conv g K) (inc : I ⊆ K) (many : 1 < I.card)
    (hw : ∀ t, 0 < w t) (F : Finset V) :
    ∃ p W, PeakPrice g w K I F p W := by
  have ne : I.Nonempty := card_pos.mp (by omega)
  let p := fun v => (price_exists g hw K F ne v).choose
  have hp : ∀ v ∈ K, Price g w K I F v (p v) :=
    fun v _ => (price_exists g hw K F ne v).choose_spec
  obtain ⟨z,hz,hmax⟩ := exists_max_image K p (ne.mono inc)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,neq⟩ := exists_mem_ne many i
  have pos := (hp i (inc hi)).positive hw cv inc (inc hi) hi hj neq.symm (g.left i j)
  exact ⟨p,p z,pos.trans_le (hmax i (inc hi)),hp,hmax,z,hz,rfl⟩

theorem PeakPrice.bound (h : PeakPrice g w K I F p W) (cv : Conv g K)
    (inc : I ⊆ K) (f : Rows g w x I) (diag : ∀ i ∈ I, i ∈ F → x i i = 1)
    (cap : ∀ i ∈ I, cost w (x i) K ≤ D) :
    W ≤ 2*D ∧ (K ⊆ I → W ≤ D) := by
  obtain ⟨z,hz,eq⟩ := h.attains
  have b := (h.labels z hz).bound cv inc hz f diag cap
  rw [eq] at b
  by_cases hi : z ∈ I
  · rw [ite_eq_left hi] at b
    exact ⟨by linarith only [h.pos,b],fun _ => b⟩
  rw [ite_eq_right hi] at b
  exact ⟨b,fun sub => (hi (sub hz)).elim⟩

/-- Retain all and only the available columns at most as expensive
as the peak. -/
def retained (w : V → ℝ) (K L : Finset V) (W : ℝ) :=
  (K ∩ L).filter fun z => w z ≤ W

theorem PeakPrice.keep (h : PeakPrice g u K I F p W) (inc : I ⊆ K)
    (legal : I ∩ F ⊆ L) (same : ∀ z ∈ K, z ∈ L → u z = w z) :
    I ∩ F ⊆ retained w K L W := by
  intro i hi
  obtain ⟨ht,hf⟩ := mem_inter.mp hi
  have eq := (h.labels i (inc ht)).required ht hf
  rw [same i (inc ht) (legal hi)] at eq
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨inc ht,legal hi⟩,eq ▸ h.max i (inc ht)⟩

theorem PeakPrice.destinations (h : PeakPrice g u K I F p W)
    (cv : Conv g K) (inc : I ⊆ K) (hu : ∀ t, 0 < u t)
    (same : ∀ z ∈ K, z ∈ L → u z = w z)
    (high : ∀ z ∈ K, z ∉ L → W < u z) (z : V) (hz : z ∈ K ∩ L) :
    ∃ C, C ⊆ K ∩ retained w K L W ∧ (∑ t ∈ C, w t) ≤ w z ∧
      (z ∈ retained w K L W → z ∈ C) ∧ Replaces g I z C := by
  obtain ⟨hk,hl⟩ := mem_inter.mp hz
  by_cases keep : w z ≤ W
  · refine ⟨{z},singleton_subset_iff.mpr (mem_inter.mpr ⟨hk,
      mem_filter.mpr ⟨hz,keep⟩⟩),by simp,fun _ => mem_singleton_self _,?_⟩
    exact fun _ _ _ _ _ hit => ⟨z,hit,mem_singleton_self z⟩
  have exp := (h.max z hk).trans_lt (lt_of_not_ge keep)
  have exp' : p z < u z := (same z hk hl).symm ▸ exp
  obtain ⟨C,sub,hit,eq⟩ := (h.labels z hk).replace hu cv inc hk exp'
  have small : ∀ t ∈ C, u t ≤ W := fun t ht =>
    (single_le_sum (f := u) (fun j _ => (hu j).le) ht).trans (eq.le.trans (h.max z hk))
  have inside : ∀ t ∈ C, t ∈ L := fun t ht => by
    by_contra hn
    exact (high t (mem_erase.mp (sub ht)).2 hn).not_ge (small t ht)
  have agree : ∀ t ∈ C, u t = w t := fun t ht =>
    same t (mem_erase.mp (sub ht)).2 (inside t ht)
  refine ⟨C,?_,(sum_congr rfl agree).symm.le.trans (eq.le.trans exp.le),
    fun h' => (keep (mem_filter.mp h').2).elim,hit⟩
  intro t ht
  have htK := (mem_erase.mp (sub ht)).2
  exact mem_inter.mpr ⟨htK,mem_filter.mpr ⟨mem_inter.mpr ⟨htK,inside t ht⟩,
    (agree t ht).ge.trans (small t ht)⟩⟩

theorem legal_budget (pos : ∀ t ∈ K, t ∈ L → 0 < w t)
    (f : Mixed.Rows g I L F x) (hi : i ∈ I) :
    cost w (x i) K ≤ ∑ t ∈ K ∩ L, w t := by
  calc
    _ = ∑ t ∈ K ∩ L, w t * x i t := by
      symm
      refine sum_subset inter_subset_left fun t ht hn => ?_
      rw [f.off i hi t (fun hl => hn (mem_inter.mpr ⟨ht,hl⟩)),mul_zero]
    _ ≤ _ := sum_le_sum fun t ht =>
      mul_le_of_le_one_right (pos t (mem_inter.mp ht).1 (mem_inter.mp ht).2).le (f.ub i t)

/-- An unavailable query is more expensive than twice the total price
of all available queries. For a feasible non-singleton block the total
is strictly positive, so the multiplier is exactly seventeen. -/
def penalized (w : V → ℝ) (K L : Finset V) (z : V) : ℝ :=
  if z ∈ K ∩ L then w z else
    let U := ∑ t ∈ K ∩ L, w t
    if 0 < U then 17*U else 1

/-- Peak selection and the set of retained columns precede the universal
quantifier over the feasible matrix. Only legal vertices in the region
need positive prices. The region need not be trimmed. -/
theorem prepare_peak (cv : Conv g K) (inc : I ⊆ K) (many : 1 < I.card)
    (legal : I ∩ F ⊆ L) (pos : ∀ t ∈ K, t ∈ L → 0 < w t) :
    ∃ (p : V → ℝ) (W : ℝ) (J : Finset V), PeakPrice g (penalized w K L) K I F p W ∧
      J = retained w K L W ∧ J ⊆ K ∩ L ∧ I ∩ F ⊆ J ∧
      (∀ t ∈ J, w t ≤ W) ∧ ∀ x, Mixed.Rows g I L F x →
        (∀ D, (∀ i ∈ I, cost w (x i) K ≤ D) → W ≤ 2*D) ∧
        ∃ y, Mixed.Rows g I J F y ∧ (∀ i t, t ∉ J → y i t = 0) ∧
          (∀ i ∈ I, cost w (y i) K ≤ cost w (x i) K) := by
  let U := ∑ t ∈ K ∩ L, w t
  have un : 0 ≤ U := sum_nonneg fun t ht => (pos t (mem_inter.mp ht).1 (mem_inter.mp ht).2).le
  let M := if 0 < U then 17*U else 1
  have hm : 2*U < M := by unfold M; split <;> linarith
  let u := fun t => if t ∈ K ∩ L then w t else M
  have hu : ∀ t, 0 < u t := by
    intro t
    unfold u
    split
    · next ht => exact pos t (mem_inter.mp ht).1 (mem_inter.mp ht).2
    · linarith
  have same : ∀ t ∈ K, t ∈ L → u t = w t := fun _ hk hl =>
    ite_eq_left (mem_inter.mpr ⟨hk,hl⟩)
  obtain ⟨p,W,h⟩ := peak_exists cv inc many hu F
  let J := retained w K L W
  have hJ : J ⊆ K ∩ L := filter_subset _ _
  have keep := h.keep inc legal same
  refine ⟨p,W,J,h,rfl,hJ,keep,fun t ht => (mem_filter.mp ht).2,?_⟩
  intro x f
  have uf : Rows g u x I := ⟨hu,f.nn,f.sep⟩
  have bound : ∀ D, (∀ i ∈ I, cost w (x i) K ≤ D) → W ≤ 2*D := by
    intro D cap
    apply (h.bound cv inc uf f.diag ?_).1
    intro i hi
    apply le_trans _ (cap i hi)
    refine sum_le_sum fun t ht => ?_
    by_cases hl : t ∈ L
    · rw [same t ht hl]
    rw [f.off i hi t hl,mul_zero,mul_zero]
  have high : ∀ z ∈ K, z ∉ L → W < u z := by
    intro z _ hl
    have he : u z = M := ite_eq_right (fun h' => hl (mem_inter.mp h').2)
    rw [he]
    exact (bound U (fun _ hi => legal_budget pos f hi)).trans_lt hm
  have dest := h.destinations cv inc hu same high
  let N := fun z => if hz : z ∈ K ∩ L then (dest z hz).choose else ∅
  have cert : ∀ z ∈ K ∩ L, N z ⊆ K ∩ J ∧ (∑ t ∈ N z, w t) ≤ w z ∧
      (z ∈ J → z ∈ N z) ∧ Replaces g I z (N z) := by
    intro z hz
    unfold N
    rw [dite_eq_left hz]
    exact (dest z hz).choose_spec
  refine ⟨bound,_,column_transfer (N := N) cv inc f
    (fun t ht ht' => (pos t ht (mem_inter.mp (hJ ht')).2).le)
    (fun z hz => (cert z hz).1) (fun z hz => (cert z hz).2.1) ?_
    (fun z hz => (cert z hz).2.2.2)⟩
  intro i hi hf
  have hj := keep (mem_inter.mpr ⟨hi,hf⟩)
  exact (cert i (hJ hj)).2.2.1 hj

/-- Ready-to-use form with an existential peak and set of retained columns. -/
theorem prepare (cv : Conv g K) (inc : I ⊆ K) (many : 1 < I.card)
    (legal : I ∩ F ⊆ L) (pos : ∀ t ∈ K, t ∈ L → 0 < w t) :
    ∃ (W : ℝ) (J : Finset V), 0 < W ∧ J ⊆ K ∩ L ∧ I ∩ F ⊆ J ∧
      (∀ t ∈ J, w t ≤ W) ∧ ∀ x, Mixed.Rows g I L F x →
        (∀ D, (∀ i ∈ I, cost w (x i) K ≤ D) → W ≤ 2*D) ∧
        ∃ y, Mixed.Rows g I J F y ∧ (∀ i t, t ∉ J → y i t = 0) ∧
          (∀ i ∈ I, cost w (y i) K ≤ cost w (x i) K) := by
  obtain ⟨_,W,J,h,_,hJ,keep,cap,rest⟩ := prepare_peak cv inc many legal pos
  exact ⟨W,J,h.pos,hJ,keep,cap,rest⟩

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.PeakPrice
#print axioms TreeSearch.MixedPrice.peak_exists
#print axioms TreeSearch.MixedPrice.PeakPrice.bound
#print axioms TreeSearch.MixedPrice.retained
#print axioms TreeSearch.MixedPrice.PeakPrice.keep
#print axioms TreeSearch.MixedPrice.PeakPrice.destinations
#print axioms TreeSearch.MixedPrice.legal_budget
#print axioms TreeSearch.MixedPrice.penalized
#print axioms TreeSearch.MixedPrice.prepare_peak
#print axioms TreeSearch.MixedPrice.prepare
