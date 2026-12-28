import MixPricePrepare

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


variable {b p q : V → ℝ} {W W' : ℝ}

theorem Packed.value_eq (ha : Packed g w S z a) (hb : Packed g w S z b)
    (hw : ∀ t, 0 < w t) : (∑ i ∈ S, a i) = ∑ i ∈ S, b i := by
  obtain ⟨_,_,ca,ea⟩ := ha.dual hw
  obtain ⟨_,_,cb,eb⟩ := hb.dual hw
  exact le_antisymm ((lower_cut ha.flow cb).trans eb.le) ((lower_cut hb.flow ca).trans ea.le)

/-- The value on a branch is the minimum cost of a cut of its arms
and does not depend on which saturation order was used. -/
theorem Packed.mass_eq (ha : Packed g w S z a) (hb : Packed g w S z b)
    (hw : ∀ t, 0 < w t) (cv : Conv g K) (inc : S ⊆ K) (hz : z ∈ K) (l : V) :
    mass S (side g K z) a l = mass S (side g K z) b l := by
  obtain ⟨_,Ca,_,ca,ea,mina,_⟩ := ha.branch_optimal hw cv inc hz l
  obtain ⟨_,Cb,_,cb,eb,minb,_⟩ := hb.branch_optimal hw cv inc hz l
  exact le_antisymm ((mina Cb cb).trans eb.le) ((minb Ca ca).trans ea.le)

/-- Different maximizing branches can be dropped, with the same remaining price. -/
theorem Packed.omit_eq (ha : Packed g w S z a) (hb : Packed g w S z b)
    (hw : ∀ t, 0 < w t) (cv : Conv g K) (inc : S ⊆ K) (hz : z ∈ K)
    (hi : i ∈ S) (hj : j ∈ S)
    (ma : ∀ v ∈ S, mass S (side g K z) a v ≤ mass S (side g K z) a i)
    (mb : ∀ v ∈ S, mass S (side g K z) b v ≤ mass S (side g K z) b j) :
    (∑ v ∈ other S (side g K z) i, a v) = ∑ v ∈ other S (side g K z) j, b v := by
  have same := ha.mass_eq hb hw cv inc hz
  have eq : mass S (side g K z) a i = mass S (side g K z) b j :=
    le_antisymm ((same i).le.trans (mb i hi)) ((same j).ge.trans (ma j hj))
  have left := split_mass S (side g K z) a i
  rw [eq,ha.value_eq hb hw] at left
  exact add_left_cancel (left.trans (split_mass S (side g K z) b j).symm)

/-- Local price uniqueness holds even at a vertex with no target row. -/
theorem Price.unique (h : Price g w K I F z P) (h' : Price g w K I F z U)
    (hw : ∀ t, 0 < w t) (cv : Conv g K) (inc : I ⊆ K) (hz : z ∈ K) : P = U := by
  cases h with
  | forced hi hf => exact (h'.required hi hf).symm
  | free hi hf ha =>
    cases h' with
    | forced _ hy => exact (hf hy).elim
    | free _ _ hb => rw [ha.value_eq hb hw]
    | outside hn => exact (hn hi).elim
  | outside hn ha _ hi ma =>
    cases h' with
    | forced hy | free hy => exact (hn hy).elim
    | outside _ hb _ hj mb => rw [ha.omit_eq hb hw cv inc hz hi hj ma mb]

/-- The input fixes all labels on the region and the peak. -/
theorem PeakPrice.unique (h : PeakPrice g w K I F p W) (h' : PeakPrice g w K I F q W')
    (hw : ∀ t, 0 < w t) (cv : Conv g K) (inc : I ⊆ K) :
    (∀ z ∈ K, p z = q z) ∧ W = W' := by
  have same := fun z hz => (h.labels z hz).unique (h'.labels z hz) hw cv inc hz
  obtain ⟨i,hi,ei⟩ := h.attains
  obtain ⟨j,hj,ej⟩ := h'.attains
  exact ⟨same,le_antisymm (ei.ge.trans ((same i hi).le.trans (h'.max i hi)))
    (ej.ge.trans ((same j hj).ge.trans (h.max j hj)))⟩

theorem penalized_pos {L : Finset V} (pos : ∀ t ∈ K, t ∈ L → 0 < w t) :
    ∀ t, 0 < penalized w K L t := by
  intro t
  unfold penalized
  split
  · next ht => exact pos t (mem_inter.mp ht).1 (mem_inter.mp ht).2
  · dsimp only
    split
    · next hu => exact mul_pos (by norm_num) hu
    · exact zero_lt_one

/-- The input-only set of retained legal columns is independent of all
choices in the packing, cut extraction and maximization steps. -/
theorem PeakPrice.retained_eq {L : Finset V}
    (h : PeakPrice g (penalized w K L) K I F p W)
    (h' : PeakPrice g (penalized w K L) K I F q W')
    (pos : ∀ t ∈ K, t ∈ L → 0 < w t) (cv : Conv g K) (inc : I ⊆ K) :
    retained w K L W = retained w K L W' := by
  have hw := penalized_pos pos
  rw [(h.unique h' hw cv inc).2]

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.Packed.value_eq
#print axioms TreeSearch.MixedPrice.Packed.mass_eq
#print axioms TreeSearch.MixedPrice.Packed.omit_eq
#print axioms TreeSearch.MixedPrice.Price.unique
#print axioms TreeSearch.MixedPrice.PeakPrice.unique
#print axioms TreeSearch.MixedPrice.penalized_pos
#print axioms TreeSearch.MixedPrice.PeakPrice.retained_eq
