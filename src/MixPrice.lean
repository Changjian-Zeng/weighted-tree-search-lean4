import MixPriceCuts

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


/-- Optional target with an expensive diagonal. Any feasible arm
packing has value at most the cost of that target's row. -/
theorem with_row (f : Rows g w x I) (cv : Conv g K) (inc : I ⊆ K)
    (hz : z ∈ I) (exp : cost w (x z) K < w z)
    (ha : Flow (I.erase z) a (arm g z) w) :
    (∑ i ∈ I.erase z, a i) ≤ cost w (x z) K := by
  have he : cost w (x z) (K.erase z) + w z * x z z = cost w (x z) K :=
    sum_erase_add _ _ (inc hz)
  have hl : w z * x z z ≤ cost w (x z) K :=
    single_le_sum (f := fun t => w t * x z t)
      (fun t _ => mul_nonneg (f.pos t).le (f.nn z t)) (inc hz)
  have hy : 0 < 1 - x z z := by
    by_contra! ht
    nlinarith only [ht, hl, exp, f.pos z]
  have hh : ∀ j ∈ I.erase z, arm g z j ⊆ K.erase z := by
    intro j hj v hv
    exact mem_erase.mpr ⟨(mem_erase.mp hv).1,
      arm_sub cv (inc (mem_erase.mp hj).2) (inc hz) hv⟩
  have hh' : (∑ j ∈ I.erase z, a j) * (1-x z z) ≤ cost w (x z) (K.erase z) := by
    rw [sum_mul]
    apply le_trans _ (pay ha hh (fun u _ => f.nn z u))
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (ha.1 j hj)
    have h := (f.sep j (mem_erase.mp hj).2 z hz (mem_erase.mp hj).1).trans
      (sum_le_sum (fun t _ => min_le_right (x j t) (x z t)))
    rw [← sum_erase_add _ _ (endMem g j z)] at h
    exact sub_le_iff_le_add.mpr h
  apply le_of_mul_le_mul_right _ hy
  exact hh'.trans (by nlinarith only [he,mul_le_mul_of_nonneg_right exp.le (f.nn z z)])

/-- Local price prescription. Only the original weights, region and
requirements are inputs. The non-target clause drops the mass of
one largest branch, measured by a simultaneous maximum packing. -/
inductive Price (g : Geo V) (w : V → ℝ) (K I F : Finset V) (z : V) : ℝ → Prop where
  | forced (hi : z ∈ I) (hf : z ∈ F) : Price g w K I F z (w z)
  | free (hi : z ∈ I) (hf : z ∉ F) {a : V → ℝ}
      (arms : Packed g w (I.erase z) z a) :
      Price g w K I F z (min (w z) (∑ i ∈ I.erase z, a i))
  | outside (out : z ∉ I) {a : V → ℝ} (arms : Packed g w I z a)
      (l : V) (hl : l ∈ I)
      (big : ∀ i ∈ I, mass I (side g K z) a i ≤ mass I (side g K z) a l) :
      Price g w K I F z (min (w z) (∑ j ∈ other I (side g K z) l, a j))

theorem price_exists (g : Geo V) (hw : ∀ t, 0 < w t) (K F : Finset V)
    (ne : I.Nonempty) (z : V) : ∃ p, Price g w K I F z p := by
  by_cases hi : z ∈ I
  · by_cases hf : z ∈ F
    · exact ⟨_,.forced hi hf⟩
    obtain ⟨a,ha⟩ := packed_exists g hw (notMem_erase z I)
    exact ⟨_,.free hi hf ha⟩
  obtain ⟨a,ha⟩ := packed_exists g hw hi
  obtain ⟨l,hl,big⟩ := exists_max_image I (mass I (side g K z) a) ne
  exact ⟨_,.outside hi ha l hl big⟩

theorem Price.no_larger (h : Price g w K I F z P) : P ≤ w z := by
  cases h with
  | forced => exact le_rfl
  | free | outside => exact min_le_left _ _

theorem Price.required (h : Price g w K I F z P) (hi : z ∈ I) (hf : z ∈ F) :
    P = w z := by
  cases h with
  | forced => rfl
  | free _ hn => exact (hn hf).elim
  | outside hn => exact (hn hi).elim

/-- Replacing a costly column by the certified cut preserves each target pair. -/
theorem Price.replace (h : Price g w K I F z P) (hw : ∀ t, 0 < w t)
    (cv : Conv g K) (inc : I ⊆ K) (hz : z ∈ K) (exp : P < w z) :
    ∃ C, C ⊆ K.erase z ∧ Replaces g I z C ∧ (∑ t ∈ C, w t) = P := by
  cases h with
  | forced => exact (lt_irrefl _ exp).elim
  | free hi _ ha =>
    obtain ⟨C,sub,hc,eq⟩ := ha.dual hw
    refine ⟨C,?_,replace_all hc,eq.trans (min_eq_right ((min_lt_iff.mp exp).resolve_left
      (lt_irrefl _)).le).symm⟩
    intro t ht
    obtain ⟨i,hi,onArm⟩ := mem_biUnion.mp (sub ht)
    exact mem_erase.mpr ⟨(mem_erase.mp onArm).1,arm_sub cv (inc (mem_erase.mp hi).2) hz onArm⟩
  | outside out ha l =>
    obtain ⟨C,sub,hc,eq⟩ := without_row_cut ha hw cv inc hz out l
    exact ⟨C,sub,hc,eq.trans (min_eq_right ((min_lt_iff.mp exp).resolve_left
      (lt_irrefl _)).le).symm⟩

/-- The price labels in a trimmed region are positive. Without trimming
the premise below holds at every target whenever there are two targets. -/
theorem Price.positive (h : Price g w K I F z P) (hw : ∀ t, 0 < w t)
    (cv : Conv g K) (inc : I ⊆ K) (hz : z ∈ K)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (onPath : z ∈ g.p i j) : 0 < P := by
  rcases lt_or_eq_of_le h.no_larger with exp|eq
  · obtain ⟨C,_,hit,fee⟩ := h.replace hw cv inc hz exp
    obtain ⟨t,_,ht⟩ := hit i hi j hj ne onPath
    rw [← fee]
    exact sum_pos (fun v _ => hw v) ⟨t,ht⟩
  exact eq.symm ▸ hw z

/-- Lemma 31 with an arbitrary feasible row budget. In particular the
matrix need not attain its minimum. -/
theorem Price.bound (h : Price g w K I F z P) (cv : Conv g K)
    (inc : I ⊆ K) (hz : z ∈ K) (f : Rows g w x I)
    (diag : ∀ i ∈ I, i ∈ F → x i i = 1) (cap : ∀ i ∈ I, cost w (x i) K ≤ D) :
    P ≤ if z ∈ I then D else 2*D := by
  cases h with
  | forced hi hf =>
    rw [ite_eq_left hi]
    have bill := f.mono z (singleton_subset_iff.mpr hz)
    simpa only [cost,sum_singleton,diag z hi hf,mul_one] using bill.trans (cap z hi)
  | free hi _ ha =>
    rw [ite_eq_left hi]
    rcases le_or_gt (w z) D with easy|exp
    · exact (min_le_left _ _).trans easy
    exact (min_le_right _ _).trans ((with_row f cv inc hi
      ((cap z hi).trans_lt exp) ha.flow).trans (cap z hi))
  | outside out ha l hl big =>
    rw [ite_eq_right out]
    have hd : 0 ≤ D :=
      (sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn l t)).trans (cap l hl)
    exact without_row f cv inc hz out ha.flow big cap hd

end TreeSearch.MixedPrice

#print axioms TreeSearch.MixedPrice.with_row
#print axioms TreeSearch.MixedPrice.Price
#print axioms TreeSearch.MixedPrice.price_exists
#print axioms TreeSearch.MixedPrice.Price.no_larger
#print axioms TreeSearch.MixedPrice.Price.required
#print axioms TreeSearch.MixedPrice.Price.replace
#print axioms TreeSearch.MixedPrice.Price.positive
#print axioms TreeSearch.MixedPrice.Price.bound
