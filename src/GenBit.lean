import PrefixSearch

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12

variable {V : Type} {g : Geo V} {G : SimpleGraph V} {p : V → ℕ}
    {A : Finset V} {E U k n b : ℕ} {x : V → V → ℝ} {Q : V → Finset V}

/-- Bounds in the original integer price units. An inflation denominator
may use clipped prices even though the row labels and stages do not. -/
def PrefixSize (g : Geo V) (p : V → ℕ) (A : Finset V)
    (E U : ℕ) (x : V → V → ℝ) : Prop :=
  let w := fun t => (p t : ℝ)
  0 < E ∧ ∀ H K, H ⊆ A → K ⊆ H → K.Nonempty →
    (∀ z i, ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((E*A.card*U : ℕ) : ℤ) ∧
      outer g w x H K z i = (m : ℝ) / E) ∧
    ∀ z q r a d, PStage g w K z q (scale g w x H K) r a d →
      (∃ m : ℤ, 0 < m ∧ m ≤ ((35*E*U : ℕ) : ℤ) ∧ r = (m : ℝ) / ((15*E : ℕ) : ℝ)) ∧
      (∃ m : ℤ, 0 < m ∧ m ≤ ((100*E*U : ℕ) : ℤ) ∧
        (∑ i ∈ K.erase z, d i) = (m : ℝ) / ((15*E : ℕ) : ℝ))

theorem prefix_size (box : GridBox E x) (he : 0 < E)
    (top : ∀ t ∈ A, p t ≤ U) : PrefixSize g p A E U x := by
  have hu (t) (ht : t ∈ A) : (p t : ℝ) ≤ U := by exact_mod_cast top t ht
  refine ⟨he, fun H K hH hK ne => ⟨fun _ i => box.row_fraction he hu i
    (sdiff_subset.trans hH), ?_⟩⟩
  intro z q r a d s
  have grid := scale_grid (g := g) (p := p) (fun i t => (box i t).2.2) H K
  have cap := scale_price_cap g x H ne (fun t ht => hu t (hH (hK ht)))
  refine ⟨s.fraction grid he (by linarith only [s.tr.lo,s.tr.hi]) cap,?_⟩
  obtain ⟨m,hm⟩ := s.mass_grid grid
  have hd : 0 < ((15*E : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 15) he
  have hp := (mul_pos hd s.tr.positive).trans_eq hm
  have bound : (m : ℝ) ≤ ((100*E*U : ℕ) : ℝ) := by
    rw [← hm]
    refine (mul_le_mul_of_nonneg_left
      (s.tr.cap.trans (by linarith : _ ≤ 20*(U:ℝ)/3)) hd.le).trans ?_
    push_cast
    exact le_of_eq (by ring)
  exact ⟨m,by exact_mod_cast hp,by exact_mod_cast bound,
    (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans hm)⟩

/-- The matrix and policy are the ones selected by the identification
run. Only the common denominator depends on the clipped peak W. -/
theorem free_prefix_size (h : G.IsTree) (run : FreeUnitsBlock h p A k n b Q)
    (top : ∀ t ∈ A, p t ≤ U) :
    let w := fun t => (p t : ℝ)
    ∃ (W : ℕ), ∃ j x,
      let E := (k-1)*(k*A.card*W)
      let y := freeMatrix G w A k x
      0 < W ∧ W ≤ U ∧ Peak (posStar G w A) A W ∧
      FreeSolve (treeGeo h) (posStar G w A) A W k j x n ∧
      Trace (treeGeo h) (blockPrice w A) y false A A Q b ∧
      PrefixSize (treeGeo h) (blockPriceNat p A) A E U y := by
  obtain ⟨W,j,x,hW,peak,s,_,_,_,box,_,pg,_,tr,_⟩ := run
  obtain ⟨t,ht,eq⟩ := peak.1
  have hw : (W:ℝ) ≤ (p t:ℝ) := eq.ge.trans (posStar_le_self ht)
  refine ⟨W,j,x,hW,le_trans (by exact_mod_cast hw) (top t ht),peak,s,tr,
    prefix_size box pg.pos ?_⟩
  intro i hi
  simpa only [blockPriceNat,ite_eq_left hi] using top i hi

/-- Binary lengths with k ≤ 2^j, block size ≤ 2^m and original prices
at most 2^l. The last inequality also dominates the threshold numerator. -/
theorem prefix_bits {W j m l : ℕ} (hk : k ≤ 2^j) (hn : n ≤ 2^m)
    (hW : W ≤ U) (hu : U ≤ 2^l) (he : E ≤ (k-1)*(k*n*W)) :
    15*E < 2^(4+j+j+m+l) ∧ E*n*U < 2^(1+j+j+m+m+l+l) ∧
      100*E*U < 2^(7+j+j+m+l+l) := by
  have e : E ≤ 2^(j+j+m+l) := by
    rw [add_assoc j j m,add_assoc j (j+m) l,pow_add,pow_add,pow_add]
    exact he.trans (Nat.mul_le_mul ((Nat.sub_le k 1).trans hk)
      (Nat.mul_le_mul (Nat.mul_le_mul hk hn) (hW.trans hu)))
  constructor
  · rw [show 4+j+j+m+l = 4+(j+j+m+l) by omega,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ e)
      (Nat.mul_lt_mul_of_pos_right (by decide : 15 < 2^4) (by positivity))
  constructor
  · have f := Nat.mul_le_mul (Nat.mul_le_mul e hn) hu
    rw [← pow_add, ← pow_add] at f
    exact f.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  · rw [show 7+j+j+m+l+l = 7+((j+j+m+l)+l) by omega,pow_add,pow_add, mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul e hu))
      (Nat.mul_lt_mul_of_pos_right (by decide : 100 < 2^7) (by positivity))

end TreeSearch.P12

#print axioms TreeSearch.P12.PrefixSize
#print axioms TreeSearch.P12.prefix_size
#print axioms TreeSearch.P12.free_prefix_size
#print axioms TreeSearch.P12.prefix_bits
