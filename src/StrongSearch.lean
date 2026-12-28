import StrongWork
import ScaleSize
import PriceUnits

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {p : V → ℕ} {H : Finset V}
    {P : V → Finset V} {n b u : ℕ}

/-- Statement for a single positive block at k = 49. The sweep budget uses n
    bisection probes after the first test. The combined recursion has b calls
    and charges u product visits and comparisons to the anchor folds. -/
def BlockCertificate (g : Geo V) (p : V → ℕ) (H : Finset V)
    (P : V → Finset V) (n b u : ℕ) : Prop :=
  let w := fun t => (p t : ℝ)
  ∃ (W : ℕ), ∃ j x, Peak w H W ∧ 0 < W ∧ Solve g w H W 49 j x n ∧
    RoundWork g w (inflate x (1/(49:ℝ))) (scoreCharge g) H H P b u ∧
    StrongGrid g p H W 49 x ∧
    ScaleSize g p H (48*(49*H.card*W)) W (inflate x (1/(49:ℝ))) ∧
    2^n ≤ 2*(49*H.card)+1 ∧ b ≤ H.card ∧
    u ≤ b * (H.card^3+H.card^2) ∧ Search g H P

theorem certify_block {j : ℕ} {W : ℝ} {x : V → V → ℝ}
    (cv : Conv g H) (hp : ∀ t, 0 < p t)
    (top : Peak (fun t => (p t : ℝ)) H W)
    (run : StrongRun g (fun t => (p t : ℝ)) H W 49 j x n P b) :
    ∃ u, BlockCertificate g p H P n b u := by
  have hw (t : V) : 0 < (p t : ℝ) := by exact_mod_cast hp t
  obtain ⟨v,hv,rfl⟩ := top.1
  have ne : H.Nonempty := ⟨v,hv⟩
  have hk : 1 < (49 : ℕ) := by decide
  obtain ⟨cnt,lim,valid,_⟩ := strong_run_sound cv hw ne top hk run
  obtain ⟨u,ann⟩ := run.2.withWork (scoreCharge g)
  have grid := strong_run_grid ne hk (hp v) run
  have size := strong_run_size hp hk top run
  norm_num only [Nat.cast_ofNat] at ann size
  exact ⟨u,p v,j,x,top,hp v,run.1,ann,grid,size,cnt,lim,ann.score_bound Subset.rfl,valid⟩

theorem BlockCertificate.bound (cert : BlockCertificate g p H P n b u) {N : ℕ}
    (hN : H.card ≤ N) : u ≤ b * (N^3+N^2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ub,_⟩ := cert
  exact ub.trans (Nat.mul_le_mul_left b
    (Nat.add_le_add (Nat.pow_le_pow_left hN 3) (Nat.pow_le_pow_left hN 2)))

variable [Fintype V] {G : SimpleGraph V}

/-- Rational hitting. The same policy has the integer computation
    certificate and the approximation in the original units. -/
theorem certified_hit_17 (h : G.IsTree) (p d : V → ℕ)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    let N := Fintype.card V
    let w := rationalPrice p d
    ∃ Q n b u, BlockCertificate (treeGeo h) (clearedPrice p d) univ Q n b u ∧
      (n+1)*(49^2*N^3+1) ≤ (2*(49*N)+1)*(49^2*N^3+1) ∧
      b ≤ N ∧ u ≤ N*(N^3+N^2) ∧ Search (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 17 * OPT h w := by
  have pos (i : V) : 0 < clearedPrice p d i :=
    Nat.mul_pos (hp i) (prod_pos fun t _ => hd t)
  obtain ⟨_,_,_,n,Q,b,top,run,checks,calls,valid,_,pay⟩ := strong_rational_tree_search_17 h p d hp hd
  obtain ⟨u,cert⟩ := certify_block (tree_conv h) pos top run
  exact ⟨Q,n,b,u,cert,checks,calls,(cert.bound (card_univ.le)).trans
    (Nat.mul_le_mul_right _ calls),valid,pay⟩

/-- Rational identification with zero prices. Every charged run is attached
    to the original free scan through the block policy that it pays for.
    The three sums count only active components. -/
theorem certified_identification_34 (h : G.IsTree) (p d : V → ℕ) (hd : ∀ i, 0 < d i) :
    let N := Fintype.card V
    let w := rationalPrice p d
    let a := clearedPrice p d
    ∃ (n b u : Finset V → ℕ) (T : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w, ∃ P,
        BlockCertificate (treeGeo h) (posStarNat G a A) A P (n A) (b A) (u A) ∧
        SearchId (treeGeo h) A (T A) ∧
        ∀ i ∈ A, (∑ t ∈ T A i, (a t : ℝ)) ≤ ∑ t ∈ P i, (posStarNat G a A t : ℝ)) ∧
      (∑ A ∈ activeBlocks h w, (n A+1)*(49^2*A.card^3+1)) ≤
        (2*(49*N)+1)*(49^2*N^3+1) ∧
      (∑ A ∈ activeBlocks h w, b A) ≤ N ∧
      (∑ A ∈ activeBlocks h w, u A) ≤ N*(N^3+N^2) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then T A else fun _ => ∅)
        univ (zeroVerts w) Q ∧ SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  let a := clearedPrice p d
  let w := rationalPrice p d
  let N := Fintype.card V
  obtain ⟨n,b,T,Q,blocks,checks,calls,sc,valid,_,pay⟩ :=
    strong_rational_identification_34 h p d hd
  have hw (i : V) : 0 ≤ w i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have D : 0 < (priceDenominator d : ℝ) := by exact_mod_cast priceDenominator_pos d hd
  have pick (A : Finset V) : ∃ u, A ∈ activeBlocks h w → ∃ P,
      BlockCertificate (treeGeo h) (posStarNat G a A) A P (n A) (b A) u ∧
      SearchId (treeGeo h) A (T A) ∧
      ∀ i ∈ A, (∑ t ∈ T A i, (a t : ℝ)) ≤ ∑ t ∈ P i, (posStarNat G a A t : ℝ) := by
    by_cases ha : A ∈ activeBlocks h w
    · obtain ⟨W,j,x,P,top,run,ok,restore⟩ := blocks A ha
      obtain ⟨cv,many,_,pos⟩ := activeBlocks_props h ha
      have hpos (t : V) (ht : t ∈ A) : 0 < a t := by
        have e : 0 < (clearedPrice p d t : ℝ) := by
          rw [clearedPrice_eq p d hd]
          exact mul_pos D (pos hw t ht)
        exact_mod_cast e
      have eq : (fun t => (posStarNat G a A t : ℝ)) = posStar G (fun t => (a t : ℝ)) A :=
        funext (posStarNat_cast G a A)
      change Peak (posStar G (fun t => (a t : ℝ)) A) A W at top
      change StrongRun _ (posStar G (fun t => (a t : ℝ)) A) A _ _ _ _ _ _ _ at run
      rw [← eq] at top run
      obtain ⟨u,cert⟩ := certify_block cv (posStarNat_pos h cv many hpos) top run
      refine ⟨u,fun _ => ⟨P,cert,ok,?_⟩⟩
      intro i hi
      simpa only [posStarNat_cast] using restore i hi
    · exact ⟨0,fun hx => (ha hx).elim⟩
  let u := fun A => (pick A).choose
  refine ⟨n,b,u,T,Q,(fun A => (pick A).choose_spec),checks,calls,?_,sc,valid,pay⟩
  calc
    (∑ A ∈ activeBlocks h w, u A) ≤ ∑ A ∈ activeBlocks h w, b A * (N^3+N^2) := by
      refine sum_le_sum fun A ha => ?_
      obtain ⟨P,cert,_⟩ := (pick A).choose_spec ha
      exact cert.bound (card_le_univ A)
    _ ≤ N*(N^3+N^2) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ calls

end TreeSearch

#print axioms TreeSearch.BlockCertificate
#print axioms TreeSearch.certify_block
#print axioms TreeSearch.BlockCertificate.bound
#print axioms TreeSearch.certified_hit_17
#print axioms TreeSearch.certified_identification_34
