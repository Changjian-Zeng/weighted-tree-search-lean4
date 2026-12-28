import GenCut

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
open TreeSearch.P12 (Rows outer fan rest fan_sub rest_sub fan_split split_pref
  extend_arm fan_mem Tight cut_of_tight best_branch ordered cross_bills)
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H I A B C S F : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

variable {P : Param}

/-- Structural witnesses for a batch, including the successful prefix and
    the stopping condition on all adjacent branches. -/
def Selected (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V)
    (R : ℝ) (c : V) (C : Finset V) : Prop :=
  (w c ≤ P.p*R ∧ C = {c}) ∨
  ∃ z ∈ K, (∀ t ∈ g.p c z, P.p*R < w t) ∧ (∀ y, ¬ direction P g w x H K I R z y) ∧
    ((z ∈ I ∧ cost w (x z) H < P.T*R ∧ (∑ t ∈ C, w t) ≤ cost w (x z) H ∧
        ∀ i ∈ (K ∩ I).erase z, ∃ t ∈ C, t ∈ arm g z i) ∨
     ((z ∈ I → P.T*R ≤ cost w (x z) H) ∧ ∃ r a b,
        PStage P g w (K ∩ I) z (outer g w x H K z) R r a b ∧
        (∀ i ∈ (K ∩ I).erase z, outer g w x H K z i < r → b i = a i) ∧
        (∀ t ∈ C, w t ≤ load (((K ∩ I).erase z).filter fun i => outer g w x H K z i < r)
          a (arm g z) t) ∧
        (∑ t ∈ C, w t) ≤ P.b*(r-R) ∧
        ∀ i ∈ (K ∩ I).erase z, outer g w x H K z i < r → ∃ t ∈ C, t ∈ arm g z i))

structure Batch (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K I : Finset V)
    (R : ℝ) (c : V) (C : Finset V) : Prop where
  rule : Selected P g w x H K I R c C
  nonempty : C.Nonempty
  sub : C ⊆ K
  bound : (∑ t ∈ C, w t) ≤ 2*P.p*R
  advance : ∀ A : Finset V, A ⊆ K → Conv g A → Disjoint A C → Whole g K C A → c ∈ A →
    (∃ z, A ∩ I = {z} ∧ cost w (x z) H < w z) ∨
    (∑ t ∈ C, w t) ≤ P.b*(scale g w x H A I - R)

theorem batch_of_le (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) (hc : c ∈ K) (er : scale g w x H K I ≤ R) :
    ∃ C, Batch P g w x H K I R c C := by
  have hr : 0 < R := (scale_pos f cv sub many).trans_le er
  by_cases small : w c ≤ P.p*R
  · refine ⟨{c},Or.inl ⟨small,rfl⟩,singleton_nonempty _,singleton_subset_iff.mpr hc,?_,?_⟩
    · rw [sum_singleton]
      linarith only [small,mul_pos P.ppos hr]
    · exact fun _ _ _ h _ h' => (disjoint_left.mp h h' (mem_singleton_self _)).elim
  obtain ⟨z,hz,high,stop⟩ := stop_exists f cv sub hr hc (lt_of_not_ge small)
  have hzbig := high z (endMem g c z)
  have highR : P.T*R < P.p*R := by rw [P.hp]; linarith
  by_cases test : z ∈ I ∧ cost w (x z) H < P.T*R
  · obtain ⟨hzi,cheap⟩ := test
    have h : cost w (x z) H < w z := cheap.trans (highR.trans hzbig)
    obtain ⟨C,ne,ss,fee,hit⟩ := isolate f cv sub many hz hzi h
    refine ⟨C,Or.inr ⟨z,hz,high,stop,Or.inl ⟨hzi,cheap,fee,hit⟩⟩,ne,ss,by linarith only [fee,cheap,highR,mul_pos P.ppos hr],?_⟩
    intro A sa ca dis wh ha
    have za : z ∈ A := wh c ha z hz (disjoint_left.mpr fun t ht ht' => by
      have ht0 := single_le_sum (f := w) (fun u _ => (f.pos u).le) ht'
      linarith only [ht0,fee,high t ht,cheap,highR])
    refine Or.inl ⟨z,?_,h⟩
    ext i
    rw [mem_singleton]
    refine ⟨fun hi => ?_,fun he => he.symm ▸ mem_inter.mpr ⟨za,hzi⟩⟩
    by_contra hn
    obtain ⟨t,ht,ht'⟩ := hit i (mem_erase.mpr ⟨hn,mem_inter.mpr ⟨sa (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩⟩)
    exact disjoint_left.mp dis (ca (mem_inter.mp hi).1 za (mem_erase.mp ht').2) ht
  have fund : z ∈ I → P.T*R ≤ cost w (x z) H := fun h => le_of_not_gt fun hlt => test ⟨h,hlt⟩
  obtain ⟨r,C,_,hu,⟨a,b,st,ok,sat⟩,ne,cap,fee,hit⟩ :=
    step_cover f cv sub hr hz hzbig fund ((score_le hz).trans er) stop
  refine ⟨C,Or.inr ⟨z,hz,high,stop,Or.inr ⟨fund,r,a,b,st,ok,sat,fee,hit⟩⟩,
    ne,fun t ht => (cap t ht).1,by linarith only [fee,P.mass_le hu],?_⟩
  intro A sa ca dis wh ha
  have za : z ∈ A := wh c ha z hz
    (disjoint_left.mpr fun t ht ht' => (high t ht).not_ge (cap t ht').2)
  have hs : r ≤ score g w x H A I z := by
    refine le_score.mpr ⟨(hu.trans highR.le).trans hzbig.le,fun h => hu.trans (fund h),?_⟩
    intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    have old : r ≤ outer g w x H K z i := by
      by_contra! bad
      obtain ⟨t,ht,ht'⟩ := hit i (mem_erase.mpr ⟨hn,mem_inter.mpr ⟨sa (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩⟩) bad
      exact disjoint_left.mp dis (ca (mem_inter.mp hi).1 za (mem_erase.mp ht').2) ht
    refine old.trans (f.mono i ?_)
    intro t ht
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_filter.mpr
      ⟨sa (mem_filter.mp h).1,(mem_filter.mp h).2⟩)⟩
  exact Or.inr (fee.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.trans (score_le za)) R) P.bpos.le))

theorem batch (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < (K ∩ I).card) (hc : c ∈ K) (er : R = scale g w x H K I) :
    ∃ C, Batch P g w x H K I R c C :=
  batch_of_le f cv sub many hc er.ge

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Selected
#print axioms TreeSearch.Parametric.Batch
#print axioms TreeSearch.Parametric.batch_of_le
#print axioms TreeSearch.Parametric.batch
