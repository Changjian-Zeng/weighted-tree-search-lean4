import TwelveCut

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R r : ℝ}
    {a b q : V → ℝ}

def scale (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) :=
  if h : K.Nonempty then K.sup' h (score g w x H K) else 0

theorem winner (h : K.Nonempty) :
    ∃ c ∈ K, score g w x H K c = scale g w x H K := by
  unfold scale
  rw [dite_eq_left h]
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h (score g w x H K)
  exact ⟨i,hi,he.symm⟩

theorem score_le (hz : z ∈ K) : score g w x H K z ≤ scale g w x H K := by
  unfold scale
  rw [dite_eq_left (show K.Nonempty from ⟨z,hz⟩)]
  exact le_sup' _ hz

theorem scale_pos (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) : 0 < scale g w x H K := by
  obtain ⟨z,hz,hs⟩ := exists_positive f cv sub many
  exact hs.trans_le (score_le hz)

theorem scale_nn (f : Rows g w x H) (ne : K.Nonempty) :
    0 ≤ scale g w x H K := by
  obtain ⟨z,hz⟩ := ne
  refine le_trans (le_score.mpr ⟨(f.pos z).le,?_,?_⟩) (score_le hz)
  · exact sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn z t)
  · exact fun i _ => sum_nonneg fun t _ => mul_nonneg (f.pos t).le (f.nn i t)

theorem scale_fund (f : Rows g w x H) (hi : i ∈ K) :
    scale g w x H K ≤ cost w (x i) H := by
  obtain ⟨_,_,e⟩ := winner (g := g) (w := w) (x := x) (H := H) (show K.Nonempty from ⟨i,hi⟩)
  exact score_fund f e.ge hi

/-- Structural witnesses for a batch, including the successful prefix and
    the stopping condition on all adjacent branches. -/
def Selected (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (R : ℝ) (c : V) (C : Finset V) : Prop :=
  (w c ≤ 10*R/3 ∧ C = {c}) ∨
  ∃ z ∈ K, (∀ t ∈ g.p c z, 10*R/3 < w t) ∧ (∀ y, ¬ direction g w x H K R z y) ∧
    ((cost w (x z) H < 7*R/3 ∧ (∑ t ∈ C, w t) ≤ cost w (x z) H ∧
        ∀ i ∈ K.erase z, ∃ t ∈ C, t ∈ arm g z i) ∨
     (7*R/3 ≤ cost w (x z) H ∧ ∃ r a b,
        PStage g w K z (outer g w x H K z) R r a b ∧
        (∀ i ∈ K.erase z, outer g w x H K z i < r → b i = a i) ∧
        (∀ t ∈ C, w t ≤ load ((K.erase z).filter fun i => outer g w x H K z i < r)
          a (arm g z) t) ∧
        (∑ t ∈ C, w t) ≤ 5*(r-R) ∧
        ∀ i ∈ K.erase z, outer g w x H K z i < r → ∃ t ∈ C, t ∈ arm g z i))

structure Batch (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (R : ℝ) (c : V) (C : Finset V) : Prop where
  rule : Selected g w x H K R c C
  nonempty : C.Nonempty
  sub : C ⊆ K
  bound : (∑ t ∈ C, w t) ≤ 20*R/3
  advance : ∀ A : Finset V, A ⊆ K → Conv g A → Disjoint A C → Whole g K C A → c ∈ A →
    (A.card = 1 ∧ ∃ z ∈ A, cost w (x z) H < w z) ∨
    (∑ t ∈ C, w t) ≤ 5*(scale g w x H A - R)

theorem batch_of_le (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) (hc : c ∈ K) (er : scale g w x H K ≤ R) :
    ∃ C, Batch g w x H K R c C := by
  have hr : 0 < R := (scale_pos f cv sub many).trans_le er
  by_cases small : w c ≤ 10*R/3
  · refine ⟨{c},Or.inl ⟨small,rfl⟩,singleton_nonempty _,singleton_subset_iff.mpr hc,?_,?_⟩
    · rw [sum_singleton]
      linarith
    · exact fun _ _ _ h _ h' => (disjoint_left.mp h h' (mem_singleton_self _)).elim
  obtain ⟨z,hz,high,stop⟩ := stop_exists f cv sub hr hc (lt_of_not_ge small)
  have hzbig := high z (endMem g c z)
  by_cases cheap : cost w (x z) H < 7*R/3
  · have h : cost w (x z) H < w z := by linarith
    obtain ⟨C,ne,ss,fee,hit⟩ := isolate f cv sub many hz h
    refine ⟨C,Or.inr ⟨z,hz,high,stop,Or.inl ⟨cheap,fee,hit⟩⟩,ne,ss,by linarith,?_⟩
    intro A sa ca dis wh ha
    have za : z ∈ A := wh c ha z hz (disjoint_left.mpr fun t ht ht' => by
      have ht0 := single_le_sum (f := w) (fun u _ => (f.pos u).le) ht'
      linarith only [ht0,fee,high t ht,cheap,hr])
    refine Or.inl ⟨card_eq_one.mpr ⟨z,?_⟩,z,za,h⟩
    ext i
    rw [mem_singleton]
    refine ⟨fun hi => ?_,fun he => he.symm ▸ za⟩
    by_contra hn
    obtain ⟨t,ht,ht'⟩ := hit i (mem_erase.mpr ⟨hn,sa hi⟩)
    exact disjoint_left.mp dis (ca hi za (mem_erase.mp ht').2) ht
  have fund := le_of_not_gt cheap
  obtain ⟨r,C,_,hu,⟨a,b,st,ok,sat⟩,ne,cap,fee,hit⟩ :=
    step_cover f cv sub hr hz hzbig fund ((score_le hz).trans er) stop
  refine ⟨C,Or.inr ⟨z,hz,high,stop,Or.inr ⟨fund,r,a,b,st,ok,sat,fee,hit⟩⟩,
    ne,fun t ht => (cap t ht).1,by linarith,?_⟩
  intro A sa ca dis wh ha
  have za : z ∈ A := wh c ha z hz
    (disjoint_left.mpr fun t ht ht' => (high t ht).not_ge (cap t ht').2)
  have hs : r ≤ score g w x H A z := by
    refine le_score.mpr ⟨by linarith,hu.trans fund,?_⟩
    intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    have old : r ≤ outer g w x H K z i := by
      by_contra! bad
      obtain ⟨t,ht,ht'⟩ := hit i (mem_erase.mpr ⟨hn,sa hi⟩) bad
      exact disjoint_left.mp dis (ca hi za (mem_erase.mp ht').2) ht
    refine old.trans (f.mono i ?_)
    intro t ht
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_filter.mpr
      ⟨sa (mem_filter.mp h).1,(mem_filter.mp h).2⟩)⟩
  exact Or.inr (by linarith only [fee,hs.trans (score_le za)])

theorem batch (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) (hc : c ∈ K) (er : R = scale g w x H K) :
    ∃ C, Batch g w x H K R c C :=
  batch_of_le f cv sub many hc er.ge

end TreeSearch.P12

#print axioms TreeSearch.P12.scale
#print axioms TreeSearch.P12.winner
#print axioms TreeSearch.P12.score_le
#print axioms TreeSearch.P12.scale_pos
#print axioms TreeSearch.P12.scale_nn
#print axioms TreeSearch.P12.scale_fund
#print axioms TreeSearch.P12.Selected
#print axioms TreeSearch.P12.Batch
#print axioms TreeSearch.P12.batch_of_le
#print axioms TreeSearch.P12.batch
