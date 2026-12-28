import GenTransfer

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Parametric
variable {V : Type} {g : Geo V} {p : V → ℕ} {w : V → ℝ} {x : V → V → ℝ}
    {K H I : Finset V} {z : V} {R r : ℝ} {q a b : V → ℝ}
    {P : Param} {E d : ℕ}

/-- A missing target row leaves the integer price itself in the score.
Each remaining candidate term is a sum on the original matrix grid. -/
theorem score_grid (hx : ∀ i t, OnGrid E (x i t)) (H K I : Finset V) (z : V) :
    OnGrid E (score g (fun t => (p t : ℝ)) x H K I z) := by
  have h := score_mem (g := g) (w := fun t => (p t : ℝ)) (x := x)
    (H := H) (K := K) (I := I) (z := z)
  rcases mem_insert.mp h with he|hm
  · rw [he,center]
    have ht : OnGrid E (p z : ℝ) := by simpa only [mul_one] using (grid_one E).nat_mul (p z)
    split
    · rcases min_choice (p z : ℝ) (cost (fun t => (p t : ℝ)) (x z) H) with hc|hc
      · rw [hc]; exact ht
      · rw [hc]; exact grid_row_cost hx z _
    exact ht
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  rw [← hi]
  exact P12.outer_grid hx _ _ _ _

theorem scale_grid (hx : ∀ i t, OnGrid E (x i t)) (H K I : Finset V) :
    OnGrid E (scale g (fun t => (p t : ℝ)) x H K I) := by
  by_cases ne : K.Nonempty
  · obtain ⟨c,_,he⟩ := winner (g := g) (w := fun t => (p t : ℝ)) (x := x)
      (H := H) (I := I) ne
    rw [← he]
    exact score_grid hx H K I c
  rw [scale,dite_eq_right ne]
  exact grid_zero E

/-- A sufficient integer multiplier for exact thresholds and retained
totals. A success uses 1/b, a failure uses T and 2p. -/
structure GridParam (P : Param) (d : ℕ) : Prop where
  pos : 0 < d
  time : OnGrid d P.T
  slope : OnGrid d (1/P.b)
  branch : OnGrid d P.p

theorem GridParam.rational : GridParam Param.rational 15 := by
  exact ⟨by decide,⟨35,by norm_num [Param.rational]⟩,⟨3,by norm_num [Param.rational]⟩,
    ⟨50,by norm_num [Param.rational]⟩⟩

theorem grid_mul {u v : ℝ} (hu : OnGrid d u) (hv : OnGrid E v) :
    OnGrid (d*E) (u*v) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  exact ⟨m*n, by rw [Nat.cast_mul, mul_mul_mul_comm,hm,hn,Int.cast_mul]⟩

/-- The integer minimum cut fixes every successful prefix total even
when individual masses on tied labels have no common denominator. -/
theorem PStage.grid (s : PStage P g (fun t => (p t : ℝ)) K z q R r a b)
    (gp : GridParam P d) (hR : OnGrid E R) :
    OnGrid (d*E) r ∧ OnGrid (d*E) (∑ i ∈ K.erase z, b i) := by
  rcases s.tr.outcome with good|bad
  · obtain ⟨m,hm⟩ := P12.tight_mass_nat (reduced s.full (filter_subset _ _)
      (fun _ _ => Subset.rfl)) (s.sat r)
    change pref (K.erase z) q a r = (m : ℝ) at hm
    rw [s.tr.full_prefix good] at hm
    have h : r = R + 1/P.b * (m : ℝ) := by
      rw [← hm,s.tr.total,← mul_assoc,div_mul_cancel₀ _ P.bpos.ne']
      ring
    have gi (n : ℕ) : OnGrid n (m : ℝ) := by simpa only [mul_one] using (grid_one n).nat_mul m
    rw [h,hm]
    exact ⟨grid_add (by simpa only [one_mul] using grid_mul (grid_one d) hR)
      (grid_mul gp.slope (gi E)),gi _⟩
  · rw [bad.1,bad.2]
    have h : OnGrid d (2*P.p) := by rw [two_mul]; exact grid_add gp.branch gp.branch
    exact ⟨grid_mul gp.time hR,grid_mul h hR⟩

/-- A direct common multiplier for T = m/n, not necessarily reduced.
Using the smaller multiplier 15 when T = 7/3 is justified separately. -/
theorem GridParam.of_fraction {m n : ℕ} (hn : 0 < n) (eq : P.T = (m:ℝ)/n) :
    GridParam P (n * (2*(m+n))) := by
  have ht : (n:ℝ)*P.T = m := by
    rw [eq,mul_comm,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hp : (n:ℝ)*P.p = (m:ℝ)+n := by rw [P.hp,mul_add,ht,mul_one]
  refine ⟨by positivity,⟨2*((m:ℤ)+n)*m,?_⟩,⟨(n:ℤ)*((m:ℤ)-n),?_⟩,⟨2*((m:ℤ)+n)^2,?_⟩⟩
  · push_cast
    rw [mul_right_comm,ht]
    ring
  · push_cast
    rw [mul_one_div,div_eq_iff P.bpos.ne']
    calc
      _ = (n:ℝ) * (n * (2 * P.p)) := by rw [← hp]; ring
      _ = _ := by rw [← P.hb,← ht]; ring
  · push_cast
    rw [mul_right_comm,hp]
    ring

/-- The original prices, row labels and scales use denominator E. A
single multiplier d handles all stages, even for a proper target subset. -/
structure PrefixGrid (P : Param) (g : Geo V) (p : V → ℕ) (d E : ℕ)
    (x : V → V → ℝ) : Prop where
  pos : 0 < E
  multiplier : GridParam P d
  rows : ∀ i S, OnGrid E (cost (fun t => (p t : ℝ)) (x i) S)
  labels : ∀ H K z i, OnGrid E (P12.outer g (fun t => (p t : ℝ)) x H K z i)
  scores : ∀ H K I z, OnGrid E (score g (fun t => (p t : ℝ)) x H K I z)
  scales : ∀ H K I, OnGrid E (scale g (fun t => (p t : ℝ)) x H K I)
  prices : ∀ H K I,
    let R := scale g (fun t => (p t : ℝ)) x H K I
    OnGrid (d*E) (P.T*R) ∧ OnGrid (d*E) (P.p*R) ∧ OnGrid (d*E) (2*P.p*R)
  stages : ∀ H K I z q r a b,
    let w := fun t => (p t : ℝ)
    PStage P g w (K ∩ I) z q (scale g w x H K I) r a b →
      OnGrid (d*E) r ∧ OnGrid (d*E) (∑ i ∈ (K ∩ I).erase z, b i)

theorem prefix_grid (gp : GridParam P d) (hx : ∀ i t, OnGrid E (x i t)) (hE : 0 < E) :
    PrefixGrid P g p d E x := by
  refine ⟨hE,gp,grid_row_cost hx,P12.outer_grid hx,score_grid hx,scale_grid hx,?_,?_⟩
  · intro H K I
    have hR := scale_grid (g := g) (p := p) hx H K I
    have h : OnGrid d (2*P.p) := by rw [two_mul]; exact grid_add gp.branch gp.branch
    exact ⟨grid_mul gp.time hR,grid_mul gp.branch hR,grid_mul h hR⟩
  intro H K I z q r a b w s
  exact s.grid gp (scale_grid hx H K I)

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.score_grid
#print axioms TreeSearch.Parametric.scale_grid
#print axioms TreeSearch.Parametric.GridParam
#print axioms TreeSearch.Parametric.GridParam.rational
#print axioms TreeSearch.Parametric.grid_mul
#print axioms TreeSearch.Parametric.PStage.grid
#print axioms TreeSearch.Parametric.GridParam.of_fraction
#print axioms TreeSearch.Parametric.PrefixGrid
#print axioms TreeSearch.Parametric.prefix_grid
