import GenWalk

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

variable {P : Param} {n : ℕ}

/-- The number of visited vertices includes the first vertex. A move
requires an actual overloaded branch in a valid trial. -/
inductive Route (P : Param) (g : Geo V) (w : V → ℝ) (x : V → V → ℝ)
    (H K I : Finset V) (R : ℝ) (c : V) : V → ℕ → Prop where
  | start (hc : c ∈ K) : Route P g w x H K I R c c 1
  | step {z y : V} {n : ℕ} (prev : Route P g w x H K I R c z n)
      (go : direction P g w x H K I R z y) : Route P g w x H K I R c y (n+1)

theorem route_progress (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (walk : Route P g w x H K I R c z n) :
    c ∈ K ∧ z ∈ K ∧ n ≤ (g.p c z).card ∧
      ∀ y ∈ g.p c z, Near g z y → direction P g w x H K I R y z := by
  induction walk with
  | start hc =>
    refine ⟨hc,hc,by simp [g.self],?_⟩
    intro y hy e
    rw [g.self,mem_singleton] at hy
    exact (e.1 hy.symm).elim
  | @step z y n _ go ih =>
    obtain ⟨hc,hz,le,prev⟩ := ih
    have e := go.2.1
    have next : z ∈ g.p c y := by
      apply (g.edge_side c z y e.1 e.2).resolve_left
      intro old
      obtain ⟨_,e',_,r',a',b',s',h'⟩ := prev y old e
      obtain ⟨hy,_,_,r,a,b,s,h⟩ := go
      rcases le_total r' r with ord|ord
      · exact no_reverse f cv sub hr hz hy e e' s s' h h' ord
      exact no_reverse f cv sub hr hy hz e' e s' s h' h ord
    refine ⟨hc,go.1,Nat.succ_le_of_lt (le.trans_lt (walkGrow g next e.1)),?_⟩
    intro t ht et
    rw [walkPrev g next e ht et]
    exact go

theorem route_bound (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (walk : Route P g w x H K I R c z n) : n ≤ K.card := by
  obtain ⟨hc,hz,le,_⟩ := route_progress f cv sub hr walk
  exact le.trans (card_le_card (cv hc hz))

theorem route_stops (f : Rows g w x (K ∩ I)) (cv : Conv g K) (sub : K ⊆ H)
    (hr : 0 < R) (hc : c ∈ K) (P : Param) :
    ∃ z n, Route P g w x H K I R c z n ∧ n ≤ K.card ∧
      ∀ y, ¬direction P g w x H K I R z y := by
  let A := (range (K.card+1)).filter (fun n => ∃ z, Route P g w x H K I R c z n)
  have mem (z n) (r : Route P g w x H K I R c z n) : n ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (route_bound f cv sub hr r)),z,r⟩
  obtain ⟨n,hn,maxn⟩ := exists_max_image A id ⟨1,mem c 1 (.start hc)⟩
  obtain ⟨z,r⟩ := (mem_filter.mp hn).2
  exact ⟨z,n,r,route_bound f cv sub hr r,fun y e =>
    (Nat.not_succ_le_self n) (maxn _ (mem y _ (.step r e)))⟩

end TreeSearch.Parametric

#print axioms TreeSearch.Parametric.Route
#print axioms TreeSearch.Parametric.route_progress
#print axioms TreeSearch.Parametric.route_bound
#print axioms TreeSearch.Parametric.route_stops
