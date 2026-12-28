import Geo
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
noncomputable section
namespace TreeSearch
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} (h : G.IsTree)

def route (u v : V) : G.Walk u v :=
  (h.existsUnique_path u v).exists.choose

theorem route_path (u v : V) : (route h u v).IsPath :=
  (h.existsUnique_path u v).exists.choose_spec

theorem route_eq {u v : V} {p : G.Walk u v} (hp : p.IsPath) : route h u v = p :=
  (h.existsUnique_path u v).unique (route_path h u v) hp

theorem route_min {u v x : V} (p : G.Walk u v) (hx : x ∈ (route h u v).support) :
    x ∈ p.support := by
  rw [route_eq h p.bypass_isPath] at hx
  exact p.support_bypass_subset_support hx

def interval (u v : V) : Finset V := (route h u v).support.toFinset

theorem mem_interval {u v x : V} : x ∈ interval h u v ↔ x ∈ (route h u v).support :=
  List.mem_toFinset

theorem interval_split (u v z : V) (hz : z ∈ interval h u v) :
    interval h u v = interval h u z ∪ interval h z v ∧
    interval h u z ∩ interval h z v = {z} := by
  obtain ⟨p,r,hp,hr,he⟩ := (route_path h u v).mem_support_iff_exists_append.mp
    ((mem_interval h).mp hz)
  have hs : (p.append r).IsPath := he ▸ route_path h u v
  unfold interval
  rw [he,route_eq h hp,route_eq h hr]
  constructor
  · ext x
    simp only [List.mem_toFinset,Walk.mem_support_append_iff,mem_union]
  · ext x
    simp only [mem_inter,List.mem_toFinset,mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      by_contra hne
      exact hs.ne_of_mem_support_of_append hne ha hb rfl
    · rintro rfl
      exact ⟨p.end_mem_support,r.start_mem_support⟩

theorem adjacent_of_pair {u v : V} (hne : u ≠ v) (he : interval h u v = {u,v}) :
    G.Adj u v := by
  have ha := (route h u v).adj_snd (Walk.not_nil_of_ne hne)
  have hx : (route h u v).snd ∈ interval h u v :=
    (mem_interval h).mpr ((route h u v).getVert_mem_support 1)
  rw [he,mem_insert,mem_singleton] at hx
  exact (hx.resolve_left ha.ne.symm) ▸ ha

theorem interval_edge (c u v : V) (hne : u ≠ v) (he : interval h u v = {u,v}) :
    v ∈ interval h c u ∨ u ∈ interval h c v := by
  by_cases hv : v ∈ interval h c u
  · exact Or.inl hv
  right
  have ha := adjacent_of_pair h hne he
  have hp := (route_path h c u).concat (fun hv' => hv ((mem_interval h).mpr hv')) ha
  rw [mem_interval,route_eq h hp]
  exact (route h c u).support_subset_support_concat ha (route h c u).end_mem_support

def treeGeo : Geo V where
  p := interval h
  self := by
    intro v
    unfold interval
    rw [route_eq h (Walk.IsPath.nil (G := G) (u := v))]
    simp
  left := fun u v => (mem_interval h).mpr (route h u v).start_mem_support
  symm := by
    intro u v
    ext x
    rw [mem_interval,mem_interval,route_eq h (route_path h u v).reverse,
      Walk.support_reverse,List.mem_reverse]
  tri := by
    intro u v z x hx
    have hm := route_min h ((route h u z).append (route h z v)) ((mem_interval h).mp hx)
    rw [mem_union,mem_interval,mem_interval]
    exact (Walk.mem_support_append_iff _ _).mp hm
  split := interval_split h
  edge_side := interval_edge h

/-- The two endpoints are in one component after deleting q exactly
    when their unique simple path does not contain q. -/
theorem avoid_iff (q u v : V) :
    (∃ p : G.Walk u v, q ∉ p.support) ↔ q ∉ (treeGeo h).p u v := by
  change (∃ p : G.Walk u v, q ∉ p.support) ↔ q ∉ interval h u v
  rw [mem_interval]
  exact ⟨fun ⟨p,hp⟩ hx => hp (route_min h p hx), fun hx => ⟨route h u v,hx⟩⟩

theorem side_iff (K : Finset V) (q u v : V) :
    u ∈ side (treeGeo h) K q v ↔ u ∈ K ∧ ∃ p : G.Walk u v, q ∉ p.support := by
  rw [side,mem_filter,avoid_iff]

end TreeSearch
#print axioms TreeSearch.route
#print axioms TreeSearch.route_path
#print axioms TreeSearch.route_eq
#print axioms TreeSearch.route_min
#print axioms TreeSearch.interval
#print axioms TreeSearch.mem_interval
#print axioms TreeSearch.interval_split
#print axioms TreeSearch.adjacent_of_pair
#print axioms TreeSearch.interval_edge
#print axioms TreeSearch.treeGeo
#print axioms TreeSearch.avoid_iff
#print axioms TreeSearch.side_iff
