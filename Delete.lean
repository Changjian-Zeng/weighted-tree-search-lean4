import Graph
set_option autoImplicit false
noncomputable section
namespace TreeSearch
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} (h : G.IsTree)

theorem induced_iff (s : Set V) (u v : s) :
    (G.induce s).Reachable u v ↔ ∀ x ∈ (treeGeo h).p u v, x ∈ s := by
  constructor
  · rintro ⟨p⟩ x hx
    have hp := route_min h (p.map (Embedding.induce s).toHom) ((mem_interval h).mp hx)
    rw [Walk.support_map] at hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    exact y.property
  · intro hs
    exact ⟨(route h u v).induce s (fun x hx => hs x ((mem_interval h).mpr hx))⟩

theorem deleted_iff (q : V) (u v : {x : V | x ≠ q}) :
    (G.induce {x : V | x ≠ q}).Reachable u v ↔ q ∉ (treeGeo h).p u v := by
  rw [induced_iff h]
  constructor
  · exact fun hall hq => hall q hq rfl
  · rintro hq x hx rfl
    exact hq hx

theorem batch_iff (s : Finset V) (u v : {x : V | x ∉ s}) :
    (G.induce {x : V | x ∉ s}).Reachable u v ↔ Disjoint ((treeGeo h).p u v) s := by
  rw [induced_iff h, Finset.disjoint_left]
  rfl

end TreeSearch
#print axioms TreeSearch.induced_iff
#print axioms TreeSearch.deleted_iff
#print axioms TreeSearch.batch_iff
