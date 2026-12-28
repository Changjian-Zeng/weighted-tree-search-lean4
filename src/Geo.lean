import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type}

/-- Vertex intervals of a finite tree. -/
structure Geo (V : Type) where
  p : V → V → Finset V
  self : ∀ v, p v v = {v}
  left : ∀ u v, u ∈ p u v
  symm : ∀ u v, p u v = p v u
  tri : ∀ u v z, p u v ⊆ p u z ∪ p z v
  split : ∀ u v z, z ∈ p u v → p u v = p u z ∪ p z v ∧ p u z ∩ p z v = {z}
  edge_side : ∀ c u v, u ≠ v → p u v = {u,v} → v ∈ p c u ∨ u ∈ p c v

variable (g : Geo V)
def Conv (K : Finset V) : Prop := ∀ ⦃u v⦄, u ∈ K → v ∈ K → g.p u v ⊆ K
def side (K : Finset V) (z v : V) := K.filter fun i => z ∉ g.p i v
def arm (z i : V) := (g.p i z).erase z
def Near (z y : V) : Prop := z ≠ y ∧ g.p z y = {z,y}

end TreeSearch
#print axioms TreeSearch.Geo
#print axioms TreeSearch.Conv
#print axioms TreeSearch.side
#print axioms TreeSearch.arm
#print axioms TreeSearch.Near
