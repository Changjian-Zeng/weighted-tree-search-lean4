import TwelveSearch
import PfxUnits
import FreeRatTrace
import CritScale
import CritEdge
import PfxObjective
import PfxScenario
import FreeParam

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch.P12

variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

/-- Both conventions apply to positive prices. The two policies may differ. -/
theorem both_models (h : G.IsTree) (hw : ∀ i, 0 < w i) :
    (LP h w ≤ OPT h w ∧ OPT h w ≤ 35/3 * LP h w) ∧
    (LP_free h w ≤ OPT_id h w ∧ OPT_id h w ≤ 35/3 * LP_free h w) ∧
    (∃ P, Search (treeGeo h) univ P ∧
      worst w univ P (tree_nonempty h) ≤ 12 * LP h w) ∧
    (∃ Q, SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w) := by
  have nn : ∀ i, 0 ≤ w i := fun i => (hw i).le
  obtain ⟨_,_,_,_,P,_,_,_,_,_,_,_,hp,_,pb,_⟩ := hitting_12 h hw
  obtain ⟨_,_,_,Q,_,_,_,hq,qb,_⟩ := identification_12 h nn
  exact ⟨hitting_gap h hw,(identification_gap h nn).2,⟨P,hp,pb⟩,⟨Q,hq,qb⟩⟩

/-- The identification chain includes zero prices and both lower bounds. -/
theorem identification_bounds (h : G.IsTree) (hw : ∀ i, 0 ≤ w i) :
    LP_id h w ≤ LP_free h w ∧ LP_free h w ≤ 2 * LP_id h w ∧
    LP_free h w ≤ OPT_id h w ∧ OPT_id h w ≤ 35/3 * LP_free h w ∧
    OPT_id h w ≤ 70/3 * LP_id h w ∧
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * LP_free h w ∧
      worst w univ Q (tree_nonempty h) ≤ 12 * OPT_id h w := by
  obtain ⟨l,u⟩ := lp_free_compare h hw
  obtain ⟨_,a,b⟩ := identification_gap h hw
  obtain ⟨_,_,_,Q,_,_,_,hq,qb,qc,_⟩ := identification_12 h hw
  exact ⟨l,u,a,b,(earlier_identification_gap h hw).2,Q,hq,qb,qc⟩

end TreeSearch.P12

#print axioms TreeSearch.P12.both_models
#print axioms TreeSearch.P12.identification_bounds
