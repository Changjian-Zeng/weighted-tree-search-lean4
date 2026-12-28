import TwelveBatch

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.P12.Critical
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A C : Finset V} {z u v i c : V} {R r : ℝ}

/- The empty-set convention is immaterial below. Every extremum in the
   critical-edge formula is proved to have a nonempty index set. -/
def least (A : Finset V) (b : V → ℝ) : ℝ :=
  if ne : A.Nonempty then (A.image b).min' (ne.image _) else 0

def greatest (A : Finset V) (b : V → ℝ) : ℝ :=
  if ne : A.Nonempty then (A.image b).max' (ne.image _) else 0

theorem le_least {b : V → ℝ} (ne : A.Nonempty) :
    R ≤ least A b ↔ ∀ i ∈ A, R ≤ b i := by
  unfold least
  rw [dite_eq_left ne]
  constructor
  · exact fun h i hi => h.trans (Finset.min'_le _ _ (mem_image_of_mem b hi))
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp (Finset.min'_mem _ (ne.image b))
    exact (h i hi).trans e.le

theorem le_greatest {b : V → ℝ} (ne : A.Nonempty) :
    R ≤ greatest A b ↔ ∃ i ∈ A, R ≤ b i := by
  unfold greatest
  rw [dite_eq_left ne]
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp (Finset.max'_mem _ (ne.image b))
    exact ⟨i,hi,h.trans e.ge⟩
  · rintro ⟨i,hi,h⟩
    exact h.trans (Finset.le_max' _ _ (mem_image_of_mem b hi))

/-- Both orientations occur. Swapping the endpoints preserves the edge value. -/
def edges (g : Geo V) (K : Finset V) : Finset (V × V) :=
  (K ×ˢ K).filter fun e => Near g e.1 e.2

theorem mem_edges : (u,v) ∈ edges g K ↔ (u ∈ K ∧ v ∈ K) ∧ Near g u v := by
  simp only [edges, mem_filter, mem_product]

theorem edges_nonempty (cv : Conv g K) (many : 1 < K.card) :
    (edges g K).Nonempty := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨i,hi,ne⟩ := exists_mem_ne many u
  obtain ⟨v,hv,e,_⟩ := first_on_arm cv hu hi ne
  exact ⟨(u,v),mem_edges.mpr ⟨⟨hu,hv⟩,e⟩⟩

def sideValue (w : V → ℝ) (x : V → V → ℝ) (H A : Finset V) : ℝ :=
  least A (fun i => cost w (x i) (H \ A))

def edgeValue (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V)
    (e : V × V) : ℝ :=
  max (sideValue w x H (side g K e.1 e.2)) (sideValue w x H (side g K e.2 e.1))

/-- Round 43, with every active vertex a candidate. -/
def oldScale (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) : ℝ :=
  min (least K (fun i => cost w (x i) H)) (least (edges g K) (edgeValue g w x H K))

def GoodSide (w : V → ℝ) (x : V → V → ℝ) (H A : Finset V) (R : ℝ) : Prop :=
  ∀ i ∈ A, R ≤ cost w (x i) (H \ A)

def EdgeTest (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (R : ℝ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, Near g u v →
    GoodSide w x H (side g K u v) R ∨ GoodSide w x H (side g K v u) R

theorem le_edgeValue (hu : u ∈ K) (hv : v ∈ K) (e : Near g u v) :
    R ≤ edgeValue g w x H K (u,v) ↔
      GoodSide w x H (side g K u v) R ∨ GoodSide w x H (side g K v u) R := by
  have a : (side g K u v).Nonempty := ⟨v,side_mem hv e.1.symm⟩
  have b : (side g K v u).Nonempty := ⟨u,side_mem hu e.1⟩
  simp only [edgeValue, le_max_iff, sideValue, le_least a, le_least b, GoodSide]

theorem le_oldScale_edges (cv : Conv g K) (many : 1 < K.card) :
    R ≤ oldScale g w x H K ↔ (∀ i ∈ K, R ≤ cost w (x i) H) ∧ EdgeTest g w x H K R := by
  have ne : K.Nonempty := card_pos.mp (by omega)
  rw [oldScale,le_min_iff,le_least ne,le_least (edges_nonempty cv many)]
  apply and_congr_right'
  constructor
  · intro h u hu v hv e
    exact (le_edgeValue hu hv e).mp (h _ (mem_edges.mpr ⟨⟨hu,hv⟩,e⟩))
  · rintro h ⟨u,v⟩ he
    obtain ⟨⟨hu,hv⟩,e⟩ := mem_edges.mp he
    exact (le_edgeValue hu hv e).mpr (h u hu v hv e)

/-- Orient an edge toward each failing side. The edge test precludes
    opposite arrows, so a sink passes the test on every branch. -/
theorem edgeTest_iff_center (f : Rows g w x H) (cv : Conv g K) (ne : K.Nonempty) :
    EdgeTest g w x H K R ↔ ∃ c ∈ K, ∀ i ∈ K.erase c, R ≤ outer g w x H K c i := by
  constructor
  · intro h
    let go := fun u v => v ∈ K ∧ Near g u v ∧ ¬GoodSide w x H (side g K u v) R
    obtain ⟨s,hs⟩ := ne
    obtain ⟨c,hc,_,stop⟩ := walkSink g (fun _ => True) go cv hs trivial
      (fun _ _ _ a => ⟨a.1,a.2.1,trivial⟩)
      (fun u hu v hv a b => (h u hu v hv a.2.1).elim a.2.2 b.2.2)
    refine ⟨c,hc,?_⟩
    intro i hi
    obtain ⟨hne,hik⟩ := mem_erase.mp hi
    obtain ⟨v,hv,e,ha⟩ := first_on_arm cv hc hik hne
    have good : GoodSide w x H (side g K c v) R := by
      by_contra bad
      exact stop v ⟨hv,e,bad⟩
    unfold outer
    rw [side_eq (arm_avoid ha)]
    exact good i (mem_filter.mpr ⟨hik,arm_avoid ha⟩)
  · rintro ⟨c,_,out⟩
    have good (A : Finset V) (sa : A ⊆ K) (ca : Conv g A) (miss : c ∉ A) :
        GoodSide w x H A R := by
      intro i hi
      apply (out i (mem_erase.mpr ⟨fun he => miss (he ▸ hi),sa hi⟩)).trans
      exact f.mono i (sdiff_subset_sdiff Subset.rfl (side_contains ca sa miss hi))
    intro u _ v _ e
    rcases g.edge_side c u v e.1 e.2 with a | a
    · exact Or.inr (good _ (side_sub _ _ _ _) (side_conv cv) fun h => (mem_filter.mp h).2 a)
    · exact Or.inl (good _ (side_sub _ _ _ _) (side_conv cv) fun h => (mem_filter.mp h).2 a)

theorem le_oldScale_iff (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card) :
    R ≤ oldScale g w x H K ↔
      (∀ i ∈ K, R ≤ cost w (x i) H) ∧
      ∃ c ∈ K, ∀ i ∈ K.erase c, R ≤ outer g w x H K c i := by
  rw [le_oldScale_edges cv many, edgeTest_iff_center f cv (card_pos.mp (by omega))]

/-- The center contributes its full row, and each other candidate contributes
    its outside cost. All other full-row bounds follow by monotonicity. -/
def uncapped (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H K : Finset V) (c : V) : ℝ :=
  least K fun i => if i = c then cost w (x i) H else outer g w x H K c i

theorem le_uncapped (hc : c ∈ K) :
    R ≤ uncapped g w x H K c ↔
      R ≤ cost w (x c) H ∧ ∀ i ∈ K.erase c, R ≤ outer g w x H K c i := by
  rw [uncapped,le_least (show K.Nonempty from ⟨c,hc⟩)]
  constructor
  · intro h
    refine ⟨by simpa using h c hc,?_⟩
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    simpa only [ite_eq_right ne] using h i hi
  · rintro ⟨a,b⟩ i hi
    split
    · next e => exact e.symm ▸ a
    · next e => exact b i (mem_erase.mpr ⟨e,hi⟩)

theorem le_uncapped_all (f : Rows g w x H) (hc : c ∈ K) :
    R ≤ uncapped g w x H K c ↔
      (∀ i ∈ K, R ≤ cost w (x i) H) ∧ ∀ i ∈ K.erase c, R ≤ outer g w x H K c i := by
  rw [le_uncapped hc]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨h.1 c hc,h.2⟩⟩
  intro i hi
  by_cases e : i = c
  · exact e.symm ▸ h.1
  exact (h.2 i (mem_erase.mpr ⟨e,hi⟩)).trans (f.mono i sdiff_subset)

theorem uncapped_le_oldScale (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card)
    (hc : c ∈ K) : uncapped g w x H K c ≤ oldScale g w x H K := by
  obtain ⟨rows,out⟩ := (le_uncapped_all f hc).mp le_rfl
  exact (le_oldScale_iff f cv many).mpr ⟨rows,c,hc,out⟩

theorem oldScale_eq_max_uncapped (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card) :
    oldScale g w x H K = greatest K (uncapped g w x H K) := by
  have ne : K.Nonempty := card_pos.mp (by omega)
  apply le_antisymm
  · obtain ⟨rows,c,hc,out⟩ := (le_oldScale_iff f cv many).mp le_rfl
    exact (le_greatest ne).mpr ⟨c,hc,(le_uncapped hc).mpr ⟨rows c hc,out⟩⟩
  · obtain ⟨c,hc,h⟩ := (le_greatest (b := uncapped g w x H K) ne).mp le_rfl
    exact h.trans (uncapped_le_oldScale f cv many hc)

theorem score_eq_min (hc : c ∈ K) :
    score g w x H K c = min (w c) (uncapped g w x H K c) := by
  apply le_antisymm
  · rw [le_min_iff,le_uncapped hc]
    exact le_score.mp le_rfl
  · rw [le_score,← le_uncapped hc,← le_min_iff]

theorem scale_le_oldScale (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card) :
    scale g w x H K ≤ oldScale g w x H K := by
  have ne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨c,hc,e⟩ := winner (g := g) (w := w) (x := x) (H := H) ne
  rw [← e,score_eq_min hc]
  exact (min_le_right _ _).trans (uncapped_le_oldScale f cv many hc)

theorem oldScale_pos (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) : 0 < oldScale g w x H K :=
  (scale_pos f cv sub many).trans_le (scale_le_oldScale f cv many)

/-- Exactly when the price cap leaves the maximum unchanged. -/
theorem scale_eq_oldScale_iff (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card) :
    scale g w x H K = oldScale g w x H K ↔
      ∃ c ∈ K, uncapped g w x H K c = oldScale g w x H K ∧ oldScale g w x H K ≤ w c := by
  constructor
  · intro h
    have ne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨c,hc,e⟩ := winner (g := g) (w := w) (x := x) (H := H) ne
    have a := (e.trans h).ge
    rw [score_eq_min hc,le_min_iff] at a
    exact ⟨c,hc,le_antisymm (uncapped_le_oldScale f cv many hc) a.2,a.1⟩
  · rintro ⟨c,hc,e,price⟩
    apply le_antisymm (scale_le_oldScale f cv many)
    apply le_trans _ (score_le hc)
    rw [score_eq_min hc,e,min_eq_right price]

/-- A strict prefix above the critical value must contain a target if
    the center row pays for the prefix. -/
theorem prefix_progress (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card)
    (hz : z ∈ K) (hr : oldScale g w x H K < r) (fund : r ≤ cost w (x z) H)
    (hit : ∀ i ∈ K.erase z, outer g w x H K z i < r → ∃ t ∈ C, t ∈ arm g z i) :
    ∃ t ∈ C, t ∈ K := by
  by_contra h
  apply hr.not_ge
  apply le_trans _ (uncapped_le_oldScale f cv many hz)
  refine (le_uncapped hz).mpr ⟨fund,?_⟩
  intro i hi
  by_contra! bad
  obtain ⟨t,ht,ha⟩ := hit i hi bad
  exact h ⟨t,ht,arm_sub cv (mem_erase.mp hi).2 hz ha⟩

/-- The three alternatives of the selection rule all make progress at
    the old scale. No nonemptiness hypothesis on the cut is used. -/
theorem oldScale_progress (f : Rows g w x H) (cv : Conv g K) (many : 1 < K.card)
    (hc : c ∈ K) (sel : Selected g w x H K (oldScale g w x H K) c C) :
    ∃ t ∈ C, t ∈ K := by
  rcases sel with ⟨_,rfl⟩ | ⟨z,hz,_,_,⟨_,_,hit⟩ | ⟨fund,r,a,b,st,_,_,_,hit⟩⟩
  · exact ⟨c,mem_singleton_self _,hc⟩
  · obtain ⟨i,hi,ne⟩ := exists_mem_ne many z
    obtain ⟨t,ht,ha⟩ := hit i (mem_erase.mpr ⟨ne,hi⟩)
    exact ⟨t,ht,arm_sub cv hi hz ha⟩
  · exact prefix_progress f cv many hz st.tr.lo (st.tr.hi.trans fund) hit

/-- The old scale can be used as the input to the current selection rule.
    The successor guarantee here is the one in Batch, measured by scale. -/
theorem oldScale_batch (f : Rows g w x H) (cv : Conv g K) (sub : K ⊆ H)
    (many : 1 < K.card) (hc : c ∈ K) :
    ∃ C, Batch g w x H K (oldScale g w x H K) c C :=
  batch_of_le f cv sub many hc (scale_le_oldScale f cv many)

theorem oldScale_advance (f : Rows g w x H)
    (batch : Batch g w x H K (oldScale g w x H K) c C)
    (sa : A ⊆ K) (ca : Conv g A) (dis : Disjoint A C) (wh : Whole g K C A)
    (ha : c ∈ A) (many : 1 < A.card) :
    (∑ t ∈ C, w t) ≤ 5 * (oldScale g w x H A - oldScale g w x H K) := by
  rcases batch.advance A sa ca dis wh ha with ⟨one,_⟩ | h
  · omega
  · linarith only [h,scale_le_oldScale f ca many]

namespace Three

inductive Node | hub | a | b
open Node

theorem forall_node {p : Node → Prop} : (∀ t, p t) ↔ p hub ∧ p a ∧ p b :=
  ⟨fun h => ⟨h _,h _,h _⟩,fun h t => by cases t <;> [exact h.1; exact h.2.1; exact h.2.2]⟩

def path (u v : Node) : Finset Node := if u = v then {u} else {u,v,hub}

def tree : Geo Node where
  p := path
  self := by simp [path]
  left := by simp [forall_node,path]
  symm := by simp [forall_node,Finset.ext_iff,path]
  tri := by
    intro u v z t
    cases u <;> cases v <;> cases z <;> cases t <;> simp [path]
  split := by simp [forall_node,Finset.ext_iff,path]
  edge_side := by simp [forall_node,Finset.ext_iff,path]

def vertices : Finset Node := {hub,a,b}
def price (t : Node) : ℝ := if t = hub then 1 else 10
def ones (_ _ : Node) : ℝ := 1

theorem all (t : Node) : t ∈ vertices := by cases t <;> simp [vertices]

theorem many : 1 < vertices.card := by norm_num [vertices]

theorem convex : Conv tree vertices := fun _ _ _ _ t _ => all t

theorem rows : Rows tree price ones vertices := by
  refine ⟨fun t => by cases t <;> norm_num [price],fun _ _ => by norm_num [ones],?_⟩
  intro i _ j _ _
  simpa [ones] using single_le_sum (f := fun _ : Node => (1:ℝ))
    (fun _ _ => zero_le_one) (tree.left i j)

theorem row (z : Node) : cost price (ones z) vertices = 21 := by
  norm_num [vertices,cost,price,ones]

theorem outside (z i : Node) (hne : i ≠ z) :
    outer tree price ones vertices vertices z i = if z = hub then 11 else 10 := by
  have eq : vertices \ side tree vertices z i =
      (if z = hub then if i = a then {hub,b} else {hub,a} else {z}) := by
    ext t
    cases z <;> cases i <;> cases t <;> simp_all [vertices,side,tree,path]
  rw [outer,eq]
  cases z <;> cases i <;> norm_num [cost,price,ones]

theorem value (z : Node) :
    uncapped tree price ones vertices vertices z = if z = hub then 11 else 10 := by
  apply le_antisymm
  · obtain ⟨i,hi,ne⟩ := exists_mem_ne many z
    rw [← outside z i ne]
    exact ((le_uncapped (all z)).mp le_rfl).2 i (mem_erase.mpr ⟨ne,hi⟩)
  · refine (le_uncapped (all z)).mpr ⟨?_,?_⟩
    · rw [row]
      split <;> norm_num
    · intro i hi
      rw [outside z i (mem_erase.mp hi).1]

/-- The price cap changes the maximum on the three-vertex path with
    prices 10, 1, 10 and the all-ones matrix. -/
theorem strict_example :
    oldScale tree price ones vertices vertices = 11 ∧
    scale tree price ones vertices vertices = 10 := by
  have ne : vertices.Nonempty := ⟨hub,all _⟩
  constructor
  · rw [oldScale_eq_max_uncapped rows convex many]
    apply le_antisymm
    · obtain ⟨z,_,h⟩ :=
        (le_greatest (b := uncapped tree price ones vertices vertices) ne).mp le_rfl
      apply h.trans
      rw [value]
      split <;> norm_num
    · exact (le_greatest ne).mpr ⟨hub,all _,by norm_num [value]⟩
  · apply le_antisymm
    · obtain ⟨z,hz,e⟩ := winner (g := tree) (w := price) (x := ones) (H := vertices) ne
      rw [← e,score_eq_min hz,value]
      cases z <;> norm_num [price]
    · apply le_trans _ (score_le (all a))
      rw [score_eq_min (all a),value]
      norm_num [price]

end Three

end TreeSearch.P12.Critical

#print axioms TreeSearch.P12.Critical.least
#print axioms TreeSearch.P12.Critical.greatest
#print axioms TreeSearch.P12.Critical.le_least
#print axioms TreeSearch.P12.Critical.le_greatest
#print axioms TreeSearch.P12.Critical.edges
#print axioms TreeSearch.P12.Critical.mem_edges
#print axioms TreeSearch.P12.Critical.edges_nonempty
#print axioms TreeSearch.P12.Critical.sideValue
#print axioms TreeSearch.P12.Critical.edgeValue
#print axioms TreeSearch.P12.Critical.oldScale
#print axioms TreeSearch.P12.Critical.GoodSide
#print axioms TreeSearch.P12.Critical.EdgeTest
#print axioms TreeSearch.P12.Critical.le_edgeValue
#print axioms TreeSearch.P12.Critical.le_oldScale_edges
#print axioms TreeSearch.P12.Critical.edgeTest_iff_center
#print axioms TreeSearch.P12.Critical.le_oldScale_iff
#print axioms TreeSearch.P12.Critical.uncapped
#print axioms TreeSearch.P12.Critical.le_uncapped
#print axioms TreeSearch.P12.Critical.le_uncapped_all
#print axioms TreeSearch.P12.Critical.uncapped_le_oldScale
#print axioms TreeSearch.P12.Critical.oldScale_eq_max_uncapped
#print axioms TreeSearch.P12.Critical.score_eq_min
#print axioms TreeSearch.P12.Critical.scale_le_oldScale
#print axioms TreeSearch.P12.Critical.oldScale_pos
#print axioms TreeSearch.P12.Critical.scale_eq_oldScale_iff
#print axioms TreeSearch.P12.Critical.prefix_progress
#print axioms TreeSearch.P12.Critical.oldScale_progress
#print axioms TreeSearch.P12.Critical.oldScale_batch
#print axioms TreeSearch.P12.Critical.oldScale_advance
#print axioms TreeSearch.P12.Critical.Three.Node
#print axioms TreeSearch.P12.Critical.Three.forall_node
#print axioms TreeSearch.P12.Critical.Three.path
#print axioms TreeSearch.P12.Critical.Three.tree
#print axioms TreeSearch.P12.Critical.Three.vertices
#print axioms TreeSearch.P12.Critical.Three.price
#print axioms TreeSearch.P12.Critical.Three.ones
#print axioms TreeSearch.P12.Critical.Three.all
#print axioms TreeSearch.P12.Critical.Three.many
#print axioms TreeSearch.P12.Critical.Three.convex
#print axioms TreeSearch.P12.Critical.Three.rows
#print axioms TreeSearch.P12.Critical.Three.row
#print axioms TreeSearch.P12.Critical.Three.outside
#print axioms TreeSearch.P12.Critical.Three.value
#print axioms TreeSearch.P12.Critical.Three.strict_example
