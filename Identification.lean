import Main

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph TreeFlow
open scoped Classical
namespace TreeSearch

section AbstractGeo
variable {V : Type} {g : Geo V}

/-- Adaptive vertex-query strategy under the ICALP 2017 identification model
    (arXiv:1702.08207, Section 2.1-2.2): once the surviving candidate set has
    cardinality at most 1, the target is uniquely identified with zero further
    queries (`stop`), or the algorithm may query an active vertex `q ∈ K` (`ask`). -/
inductive SearchId (g : Geo V) : Finset V → (V → Finset V) → Prop where
  | stop {K : Finset V} (Q : V → Finset V) (hcard : K.card ≤ 1)
      (bills : ∀ i ∈ K, Q i = ∅) : SearchId g K Q
  | ask {K : Finset V} {Q : V → Finset V} (q : V) (hq : q ∈ K)
      (hit : Q q = {q})
      (T : Finset V → V → Finset V)
      (branch : ∀ v ∈ K, v ≠ q → SearchId g (side g K q v) (T (side g K q v)))
      (bills : ∀ v ∈ K, v ≠ q → ∀ i ∈ side g K q v, Q i = insert q (T (side g K q v) i)) :
      SearchId g K Q

/-- Every strategy that explicitly hits the target is also a valid identification strategy. -/
theorem Search.toSearchId {K : Finset V} {Q : V → Finset V}
    (hs : Search g K Q) : SearchId g K Q := by
  induction hs with
  | empty Q =>
    exact SearchId.stop Q (by simp) (fun i hi => (notMem_empty i hi).elim)
  | ask q hq hit T _ bills ih =>
    exact SearchId.ask q hq hit T ih bills

/-- Every query billed to a surviving candidate lies inside the active set. -/
theorem SearchId.support {K : Finset V} {Q : V → Finset V}
    (hs : SearchId g K Q) : ∀ i ∈ K, Q i ⊆ K := by
  induction hs with
  | stop _ _ bills =>
    intro i hi
    rw [bills i hi]
    exact empty_subset _
  | @ask K Q q hq hit T _ bills ih =>
    intro i hi
    by_cases he : i = q
    · subst i
      rw [hit]
      exact singleton_subset_iff.mpr hq
    · have hm : i ∈ side g K q i := side_mem hi he
      rw [bills i hi he i hm]
      exact insert_subset hq ((ih i hi he i hm).trans (side_sub g K q i))

/-- A child branch never re-queries the parent pivot `q`. -/
theorem SearchId.fresh {K : Finset V} {q v : V} {Q : V → Finset V}
    (hs : SearchId g (side g K q v) Q) {i : V} (hi : i ∈ side g K q v) :
    q ∉ Q i :=
  fun hq => side_miss g K q v (hs.support i hi hq)

/-- Every finite candidate subset admits at least one valid identification strategy. -/
theorem exists_searchId (g : Geo V) (K : Finset V) : ∃ Q, SearchId g K Q := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases hc : K.card ≤ 1
    · exact ⟨fun _ => ∅, SearchId.stop _ hc (fun _ _ => rfl)⟩
    · have hne : K.Nonempty := card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      have rep (A : Finset V) : ∃ U : V → Finset V, A ⊂ K → SearchId g A U := by
        by_cases hA : A ⊂ K
        · exact ⟨(ih A hA).choose, fun _ => (ih A hA).choose_spec⟩
        · exact ⟨fun _ => ∅, fun hA' => (hA hA').elim⟩
      let T : Finset V → V → Finset V := fun A => (rep A).choose
      let Q : V → Finset V := fun i =>
        if i = q then {q} else insert q (T (side g K q i) i)
      refine ⟨Q, SearchId.ask q hq (ite_eq_left rfl) T ?_ ?_⟩
      · intro v hv _
        have hlt : side g K q v ⊂ K :=
          ⟨side_sub g K q v, fun he => side_miss g K q v (he hq)⟩
        exact (rep (side g K q v)).choose_spec hlt
      · intro v _ _ i hi
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hi)
        have heq : side g K q i = side g K q v := side_eq (mem_filter.mp hi).2
        dsimp only [Q]
        rw [ite_eq_right hiq, heq]

theorem side_mono {A K : Finset V} {z v : V} (sub : A ⊆ K) :
    side g A z v ⊆ side g K z v := by
  intro i hi
  obtain ⟨hiA, hni⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨sub hiA, hni⟩

/-- Restricting an identification strategy to a convex subset never adds queries. -/
theorem SearchId.restrict {K A : Finset V} {P : V → Finset V}
    (hs : SearchId g K P) (sub : A ⊆ K) (cv : Conv g A) :
    ∃ P_A, SearchId g A P_A ∧ ∀ i ∈ A, P_A i ⊆ P i := by
  induction hs generalizing A with
  | stop _ hcard _ =>
    have hcA : A.card ≤ 1 := (card_le_card sub).trans hcard
    exact ⟨fun _ => ∅, SearchId.stop _ hcA (fun _ _ => rfl),
      fun _ _ => empty_subset _⟩
  | @ask K Q q _ hit T _ bills ih =>
    by_cases hqA : q ∈ A
    · let Child (B : Finset V) : Prop := ∃ v ∈ A, v ≠ q ∧ B = side g A q v
      have rep (B : Finset V) : ∃ U : V → Finset V,
          ∀ hB : Child B,
            SearchId g B U ∧
            ∀ i ∈ B, U i ⊆ T (side g K q hB.choose) i := by
        by_cases hB : Child B
        · obtain ⟨hvA, hne, heq⟩ := hB.choose_spec
          have hsubB : B ⊆ side g K q hB.choose :=
            (subset_of_eq heq).trans (side_mono sub)
          have hcvB : Conv g B := by
            rw [heq]
            exact side_conv cv
          obtain ⟨U, hsU, hsubU⟩ := ih hB.choose (sub hvA) hne hsubB hcvB
          exact ⟨U, fun hB' => by
            have hsame : hB' = hB := Subsingleton.elim _ _
            subst hsame
            exact ⟨hsU, hsubU⟩⟩
        · exact ⟨fun _ => ∅, fun hB' => (hB hB').elim⟩
      let T_A : Finset V → V → Finset V := fun B => (rep B).choose
      let P_A : V → Finset V := fun i =>
        if i = q then {q} else insert q (T_A (side g A q i) i)
      refine ⟨P_A, SearchId.ask q hqA (ite_eq_left rfl) T_A ?_ ?_, ?_⟩
      · intro v hv hvq
        exact ((rep (side g A q v)).choose_spec ⟨v, hv, hvq, rfl⟩).1
      · intro v _ _ i hi
        have hiq : i ≠ q := fun he => side_miss g A q v (he ▸ hi)
        have heq : side g A q i = side g A q v := side_eq (mem_filter.mp hi).2
        dsimp only [P_A]
        rw [ite_eq_right hiq, heq]
      · intro i hi
        dsimp only [P_A]
        by_cases hiq : i = q
        · subst i
          rw [ite_eq_left rfl, hit]
        · rw [ite_eq_right hiq]
          have hB : Child (side g A q i) := ⟨i, hi, hiq, rfl⟩
          obtain ⟨hv₀A, hne₀, heq₀⟩ := hB.choose_spec
          have hiB : i ∈ side g A q i := side_mem hi hiq
          have hiK₀ : i ∈ side g K q hB.choose := side_mono sub (heq₀ ▸ hiB)
          have hU := ((rep (side g A q i)).choose_spec hB).2 i hiB
          rw [bills hB.choose (sub hv₀A) hne₀ i hiK₀]
          exact insert_subset_insert q hU
    · rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · exact ⟨fun _ => ∅, SearchId.stop _ (by simp) (fun i hi => (notMem_empty i hi).elim),
          fun i hi => (notMem_empty i hi).elim⟩
      · have ha₀q : a₀ ≠ q := fun he => hqA (he ▸ ha₀)
        have hsub : A ⊆ side g K q a₀ := side_contains cv sub hqA ha₀
        obtain ⟨P_A, hsA, hsubP⟩ := ih a₀ (sub ha₀) ha₀q hsub cv
        refine ⟨P_A, hsA, ?_⟩
        intro i hi
        rw [bills a₀ (sub ha₀) ha₀q i (hsub hi)]
        exact (hsubP i hi).trans (subset_insert q _)

/-- Along every path between `i` and any distinct candidate `u ∈ K`, an identification
    strategy must query at least one vertex on `g.p i u` when searching for `i`. -/
theorem SearchId.path_hit {K : Finset V} {P : V → Finset V}
    (hs : SearchId g K P) {i u : V} (hi : i ∈ K) (hu : u ∈ K) (hui : u ≠ i) :
    ∃ t ∈ g.p i u, t ∈ P i := by
  induction hs with
  | @stop K _ hcard _ =>
    exfalso
    have hlt : ({i} : Finset V) ⊂ K :=
      ⟨singleton_subset_iff.mpr hi, fun he => hui (mem_singleton.mp (he hu))⟩
    have hc := card_lt_card hlt
    rw [card_singleton] at hc
    omega
  | @ask K Q q _ hit T _ bills ih =>
    by_cases hiq : i = q
    · subst i
      rw [hit]
      exact ⟨q, g.left q u, mem_singleton_self q⟩
    · have hiS : i ∈ side g K q i := side_mem hi hiq
      by_cases hqp : q ∈ g.p i u
      · rw [bills i hi hiq i hiS]
        exact ⟨q, hqp, mem_insert_self q _⟩
      · have huS : u ∈ side g K q i := mem_filter.mpr ⟨hu, reverseAvoid hqp⟩
        obtain ⟨t, htp, htT⟩ := ih i hi hiq hiS huS
        rw [bills i hi hiq i hiS]
        exact ⟨t, htp, mem_insert_of_mem htT⟩

/-- Completion of an identification strategy into a target-hitting strategy by adding
    at most the target `i` itself at singleton leaves. -/
theorem SearchId.toSearch {K : Finset V} {P : V → Finset V}
    (hs : SearchId g K P) :
    ∃ P_hit, Search g K P_hit ∧ ∀ i ∈ K, P_hit i ⊆ insert i (P i) := by
  induction hs with
  | @stop K Q hcard _ =>
    rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨fun _ => ∅, Search.empty _, fun i hi => (notMem_empty i hi).elim⟩
    · have hall (v : V) (hv : v ∈ K) : v = a := by
        by_contra hne
        have hlt : ({a} : Finset V) ⊂ K :=
          ⟨singleton_subset_iff.mpr ha, fun he => hne (mem_singleton.mp (he hv))⟩
        have hc := card_lt_card hlt
        rw [card_singleton] at hc
        omega
      refine ⟨fun _ => {a}, Search.ask a ha rfl (fun _ _ => ∅)
        (fun v hv hva => (hva (hall v hv)).elim)
        (fun v hv hva => (hva (hall v hv)).elim), ?_⟩
      intro i hi
      obtain rfl : i = a := hall i hi
      exact singleton_subset_iff.mpr (mem_insert_self i (Q i))
  | @ask K Q q hq hit T _ bills ih =>
    let Valid (B : Finset V) : Prop := ∃ v ∈ K, v ≠ q ∧ B = side g K q v
    have rep (B : Finset V) : ∃ U : V → Finset V,
        Valid B → Search g B U ∧ ∀ i ∈ B, U i ⊆ insert i (T B i) := by
      by_cases hB : Valid B
      · obtain ⟨v₀, hv₀, hne₀, rfl⟩ := hB
        obtain ⟨U, hsU, hsubU⟩ := ih v₀ hv₀ hne₀
        exact ⟨U, fun _ => ⟨hsU, hsubU⟩⟩
      · exact ⟨fun _ => ∅, fun hB' => (hB hB').elim⟩
    let T_hit : Finset V → V → Finset V := fun B => (rep B).choose
    let P_hit : V → Finset V := fun i =>
      if i = q then {q} else insert q (T_hit (side g K q i) i)
    refine ⟨P_hit, Search.ask q hq (ite_eq_left rfl) T_hit ?_ ?_, ?_⟩
    · intro v hv hvq
      exact ((rep (side g K q v)).choose_spec ⟨v, hv, hvq, rfl⟩).1
    · intro v _ _ i hi
      have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hi)
      have heq : side g K q i = side g K q v := side_eq (mem_filter.mp hi).2
      dsimp only [P_hit]
      rw [ite_eq_right hiq, heq]
    · intro i hi
      dsimp only [P_hit]
      by_cases hiq : i = q
      · subst i
        rw [ite_eq_left rfl]
        exact singleton_subset_iff.mpr (mem_insert_self _ _)
      · rw [ite_eq_right hiq]
        have hiB : i ∈ side g K q i := side_mem hi hiq
        have hU := ((rep (side g K q i)).choose_spec ⟨i, hi, hiq, rfl⟩).2 i hiB
        rw [bills i hi hiq i hiB]
        intro t ht
        rcases mem_insert.mp ht with rfl | htU
        · exact mem_insert_of_mem (mem_insert_self t _)
        · rcases mem_insert.mp (hU htU) with rfl | htT
          · exact mem_insert_self t _
          · exact mem_insert_of_mem (mem_insert_of_mem htT)

/-- Batch scanning soundness for `SearchId` under nonnegative vertex weights (`0 ≤ w t`). -/
theorem scan_sound_id {K C : Finset V} {w b : V → ℝ} {Q : V → Finset V}
    {T : Finset V → V → Finset V} (hw : ∀ t, 0 ≤ w t) (hk : Conv g K)
    (run : Scan g T K C Q) (hbudget : ∀ i ∈ K, (∑ t ∈ C, w t) ≤ b i)
    (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty → Disjoint A C → Whole g K C A →
      SearchId g A (T A) ∧ ∀ i ∈ A, (∑ t ∈ T A i, w t) ≤ b i - ∑ t ∈ C, w t) :
    SearchId g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ b i := by
  induction C using Finset.strongInductionOn generalizing K Q b with
  | _ C ih =>
    cases run with
    | done hd =>
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨SearchId.stop _ (by simp) (fun i hi => (notMem_empty i hi).elim),
          fun i hi => (notMem_empty i hi).elim⟩
      have ht := next K Subset.rfl hk hne hd (fun _ _ _ hv _ => hv)
      exact ⟨ht.1, fun i hi => (ht.2 i hi).trans
        (sub_le_self _ (sum_nonneg fun t _ => hw t))⟩
    | ask q hq hc U branch =>
      have hsum := add_sum_erase C w hc
      have child (v : V) (hv : v ∈ K) (hne : v ≠ q) :
          SearchId g (side g K q v) (U (side g K q v)) ∧
          ∀ i ∈ side g K q v, (∑ t ∈ U (side g K q v) i, w t) ≤ b i - w q := by
        refine ih (C.erase q) (erase_ssubset hc) (b := fun i => b i - w q)
          (side_conv hk) (branch v hv hne) ?_ ?_
        · intro i hi
          have hb := hbudget i (side_sub g K q v hi)
          linarith only [hb, hsum]
        · intro A hA ha hn hd whole
          have hdA : Disjoint A C := by
            refine disjoint_left.mpr fun i hi hic => ?_
            have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hA hi)
            exact disjoint_left.mp hd hi (mem_erase.mpr ⟨hiq, hic⟩)
          have hall : Whole g K C A := by
            intro i hi j hj hsep
            have ha1 : q ∉ g.p i j := fun h => disjoint_left.mp hsep h hc
            have hj1 : j ∈ side g K q v :=
              mem_filter.mpr ⟨hj, notPath (reverseAvoid ha1) (mem_filter.mp (hA hi)).2⟩
            exact whole i hi j hj1 (hsep.mono_right (erase_subset _ _))
          obtain ⟨ht, hb⟩ := next A (hA.trans (side_sub g K q v)) ha hn hdA hall
          refine ⟨ht, ?_⟩
          intro i hi
          linarith only [hsum, hb i hi]
      refine ⟨SearchId.ask q hq (ite_eq_left rfl) U (fun v hv hne => (child v hv hne).1) ?_, ?_⟩
      · intro v _ _ i hi
        have hiq : i ≠ q := fun he => side_miss g K q v (he ▸ hi)
        have he : side g K q i = side g K q v := side_eq (mem_filter.mp hi).2
        rw [ite_eq_right hiq, he]
      · intro i hi
        change (∑ t ∈ (if i = q then ({q} : Finset V) else insert q (U (side g K q i) i)), w t) ≤ b i
        by_cases he : i = q
        · subst i
          rw [ite_eq_left rfl, sum_singleton]
          exact (single_le_sum (f := w) (fun t _ => hw t) hc).trans (hbudget q hq)
        · have ht := (child i hi he).2 i (side_mem hi he)
          rw [ite_eq_right he]
          by_cases hm : q ∈ U (side g K q i) i
          · rw [insert_eq_of_mem hm]
            exact ht.trans (sub_le_self _ (hw q))
          · rw [sum_insert hm, add_comm]
            exact le_sub_iff_add_le.mp ht

end AbstractGeo

section StarBridge
variable {V : Type} {G : SimpleGraph V}

/-- Neighbors of `v` inside a candidate subset `A`. -/
def nbrs (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  A.filter (G.Adj v)

/-- Star-truncated vertex weight inside `A`: `min (w v) (∑_{u ∈ N_A(v)} w u)`. -/
def starCap (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) (v : V) : ℝ :=
  min (w v) (∑ u ∈ nbrs G A v, w u)

/-- Globally positive extension of the `A`-local star-truncated weight (`1` outside `A`). -/
def posStar (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) (v : V) : ℝ :=
  if v ∈ A then starCap G w A v else 1

/-- Integer star-truncated weight inside `A`. -/
def starCapNat (G : SimpleGraph V) (p : V → ℕ) (A : Finset V) (v : V) : ℕ :=
  min (p v) (∑ u ∈ nbrs G A v, p u)

/-- Globally positive integer extension (`1` outside `A`). -/
def posStarNat (G : SimpleGraph V) (p : V → ℕ) (A : Finset V) (v : V) : ℕ :=
  if v ∈ A then starCapNat G p A v else 1

theorem posStarNat_cast (G : SimpleGraph V) (p : V → ℕ) (A : Finset V) (v : V) :
    (posStarNat G p A v : ℝ) = posStar G (fun t => (p t : ℝ)) A v := by
  unfold posStarNat posStar starCapNat starCap
  split
  · rcases le_total (p v) (∑ u ∈ nbrs G A v, p u) with hle | hle
    · have hle' : (p v : ℝ) ≤ ∑ u ∈ nbrs G A v, (p u : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hle
      rw [min_eq_left hle, min_eq_left hle']
    · have hle' : (∑ u ∈ nbrs G A v, (p u : ℝ)) ≤ (p v : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hle
      rw [min_eq_right hle, min_eq_right hle', Nat.cast_sum]
  · simp

theorem adj_interval (h : G.IsTree) {i u : V} (hadj : G.Adj i u) :
    (treeGeo h).p i u = {i, u} := by
  have hp : (Walk.cons hadj Walk.nil).IsPath := by
    simp [Walk.isPath_def, hadj.ne]
  change interval h i u = {i, u}
  unfold interval
  rw [route_eq h hp]
  simp

/-- If an identification strategy on `A` identifies `i ∈ A` without ever querying `i`,
    then it must have queried every neighbor of `i` in `A`. -/
theorem SearchId.neighbors_subset (h : G.IsTree) {A : Finset V} {P : V → Finset V}
    (hs : SearchId (treeGeo h) A P) {i : V} (hi : i ∈ A) (hni : i ∉ P i) :
    nbrs G A i ⊆ P i := by
  intro u hu
  obtain ⟨huA, hadj⟩ := mem_filter.mp hu
  obtain ⟨t, htp, htP⟩ := hs.path_hit hi huA hadj.ne.symm
  rw [adj_interval h hadj] at htp
  rcases mem_insert.mp htp with rfl | htu
  · exact (hni htP).elim
  · obtain rfl := mem_singleton.mp htu
    exact htP

/-- In any convex subset `B ⊆ A`, the first step along the tree path from `q ∈ B`
    to any distinct `z ∈ B` lies in `B` and in `nbrs G A q`. -/
theorem first_step_mem_nbrs (h : G.IsTree) {A B : Finset V}
    (subBA : B ⊆ A) (cvB : Conv (treeGeo h) B) {q z : V}
    (hq : q ∈ B) (hz : z ∈ B) (hne : q ≠ z) :
    ∃ u ∈ B, u ∈ nbrs G A q := by
  have hnil : ¬ (route h q z).Nil := Walk.not_nil_of_ne hne
  let u := (route h q z).snd
  have hadj : G.Adj q u := (route h q z).adj_snd hnil
  have hmem : u ∈ (treeGeo h).p q z :=
    (mem_interval h).mpr ((route h q z).getVert_mem_support 1)
  have huB : u ∈ B := cvB hq hz hmem
  exact ⟨u, huB, mem_filter.mpr ⟨subBA huB, hadj⟩⟩

theorem nbrs_nonempty (h : G.IsTree) {A : Finset V}
    (cvA : Conv (treeGeo h) A) (hcard : 2 ≤ A.card) {v : V} (hv : v ∈ A) :
    (nbrs G A v).Nonempty := by
  have hne_erase : (A.erase v).Nonempty := by
    have hc := card_erase_of_mem hv
    exact card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hne_erase
  obtain ⟨hzv, hzA⟩ := mem_erase.mp hz
  obtain ⟨u, _, huN⟩ := first_step_mem_nbrs h Subset.rfl cvA hv hzA hzv.symm
  exact ⟨u, huN⟩

theorem posStar_nonneg {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) (A : Finset V) (t : V) :
    0 ≤ posStar G w A t := by
  unfold posStar starCap
  split
  · exact le_min (hw t) (sum_nonneg fun u _ => hw u)
  · exact zero_le_one

theorem posStar_le_self {A : Finset V} {w : V → ℝ} {t : V} (ht : t ∈ A) :
    posStar G w A t ≤ w t := by
  unfold posStar starCap
  rw [ite_eq_left ht]
  exact min_le_left _ _

theorem posStar_pos (h : G.IsTree) {A : Finset V} {w : V → ℝ}
    (cvA : Conv (treeGeo h) A) (hcard : 2 ≤ A.card) (hwA : ∀ t ∈ A, 0 < w t) :
    ∀ t : V, 0 < posStar G w A t := by
  intro t
  unfold posStar starCap
  split
  · next ht =>
    refine lt_min (hwA t ht) ?_
    obtain ⟨u, hu⟩ := nbrs_nonempty h cvA hcard ht
    have huA : u ∈ A := (mem_filter.mp hu).1
    exact (hwA u huA).trans_le
      (single_le_sum (f := w) (fun x hx => (hwA x (mem_filter.mp hx).1).le) hu)
  · exact zero_lt_one

theorem posStarNat_pos (h : G.IsTree) {A : Finset V} {p : V → ℕ}
    (cvA : Conv (treeGeo h) A) (hcard : 2 ≤ A.card) (hpA : ∀ t ∈ A, 0 < p t) :
    ∀ t : V, 0 < posStarNat G p A t := by
  intro t
  have hwA : ∀ x ∈ A, 0 < (p x : ℝ) := fun x hx => by exact_mod_cast hpA x hx
  have hpos := posStar_pos h cvA hcard hwA t
  rw [← posStarNat_cast] at hpos
  exact_mod_cast hpos

/-- Lower-bound bridge: every identification strategy `P` on `A` extends to a
    target-hitting strategy `P_hit` on `A` whose `posStar`-cost is at most twice
    the `w`-cost of `P` on every target `i ∈ A`. -/
theorem toSearch_posStar_cost (h : G.IsTree) {A : Finset V} {w : V → ℝ} {P : V → Finset V}
    (hw : ∀ t, 0 ≤ w t) (hs : SearchId (treeGeo h) A P) :
    ∃ P_hit, Search (treeGeo h) A P_hit ∧
      ∀ i ∈ A, (∑ t ∈ P_hit i, posStar G w A t) ≤ 2 * (∑ t ∈ P i, w t) := by
  obtain ⟨P_hit, hs_hit, hsub⟩ := hs.toSearch
  refine ⟨P_hit, hs_hit, ?_⟩
  intro i hi
  have hle_ins : (∑ t ∈ P_hit i, posStar G w A t) ≤
      ∑ t ∈ insert i (P i), posStar G w A t :=
    sum_le_sum_of_subset_of_nonneg (hsub i hi) (fun t _ _ => posStar_nonneg hw A t)
  have hP_le : (∑ t ∈ P i, posStar G w A t) ≤ ∑ t ∈ P i, w t :=
    sum_le_sum fun t ht => posStar_le_self (hs.support i hi ht)
  have hP_nn : 0 ≤ ∑ t ∈ P i, w t := sum_nonneg fun t _ => hw t
  by_cases hiP : i ∈ P i
  · rw [insert_eq_of_mem hiP] at hle_ins
    linarith
  · rw [sum_insert hiP] at hle_ins
    have hi_cap : posStar G w A i ≤ ∑ u ∈ nbrs G A i, w u := by
      unfold posStar starCap
      rw [ite_eq_left hi]
      exact min_le_right _ _
    have hnbr_le : (∑ u ∈ nbrs G A i, w u) ≤ ∑ t ∈ P i, w t :=
      sum_le_sum_of_subset_of_nonneg (hs.neighbors_subset h hi hiP) (fun t _ _ => hw t)
    linarith

/-- Upper-bound restoration: every target-hitting strategy `Q_hit` on a convex subset `K ⊆ A`
    translates with factor 1 (zero extra loss) into an identification strategy `Q_id` on `K`
    whose actual `w`-cost never exceeds the `posStar G w A`-cost of `Q_hit`. -/
theorem hit_to_id (h : G.IsTree) {A K : Finset V} {w : V → ℝ} {Q_hit : V → Finset V}
    (hw : ∀ t, 0 ≤ w t) (subKA : K ⊆ A) (cvK : Conv (treeGeo h) K)
    (hs : Search (treeGeo h) K Q_hit) :
    ∃ Q_id, SearchId (treeGeo h) K Q_id ∧
      ∀ i ∈ K, (∑ t ∈ Q_id i, w t) ≤ ∑ t ∈ Q_hit i, posStar G w A t := by
  induction hs with
  | empty _ =>
    exact ⟨fun _ => ∅, SearchId.stop _ (by simp) (fun i hi => (notMem_empty i hi).elim),
      fun i hi => (notMem_empty i hi).elim⟩
  | @ask K Q q hq hit T branch_hit bills ih =>
    have hqA : q ∈ A := subKA hq
    let ValidSide (S : Finset V) : Prop :=
      ∃ v ∈ K, v ≠ q ∧ S = side (treeGeo h) K q v
    have rep (S : Finset V) : ∃ U : V → Finset V,
        ValidSide S →
          SearchId (treeGeo h) S U ∧
          ∀ i ∈ S, (∑ t ∈ U i, w t) ≤ ∑ t ∈ T S i, posStar G w A t := by
      by_cases hS : ValidSide S
      · obtain ⟨v₀, hv₀, hne₀, rfl⟩ := hS
        obtain ⟨U, hsU, hpayU⟩ := ih v₀ hv₀ hne₀
          ((side_sub (treeGeo h) K q v₀).trans subKA) (side_conv cvK)
        exact ⟨U, fun _ => ⟨hsU, hpayU⟩⟩
      · exact ⟨fun _ => ∅, fun hS' => (hS hS').elim⟩
    let T_id : Finset V → V → Finset V := fun S => (rep S).choose
    have hQ_decomp (v : V) (hv : v ∈ K) (hvq : v ≠ q) (i : V)
        (hi : i ∈ side (treeGeo h) K q v) :
        (∑ t ∈ Q i, posStar G w A t) =
          posStar G w A q + ∑ t ∈ T (side (treeGeo h) K q v) i, posStar G w A t := by
      rw [bills v hv hvq i hi, sum_insert ((branch_hit v hv hvq).fresh hi)]
    rcases le_or_gt (w q) (∑ u ∈ nbrs G A q, w u) with hlight | hheavy
    · have hq_cost : posStar G w A q = w q := by
        unfold posStar starCap
        rw [ite_eq_left hqA, min_eq_left hlight]
      let Q_id : V → Finset V := fun i =>
        if i = q then {q} else insert q (T_id (side (treeGeo h) K q i) i)
      refine ⟨Q_id, SearchId.ask q hq (ite_eq_left rfl) T_id ?_ ?_, ?_⟩
      · intro v hv hvq
        exact ((rep (side (treeGeo h) K q v)).choose_spec ⟨v, hv, hvq, rfl⟩).1
      · intro v _ _ i hi
        have hiq : i ≠ q := fun he => side_miss (treeGeo h) K q v (he ▸ hi)
        have heq : side (treeGeo h) K q i = side (treeGeo h) K q v :=
          side_eq (mem_filter.mp hi).2
        dsimp only [Q_id]
        rw [ite_eq_right hiq, heq]
      · intro i hi
        dsimp only [Q_id]
        by_cases hiq : i = q
        · subst i
          rw [ite_eq_left rfl, hit, sum_singleton, sum_singleton, hq_cost]
        · rw [ite_eq_right hiq]
          have hiS : i ∈ side (treeGeo h) K q i := side_mem hi hiq
          obtain ⟨hsS, hpayS⟩ :=
            (rep (side (treeGeo h) K q i)).choose_spec ⟨i, hi, hiq, rfl⟩
          rw [sum_insert (hsS.fresh hiS), hQ_decomp i hi hiq i hiS, hq_cost]
          exact add_le_add le_rfl (hpayS i hiS)
    · let C := nbrs G A q
      have hq_cost : posStar G w A q = ∑ u ∈ C, w u := by
        unfold posStar starCap
        rw [ite_eq_left hqA, min_eq_right hheavy.le]
      let b : V → ℝ := fun i => ∑ t ∈ Q i, posStar G w A t
      have hbudget : ∀ i ∈ K, (∑ u ∈ C, w u) ≤ b i := by
        intro i hi
        dsimp only [b]
        rw [← hq_cost]
        by_cases hiq : i = q
        · subst i
          rw [hit, sum_singleton]
        · have hiS : i ∈ side (treeGeo h) K q i := side_mem hi hiq
          rw [hQ_decomp i hi hiq i hiS]
          have hnn : 0 ≤ ∑ t ∈ T (side (treeGeo h) K q i) i, posStar G w A t :=
            sum_nonneg fun t _ => posStar_nonneg hw A t
          linarith
      let RemCond (B : Finset V) : Prop :=
        B ⊆ K ∧ Conv (treeGeo h) B ∧ B.Nonempty ∧ Disjoint B C
      have rem_rep (B : Finset V) : ∃ U : V → Finset V,
          RemCond B →
            SearchId (treeGeo h) B U ∧
            ∀ i ∈ B, (∑ t ∈ U i, w t) ≤ b i - ∑ u ∈ C, w u := by
        by_cases hB : RemCond B
        · obtain ⟨subBK, cvB, neB, disBC⟩ := hB
          by_cases hqB : q ∈ B
          · have hcardB : B.card ≤ 1 := by
              have hsub_q : B ⊆ {q} := by
                intro z hz
                rw [mem_singleton]
                by_contra hzq
                obtain ⟨u, huB, huC⟩ := first_step_mem_nbrs h
                  (subBK.trans subKA) cvB hqB hz (Ne.symm hzq)
                exact disjoint_left.mp disBC huB huC
              exact (card_le_card hsub_q).trans (by simp)
            refine ⟨fun _ => ∅, fun _ => ⟨SearchId.stop _ hcardB (fun _ _ => rfl), ?_⟩⟩
            intro i hi
            rw [sum_empty]
            exact sub_nonneg.mpr (hbudget i (subBK hi))
          · let b₀ := neB.choose
            have hb₀B : b₀ ∈ B := neB.choose_spec
            have hb₀K : b₀ ∈ K := subBK hb₀B
            have hb₀q : b₀ ≠ q := fun he => hqB (he ▸ hb₀B)
            have hB_sub : B ⊆ side (treeGeo h) K q b₀ :=
              side_contains cvB subBK hqB hb₀B
            let S := side (treeGeo h) K q b₀
            obtain ⟨hsS, hpayS⟩ := (rep S).choose_spec ⟨b₀, hb₀K, hb₀q, rfl⟩
            obtain ⟨U_B, hsB, hsubU⟩ := hsS.restrict hB_sub cvB
            refine ⟨U_B, fun _ => ⟨hsB, ?_⟩⟩
            intro i hiB
            have hiS : i ∈ S := hB_sub hiB
            have h1 : (∑ t ∈ U_B i, w t) ≤ ∑ t ∈ T_id S i, w t :=
              sum_le_sum_of_subset_of_nonneg (hsubU i hiB) (fun t _ _ => hw t)
            have h2 := hpayS i hiS
            have h3 : b i = (∑ u ∈ C, w u) + ∑ t ∈ T S i, posStar G w A t := by
              dsimp only [b]
              rw [hQ_decomp b₀ hb₀K hb₀q i hiS, hq_cost]
            linarith
        · exact ⟨fun _ => ∅, fun hB' => (hB hB').elim⟩
      let T_rem : Finset V → V → Finset V := fun B => (rem_rep B).choose
      obtain ⟨Q_id, sc⟩ := scan_total (treeGeo h) T_rem K C
      have hsound := scan_sound_id hw cvK sc hbudget
        (fun B subBK cvB neB disBC _ =>
          (rem_rep B).choose_spec ⟨subBK, cvB, neB, disBC⟩)
      exact ⟨Q_id, hsound.1, hsound.2⟩

end StarBridge

section FullTreeIdentification
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Attainable worst-case query costs on the full tree under the ICALP 2017 identification rule. -/
def expensesId (h : G.IsTree) (w : V → ℝ) : Set ℝ :=
  {D | ∃ P, SearchId (treeGeo h) univ P ∧ worst w univ P (tree_nonempty h) = D}

/-- Optimal worst-case deterministic identification cost on the full tree. -/
def OPT_id (h : G.IsTree) (w : V → ℝ) : ℝ := sInf (expensesId h w)

theorem min_expense_id (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t)
    {Q : V → Finset V} (valid : SearchId (treeGeo h) univ Q) :
    OPT_id h w ≤ worst w univ Q (tree_nonempty h) := by
  obtain ⟨i, hi⟩ := tree_nonempty h
  refine csInf_le (show BddBelow (expensesId h w) from ⟨0, ?_⟩) ⟨Q, valid, rfl⟩
  rintro _ ⟨P, _, rfl⟩
  exact (sum_nonneg fun t _ => hw t).trans (worst_target (tree_nonempty h) hi)

theorem optimum_id_attained (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) :
    ∃ P, SearchId (treeGeo h) univ P ∧ worst w univ P (tree_nonempty h) = OPT_id h w := by
  obtain ⟨Q₀, hQ₀⟩ := exists_searchId (treeGeo h) univ
  let S := (univ : Finset (V → Finset V)).filter (SearchId (treeGeo h) univ)
  have neS : S.Nonempty := ⟨Q₀, mem_filter.mpr ⟨mem_univ _, hQ₀⟩⟩
  obtain ⟨P, hP, least⟩ := exists_min_image S
    (fun T => worst w univ T (tree_nonempty h)) neS
  have valid : SearchId (treeGeo h) univ P := (mem_filter.mp hP).2
  have mem : worst w univ P (tree_nonempty h) ∈ expensesId h w := ⟨P, valid, rfl⟩
  have lb : worst w univ P (tree_nonempty h) ∈ lowerBounds (expensesId h w) := by
    rintro _ ⟨T, ht, rfl⟩
    exact least T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  exact ⟨P, valid, le_antisymm (le_csInf ⟨_, mem⟩ lb) (min_expense_id h hw valid)⟩

theorem opt_id_nonneg (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) :
    0 ≤ OPT_id h w := by
  obtain ⟨P, _, eq⟩ := optimum_id_attained h hw
  obtain ⟨i, hi⟩ := tree_nonempty h
  rw [← eq]
  exact (sum_nonneg fun t _ => hw t).trans (worst_target (tree_nonempty h) hi)

/-- Whenever weights are strictly positive, identification cost never exceeds hitting cost. -/
theorem opt_id_le_opt (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 < w t) :
    OPT_id h w ≤ OPT h w := by
  obtain ⟨P, hP, eq⟩ := optimum_attained h hw
  rw [← eq]
  exact min_expense_id h (fun t => (hw t).le) hP.toSearchId

/-- On a 1-vertex tree, `OPT_id = 0` because no query is required to identify the unique vertex. -/
theorem opt_id_subsingleton (h : G.IsTree) {w : V → ℝ}
    (hcard : (univ : Finset V).card ≤ 1) (hw : ∀ t, 0 ≤ w t) :
    OPT_id h w = 0 := by
  have hs : SearchId (treeGeo h) univ (fun _ => ∅) :=
    SearchId.stop _ hcard (fun _ _ => rfl)
  have hle : OPT_id h w ≤ 0 := by
    refine (min_expense_id h hw hs).trans ?_
    exact worst_upper (tree_nonempty h) (fun _ _ => by simp)
  exact le_antisymm hle (opt_id_nonneg h hw)

/-- Set of zero-weight vertices pre-queried at zero cost in the top-level sweep. -/
def zeroVerts (w : V → ℝ) : Finset V :=
  univ.filter (fun t => w t = 0)

/-- Surviving connected components of cardinality at least 2 after deleting `zeroVerts w`. -/
def activeBlocks (h : G.IsTree) (w : V → ℝ) : Finset (Finset V) :=
  (groups (treeGeo h) univ (zeroVerts w)).filter (fun A => 2 ≤ A.card)

theorem activeBlocks_props (h : G.IsTree) {w : V → ℝ} {A : Finset V}
    (hA : A ∈ activeBlocks h w) :
    Conv (treeGeo h) A ∧ 2 ≤ A.card ∧ A.Nonempty ∧
      ((∀ t, 0 ≤ w t) → ∀ t ∈ A, 0 < w t) := by
  obtain ⟨hgrp, hcard⟩ := mem_filter.mp hA
  obtain ⟨_, cvA, neA, disA, _⟩ := (groups_iff (tree_conv h)).mp hgrp
  refine ⟨cvA, hcard, neA, ?_⟩
  intro hw t htA
  have htz : t ∉ zeroVerts w := disjoint_left.mp disA htA
  have hne0 : w t ≠ 0 := fun h0 => htz (mem_filter.mpr ⟨mem_univ t, h0⟩)
  exact lt_of_le_of_ne (hw t) (Ne.symm hne0)

/-- Top-level zero-weight pre-cleaning assembly: querying `zeroVerts w` first (at cost 0),
    stopping immediately on components with `|A| ≤ 1`, and running `Q_blk A` on each
    `A ∈ activeBlocks h w` produces a single global deterministic `SearchId` policy. -/
theorem assemble_zero_clean (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t)
    {C_fac : ℝ} (hC_nn : 0 ≤ C_fac)
    (Q_blk : Finset V → V → Finset V)
    (hvalid : ∀ A ∈ activeBlocks h w, SearchId (treeGeo h) A (Q_blk A))
    (hbound : ∀ A ∈ activeBlocks h w, ∀ (neA : A.Nonempty) (P_A : V → Finset V),
      SearchId (treeGeo h) A P_A →
      worst w A (Q_blk A) neA ≤ C_fac * worst w A P_A neA) :
    ∃ Q,
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ C_fac * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ C_fac * OPT_id h w := by
  let T : Finset V → V → Finset V := fun A =>
    if 2 ≤ A.card then Q_blk A else fun _ => ∅
  obtain ⟨Q, sc⟩ := scan_total (treeGeo h) T univ (zeroVerts w)
  have hZ_zero : (∑ t ∈ zeroVerts w, w t) = 0 :=
    sum_eq_zero fun t ht => (mem_filter.mp ht).2
  have eval_against (P : V → Finset V) (hP : SearchId (treeGeo h) univ P) :
      SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ C_fac * worst w univ P (tree_nonempty h) := by
    let D := C_fac * worst w univ P (tree_nonempty h)
    have hP_nn : 0 ≤ worst w univ P (tree_nonempty h) := by
      obtain ⟨i, hi⟩ := tree_nonempty h
      exact (sum_nonneg fun t _ => hw t).trans (worst_target (tree_nonempty h) hi)
    have hD_nn : 0 ≤ D := mul_nonneg hC_nn hP_nn
    have hsound := scan_sound_id hw (tree_conv h) sc
      (b := fun _ => D)
      (fun _ _ => by rw [hZ_zero]; exact hD_nn)
      (by
        intro A subA cvA neA disA whA
        have hgrp : A ∈ groups (treeGeo h) univ (zeroVerts w) :=
          (groups_iff (tree_conv h)).mpr ⟨subA, cvA, neA, disA, whA⟩
        dsimp only [T]
        by_cases hc : 2 ≤ A.card
        · rw [ite_eq_left hc]
          have hA : A ∈ activeBlocks h w := mem_filter.mpr ⟨hgrp, hc⟩
          obtain ⟨P_A, hsPA, hsubPA⟩ := hP.restrict subA cvA
          have hwPA : worst w A P_A neA ≤ worst w univ P (tree_nonempty h) := by
            refine worst_upper neA fun i hi => ?_
            exact (sum_le_sum_of_subset_of_nonneg (hsubPA i hi) (fun t _ _ => hw t)).trans
              (worst_target (tree_nonempty h) (subA hi))
          have hwQA : worst w A (Q_blk A) neA ≤ D :=
            (hbound A hA neA P_A hsPA).trans (mul_le_mul_of_nonneg_left hwPA hC_nn)
          refine ⟨hvalid A hA, ?_⟩
          intro i hi
          rw [hZ_zero, sub_zero]
          exact (worst_target neA hi).trans hwQA
        · rw [ite_eq_right hc]
          have hc1 : A.card ≤ 1 := by omega
          refine ⟨SearchId.stop _ hc1 (fun _ _ => rfl), ?_⟩
          intro _ _
          rw [sum_empty, hZ_zero, sub_zero]
          exact hD_nn)
    exact ⟨hsound.1, worst_upper (tree_nonempty h) hsound.2⟩
  obtain ⟨P_opt, hP_opt, heq_opt⟩ := optimum_id_attained h hw
  obtain ⟨hsQ, hopt_bound⟩ := eval_against P_opt hP_opt
  rw [heq_opt] at hopt_bound
  exact ⟨Q, sc, hsQ, fun P hP => (eval_against P hP).2, hopt_bound⟩

theorem factor_nonneg {k : ℕ} (hk : 1 < k) : 0 ≤ factor k := by
  unfold factor
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- Solver-free approximation theorem for the ICALP 2017 identification model with
    arbitrary nonnegative real weights (`0 ≤ w t`) and arbitrary tree size (`|V| ≥ 1`).
    Produces block-level `RunTree` witnesses on every surviving nontrivial component
    and one global deterministic policy achieving `2 * factor k * OPT_id`. -/
theorem icalp2017_weighted_tree_search (h : G.IsTree) {w : V → ℝ}
    (hw : ∀ t, 0 ≤ w t) {k : ℕ} (hk : 1 < k) :
    ∃ (W : Finset V → ℝ) (d j : Finset V → ℕ) (x : Finset V → V → V → ℝ)
      (n : Finset V → ℕ) (Q_hit Q_blk : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ activeBlocks h w,
        Peak (posStar G w A) A (W A) ∧
        Width (posStar G w A) A (d A) ∧
        RunTree (treeGeo h) (posStar G w A) A (W A) k (d A) (j A) (x A) (n A) (Q_hit A) ∧
        2 ^ (n A) ≤ 2 * (k * A.card) + 1 ∧
        SearchId (treeGeo h) A (Q_blk A) ∧
        ∀ i ∈ A, (∑ t ∈ Q_blk A i, w t) ≤ ∑ t ∈ Q_hit A i, posStar G w A t) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ (zeroVerts w) Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 2 * factor k * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 2 * factor k * OPT_id h w := by
  have hfac_nn : 0 ≤ 2 * factor k := mul_nonneg zero_le_two (factor_nonneg hk)
  have blk_data (A : Finset V) :
      ∃ (W₀ : ℝ) (d₀ j₀ : ℕ) (x₀ : V → V → ℝ) (n₀ : ℕ) (Qh QB : V → Finset V),
        A ∈ activeBlocks h w →
          Peak (posStar G w A) A W₀ ∧
          Width (posStar G w A) A d₀ ∧
          RunTree (treeGeo h) (posStar G w A) A W₀ k d₀ j₀ x₀ n₀ Qh ∧
          2 ^ n₀ ≤ 2 * (k * A.card) + 1 ∧
          SearchId (treeGeo h) A QB ∧
          (∀ i ∈ A, (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, posStar G w A t) ∧
          ∀ (neA : A.Nonempty) (P_A : V → Finset V), SearchId (treeGeo h) A P_A →
            worst w A QB neA ≤ 2 * factor k * worst w A P_A neA := by
    by_cases hA : A ∈ activeBlocks h w
    · obtain ⟨cvA, hcard, neA, hwA_imp⟩ := activeBlocks_props h hA
      have hw' : ∀ t : V, 0 < posStar G w A t := posStar_pos h cvA hcard (hwA_imp hw)
      obtain ⟨W₀, d₀, top, wd⟩ := price_spread hw' neA
      obtain ⟨j₀, x₀, n₀, Qh, run⟩ := run_exists cvA hw' neA top wd hk
      obtain ⟨cnt, hs_hit, pay_hit⟩ := run_sound cvA hw' neA top hk run
      obtain ⟨QB, hsQB, hrestore⟩ := hit_to_id h hw Subset.rfl cvA hs_hit
      refine ⟨W₀, d₀, j₀, x₀, n₀, Qh, QB, fun _ => ⟨top, wd, run, cnt, hsQB, hrestore, ?_⟩⟩
      intro neA' P_A hsPA
      obtain ⟨P_hit, hsP_hit, hbridge⟩ := toSearch_posStar_cost h hw hsPA
      have hcap : ∀ i ∈ A, (∑ t ∈ P_hit i, posStar G w A t) ≤ 2 * worst w A P_A neA' :=
        fun i hi => (hbridge i hi).trans
          (mul_le_mul_of_nonneg_left (worst_target neA' hi) zero_le_two)
      have hpay := pay_hit P_hit (2 * worst w A P_A neA') hsP_hit hcap
      refine worst_upper neA' fun i hi => ?_
      calc
        (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, posStar G w A t := hrestore i hi
        _ ≤ factor k * (2 * worst w A P_A neA') := hpay i hi
        _ = 2 * factor k * worst w A P_A neA' := by ring
    · exact ⟨0, 0, 0, fun _ _ => 0, 0, fun _ => ∅, fun _ => ∅, fun hA' => (hA hA').elim⟩
  let W := fun A => (blk_data A).choose
  let d := fun A => (blk_data A).choose_spec.choose
  let j := fun A => (blk_data A).choose_spec.choose_spec.choose
  let x := fun A => (blk_data A).choose_spec.choose_spec.choose_spec.choose
  let n := fun A => (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Q_hit := fun A =>
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Q_blk := fun A =>
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec (A : Finset V) (hA : A ∈ activeBlocks h w) :=
    (blk_data A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hA
  obtain ⟨Q, sc, hsQ, hallQ, hoptQ⟩ := assemble_zero_clean h hw hfac_nn Q_blk
    (fun A hA => (hspec A hA).2.2.2.2.1)
    (fun A hA => (hspec A hA).2.2.2.2.2.2)
  exact ⟨W, d, j, x, n, Q_hit, Q_blk, Q,
    fun A hA => ⟨(hspec A hA).1, (hspec A hA).2.1, (hspec A hA).2.2.1,
      (hspec A hA).2.2.2.1, (hspec A hA).2.2.2.2.1, (hspec A hA).2.2.2.2.2.1⟩,
    sc, hsQ, hallQ, hoptQ⟩

/-- Explicit 34-competitive solver-free guarantee (`k = 49`, `2 * factor 49 = 34`)
    for the ICALP 2017 identification model under nonnegative real weights (`0 ≤ w t`). -/
theorem icalp2017_tree_search_34 (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) :
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  obtain ⟨_, _, _, _, _, _, _, Q, _, _, hsQ, hallQ, hoptQ⟩ :=
    icalp2017_weighted_tree_search h hw (by decide : 1 < 49)
  have h34 : (2 : ℝ) * factor 49 = 34 := by rw [factor_17]; norm_num
  rw [h34] at hallQ hoptQ
  exact ⟨Q, hsQ, hallQ, hoptQ⟩

/-- Normalized fractional relaxation for the identification model across all active blocks. -/
def fractionalId (h : G.IsTree) (w : V → ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∀ A ∈ activeBlocks h w,
    ∃ x y, LinearRows (treeGeo h) (posStar G w A) x A y ∧
      ∀ i ∈ A, cost (posStar G w A) (x i) A ≤ 2 * D}

def LP_id (h : G.IsTree) (w : V → ℝ) : ℝ := sInf (fractionalId h w)

/-- Integrality gap bound `LP_id ≤ OPT_id ≤ 32 * LP_id` for arbitrary nonnegative weights
    (`0 ≤ w t`) and arbitrary tree sizes (`|V| ≥ 1`). -/
theorem icalp2017_lp_id_opt (h : G.IsTree) {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) :
    0 ≤ LP_id h w ∧ LP_id h w ≤ OPT_id h w ∧ OPT_id h w ≤ 32 * LP_id h w := by
  obtain ⟨P_opt, hP_opt, heq_opt⟩ := optimum_id_attained h hw
  have hopt_nn : 0 ≤ OPT_id h w := opt_id_nonneg h hw
  have hmem : OPT_id h w ∈ fractionalId h w := by
    refine ⟨hopt_nn, ?_⟩
    intro A hA
    obtain ⟨cvA, hcard, neA, hwA_imp⟩ := activeBlocks_props h hA
    have hw' : ∀ t : V, 0 < posStar G w A t := posStar_pos h cvA hcard (hwA_imp hw)
    obtain ⟨d, wd⟩ := width_exists hw' neA
    obtain ⟨P_A, hsPA, hsubPA⟩ := hP_opt.restrict (subset_univ A) cvA
    obtain ⟨P_hit, hs_hit, hbridge⟩ := toSearch_posStar_cost h hw hsPA
    have hcan : Can (treeGeo h) (posStar G w A) A (fun _ => 2 * OPT_id h w) := by
      refine ⟨P_hit, hs_hit, fun i hi => (hbridge i hi).trans ?_⟩
      have hle : (∑ t ∈ P_A i, w t) ≤ OPT_id h w := by
        rw [← heq_opt]
        exact (sum_le_sum_of_subset_of_nonneg (hsubPA i hi) (fun t _ _ => hw t)).trans
          (worst_target (tree_nonempty h) (mem_univ i))
      linarith
    exact (linear_sandwich cvA hw' neA wd (2 * OPT_id h w)).1 hcan
  have hbdd : BddBelow (fractionalId h w) := ⟨0, fun _ hD => hD.1⟩
  have hLP_nn : 0 ≤ LP_id h w :=
    le_csInf ⟨OPT_id h w, hmem⟩ (fun _ hD => hD.1)
  have hLP_le : LP_id h w ≤ OPT_id h w := csInf_le hbdd hmem
  have hOPT_le : OPT_id h w ≤ 32 * LP_id h w := by
    rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    refine le_csInf ⟨OPT_id h w, hmem⟩ ?_
    rintro D ⟨hD_nn, hrows⟩
    have blk_round (A : Finset V) :
        ∃ QB : V → Finset V, A ∈ activeBlocks h w →
          SearchId (treeGeo h) A QB ∧ ∀ i ∈ A, (∑ t ∈ QB i, w t) ≤ 32 * D := by
      by_cases hA : A ∈ activeBlocks h w
      · obtain ⟨cvA, hcard, neA, hwA_imp⟩ := activeBlocks_props h hA
        have hw' : ∀ t : V, 0 < posStar G w A t := posStar_pos h cvA hcard (hwA_imp hw)
        obtain ⟨d, wd⟩ := width_exists hw' neA
        obtain ⟨x, y, hx, cap⟩ := hrows A hA
        obtain ⟨⟨Qh, tr⟩, sound⟩ := (linear_sandwich cvA hw' neA wd (2 * D)).2 x y hx cap
        obtain ⟨hs_hit, hworst_hit⟩ := sound Qh _ tr
        obtain ⟨QB, hsQB, hrestore⟩ := hit_to_id h hw Subset.rfl cvA hs_hit
        refine ⟨QB, fun _ => ⟨hsQB, fun i hi => ?_⟩⟩
        have h1 : (∑ t ∈ QB i, w t) ≤ worst (posStar G w A) A Qh neA :=
          (hrestore i hi).trans (worst_target neA hi)
        linarith
      · exact ⟨fun _ => ∅, fun hA' => (hA hA').elim⟩
    let Q_blk : Finset V → V → Finset V := fun A => (blk_round A).choose
    let T : Finset V → V → Finset V := fun A =>
      if 2 ≤ A.card then Q_blk A else fun _ => ∅
    obtain ⟨Q_full, sc⟩ := scan_total (treeGeo h) T univ (zeroVerts w)
    have hZ_zero : (∑ t ∈ zeroVerts w, w t) = 0 :=
      sum_eq_zero fun t ht => (mem_filter.mp ht).2
    have h32D_nn : 0 ≤ 32 * D := by positivity
    have hsound := scan_sound_id hw (tree_conv h) sc
      (b := fun _ => 32 * D)
      (fun _ _ => by rw [hZ_zero]; exact h32D_nn)
      (by
        intro A subA cvA neA disA whA
        have hgrp : A ∈ groups (treeGeo h) univ (zeroVerts w) :=
          (groups_iff (tree_conv h)).mpr ⟨subA, cvA, neA, disA, whA⟩
        dsimp only [T]
        by_cases hc : 2 ≤ A.card
        · rw [ite_eq_left hc]
          have hA : A ∈ activeBlocks h w := mem_filter.mpr ⟨hgrp, hc⟩
          obtain ⟨hsQB, hpayQB⟩ := (blk_round A).choose_spec hA
          refine ⟨hsQB, fun i hi => ?_⟩
          rw [hZ_zero, sub_zero]
          exact hpayQB i hi
        · rw [ite_eq_right hc]
          have hc1 : A.card ≤ 1 := by omega
          refine ⟨SearchId.stop _ hc1 (fun _ _ => rfl), fun _ _ => ?_⟩
          rw [sum_empty, hZ_zero, sub_zero]
          exact h32D_nn)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32), mul_comm]
    exact (min_expense_id h hw hsound.1).trans (worst_upper (tree_nonempty h) hsound.2)
  exact ⟨hLP_nn, hLP_le, hOPT_le⟩

/-- Direct comparison between `OPT_id h w` and the original `Main.LP` evaluated at the
    global star-truncated weight `posStar G w univ` when `2 ≤ Fintype.card V` and `0 < w t`:
    `LP(w*) ≤ 2 * OPT_id(w)` and `OPT_id(w) ≤ 16 * LP(w*)` (combined gap 32). -/
theorem icalp2017_lp_posStar_opt (h : G.IsTree) {w : V → ℝ}
    (hcard : 2 ≤ Fintype.card V) (hw : ∀ t, 0 < w t) :
    let w_star := posStar G w univ
    LP h w_star ≤ 2 * OPT_id h w ∧
    OPT_id h w ≤ 16 * LP h w_star ∧
    ∀ x y B, LinearRows (treeGeo h) w_star x univ y →
      (∀ i ∈ (univ : Finset V), cost w_star (x i) univ ≤ B) →
      ∃ Q_id, SearchId (treeGeo h) univ Q_id ∧
        worst w univ Q_id (tree_nonempty h) ≤ 16 * B := by
  let w_star := posStar G w univ
  have hc_univ : 2 ≤ (univ : Finset V).card := by simpa only [card_univ] using hcard
  have hw_nn : ∀ t, 0 ≤ w t := fun t => (hw t).le
  have hw_star : ∀ t : V, 0 < w_star t :=
    posStar_pos h (tree_conv h) hc_univ (fun t _ => hw t)
  have ne := tree_nonempty h
  obtain ⟨d, wd⟩ := width_exists hw_star ne
  have round_from (x : V → V → ℝ) (y : V → V → V → ℝ) (B : ℝ)
      (hx : LinearRows (treeGeo h) w_star x univ y)
      (cap : ∀ i ∈ (univ : Finset V), cost w_star (x i) univ ≤ B) :
      ∃ Q_id, SearchId (treeGeo h) univ Q_id ∧ worst w univ Q_id ne ≤ 16 * B := by
    obtain ⟨⟨Qh, tr⟩, sound⟩ := (linear_sandwich (tree_conv h) hw_star ne wd B).2 x y hx cap
    obtain ⟨hs_hit, hworst⟩ := sound Qh _ tr
    obtain ⟨Q_id, hs_id, hrestore⟩ := hit_to_id h hw_nn Subset.rfl (tree_conv h) hs_hit
    refine ⟨Q_id, hs_id, worst_upper ne fun i hi => ?_⟩
    exact (hrestore i hi).trans ((worst_target ne hi).trans hworst)
  obtain ⟨P_opt, hP_opt, heq_opt⟩ := optimum_id_attained h hw_nn
  obtain ⟨P_hit, hs_hit, hbridge⟩ := toSearch_posStar_cost h hw_nn hP_opt
  have hmem : 2 * OPT_id h w ∈ fractional h w_star := by
    refine (linear_sandwich (tree_conv h) hw_star ne wd (2 * OPT_id h w)).1 ⟨P_hit, hs_hit, ?_⟩
    intro i hi
    have hle : (∑ t ∈ P_opt i, w t) ≤ OPT_id h w :=
      (worst_target ne hi).trans heq_opt.le
    linarith [hbridge i hi]
  refine ⟨?_, ?_, round_from⟩
  · obtain ⟨i, hi⟩ := ne
    refine csInf_le (show BddBelow (fractional h w_star) from ⟨w_star i, ?_⟩) hmem
    rintro b ⟨x, y, hx, cap⟩
    exact ((linear_iff.mp ⟨y, hx⟩).billSelf hi).trans (cap i hi)
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    refine le_csInf ⟨2 * OPT_id h w, hmem⟩ ?_
    rintro b ⟨x, y, hx, cap⟩
    obtain ⟨Q_id, hs_id, hbound⟩ := round_from x y b hx cap
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16), mul_comm]
    exact (min_expense_id h hw_nn hs_id).trans hbound

/-- Unified ICALP 2017 guarantee combining the 32-gap fractional sandwich and the
    solver-free `2 * factor k` identification strategy construction under `0 ≤ w t`. -/
theorem icalp2017_tree_search_guarantee (h : G.IsTree) {w : V → ℝ}
    (hw : ∀ t, 0 ≤ w t) {k : ℕ} (hk : 1 < k) :
    LP_id h w ≤ OPT_id h w ∧
    OPT_id h w ≤ 32 * LP_id h w ∧
    ∃ Q, SearchId (treeGeo h) univ Q ∧
      worst w univ Q (tree_nonempty h) ≤ 2 * factor k * OPT_id h w := by
  obtain ⟨_, hlo, hhi⟩ := icalp2017_lp_id_opt h hw
  obtain ⟨_, _, _, _, _, _, _, Q, _, _, hsQ, _, hoptQ⟩ :=
    icalp2017_weighted_tree_search h hw hk
  exact ⟨hlo, hhi, Q, hsQ, hoptQ⟩

end FullTreeIdentification

section IntegerComplexityIdentification
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem probe_poly_mono {a b : ℕ} (hab : a ≤ b) :
    (2 * (49 * a) + 1) * (49 ^ 2 * a ^ 3 + 1) ≤
      (2 * (49 * b) + 1) * (49 ^ 2 * b ^ 3 + 1) := by
  have h1 : 2 * (49 * a) + 1 ≤ 2 * (49 * b) + 1 := by omega
  have h2 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
  have h3 : 49 ^ 2 * a ^ 3 + 1 ≤ 49 ^ 2 * b ^ 3 + 1 := by omega
  exact Nat.mul_le_mul h1 h3

theorem probe_poly_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * (49 * a) + 1) * (49 ^ 2 * a ^ 3 + 1) +
      (2 * (49 * b) + 1) * (49 ^ 2 * b ^ 3 + 1) ≤
      (2 * (49 * (a + b)) + 1) * (49 ^ 2 * (a + b) ^ 3 + 1) := by
  have ha2b : 1 ≤ a ^ 2 * b := by
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hab2 : 1 ≤ a * b ^ 2 := by
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    nlinarith
  have hcube : a ^ 3 + b ^ 3 + 2 ≤ (a + b) ^ 3 := by nlinarith
  have hca : a ^ 3 ≤ (a + b) ^ 3 := by omega
  have hcb : b ^ 3 ≤ (a + b) ^ 3 := by omega
  let M := 49 ^ 2 * (a + b) ^ 3 + 1
  have hMa : 49 ^ 2 * a ^ 3 + 1 ≤ M := by dsimp only [M]; omega
  have hMb : 49 ^ 2 * b ^ 3 + 1 ≤ M := by dsimp only [M]; omega
  have hrem : (49 ^ 2 * a ^ 3 + 1) + (49 ^ 2 * b ^ 3 + 1) ≤ M := by
    dsimp only [M]
    omega
  calc
    (2 * (49 * a) + 1) * (49 ^ 2 * a ^ 3 + 1) +
        (2 * (49 * b) + 1) * (49 ^ 2 * b ^ 3 + 1)
      = 98 * a * (49 ^ 2 * a ^ 3 + 1) + 98 * b * (49 ^ 2 * b ^ 3 + 1) +
          ((49 ^ 2 * a ^ 3 + 1) + (49 ^ 2 * b ^ 3 + 1)) := by ring
    _ ≤ 98 * a * M + 98 * b * M + M :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ hMa) (Nat.mul_le_mul_left _ hMb))
          hrem
    _ = (2 * (49 * (a + b)) + 1) * M := by ring

theorem sum_probe_poly_le {α : Type} (S : Finset α) (f : α → ℕ) {N : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ f x) (hsum : (∑ x ∈ S, f x) ≤ N) :
    (∑ x ∈ S, (2 * (49 * f x) + 1) * (49 ^ 2 * (f x) ^ 3 + 1)) ≤
      (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) := by
  have h_ind : ∀ (T : Finset α), (∀ x ∈ T, 1 ≤ f x) →
      (∑ x ∈ T, (2 * (49 * f x) + 1) * (49 ^ 2 * (f x) ^ 3 + 1)) ≤
        (2 * (49 * (∑ x ∈ T, f x)) + 1) * (49 ^ 2 * (∑ x ∈ T, f x) ^ 3 + 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert x S' hx ih =>
      intro hposT
      have hpos' : ∀ y ∈ S', 1 ≤ f y := fun y hy => hposT y (mem_insert_of_mem hy)
      have hfx : 1 ≤ f x := hposT x (mem_insert_self x S')
      rw [sum_insert hx, sum_insert hx]
      rcases S'.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simp
      · have hS'_pos : 1 ≤ ∑ z ∈ S', f z :=
          (hpos' y hy).trans (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hy)
        exact (Nat.add_le_add le_rfl (ih hpos')).trans (probe_poly_superadd hfx hS'_pos)
  exact (h_ind S hpos).trans (probe_poly_mono hsum)

theorem activeBlocks_card_sum_le (h : G.IsTree) (w : V → ℝ) :
    (∑ A ∈ activeBlocks h w, A.card) ≤ Fintype.card V := by
  calc
    (∑ A ∈ activeBlocks h w, A.card)
      ≤ ∑ A ∈ groups (treeGeo h) univ (zeroVerts w), A.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (univ \ zeroVerts w).card := groups_total (tree_conv h) (zeroVerts w)
    _ ≤ (univ : Finset V).card := card_le_card sdiff_subset
    _ = Fintype.card V := card_univ

/-- Polynomial-time resource, fixed-denominator grid, and 34-approximation theorem
    for the ICALP 2017 identification model with **nonnegative integer weights**
    (`p : V → ℕ`, allowing `p t = 0`, with `p t < 2^L`).
    Across all surviving nontrivial blocks `A` (`2 ≤ A.card`) after zero-weight deletion,
    total matrix-sweep probes and total tree-construction `Calls` obey the exact same
    global polynomial bounds as the single-block positive-weight theorem `integer_search_17`. -/
theorem icalp2017_integer_search_34 (h : G.IsTree) (p : V → ℕ) {L : ℕ}
    (size : ∀ t, p t < 2 ^ L) :
    let w := fun t => (p t : ℝ)
    let N := Fintype.card V
    let Z₀ := (univ : Finset V).filter (fun t => p t = 0)
    let Blks := (groups (treeGeo h) univ Z₀).filter (fun A => 2 ≤ A.card)
    ∃ (W j : Finset V → ℕ) (x : Finset V → V → V → ℝ) (n : Finset V → ℕ)
      (Q_hit : Finset V → V → Finset V) (b : Finset V → ℕ)
      (Q_blk : Finset V → V → Finset V) (Q : V → Finset V),
      (∀ A ∈ Blks,
        Peak (posStar G w A) A (W A) ∧
        0 < W A ∧ W A < 2 ^ L ∧
        RunTree (treeGeo h) (posStar G w A) A (W A) 49 (L + 2) (j A) (x A) (n A) (Q_hit A) ∧
        (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1) ≤
          (2 * (49 * A.card) + 1) * (49 ^ 2 * A.card ^ 3 + 1) ∧
        Calls (treeGeo h) (posStar G w A) (inflate (x A) (1 / (49 : ℝ)))
          .enter A (Q_hit A) (A.card * (L + 3)) (b A) ∧
        b A ≤ A.card * (A.card * (L + 3) + 1) ∧
        (let den := 48 * (49 * A.card * W A)
         ∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (den : ℤ) ∧
           inflate (x A) (1 / (49 : ℝ)) i t = (m : ℝ) / (den : ℝ)) ∧
        SearchId (treeGeo h) A (Q_blk A) ∧
        ∀ i ∈ A, (∑ t ∈ Q_blk A i, w t) ≤ ∑ t ∈ Q_hit A i, posStar G w A t) ∧
      (∑ A ∈ Blks, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1)) ≤
        (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) ∧
      (∑ A ∈ Blks, b A) ≤ N * (N * (L + 3) + 1) ∧
      Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
        univ Z₀ Q ∧
      SearchId (treeGeo h) univ Q ∧
      (∀ P, SearchId (treeGeo h) univ P →
        worst w univ Q (tree_nonempty h) ≤ 34 * worst w univ P (tree_nonempty h)) ∧
      worst w univ Q (tree_nonempty h) ≤ 34 * OPT_id h w := by
  let w := fun t => (p t : ℝ)
  let N := Fintype.card V
  have hw_nn : ∀ t, 0 ≤ w t := fun t => Nat.cast_nonneg (p t)
  have hZ_eq : (univ : Finset V).filter (fun t => p t = 0) = zeroVerts w := by
    ext t
    simp [zeroVerts, w]
  have hBlks_eq :
      ((groups (treeGeo h) univ ((univ : Finset V).filter (fun t => p t = 0))).filter
        (fun A => 2 ≤ A.card)) = activeBlocks h w := by
    rw [hZ_eq]
    rfl
  have hk : 1 < (49 : ℕ) := by decide
  have blk_int (A : Finset V) :
      ∃ (W₀ j₀ : ℕ) (x₀ : V → V → ℝ) (n₀ : ℕ) (Qh : V → Finset V) (b₀ : ℕ)
        (QB : V → Finset V),
        A ∈ activeBlocks h w →
          Peak (posStar G w A) A W₀ ∧
          0 < W₀ ∧ W₀ < 2 ^ L ∧
          RunTree (treeGeo h) (posStar G w A) A W₀ 49 (L + 2) j₀ x₀ n₀ Qh ∧
          (n₀ + 1) * (49 ^ 2 * A.card ^ 3 + 1) ≤
            (2 * (49 * A.card) + 1) * (49 ^ 2 * A.card ^ 3 + 1) ∧
          Calls (treeGeo h) (posStar G w A) (inflate x₀ (1 / (49 : ℝ)))
            .enter A Qh (A.card * (L + 3)) b₀ ∧
          b₀ ≤ A.card * (A.card * (L + 3) + 1) ∧
           (let den := 48 * (49 * A.card * W₀)
            ∀ i t, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (den : ℤ) ∧
              inflate x₀ (1 / (49 : ℝ)) i t = (m : ℝ) / (den : ℝ)) ∧
           SearchId (treeGeo h) A QB ∧
           (∀ i ∈ A, (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, posStar G w A t) ∧
           ∀ (neA : A.Nonempty) (P_A : V → Finset V), SearchId (treeGeo h) A P_A →
             worst w A QB neA ≤ 34 * worst w A P_A neA := by
    by_cases hA : A ∈ activeBlocks h w
    · obtain ⟨cvA, hcard, neA, hwA_imp⟩ := activeBlocks_props h hA
      have hpA : ∀ t ∈ A, 0 < p t := by
        intro t ht
        have hwt : (0 : ℝ) < (p t : ℝ) := hwA_imp hw_nn t ht
        exact_mod_cast hwt
      let p_star := posStarNat G p A
      let w_star := posStar G w A
      have hcast_fn : (fun t => (p_star t : ℝ)) = w_star := by
        funext t
        exact posStarNat_cast G p A t
      have hp_star_pos : ∀ t : V, 0 < p_star t := posStarNat_pos h cvA hcard hpA
      have hw_star_pos : ∀ t : V, 0 < w_star t := posStar_pos h cvA hcard (hwA_imp hw_nn)
      have hp_star_lt : ∀ t ∈ A, p_star t < 2 ^ L := by
        intro t ht
        dsimp only [p_star, posStarNat, starCapNat]
        rw [ite_eq_left ht]
        exact (min_le_left _ _).trans_lt (size t)
      have hlo : ∀ u ∈ A, 1 ≤ w_star u := by
        intro u _
        change (1 : ℝ) ≤ posStar G (fun t => (p t : ℝ)) A u
        rw [← posStarNat_cast G p A u]
        exact_mod_cast (show 1 ≤ p_star u from hp_star_pos u)
      have hhi : ∀ t ∈ A, w_star t < 2 ^ L := by
        intro t ht
        change posStar G (fun x => (p x : ℝ)) A t < ((2 : ℝ) ^ L)
        rw [← posStarNat_cast G p A t]
        exact_mod_cast hp_star_lt t ht
      have wd : Width w_star A (L + 2) := bit_width hlo hhi
      obtain ⟨u_max, hu_max, hmax⟩ := exists_max_image A w_star neA
      let W₀ : ℕ := p_star u_max
      have hu_eq : w_star u_max = (W₀ : ℝ) := by
        change posStar G (fun t => (p t : ℝ)) A u_max = ((p_star u_max : ℕ) : ℝ)
        exact (posStarNat_cast G p A u_max).symm
      have top : Peak w_star A W₀ := ⟨⟨u_max, hu_max, hu_eq⟩, fun u hu => hu_eq ▸ hmax u hu⟩
      have hW_pos : 0 < W₀ := hp_star_pos u_max
      have hW_lt : W₀ < 2 ^ L := hp_star_lt u_max hu_max
      obtain ⟨j₀, x₀, n₀, Qh, run⟩ := run_exists cvA hw_star_pos neA top wd hk
      obtain ⟨cnt, hs_hit, pay_hit⟩ := run_sound cvA hw_star_pos neA top hk run
      have hprobe : (n₀ + 1) * (49 ^ 2 * A.card ^ 3 + 1) ≤
          (2 * (49 * A.card) + 1) * (49 ^ 2 * A.card ^ 3 + 1) :=
        Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n₀)).trans_le cnt)
      have ready : Ready (treeGeo h) w_star (inflate x₀ (1 / (49 : ℝ))) A .enter :=
        ⟨(test_pass hw_star_pos hk (accepted run.1)).1, cvA, neA⟩
      obtain ⟨b₀, cb⟩ := count_trace run.2 ready
      have hlim : b₀ ≤ A.card * (A.card * (L + 3) + 1) := calls_bound cb ready
      have cb' : Calls (treeGeo h) w_star (inflate x₀ (1 / (49 : ℝ)))
          .enter A Qh (A.card * (L + 3)) b₀ := cb
      have acc_cast : Test (treeGeo h) (fun t => (p_star t : ℝ)) A (W₀ : ℝ)
          (price (W₀ : ℝ) 49 j₀) 49 (some x₀) := by
        rw [hcast_fn]
        exact accepted run.1
      have hgrid := (test_grid (w := p_star) neA hk hW_pos acc_cast).2
      obtain ⟨QB, hsQB, hrestore⟩ := hit_to_id h hw_nn Subset.rfl cvA hs_hit
      refine ⟨W₀, j₀, x₀, n₀, Qh, b₀, QB, fun _ =>
        ⟨top, hW_pos, hW_lt, run, hprobe, cb', hlim, hgrid, hsQB, hrestore, ?_⟩⟩
      intro neA' P_A hsPA
      obtain ⟨P_hit, hsP_hit, hbridge⟩ := toSearch_posStar_cost h hw_nn hsPA
      have hcap : ∀ i ∈ A, (∑ t ∈ P_hit i, w_star t) ≤ 2 * worst w A P_A neA' :=
        fun i hi => (hbridge i hi).trans
          (mul_le_mul_of_nonneg_left (worst_target neA' hi) zero_le_two)
      have hpay := pay_hit P_hit (2 * worst w A P_A neA') hsP_hit hcap
      refine worst_upper neA' fun i hi => ?_
      calc
        (∑ t ∈ QB i, w t) ≤ ∑ t ∈ Qh i, w_star t := hrestore i hi
        _ ≤ factor 49 * (2 * worst w A P_A neA') := hpay i hi
        _ = 34 * worst w A P_A neA' := by rw [factor_17]; ring
    · exact ⟨0, 0, fun _ _ => 0, 0, fun _ => ∅, 0, fun _ => ∅, fun hA' => (hA hA').elim⟩
  let W := fun A => (blk_int A).choose
  let j := fun A => (blk_int A).choose_spec.choose
  let x := fun A => (blk_int A).choose_spec.choose_spec.choose
  let n := fun A => (blk_int A).choose_spec.choose_spec.choose_spec.choose
  let Q_hit := fun A => (blk_int A).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let b := fun A =>
    (blk_int A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Q_blk := fun A =>
    (blk_int A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec (A : Finset V) (hA : A ∈ activeBlocks h w) :=
    (blk_int A).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hA
  have hcard_sum : (∑ A ∈ activeBlocks h w, A.card) ≤ N := activeBlocks_card_sum_le h w
  have hsum_probes :
      (∑ A ∈ activeBlocks h w, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1)) ≤
        (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) := by
    calc
      (∑ A ∈ activeBlocks h w, (n A + 1) * (49 ^ 2 * A.card ^ 3 + 1))
        ≤ ∑ A ∈ activeBlocks h w, (2 * (49 * A.card) + 1) * (49 ^ 2 * A.card ^ 3 + 1) :=
          sum_le_sum fun A hA => (hspec A hA).2.2.2.2.1
      _ ≤ (2 * (49 * N) + 1) * (49 ^ 2 * N ^ 3 + 1) :=
          sum_probe_poly_le (activeBlocks h w) Finset.card
            (fun A hA => by have hc := (activeBlocks_props h hA).2.1; omega)
            hcard_sum
  have hsum_calls :
      (∑ A ∈ activeBlocks h w, b A) ≤ N * (N * (L + 3) + 1) := by
    calc
      (∑ A ∈ activeBlocks h w, b A)
        ≤ ∑ A ∈ activeBlocks h w, A.card * (N * (L + 3) + 1) := by
          refine sum_le_sum fun A hA => ?_
          have hA_le_N : A.card ≤ N :=
            (single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hA).trans hcard_sum
          exact ((hspec A hA).2.2.2.2.2.2.1).trans
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hA_le_N) 1))
      _ = (∑ A ∈ activeBlocks h w, A.card) * (N * (L + 3) + 1) := (sum_mul _ _ _).symm
      _ ≤ N * (N * (L + 3) + 1) := Nat.mul_le_mul_right _ hcard_sum
  obtain ⟨Q, sc, hsQ, hallQ, hoptQ⟩ := assemble_zero_clean h hw_nn (by norm_num : (0 : ℝ) ≤ 34) Q_blk
    (fun A hA => (hspec A hA).2.2.2.2.2.2.2.2.1)
    (fun A hA => (hspec A hA).2.2.2.2.2.2.2.2.2.2)
  have sc_Z₀ : Scan (treeGeo h) (fun A => if 2 ≤ A.card then Q_blk A else fun _ => ∅)
      univ ((univ : Finset V).filter (fun t => p t = 0)) Q := by
    rw [hZ_eq]
    exact sc
  refine ⟨W, j, x, n, Q_hit, b, Q_blk, Q, ?_, ?_, ?_, sc_Z₀, hsQ, hallQ, hoptQ⟩
  · intro A hA
    rw [hBlks_eq] at hA
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ := hspec A hA
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · simpa only [hBlks_eq] using hsum_probes
  · simpa only [hBlks_eq] using hsum_calls

end IntegerComplexityIdentification

end TreeSearch

#print axioms TreeSearch.SearchId
#print axioms TreeSearch.Search.toSearchId
#print axioms TreeSearch.SearchId.support
#print axioms TreeSearch.SearchId.fresh
#print axioms TreeSearch.exists_searchId
#print axioms TreeSearch.side_mono
#print axioms TreeSearch.SearchId.restrict
#print axioms TreeSearch.SearchId.path_hit
#print axioms TreeSearch.SearchId.toSearch
#print axioms TreeSearch.scan_sound_id
#print axioms TreeSearch.nbrs
#print axioms TreeSearch.starCap
#print axioms TreeSearch.posStar
#print axioms TreeSearch.starCapNat
#print axioms TreeSearch.posStarNat
#print axioms TreeSearch.posStarNat_cast
#print axioms TreeSearch.adj_interval
#print axioms TreeSearch.SearchId.neighbors_subset
#print axioms TreeSearch.first_step_mem_nbrs
#print axioms TreeSearch.nbrs_nonempty
#print axioms TreeSearch.posStar_nonneg
#print axioms TreeSearch.posStar_le_self
#print axioms TreeSearch.posStar_pos
#print axioms TreeSearch.posStarNat_pos
#print axioms TreeSearch.toSearch_posStar_cost
#print axioms TreeSearch.hit_to_id
#print axioms TreeSearch.expensesId
#print axioms TreeSearch.OPT_id
#print axioms TreeSearch.min_expense_id
#print axioms TreeSearch.optimum_id_attained
#print axioms TreeSearch.opt_id_nonneg
#print axioms TreeSearch.opt_id_le_opt
#print axioms TreeSearch.opt_id_subsingleton
#print axioms TreeSearch.zeroVerts
#print axioms TreeSearch.activeBlocks
#print axioms TreeSearch.activeBlocks_props
#print axioms TreeSearch.assemble_zero_clean
#print axioms TreeSearch.factor_nonneg
#print axioms TreeSearch.icalp2017_weighted_tree_search
#print axioms TreeSearch.icalp2017_tree_search_34
#print axioms TreeSearch.fractionalId
#print axioms TreeSearch.LP_id
#print axioms TreeSearch.icalp2017_lp_id_opt
#print axioms TreeSearch.icalp2017_lp_posStar_opt
#print axioms TreeSearch.icalp2017_tree_search_guarantee
#print axioms TreeSearch.probe_poly_mono
#print axioms TreeSearch.probe_poly_superadd
#print axioms TreeSearch.sum_probe_poly_le
#print axioms TreeSearch.activeBlocks_card_sum_le
#print axioms TreeSearch.icalp2017_integer_search_34
