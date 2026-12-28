import MixLiftDecompose

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch.Mixed

variable {V : Type} {g : Geo V} {K C : Finset V} {i q : V}
    {Q : V → Finset V} {T : Finset V → V → Finset V}

/-- The recorded answer is the new region. The empty region denotes a hit. -/
def arrival (K : Finset V) (s : List (V × Finset V)) : Finset V :=
  s.foldl (fun _ e => e.2) K

/-- Decorate a scan with its actual questions and answers in order. -/
inductive History (g : Geo V) (T : Finset V → V → Finset V) :
    Finset V → Finset V → (V → Finset V) → (V → List (V × Finset V)) → Prop where
  | done {K C : Finset V} (hd : Disjoint K C) : History g T K C (T K) (fun _ => [])
  | ask {K C : Finset V} (q : V) (hq : q ∈ K) (hc : q ∈ C)
      (U : Finset V → V → Finset V) (H : Finset V → V → List (V × Finset V))
      (branch : ∀ v ∈ K, v ≠ q → History g T (side g K q v) (C.erase q)
        (U (side g K q v)) (H (side g K q v))) :
      History g T K C (fun i => if i = q then {q} else insert q (U (side g K q i) i))
        (fun i => if i = q then [(q,∅)] else (q,side g K q i) :: H (side g K q i) i)

theorem history (run : Scan g T K C Q) : ∃ H, History g T K C Q H := by
  induction run with
  | done hd => exact ⟨_,.done hd⟩
  | @ask K C q hq hc U _ ih =>
    have pick (A : Finset V) : ∃ H, (∃ i ∈ K, i ≠ q ∧ A = side g K q i) →
        History g T A (C.erase q) (U A) H := by
      by_cases h : ∃ i ∈ K, i ≠ q ∧ A = side g K q i
      · obtain ⟨i,hi,ne,rfl⟩ := h
        obtain ⟨H,r⟩ := ih i hi ne
        exact ⟨H,fun _ => r⟩
      exact ⟨fun _ => [],fun ha => (h ha).elim⟩
    exact ⟨_,.ask q hq hc U (fun A => (pick A).choose)
      (fun v hv ne => (pick _).choose_spec ⟨v,hv,ne,rfl⟩)⟩

theorem block_step (hc : q ∈ C) :
    block g (side g K q i) (C.erase q) i = block g K C i := by
  ext j
  simp only [block,side,mem_filter]
  constructor
  · rintro ⟨⟨hj,hq⟩,hd⟩
    refine ⟨hj,disjoint_left.mpr fun t ht hm => ?_⟩
    have nt : t ≠ q := fun h => reverseAvoid hq (h ▸ ht)
    exact disjoint_left.mp hd ht (mem_erase.mpr ⟨nt,hm⟩)
  rintro ⟨hj,hd⟩
  exact ⟨⟨hj,reverseAvoid (fun h => disjoint_left.mp hd h hc)⟩,hd.mono_right (erase_subset _ _)⟩

variable {H : V → List (V × Finset V)}

theorem History.same (r : History g T K C Q H) :
    ∀ i ∈ K, ∀ j ∈ K, Disjoint (g.p i j) C → H i = H j := by
  induction r with
  | done => exact fun _ _ _ _ _ => rfl
  | @ask K C q _ hc U H _ ih =>
    intro i hi j hj d
    have hq : q ∉ g.p i j := fun h => disjoint_left.mp d h hc
    have ni : i ≠ q := fun h => hq (h ▸ g.left i j)
    have nj : j ≠ q := fun h => hq (h ▸ endMem _ i j)
    simp only [ite_eq_right ni,ite_eq_right nj,side_eq hq]
    exact congrArg _ (ih j hj nj i (mem_filter.mpr ⟨hi,hq⟩) j (side_mem hj nj)
      (d.mono_right (erase_subset _ _)))

/-- The scan part uses each question at most once. Equality terminates
    at the target, otherwise the recorded region is its entire component. -/
theorem History.result (r : History g T K C Q H) (cv : Conv g K) :
    ∀ i ∈ K, ((H i).map Prod.fst).Nodup ∧ ((H i).map Prod.fst).toFinset ⊆ C ∧
      (if i ∈ C then arrival K (H i) = ∅ ∧ i ∈ Q i ∧ Q i = ((H i).map Prod.fst).toFinset
       else arrival K (H i) = block g K C i ∧
        Q i = ((H i).map Prod.fst).toFinset ∪ T (block g K C i) i) := by
  induction r with
  | @done K C hd =>
    intro i hi
    have eq : block g K C i = K := filter_true_of_mem fun j hj => hd.mono_left (cv hi hj)
    simp [disjoint_left.mp hd hi,arrival,eq]
  | @ask K C q hq hc U H _ ih =>
    intro i hi
    by_cases e : i = q
    · subst i
      simp [arrival,hc]
    obtain ⟨nodup,sub,done⟩ := ih i hi e (side_conv cv) i (side_mem hi e)
    have miss : q ∉ (H (side g K q i) i).map Prod.fst :=
      fun h => notMem_erase _ _ (sub (List.mem_toFinset.mpr h))
    simp only [ite_eq_right e,List.map_cons,List.nodup_cons,List.toFinset_cons]
    refine ⟨⟨miss,nodup⟩,insert_subset hc (sub.trans (erase_subset _ _)),?_⟩
    have st := block_step (g := g) (K := K) (i := i) hc
    by_cases ic : i ∈ C
    · rw [ite_eq_left (mem_erase.mpr ⟨e,ic⟩)] at done
      rw [ite_eq_left ic]
      exact ⟨done.1,mem_insert_of_mem done.2.1,congrArg (insert q) done.2.2⟩
    rw [ite_eq_right (fun h => ic (mem_erase.mp h).2),st] at done
    rw [ite_eq_right ic]
    exact ⟨done.1,by rw [done.2,insert_union]⟩

theorem History.price (r : History g T K C Q H) (cv : Conv g K) (hi : i ∈ K)
    {w : V → ℝ} (hw : ∀ t, 0 ≤ w t) :
    (((H i).map Prod.fst).map w).sum ≤ ∑ t ∈ C, w t := by
  obtain ⟨nodup,sub,_⟩ := r.result cv i hi
  rw [← List.sum_toFinset _ nodup]
  exact sum_le_sum_of_subset_of_nonneg sub fun t _ _ => hw t

end TreeSearch.Mixed

#print axioms TreeSearch.Mixed.arrival
#print axioms TreeSearch.Mixed.History
#print axioms TreeSearch.Mixed.history
#print axioms TreeSearch.Mixed.block_step
#print axioms TreeSearch.Mixed.History.same
#print axioms TreeSearch.Mixed.History.result
#print axioms TreeSearch.Mixed.History.price
