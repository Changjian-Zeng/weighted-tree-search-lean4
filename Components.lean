import Trace

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {n : ℕ} {m : Stage V} {Q : V → Finset V}

/-- Enumerate just the classes of surviving vertices. -/
def block (g : Geo V) (K C : Finset V) (i : V) :=
  K.filter (fun t => Disjoint (g.p i t) C)

def groups (g : Geo V) (K C : Finset V) :=
  (K \ C).image (block g K C)

theorem survivor (hi : i ∈ K \ C) : i ∈ block g K C i := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨a,by simpa [g.self] using b⟩

theorem no_cut (a : Disjoint (g.p i t) C) (b : Disjoint (g.p t j) C) :
    Disjoint (g.p i j) C :=
  disjoint_left.mpr fun _ hu h =>
    (mem_union.mp (g.tri i j t hu)).elim
      (fun e => disjoint_left.mp a e h) (fun e => disjoint_left.mp b e h)

theorem groups_iff (cv : Conv g K) : A ∈ groups g K C ↔
    A ⊆ K ∧ Conv g A ∧ A.Nonempty ∧ Disjoint A C ∧ Whole g K C A := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    refine ⟨filter_subset _ _,?_,⟨u,survivor hu⟩,?_,?_⟩
    · intro i j hi hj t ht
      obtain ⟨ik,ic⟩ := mem_filter.mp hi
      obtain ⟨jk,jc⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨cv ik jk ht,?_⟩
      rcases mem_union.mp (g.tri i j u ht) with a|a
      · rw [g.symm] at a
        exact ic.mono_left (subPath a)
      · exact jc.mono_left (subPath a)
    · exact disjoint_left.mpr fun t ht =>
        disjoint_left.mp (mem_filter.mp ht).2 (endMem g u t)
    · exact fun _ hi _ hj hsep => mem_filter.mpr ⟨hj,no_cut (mem_filter.mp hi).2 hsep⟩
  · rintro ⟨sub,ca,⟨u,hu⟩,dis,whole⟩
    refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨sub hu,disjoint_left.mp dis hu⟩,?_⟩
    ext t
    simp only [block,mem_filter]
    exact ⟨fun h => whole u hu t h.1 h.2,fun ht => ⟨sub ht,dis.mono_left (ca hu ht)⟩⟩

theorem groups_unique (cv : Conv g K) (a : A ∈ groups g K C)
    (b : B ∈ groups g K C) (ha : i ∈ A) (hb : i ∈ B) : A = B := by
  obtain ⟨sa,ca,_,da,wa⟩ := (groups_iff cv).mp a
  obtain ⟨sb,cb,_,db,wb⟩ := (groups_iff cv).mp b
  exact Subset.antisymm (fun t ht => wb i hb t (sa ht) (da.mono_left (ca ha ht)))
    (fun t ht => wa i ha t (sb ht) (db.mono_left (cb hb ht)))

theorem groups_total (cv : Conv g K) (C : Finset V) :
    ∑ A ∈ groups g K C, A.card = (K \ C).card := by
  have sep : (↑(groups g K C) : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb hne
    exact disjoint_left.mpr fun _ hi hj => hne (groups_unique cv ha hb hi hj)
  have eq : (groups g K C).biUnion id = K \ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hi
      obtain ⟨sub,_,_,dis,_⟩ := (groups_iff cv).mp hA
      exact mem_sdiff.mpr ⟨sub ha,disjoint_left.mp dis ha⟩
    · intro h
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem (block g K C) h,survivor h⟩
  exact (card_biUnion sep).symm.trans (congrArg Finset.card eq)

/-- Counts actual stage calls, one recursive call per distinct remaining component.
    Feasibility predicates over other subsets need never be evaluated. -/
inductive Calls (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) :
    Stage V → Finset V → (V → Finset V) → ℕ → ℕ → Prop where
  | hit {i : V} {m : Stage V} {n : ℕ} {Q : V → Finset V}
      (eq : Q i = {i}) : Calls g w x m {i} Q n 1
  | beginEntry {K : Finset V} {Q : V → Finset V} {n b : ℕ} {R : ℝ} {c : V}
      (start : Launch g w x K R c)
      (tail : Calls g w x (.work K R c) K Q n b) :
      Calls g w x .enter K Q (n+1) (b+1)
  | query {K H C : Finset V} {Q : V → Finset V} {n : ℕ} {R : ℝ} {c z : V}
      (T : Finset V → V → Finset V) (bill : Finset V → ℕ)
      (a : Act g w x H K R c z C)
      (sc : Scan g T K C Q)
      (next : ∀ A ∈ groups g K C, Calls g w x (dest H R c z A) A (T A) n (bill A)) :
      Calls g w x (.work H R c) K Q (n+1) ((∑ A ∈ groups g K C, bill A)+1)

theorem count_trace (run : Trace g w x m K Q n) (good : Ready g w x K m) :
    ∃ b, Calls g w x m K Q n b := by
  induction run with
  | hit eq => exact ⟨1,.hit eq⟩
  | beginEntry l _ ih =>
    obtain ⟨f,cv,_⟩ := good
    obtain ⟨b,t⟩ := ih ⟨f,launch_credit f cv l⟩
    exact ⟨_,.beginEntry l t⟩
  | @query K H C Q n R c z T act sc _ ih =>
    obtain ⟨f,r⟩ := good
    have pick (A : Finset V) : ∃ b, A ∈ groups g K C →
        Calls g w x (dest H R c z A) A (T A) n b := by
      by_cases h : A ∈ groups g K C
      · obtain ⟨sub,cv,ne,dis,wh⟩ := (groups_iff r.active).mp h
        obtain ⟨b,t⟩ := ih A sub cv ne dis wh (next_valid f r act sub cv ne dis wh).1
        exact ⟨b,fun _ => t⟩
      · exact ⟨0,fun ha => (h ha).elim⟩
    exact ⟨_,.query T (fun A => (pick A).choose) act sc (fun A => (pick A).choose_spec)⟩

theorem calls_bound {b : ℕ} (run : Calls g w x m K Q n b) (good : Ready g w x K m) :
    b ≤ K.card * (n+1) := by
  induction run with
  | hit => simp
  | @beginEntry K _ n b _ _ start _ ih =>
    obtain ⟨f,cv,ne⟩ := good
    have small := ih ⟨f,launch_credit f cv start⟩
    have h := card_pos.mpr ne
    rw [Nat.mul_succ]
    omega
  | @query K H C Q n R c z T bill a sc _ ih =>
    obtain ⟨f,r⟩ := good
    have small : (∑ A ∈ groups g K C, bill A) ≤ K.card * (n+1) := by
      calc
        _ ≤ ∑ A ∈ groups g K C, A.card * (n+1) := by
          apply sum_le_sum
          intro A hA
          obtain ⟨sub,cv,ne,dis,wh⟩ := (groups_iff r.active).mp hA
          exact ih A hA (next_valid f r a sub cv ne dis wh).1
        _ = (K \ C).card * (n+1) := by rw [← sum_mul,groups_total r.active]
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    have h := card_pos.mpr (show K.Nonempty from ⟨c,r.anchor⟩)
    rw [Nat.mul_succ]
    omega

end TreeSearch

#print axioms TreeSearch.block
#print axioms TreeSearch.groups
#print axioms TreeSearch.survivor
#print axioms TreeSearch.no_cut
#print axioms TreeSearch.groups_iff
#print axioms TreeSearch.groups_unique
#print axioms TreeSearch.groups_total
#print axioms TreeSearch.Calls
#print axioms TreeSearch.count_trace
#print axioms TreeSearch.calls_bound
