import Geo
import TreeFlow

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}

structure Feasible (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) (H : Finset V) : Prop where
  pos : ∀ t, 0 < w t
  nn : ∀ i t, 0 ≤ x i t
  diag : ∀ i ∈ H, x i i = 1
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 1 ≤ ∑ t ∈ g.p i j, min (x i t) (x j t)

theorem Feasible.restrict (f : Feasible g w x H) (sub : K ⊆ H) :
    Feasible g w x K :=
  ⟨f.pos,f.nn,fun i hi => f.diag i (sub hi),
    fun i hi j hj => f.sep i (sub hi) j (sub hj)⟩

theorem Feasible.mono (f : Feasible g w x H) (i : V) (h : A ⊆ B) :
    cost w (x i) A ≤ cost w (x i) B :=
  sum_le_sum_of_subset_of_nonneg h (fun t _ _ => mul_nonneg (f.pos _).le (f.nn i t))

theorem Feasible.billSelf (f : Feasible g w x H) (hi : i ∈ H) :
    w i ≤ cost w (x i) H := by
  have h := f.mono i (singleton_subset_iff.mpr hi)
  simpa [cost,f.diag i hi] using h

theorem endMem (g : Geo V) (u v : V) : v ∈ g.p u v :=
  g.symm v u ▸ g.left v u

theorem notPath (h : z ∉ g.p u t) (h' : z ∉ g.p t v) : z ∉ g.p u v := by
  intro ht
  exact (mem_union.mp (g.tri u v t ht)).elim h h'

theorem reverseAvoid (h : z ∉ g.p u v) : z ∉ g.p v u := by
  rwa [g.symm v u]

theorem subPath (h : t ∈ g.p u v) : g.p u t ⊆ g.p u v := by
  rw [(g.split u v t h).1]
  exact subset_union_left

theorem subTail (h : t ∈ g.p u v) : g.p t v ⊆ g.p u v := by
  rw [(g.split u v t h).1]
  exact subset_union_right

theorem beforeEnd (h : t ∈ g.p u z) (hne : t ≠ z) : z ∉ g.p u t := by
  intro hh
  have hm : z ∈ g.p u t ∩ g.p t z := mem_inter.mpr ⟨hh,endMem g _ _⟩
  rw [(g.split u z t h).2] at hm
  exact hne (mem_singleton.mp hm).symm

theorem side_eq (h : z ∉ g.p u v) : side g K z u = side g K z v := by
  ext i
  simp only [side,mem_filter]
  exact and_congr_right' ⟨fun a => notPath a h, fun a => notPath a (reverseAvoid h)⟩

theorem side_sub (g : Geo V) (K : Finset V) (z v : V) : side g K z v ⊆ K :=
  filter_subset _ _

theorem side_miss (g : Geo V) (K : Finset V) (z v : V) : z ∉ side g K z v :=
  fun h => (mem_filter.mp h).2 (g.left z v)

theorem side_mem (hv : v ∈ K) (hne : v ≠ z) : v ∈ side g K z v :=
  mem_filter.mpr ⟨hv, by simp [g.self,Ne.symm hne]⟩

theorem side_conv (hc : Conv g K) : Conv g (side g K z v) := by
  intro i j hi hj t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hc h1 h3 ht,?_⟩
  rcases mem_union.mp (g.tri i j v ht) with a|a
  · exact fun hz => h2 (subTail a hz)
  · have b : t ∈ g.p j v := by rwa [g.symm]
    exact fun hz => h4 (subTail b hz)

theorem side_contains (ha : Conv g A) (sub : A ⊆ K) (mi : z ∉ A) (hv : v ∈ A) :
    A ⊆ side g K z v := by
  intro i hi
  exact mem_filter.mpr ⟨sub hi,fun h => mi (ha hi hv h)⟩

theorem arm_avoid (h : t ∈ arm g z i) : z ∉ g.p i t :=
  beforeEnd (mem_erase.mp h).2 (mem_erase.mp h).1

theorem arm_sub (hk : Conv g K) (hi : i ∈ K) (hz : z ∈ K) :
    arm g z i ⊆ K := fun _ ht => hk hi hz (mem_erase.mp ht).2

theorem arm_home (hk : Conv g K) (hi : i ∈ K) (hz : z ∈ K) :
    arm g z i ⊆ side g K z i := by
  intro t ht
  exact mem_filter.mpr ⟨arm_sub hk hi hz ht, reverseAvoid (arm_avoid ht)⟩

theorem away (hne : side g K z i ≠ side g K z j) (h : z ∉ g.p j t) :
    t ∉ side g K z i := by
  intro hm
  exact hne (side_eq (notPath (reverseAvoid (mem_filter.mp hm).2) (reverseAvoid h)))

theorem arm_cross (hk : Conv g K) (sub : K ⊆ H) (hj : j ∈ K) (hz : z ∈ K)
    (hne : side g K z i ≠ side g K z j) : arm g z j ⊆ (H \ side g K z i).erase z := by
  intro t ht
  exact mem_erase.mpr ⟨(mem_erase.mp ht).1,
    mem_sdiff.mpr ⟨sub (arm_sub hk hj hz ht),away hne (arm_avoid ht)⟩⟩

theorem common_arm (a : t ∈ arm g z i) (b : t ∈ arm g z j) :
    side g K z i = side g K z j :=
  side_eq (notPath (arm_avoid a) (reverseAvoid (arm_avoid b)))

theorem edge_cross (hk : Conv g K) (sub : K ⊆ H) (hj : j ∈ K) (hy : y ∈ K)
    (near : Near g z y) (a : y ∈ arm g z i) (b : z ∈ arm g y j) :
    arm g y j ⊆ H \ side g K z i := by
  intro t ht
  refine mem_sdiff.mpr ⟨sub (arm_sub hk hj hy ht),fun him => ?_⟩
  have h₁ : y ∉ g.p t z := notPath (reverseAvoid (arm_avoid ht)) (arm_avoid b)
  have h₂ : z ∉ g.p t y := notPath (mem_filter.mp him).2 (arm_avoid a)
  exact (g.edge_side t z y near.1 near.2).elim h₁ h₂

theorem edge_cover (a : y ∈ arm g z i) :
    g.p i j ⊆ arm g y j ∪ arm g z i := by
  intro t h
  rcases mem_union.mp (g.tri i j y h) with ht|ht
  · exact mem_union_right _ (mem_erase.mpr
      ⟨fun e => arm_avoid a (e ▸ ht), subPath (mem_erase.mp a).2 ht⟩)
  · by_cases e : t = y
    · exact mem_union_right _ (e.symm ▸ a)
    · rw [g.symm] at ht
      exact mem_union_left _ (mem_erase.mpr ⟨e,ht⟩)

theorem sum_cover (p : V → ℝ) (hp : ∀ t, 0 ≤ p t) (sub : A ⊆ B ∪ C) :
    (∑ t ∈ A, p t) ≤ (∑ t ∈ B, p t) + ∑ t ∈ C, p t := by
  have h := sum_le_sum_of_subset_of_nonneg (f := p) sub (fun t _ _ => hp t)
  have hh : 0 ≤ ∑ t ∈ B ∩ C, p t := sum_nonneg fun t _ => hp t
  have he : (∑ t ∈ B ∪ C, p t) + (∑ t ∈ B ∩ C, p t) =
      (∑ t ∈ B, p t) + ∑ t ∈ C, p t := sum_union_inter
  linarith

end TreeSearch

#print axioms TreeSearch.Feasible
#print axioms TreeSearch.Feasible.restrict
#print axioms TreeSearch.Feasible.mono
#print axioms TreeSearch.Feasible.billSelf
#print axioms TreeSearch.endMem
#print axioms TreeSearch.notPath
#print axioms TreeSearch.reverseAvoid
#print axioms TreeSearch.subPath
#print axioms TreeSearch.subTail
#print axioms TreeSearch.beforeEnd
#print axioms TreeSearch.side_eq
#print axioms TreeSearch.side_sub
#print axioms TreeSearch.side_miss
#print axioms TreeSearch.side_mem
#print axioms TreeSearch.side_conv
#print axioms TreeSearch.side_contains
#print axioms TreeSearch.arm_avoid
#print axioms TreeSearch.arm_sub
#print axioms TreeSearch.arm_home
#print axioms TreeSearch.away
#print axioms TreeSearch.arm_cross
#print axioms TreeSearch.common_arm
#print axioms TreeSearch.edge_cross
#print axioms TreeSearch.edge_cover
#print axioms TreeSearch.sum_cover
