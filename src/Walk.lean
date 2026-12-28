import Geo

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical
namespace TreeSearch
variable {V : Type} (g : Geo V) {K : Finset V}

theorem walkRight (u v : V) : v ∈ g.p u v := by
  rw [g.symm]
  exact g.left _ _

theorem walkPrefix {u v t : V} (ht : t ∈ g.p u v) : g.p u t ⊆ g.p u v := by
  intro x hx
  rw [(g.split u v t ht).1]
  exact mem_union.mpr (Or.inl hx)

theorem walkStop {u v t : V} (ht : t ∈ g.p u v) (hv : v ∈ g.p u t) : v = t := by
  have he : v ∈ g.p u t ∩ g.p t v := mem_inter.mpr ⟨hv, walkRight g t v⟩
  rw [(g.split u v t ht).2] at he
  exact mem_singleton.mp he

theorem walkGrow {u v t : V} (ht : t ∈ g.p u v) (hne : t ≠ v) :
    (g.p u t).card < (g.p u v).card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (walkPrefix g ht)).mpr
    ⟨v, walkRight g u v, fun hv => hne (walkStop g ht hv).symm⟩

theorem nested {u v t s : V} (ht : t ∈ g.p u v) (hs : s ∈ g.p u v) :
    t ∈ g.p s v ∨ s ∈ g.p t v := by
  rcases mem_union.mp (g.tri u v s ht) with hts | hts
  · rcases mem_union.mp (g.tri u v t hs) with hst | hst
    · have he := walkStop g hts hst
      subst s
      exact Or.inl (g.left _ _)
    · exact Or.inr hst
  · exact Or.inl hts

theorem step {u v : V} (h : u ≠ v) : ∃ y ∈ g.p u v, Near g u y := by
  have hne : ((g.p u v).erase u).Nonempty :=
    ⟨v, mem_erase.mpr ⟨h.symm, walkRight g u v⟩⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ (fun t => (g.p u t).card) hne
  obtain ⟨hyu, hyv⟩ := mem_erase.mp hy
  refine ⟨y, hyv, hyu.symm, ?_⟩
  ext t
  rw [mem_insert, mem_singleton]
  constructor
  · intro ht
    by_cases htu : t = u
    · exact Or.inl htu
    · right
      by_contra hty
      exact (not_lt_of_ge (hmin t (mem_erase.mpr ⟨htu, walkPrefix g hyv ht⟩)))
        (walkGrow g ht hty)
  · rintro (rfl | rfl)
    · exact g.left _ _
    · exact walkRight g _ _

theorem walkPrev {c z y t : V} (hz : z ∈ g.p c y) (hzy : Near g z y)
    (ht : t ∈ g.p c y) (hyt : Near g y t) : t = z := by
  rcases nested g ht hz with h | h
  · rw [hzy.2, mem_insert, mem_singleton] at h
    exact h.resolve_right hyt.1.symm
  · rw [g.symm t y, hyt.2, mem_insert, mem_singleton] at h
    exact (h.resolve_left hzy.1).symm

theorem walkSink (good : V → Prop) (go : V → V → Prop) (hc : Conv g K)
    {c : V} (hck : c ∈ K) (hgood : good c)
    (edge : ∀ u ∈ K, ∀ v, go u v → v ∈ K ∧ Near g u v ∧ good v)
    (anti : ∀ u ∈ K, ∀ v ∈ K, go u v → go v u → False) :
    ∃ z ∈ K, (∀ t ∈ g.p c z, good t) ∧ ∀ v, ¬ go z v := by
  let S := K.filter fun z =>
    (∀ t ∈ g.p c z, good t) ∧ (∀ t ∈ g.p c z, Near g z t → go t z)
  have hstart : c ∈ S := by
    refine mem_filter.mpr ⟨hck, ?_, ?_⟩
    · intro t ht
      rw [g.self, mem_singleton] at ht
      exact ht.symm ▸ hgood
    · intro t ht hnear
      rw [g.self, mem_singleton] at ht
      exact (hnear.1 ht.symm).elim
  obtain ⟨z, hz, hmax⟩ := exists_max_image S (fun z => (g.p c z).card) ⟨c, hstart⟩
  obtain ⟨hzk, hall, hprev⟩ := mem_filter.mp hz
  refine ⟨z, hzk, hall, ?_⟩
  intro y hy
  obtain ⟨hyk, hzy, hgy⟩ := edge z hzk y hy
  have hz' : z ∈ g.p c y := (g.edge_side c z y hzy.1 hzy.2).resolve_left
    (fun h => anti z hzk y (hc hck hzk h) hy (hprev y h hzy))
  have hys : y ∈ S := by
    refine mem_filter.mpr ⟨hyk, ?_, ?_⟩
    · intro t ht
      rcases mem_union.mp (g.tri c y z ht) with h | h
      · exact hall t h
      · rw [hzy.2, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact hall _ (walkRight g _ _)
        · exact hgy
    · intro t ht hyt
      rw [walkPrev g hz' hzy ht hyt]
      exact hy
  exact (not_lt_of_ge (hmax y hys)) (walkGrow g hz' hzy.1)

end TreeSearch

#print axioms TreeSearch.walkRight
#print axioms TreeSearch.walkPrefix
#print axioms TreeSearch.walkStop
#print axioms TreeSearch.walkGrow
#print axioms TreeSearch.nested
#print axioms TreeSearch.step
#print axioms TreeSearch.walkPrev
#print axioms TreeSearch.walkSink
