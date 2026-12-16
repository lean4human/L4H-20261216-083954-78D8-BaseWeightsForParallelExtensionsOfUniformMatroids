import Stabilizer

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {G : Type} [AddCommGroup G]

def saturated (H : AddSubgroup G) (S : Set G) : Set G :=
  (QuotientAddGroup.mk' H) ⁻¹' ((QuotientAddGroup.mk' H) '' S)

theorem saturated_mem {H : AddSubgroup G} {S : Set G} {x : G} :
    x ∈ saturated H S ↔ ∃ y ∈ S, x-y ∈ H := by
  change (∃ y ∈ S, (QuotientAddGroup.mk' H) y = (QuotientAddGroup.mk' H) x) ↔ _
  refine exists_congr (fun y => and_congr_right (fun _ => ?_))
  rw [eq_comm]
  exact QuotientAddGroup.eq_iff_sub_mem

theorem subset_saturated (H : AddSubgroup G) (S : Set G) : S ⊆ saturated H S :=
  fun _ h => ⟨_,h,rfl⟩

theorem saturated_mono {H K : AddSubgroup G} (hk : H ≤ K) {S T : Set G} (st : S ⊆ T) :
    saturated H S ⊆ saturated K T := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := saturated_mem.mp hx
  exact saturated_mem.mpr ⟨y,st hy,hk hxy⟩

theorem saturated_finite (H : AddSubgroup G) [Finite H] {S : Set G} (hs : S.Finite) :
    (saturated H S).Finite := by
  let _ : Finite S := hs
  let f (p : H × S) := p.1.val+p.2.val
  have h : saturated H S = Set.range f := by
    ext x
    rw [saturated_mem]
    constructor
    · rintro ⟨y,hy,g⟩
      exact ⟨(⟨x-y,g⟩,⟨y,hy⟩),sub_add_cancel _ _⟩
    · rintro ⟨⟨p,y⟩,rfl⟩
      exact ⟨y.val,y.property,by simpa only [f,add_sub_cancel_right] using p.property⟩
  rw [h]
  exact Set.finite_range f

theorem saturation_period {H : AddSubgroup G} {S : Set G} : H ≤ periodGroup (saturated H S) := by
  intro g hg x
  have h : (QuotientAddGroup.mk' H) g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr hg
  change (QuotientAddGroup.mk' H) (g+x) ∈ (QuotientAddGroup.mk' H) '' S ↔
    (QuotientAddGroup.mk' H) x ∈ (QuotientAddGroup.mk' H) '' S
  rw [map_add,h,zero_add]

theorem saturation_card (H : AddSubgroup G) (S : Set G) :
    (saturated H S).ncard = Nat.card H * (((QuotientAddGroup.mk' H) '' S).ncard) := by
  have eq : (QuotientAddGroup.mk' H) '' saturated H S = (QuotientAddGroup.mk' H) '' S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · exact Set.image_mono (subset_saturated H S)
  rw [← eq]
  exact saturated_quotient_ncard (fun h hh x hx => (saturation_period hh x).mpr hx)

theorem saturated_bot (S : Set G) : saturated (⊥ : AddSubgroup G) S = S := by
  ext x
  rw [saturated_mem]
  constructor
  · rintro ⟨y,hy,hxy⟩
    have eq : x-y = 0 := hxy
    rwa [sub_eq_zero.mp eq]
  · intro hx
    exact ⟨x,hx,by simp⟩

end ParallelBases
