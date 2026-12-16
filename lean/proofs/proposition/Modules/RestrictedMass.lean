import PatternPeriod

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem saturate_image_eq {H K : AddSubgroup G} (le : H ≤ K) [Finite H] (A : Finset G) :
    (((saturated_finite H (Finset.finite_toSet A)).toFinset).image (QuotientAddGroup.mk' K)) =
      A.image (QuotientAddGroup.mk' K) := by
  ext q
  constructor
  · intro hq
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hq
    have m : x ∈ saturated H (↑A : Set G) := Set.Finite.mem_toFinset _ |>.mp hx
    obtain ⟨a,ha,he⟩ := saturated_mem.mp m
    have h := QuotientAddGroup.eq_iff_sub_mem.mpr (le he)
    exact Finset.mem_image.mpr ⟨a,ha,h.symm.trans eq⟩
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨a,(Set.Finite.mem_toFinset _).mpr (subset_saturated H _ ha),rfl⟩

theorem weightedMass_saturate {H K : AddSubgroup G} (le : H ≤ K) [Finite H] (J : Finset ι)
    (A : ι → Finset G) (k : ℕ) :
    weightedMass K J (fun i => (saturated_finite H (Finset.finite_toSet (A i))).toFinset) k =
      weightedMass K J A k := by
  unfold weightedMass
  rw [show (fun i => ((saturated_finite H (Finset.finite_toSet (A i))).toFinset).image
      (QuotientAddGroup.mk' K)) = (fun i => (A i).image (QuotientAddGroup.mk' K))
    from funext (fun i => saturate_image_eq le (A i))]

theorem periodGroup_unique {S : Set G} {H : AddSubgroup G} (h : periods369 S H) :
    periodGroup S = H := by
  ext g
  exact (h g).symm

theorem patternWeight_mapDomain {Q R : Type} (e : Q → R) (p : Q →₀ ℕ) :
    patternWeight (Finsupp.mapDomain e p) = patternWeight p := by
  exact Finsupp.sum_mapDomain_index_addMonoidHom (fun _ => AddMonoidHom.id ℕ)

end ParallelBases
