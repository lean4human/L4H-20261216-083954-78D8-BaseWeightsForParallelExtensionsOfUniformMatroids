import PatternCosets

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G Q R : Type} [AddCommGroup G] [AddCommGroup Q]

theorem patternedSums_project [DecidableEq Q] (π : G →+ Q) (label : Q → R) (J : Finset ι)
    (A : ι → Finset G) (p : R →₀ ℕ) :
    patternedSums label J (fun i => (A i).image π) p =
      π '' patternedSums (label ∘ π) J A p := by
  ext q
  constructor
  · rintro ⟨I,sub,f,hf,pat,sum⟩
    have pre (i : ι) : ∃ g : G, i ∈ I → g ∈ A i ∧ π g = f i := by
      by_cases hi : i ∈ I
      · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (hf i hi)
        exact ⟨a,fun _ => ⟨ha,eq⟩⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose g hg using pre
    refine ⟨∑ i ∈ I, g i,⟨I,sub,g,fun i hi => (hg i hi).1,?_,rfl⟩,?_⟩
    · exact (patternWeight_congr _ _ (fun i hi => congrArg label (hg i hi).2)).trans pat
    · rw [map_sum]
      exact (Finset.sum_congr rfl (fun i hi => (hg i hi).2)).trans sum
  · rintro ⟨g,⟨I,sub,f,hf,pat,sum⟩,eq⟩
    refine ⟨I,sub,π ∘ f,fun i hi => Finset.mem_image.mpr ⟨f i,hf i hi,rfl⟩,pat,?_⟩
    change ∑ i ∈ I, π (f i) = q
    rw [← map_sum,sum,eq]

theorem cast_quotient_factor {H K : AddSubgroup G} (hk : H ≤ K) :
    ∃ ψ : G ⧸ H →+ G ⧸ K, ∀ g, ψ ((QuotientAddGroup.mk' H) g) = (QuotientAddGroup.mk' K) g := by
  let φ := QuotientAddGroup.mk' K
  have les : H ≤ φ.ker := by rw [QuotientAddGroup.ker_mk']; exact hk
  exact ⟨QuotientAddGroup.lift H φ les,QuotientAddGroup.lift_mk' H les⟩

theorem patternedSums_quotient {H K : AddSubgroup G} (hk : H ≤ K) (J : Finset ι)
    (A : ι → Finset G) (p : (G ⧸ K) →₀ ℕ) :
    ∃ ψ : G ⧸ H →+ G ⧸ K,
      patternedSums ψ J (fun i => (A i).image (QuotientAddGroup.mk' H)) p =
        (QuotientAddGroup.mk' H) '' patternedSums (QuotientAddGroup.mk' K) J A p := by
  obtain ⟨ψ,hψ⟩ := cast_quotient_factor hk
  refine ⟨ψ,?_⟩
  have factored : (ψ ∘ QuotientAddGroup.mk' H) = ⇑(QuotientAddGroup.mk' K) := funext hψ
  have e := patternedSums_project (Q := G ⧸ H) (QuotientAddGroup.mk' H) (⇑ψ) J A p
  rw [factored] at e
  exact e

end ParallelBases
