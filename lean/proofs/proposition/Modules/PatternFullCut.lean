import CosetRestrictionMass

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem witness_uses_all {Q : Type} {label : G → Q} {I J : Finset ι} {p : Q →₀ ℕ}
    {f : ι → G} (sub : I ⊆ J) (eq : weightPattern label I f = p)
    (weight : patternWeight p = J.card) : I = J := by
  apply Finset.eq_of_subset_of_card_le sub
  rw [← weight,← eq,patternWeight_card]

theorem restrictFamily_full {K : AddSubgroup G} (J : Finset ι) (A : ι → Finset G)
    (f : ι → G) (hf : ∀ i ∈ J, f i ∈ A i) :
    patternedSums (QuotientAddGroup.mk' K) J (restrictFamily A K f)
      (weightPattern (QuotientAddGroup.mk' K) J f) = fullSums J (restrictFamily A K f) := by
  let φ := QuotientAddGroup.mk' K
  have m (i : ι) (hi : i ∈ J) : f i ∈ restrictFamily A K f i :=
    Finset.mem_filter.mpr ⟨hf i hi,self_mem_addCoset K (f i)⟩
  have he (i : ι) (a : G) (ha : a ∈ restrictFamily A K f i) : φ a = φ (f i) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (mem_addCoset.mp (Finset.mem_filter.mp ha).2)
  refine fullSums_eq_pattern J _ _ (patternWeight_card _ _ _) ?_ ?_
  · exact fun i _ a ha b hb => (he i a ha).trans (he i b hb).symm
  · exact ⟨∑ i ∈ J, f i,J,Finset.Subset.rfl,f,m,rfl,rfl⟩

theorem restrictFamily_strict {K : AddSubgroup G} (J : Finset ι) (A : ι → Finset G)
    (f : ι → G) {j : ι} (hj : j ∈ J)
    (different : ∃ a ∈ A j, ∃ b ∈ A j,
      (QuotientAddGroup.mk' K) a ≠ (QuotientAddGroup.mk' K) b) :
    ∑ i ∈ J, (restrictFamily A K f i).card < ∑ i ∈ J, (A i).card := by
  have all (i : ι) (_ : i ∈ J) : (restrictFamily A K f i).card ≤ (A i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have strictly : (restrictFamily A K f j).card < (A j).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro eq
    obtain ⟨a,ha,b,hb,ne⟩ := different
    have same (x : G) (hi : x ∈ A j) : (QuotientAddGroup.mk' K) x = (QuotientAddGroup.mk' K) (f j) := by
      have hx : x ∈ restrictFamily A K f j := eq.symm ▸ hi
      exact QuotientAddGroup.eq_iff_sub_mem.mpr (mem_addCoset.mp (Finset.mem_filter.mp hx).2)
    exact ne ((same a ha).trans (same b hb).symm)
  exact Finset.sum_lt_sum all ⟨j,hj,strictly⟩

theorem restrictFamily_mass_at_top (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    (f : ι → G) (hf : ∀ i ∈ J, f i ∈ A i) :
    weightedMass K J (restrictFamily A K f) J.card = Nat.card K * J.card := by
  rw [weightedMass_at_card,Nat.mul_comm]
  apply Finset.sum_const_nat
  intro i hi
  have he : saturated K (↑(restrictFamily A K f i) : Set G) = addCoset K (f i) := by
    apply Set.Subset.antisymm
    · rw [restrictFamily_coe,saturated_restrict le_rfl]
      exact Set.inter_subset_right
    · intro x hx
      exact saturated_mem.mpr ⟨f i,Finset.mem_filter.mpr ⟨hf i hi,self_mem_addCoset K (f i)⟩,
        mem_addCoset.mp hx⟩
  rw [he,addCoset_card]

end ParallelBases
