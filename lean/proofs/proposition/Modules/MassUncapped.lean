import ManyKneser

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators Pointwise

variable {ι G Q : Type} [AddCommGroup G]

theorem cappedCount_at_card [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) :
    cappedCount J A J.card = ∑ i ∈ J, (A i).card := by
  unfold cappedCount
  calc
    _ = ∑ x ∈ J.biUnion A, (J.filter fun i => x ∈ A i).card := by
      exact Finset.sum_congr rfl (fun x _ => min_eq_right (Finset.card_filter_le _ _))
    _ = ∑ x ∈ J.biUnion A, ∑ i ∈ J, if x ∈ A i then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_boole,Nat.cast_id]
    _ = ∑ i ∈ J, (A i).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext x
      constructor
      · exact fun h => (Finset.mem_filter.mp h).2
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩

theorem weightedMass_at_card (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G) :
    weightedMass K J A J.card = ∑ i ∈ J, (saturated K (↑(A i) : Set G)).ncard := by
  unfold weightedMass
  rw [cappedCount_at_card,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [saturation_card,← Finset.coe_image,Set.ncard_coe_finset]

theorem relative_manySets {H : AddSubgroup G} [Finite H] (J : Finset ι) (A : ι → Finset G)
    (nonempty : J.Nonempty) (survives : ∀ i ∈ J, (A i).Nonempty)
    (per : periodGroup (fullSums J A) = H) :
    weightedMass H J A J.card + Nat.card H ≤ (fullSums J A).ncard + Nat.card H * J.card := by
  rw [weightedMass_at_card]
  have sat : saturated H (fullSums J A) = fullSums J A :=
    quotient_period_eq (show periods369 (fullSums J A) H from per ▸ isPeriodGroup (fullSums J A))
  have h := full_kneser_relative (K := H) J A nonempty survives
  rw [sat] at h
  exact h per

end ParallelBases
