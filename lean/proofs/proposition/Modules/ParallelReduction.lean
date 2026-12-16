import QuotientSets

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G]

theorem selectedSums_nonempty {m k : ℕ} {A : Fin m → Finset G}
    (km : k ≤ m) (nonempty : ∀ j, (A j).Nonempty) :
    (selectedSums k A).Nonempty := by
  obtain ⟨I,_,ic⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using km)
  choose a ha using nonempty
  exact ⟨∑ i ∈ I, a i, I,ic,a,fun i _ => ha i,rfl⟩

theorem selectedSums_zero {m : ℕ} (A : Fin m → Finset G) : selectedSums 0 A = {0} := by
  ext s
  constructor
  · rintro ⟨I,ic,a,_,h⟩
    simpa [Finset.card_eq_zero.mp ic] using h.symm
  · intro h
    have e : s = 0 := h
    subst s
    exact ⟨∅,rfl,fun _ => 0,fun i hi => (Finset.notMem_empty i hi).elim,Finset.sum_empty⟩

theorem selectedSums_one {m : ℕ} (A : Fin m → Finset G) : selectedSums 1 A = ↑(classSupport A) := by
  ext s
  constructor
  · rintro ⟨I,ic,a,h,hs⟩
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp ic
    simp only [Finset.sum_singleton] at hs
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hs ▸ h j (Finset.mem_singleton_self j)⟩
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    refine ⟨{j},Finset.card_singleton j,fun _ => s,?_,Finset.sum_singleton _ _⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact hj

theorem one_rank_bound {m : ℕ} (A : Fin m → Finset G) :
    (∑ g ∈ classSupport A, min 1 (Finset.univ.filter fun j => g ∈ A j).card) + 1 - 1 ≤
      (selectedSums 1 A).ncard := by
  rw [selectedSums_one,Set.ncard_coe_finset,Nat.add_sub_cancel]
  have one (g : G) (hg : g ∈ classSupport A) : min 1 (Finset.univ.filter fun j => g ∈ A j).card = 1 := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
    exact min_eq_left (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  rw [Finset.sum_congr rfl one]
  simp

def AperiodicSumBound : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] (m k : ℕ) (A : Fin m → Finset Q),
    2 ≤ k → k ≤ m → (∀ j, (A j).Nonempty) →
    periods369 (selectedSums k A) (⊥ : AddSubgroup Q) →
    (∑ g ∈ classSupport A, min k (Finset.univ.filter fun j => g ∈ A j).card) + 1 - k ≤
      (selectedSums k A).ncard

theorem aperiodic_all_ranks (bound : AperiodicSumBound)
    {Q : Type} [AddCommGroup Q] {m k : ℕ} (A : Fin m → Finset Q)
    (km : k ≤ m) (nonempty : ∀ j, (A j).Nonempty)
    (hp : periods369 (selectedSums k A) (⊥ : AddSubgroup Q)) :
    (∑ g ∈ classSupport A, min k (Finset.univ.filter fun j => g ∈ A j).card) + 1 - k ≤
      (selectedSums k A).ncard := by
  by_cases zero : k = 0
  · subst k
    simp [selectedSums_zero]
  by_cases one : k = 1
  · subst k
    exact one_rank_bound A
  exact bound Q m k A (by omega) km nonempty hp

theorem reduction (bound : AperiodicSumBound)
    {n : ℕ} (M : Matroid (Fin n)) (ground : M.E = Set.univ) (parallel : parallel369 M)
    (w : Fin n → G) (H : AddSubgroup G) (period : periods369 (sums369 M w) H) :
    Nat.card H * (rankSum369 M ((QuotientAddGroup.mk' H) ∘ w) + 1 - M.eRank.toNat)
      ≤ (sums369 M w).ncard := by
  obtain ⟨m,k,c,surj,km,ind⟩ := parallel
  let π := QuotientAddGroup.mk' H
  let A := classWeights c (π ∘ w)
  have base := fun B => base_iff_select (B := B) ground surj km ind
  have image : selectedSums k A = π '' sums369 M w := by
    change selectedSums k (classWeights c (π ∘ w)) = _
    rw [classWeights_map,selectedSums_map,selectedSums_eq base]
  have nonempty (j : Fin m) : (A j).Nonempty := by
    obtain ⟨i,hi⟩ := surj j
    exact ⟨π (w i),(classWeights_mem _ _ _).mpr ⟨i,hi,rfl⟩⟩
  have aperiodic : periods369 (selectedSums k A) (⊥ : AddSubgroup (G ⧸ H)) := by
    rw [image]
    exact quotient_aperiodic period
  have h := aperiodic_all_ranks bound A km nonempty aperiodic
  rw [eRank_parallel ground surj km ind,rankSum_eq ind,quotient_ncard period,← image]
  exact Nat.mul_le_mul_left _ h

end ParallelBases
