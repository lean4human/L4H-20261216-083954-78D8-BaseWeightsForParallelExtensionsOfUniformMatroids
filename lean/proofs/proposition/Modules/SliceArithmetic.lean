import CandidateSlice

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem slice_arithmetic {h l k t d b holes MH ML TH TL : ℕ} (rank : k = t+2)
    (bad : d+MH+h+l*k < ML+h*k+l)
    (growth : b+TL+h*t ≤ d+l*t+TH)
    (charge : ML+TH+holes ≤ MH+TL) :
    b+holes+l < h := by
  rw [rank,Nat.mul_add,Nat.mul_add] at bad
  simp only [Nat.mul_two] at bad
  omega

theorem full_candidate_resolves {K : AddSubgroup G} [Finite K] (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (weight : patternWeight p = J.card)
    (hn : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty)
    (aper : periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p) = ⊥)
    (smaller : ∀ (L : AddSubgroup G) [Finite L] (q : (G ⧸ L) →₀ ℕ),
      (patternedSums (QuotientAddGroup.mk' L) J A q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' L) J A q).ncard <
        (patternedSums (QuotientAddGroup.mk' K) J A p).ncard →
      patternBound L J A q) :
    patternBound K J A p := by
  have ex := full_cut_candidate J A p weight hn
  obtain ⟨C,h,only⟩ := choose_pattern_candidate (patternedSums_finite _ _ _ _) ex
  by_cases bot : periodGroup C = ⊥
  · exact patternCandidate_bot h bot aper rfl le_rfl
  obtain ⟨C',good,lt⟩ := candidate_grows h bot aper smaller
  exact (only C' good lt).elim

end ParallelBases
