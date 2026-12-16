import PatternBase

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

def patternCandidate (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    (k : ℕ) (S C₀ C : Set G) : Prop :=
  let H := periodGroup C
  C.Nonempty ∧ C₀ ⊆ C ∧ C ⊆ S ∧
    weightedMass H J A k + Nat.card H + Nat.card K * k ≤
      C.ncard + Nat.card H * k + weightedMass K J A k

theorem choose_pattern_candidate {K : AddSubgroup G} {J : Finset ι} {A : ι → Finset G} {k : ℕ}
    {S C₀ : Set G} (finite : S.Finite) (ex : ∃ C, patternCandidate K J A k S C₀ C) :
    ∃ C, patternCandidate K J A k S C₀ C ∧
      ∀ C', patternCandidate K J A k S C₀ C' → ¬ periodGroup C' < periodGroup C := by
  let P (m : ℕ) := ∃ C, patternCandidate K J A k S C₀ C ∧ Nat.card (periodGroup C) = m
  have witness : ∃ m, P m := by
    obtain ⟨C,h⟩ := ex
    exact ⟨_,C,h,rfl⟩
  obtain ⟨C,hC,card⟩ := Nat.find_spec witness
  let _ : Finite (periodGroup C) := period_finite (finite.subset hC.2.2.1) hC.1
  refine ⟨C,hC,fun C' h' proper => (proper_subgroup_card proper).not_ge ?_⟩
  exact card ▸ Nat.find_min' witness (show P (Nat.card (periodGroup C')) from ⟨C',h',rfl⟩)

theorem patternCandidate_bot {K : AddSubgroup G} {J : Finset ι} {A B : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} {C₀ C : Set G}
    (h : patternCandidate K J B (patternWeight p) (patternedSums (QuotientAddGroup.mk' K) J A p) C₀ C)
    (bot : periodGroup C = ⊥) (aperiodic : periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p) = ⊥)
    (mass₀ : weightedMass (⊥ : AddSubgroup G) J B (patternWeight p) =
      weightedMass (⊥ : AddSubgroup G) J A (patternWeight p))
    (massK : weightedMass K J B (patternWeight p) ≤ weightedMass K J A (patternWeight p)) :
    patternBound K J A p := by
  have rel := h.2.2.2
  rw [bot,mass₀] at rel
  have le := Set.ncard_le_ncard h.2.2.1 (patternedSums_finite _ _ _ _)
  unfold patternBound
  dsimp only
  rw [aperiodic]
  omega

theorem patternCandidate_initial {K : AddSubgroup G} {J : Finset ι} {A B : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ}
    (sub : patternedSums (QuotientAddGroup.mk' K) J B p ⊆ patternedSums (QuotientAddGroup.mk' K) J A p)
    (nonempty : (patternedSums (QuotientAddGroup.mk' K) J B p).Nonempty)
    (h : patternBound K J B p) :
    patternCandidate K J B (patternWeight p)
      (patternedSums (QuotientAddGroup.mk' K) J A p)
      (patternedSums (QuotientAddGroup.mk' K) J B p)
      (patternedSums (QuotientAddGroup.mk' K) J B p) :=
  ⟨nonempty,Set.Subset.rfl,sub,h⟩

end ParallelBases
