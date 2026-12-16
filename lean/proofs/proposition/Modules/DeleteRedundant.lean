import FullCandidateGrow

namespace ParallelBases

open Finset Set
open scoped Classical Pointwise BigOperators

variable {ι G Q : Type} [AddCommGroup G]

theorem delete_redundant_sums {label : G → Q} {J : Finset ι} {A : ι → Finset G}
    {p : Q →₀ ℕ} {i : ι} (enough : patternWeight p < J.card)
    (red : ∀ j ∈ J, A i ⊆ A j) :
    patternedSums label (J.erase i) A p = patternedSums label J A p := by
  apply Set.Subset.antisymm (patternedSums_erase_subset _ _ (Finset.erase_subset _ _) _)
  rintro s ⟨I,sub,f,hf,rfl,rfl⟩
  by_cases im : i ∈ I
  · have exists_new : ∃ j ∈ J, j ∉ I := by
      by_contra! none
      have le := Finset.card_le_card none
      rw [patternWeight_card] at enough
      omega
    obtain ⟨j,jm,jn⟩ := exists_new
    refine patternedSums_reindex_mem f (Equiv.swap i j) ?_ ?_
    · intro t ht
      by_cases te : t = i
      · subst t
        rw [Equiv.swap_apply_left]
        exact Finset.mem_erase.mpr ⟨fun e => jn (e ▸ im),jm⟩
      · have tj : t ≠ j := fun eq => jn (eq ▸ ht)
        rw [Equiv.swap_apply_of_ne_of_ne te tj]
        exact Finset.mem_erase.mpr ⟨te,sub ht⟩
    · intro t ht
      by_cases te : t = i
      · subst t
        rw [Equiv.swap_apply_left]
        exact red j jm (hf i ht)
      · have tj : t ≠ j := fun eq => jn (eq ▸ ht)
        rw [Equiv.swap_apply_of_ne_of_ne te tj]
        exact hf t ht
  · exact ⟨I,fun j hj => Finset.mem_erase.mpr ⟨fun e => im (e ▸ hj),sub hj⟩,f,hf,rfl,rfl⟩

theorem cappedCount_erase_redundant [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q)
    {i : ι} (im : i ∈ J) {k : ℕ} (enough : k < J.card) (red : ∀ j ∈ J, A i ⊆ A j) :
    cappedCount (J.erase i) A k = cappedCount J A k := by
  have nz : (J.erase i).Nonempty ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with eq | hp
    · exact Or.inr eq
    · left
      apply Finset.card_pos.mp
      have cc := Finset.card_erase_add_one im
      omega
  rcases nz with ⟨j,hj⟩ | rfl
  swap
  · rw [cappedCount_zero,cappedCount_zero]
  unfold cappedCount
  have sup : (J.erase i).biUnion A = J.biUnion A := by
    ext q
    constructor
    · exact fun h => let ⟨l,hl,hq⟩ := Finset.mem_biUnion.mp h
      Finset.mem_biUnion.mpr ⟨l,Finset.mem_of_mem_erase hl,hq⟩
    · intro h
      obtain ⟨l,hl,hq⟩ := Finset.mem_biUnion.mp h
      by_cases u : l = i
      · subst l
        exact Finset.mem_biUnion.mpr ⟨j,hj,red j (Finset.mem_of_mem_erase hj) hq⟩
      · exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_erase.mpr ⟨u,hl⟩,hq⟩
  rw [sup]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hit : q ∈ A i
  · have full : J.filter (fun l => q ∈ A l) = J := by
      exact Finset.filter_eq_self.mpr (fun l hl => red l hl hit)
    have rest : (J.erase i).filter (fun l => q ∈ A l) = J.erase i :=
      Finset.filter_eq_self.mpr (fun l hl => red l (Finset.mem_of_mem_erase hl) hit)
    rw [full,rest,min_eq_left enough.le,min_eq_left (by
      have cc := Finset.card_erase_add_one im
      omega)]
  · congr 2
    ext j'
    simp only [Finset.mem_filter,Finset.mem_erase]
    by_cases eq : j' = i
    · subst j'
      simp [hit]
    · simp [eq]

theorem weightedMass_erase_redundant (H : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    {i : ι} (im : i ∈ J) {k : ℕ} (enough : k < J.card) (red : ∀ j ∈ J, A i ⊆ A j) :
    weightedMass H (J.erase i) A k = weightedMass H J A k := by
  unfold weightedMass
  rw [cappedCount_erase_redundant J _ im enough
    (fun j hj => Finset.image_mono (QuotientAddGroup.mk' H) (red j hj))]

end ParallelBases
