import SliceArithmetic

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem slice_cap {K H : AddSubgroup G} [Finite H] {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty)
    {S C₀ C : Set G} (fS : S.Finite)
    (good : patternCandidate K J (compress A i j) I.card S C₀ C)
    (min : ∀ C', patternCandidate K J (compress A i j) I.card S C₀ C' → ¬ periodGroup C' < H)
    (per : periodGroup C = H)
    {s : G} (missing : ∃ x ∈ addCoset H s, x ∉ S)
    (disj : Disjoint C (addCoset H s))
    {B : Set G} (bf : B.Finite) (bn : B.Nonempty)
    {q : (G ⧸ H) →₀ ℕ} (weight : patternWeight q+2 = I.card)
    (tn : (patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A q).Nonempty)
    {L : AddSubgroup G} [Finite L] (LH : L ≤ H)
    (hD : let U := patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A q
      let D := saturated L (B+U)
      D ⊆ S ∧ D ⊆ addCoset H s ∧ periodGroup D = L)
    (ind : let A' (i : ι) := (saturated_finite L (Finset.finite_toSet (A i))).toFinset
      let J' := (J.erase i).erase j
      (patternedSums (QuotientAddGroup.mk' H) J' A' q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' H) J' A' q).ncard < S.ncard →
      patternBound H J' A' q) :
    (saturated L B).ncard +
      (sliceHoles H L (↑(A i ∪ A j) : Set G) (f i) ∪
        sliceHoles H L (↑(A i ∪ A j) : Set G) (f j)).ncard + Nat.card L < Nat.card H := by
  let T := (J.erase i).erase j
  let U := patternedSums (QuotientAddGroup.mk' H) T A q
  let D := saturated L (B+U)
  have dn : D.Nonempty := by
    obtain ⟨b,hb⟩ := bn
    obtain ⟨t,ht⟩ := tn
    exact ⟨b+t,subset_saturated L _ (Set.add_mem_add hb ht)⟩
  have bad := candidate_slice_deficit fS good (by rwa [per]) dn
    (by rw [per]; exact hD.2.1) hD.1 (by rwa [per]) (by rwa [per])
  dsimp only at bad
  rw [per,hD.2.2] at bad
  have stepBound : let A' (i : ι) := (saturated_finite L (Finset.finite_toSet (A i))).toFinset
      (patternedSums (QuotientAddGroup.mk' H) T A' q).Nonempty → patternBound H T A' q := by
    intro A' hn
    apply ind hn
    obtain ⟨b,hb⟩ := bn
    have finD : D.Finite := fS.subset hD.1
    have hV : (saturated L U).Finite := saturated_finite L (patternedSums_finite _ _ _ _)
    have hshift : (b+·) '' saturated L U ⊆ D := by
      rintro _ ⟨t,ht,rfl⟩
      change b+t ∈ saturated L (B+U)
      rw [saturated_add_right]
      exact Set.add_mem_add hb ht
    have ht := Set.ncard_le_ncard hshift finD
    rw [translate_set_card] at ht
    have subA' : patternedSums (QuotientAddGroup.mk' H) T A' q ⊆ saturated L U := by
      have hm := pattern_saturate_finite LH T A q
      dsimp only at hm
      exact hm.symm ▸ Set.inter_subset_left
    exact (Set.ncard_le_ncard subA' hV).trans_lt (ht.trans_lt bad.2.1)
  have growth := slice_growth_lower LH bf bn tn rfl hD.2.2 stepBound
  have charge := slice_hole_mass LH hi hj ne sub hf none
  dsimp only at growth charge
  rw [show I.card-2 = patternWeight q by omega] at charge
  exact slice_arithmetic weight.symm bad.2.2 growth charge

end ParallelBases
