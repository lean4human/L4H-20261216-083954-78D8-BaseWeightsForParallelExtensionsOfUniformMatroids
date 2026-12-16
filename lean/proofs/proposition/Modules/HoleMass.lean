import HoleCharge

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

def sliceHoles (H L : AddSubgroup G) (X : Set G) (a : G) : Set G :=
  addCoset H a \ saturated L (X ∩ addCoset H a)

theorem slice_hole_mass {H L : AddSubgroup G} (le : L ≤ H) [Finite H] [Finite L]
    {J I : Finset ι} {A : ι → Finset G} {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty) :
    let T := (J.erase i).erase j
    let B := compress A i j
    let k := I.card
    let X := (↑(A i ∪ A j) : Set G)
    weightedMass L J B k + weightedMass H T A (k-2) +
      (sliceHoles H L X (f i) ∪ sliceHoles H L X (f j)).ncard ≤
      weightedMass H J B k + weightedMass L T A (k-2) := by
  dsimp only
  let T := (J.erase i).erase j
  let B := compress A i j
  let AH (t : ι) := (saturated_finite H (Finset.finite_toSet (A t))).toFinset
  let AL (t : ι) := (saturated_finite L (Finset.finite_toSet (A t))).toFinset
  let BH (t : ι) := (saturated_finite H (Finset.finite_toSet (B t))).toFinset
  let BL (t : ι) := (saturated_finite L (Finset.finite_toSet (B t))).toFinset
  let X := (↑(A i ∪ A j) : Set G)
  let holes := sliceHoles H L X (f i) ∪ sliceHoles H L X (f j)
  have fh : holes.Finite := ((addCoset_finite H _).subset Set.sdiff_subset).union
    ((addCoset_finite H _).subset Set.sdiff_subset)
  let U : Finset G := J.biUnion BH ∪ J.biUnion BL ∪ T.biUnion AH ∪ T.biUnion AL ∪ fh.toFinset
  have equiv (D : AddSubgroup G) [Finite D] (x : G) :
      pointMass T (fun t => (saturated_finite D (Finset.finite_toSet (B t))).toFinset) (I.card-2) x =
      pointMass T (fun t => (saturated_finite D (Finset.finite_toSet (A t))).toFinset) (I.card-2) x := by
    apply pointMass_congr
    intro t ht
    simp only [Set.Finite.mem_toFinset,B,compress_other A
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)]
  have i2 : 2 ≤ I.card := by
    have c1 := Finset.card_erase_add_one hi
    have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ I.erase i)
    omega
  have inc (x : G) : pointMass J BL I.card x + pointMass T AH (I.card-2) x+
      (if x ∈ holes then 1 else 0) ≤ pointMass J BH I.card x+pointMass T AL (I.card-2) x := by
    have eqH : pointMass T BH (I.card-2) x = pointMass T AH (I.card-2) x := equiv H x
    have eqL : pointMass T BL (I.card-2) x = pointMass T AL (I.card-2) x := equiv L x
    by_cases h : x ∈ holes
    · rw [ite_eq_left h]
      rcases h with h | h
      · have h' := hole_increment le hi hj ne sub hf none (Or.inl rfl) h.1 h.2
        change pointMass J BL I.card x+pointMass T BH (I.card-2) x+1 ≤
          pointMass J BH I.card x+pointMass T BL (I.card-2) x at h'
        rw [eqH,eqL] at h'
        exact h'
      · have h' := hole_increment le hi hj ne sub hf none (Or.inr rfl) h.1 h.2
        change pointMass J BL I.card x+pointMass T BH (I.card-2) x+1 ≤
          pointMass J BH I.card x+pointMass T BL (I.card-2) x at h'
        rw [eqH,eqL] at h'
        exact h'
    · rw [ite_eq_right h,add_zero]
      have h' := pair_increment_mono le B (sub hi) (sub hj) ne i2 x
      change pointMass J BL I.card x+pointMass T BH (I.card-2) x ≤
        pointMass J BH I.card x+pointMass T BL (I.card-2) x at h'
      rw [eqH,eqL] at h'
      exact h'
  have subBH : J.biUnion BH ⊆ U := by intro x hx; simp only [U,Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have subBL : J.biUnion BL ⊆ U := by intro x hx; simp only [U,Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have subAH : T.biUnion AH ⊆ U := by intro x hx; simp only [U,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hx))
  have subAL : T.biUnion AL ⊆ U := by intro x hx; simp only [U,Finset.mem_union]; exact Or.inl (Or.inr hx)
  have subHole : fh.toFinset ⊆ U := by intro x hx; exact Finset.mem_union.mpr (Or.inr hx)
  have count : (∑ q ∈ U, if q ∈ holes then (1:ℕ) else 0) = holes.ncard := by
    rw [Finset.sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card holes fh]
    congr 1
    ext x
    exact Finset.mem_filter.trans ⟨fun h => (Set.Finite.mem_toFinset _).mpr h.2,
      fun h => ⟨subHole h,(Set.Finite.mem_toFinset _).mp h⟩⟩
  have hBH := (saturatedFamilyWeights (H := H) J B I.card).trans (pointMass_on_cover J BH I.card subBH)
  have hBL := (saturatedFamilyWeights (H := L) J B I.card).trans (pointMass_on_cover J BL I.card subBL)
  have hAH := (saturatedFamilyWeights (H := H) T A (I.card-2)).trans (pointMass_on_cover T AH (I.card-2) subAH)
  have hAL := (saturatedFamilyWeights (H := L) T A (I.card-2)).trans (pointMass_on_cover T AL (I.card-2) subAL)
  change weightedMass L J B I.card+weightedMass H T A (I.card-2)+holes.ncard ≤
    weightedMass H J B I.card+weightedMass L T A (I.card-2)
  rw [hBH,hBL,hAH,hAL,← count,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun q _ => inc q)

end ParallelBases
