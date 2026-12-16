import SelectedCoset

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

omit [AddCommGroup G] in theorem pointMass_congr {J : Finset ι} {A B : ι → Finset G} (k : ℕ) (x : G)
    (eq : ∀ t ∈ J, x ∈ A t ↔ x ∈ B t) : pointMass J A k x = pointMass J B k x := by
  unfold pointMass
  rw [Finset.filter_congr eq]

theorem hole_increment {H K : AddSubgroup G} (le : K ≤ H) [Finite H] [Finite K]
    {J I : Finset ι} {A : ι → Finset G} {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty)
    {a x : G} (label : a = f i ∨ a = f j) (hx : x ∈ addCoset H a)
    (hole : x ∉ saturated K ((↑(A i ∪ A j) : Set G) ∩ addCoset H a)) :
    let J' := (J.erase i).erase j
    let k := I.card
    let B := compress A i j
    let BH (t : ι) := (saturated_finite H (Finset.finite_toSet (B t))).toFinset
    let BK (t : ι) := (saturated_finite K (Finset.finite_toSet (B t))).toFinset
    pointMass J BK k x + pointMass J' BH (k-2) x + 1 ≤
      pointMass J BH k x + pointMass J' BK (k-2) x := by
  let J' := (J.erase i).erase j
  let B := compress A i j
  let BH (t : ι) := (saturated_finite H (Finset.finite_toSet (B t))).toFinset
  let BK (t : ι) := (saturated_finite K (Finset.finite_toSet (B t))).toFinset
  let AH (t : ι) := (saturated_finite H (Finset.finite_toSet (A t))).toFinset
  let AK (t : ι) := (saturated_finite K (Finset.finite_toSet (A t))).toFinset
  have not_mem : x ∉ BK j := by
    intro h
    apply hole
    have bm : x ∈ saturated K (↑(B j) : Set G) := (Set.Finite.mem_toFinset _).mp h
    rw [show B j = A i ∪ A j from compress_second A i j] at bm
    exact (sat_restrict_member le hx).mp bm
  have yes_mem : x ∈ BH j := by
    apply (Set.Finite.mem_toFinset _).mpr
    rw [show B j = A i ∪ A j from compress_second A i j]
    refine saturated_mem.mpr ⟨a,?_,mem_addCoset.mp hx⟩
    rcases label with e | e
    · exact Finset.mem_union.mpr (Or.inl (e.symm ▸ hf i hi))
    · exact Finset.mem_union.mpr (Or.inr (e.symm ▸ hf j hj))
  have eq (L : AddSubgroup G) [Finite L] :
      pointMass J' (fun t => (saturated_finite L (Finset.finite_toSet (B t))).toFinset) (I.card-2) x =
        pointMass J' (fun t => (saturated_finite L (Finset.finite_toSet (A t))).toFinset) (I.card-2) x := by
    apply pointMass_congr
    intro t ht
    simp only [Set.Finite.mem_toFinset,B,compress_other A
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)]
  have l := compressed_coset_counts le hi hj ne sub hf none label hx
  have h := compressed_coset_counts (le_rfl : H ≤ H) hi hj ne sub hf none label hx
  change pointMass J BK I.card x = pointMass J' AK (I.card-2) x+(if x ∈ BK j then 1 else 0) at l
  change pointMass J BH I.card x = pointMass J' AH (I.card-2) x+(if x ∈ BH j then 1 else 0) at h
  rw [ite_eq_left yes_mem] at h
  rw [ite_eq_right not_mem,add_zero] at l
  change pointMass J BK I.card x+pointMass J' BH (I.card-2) x+1 ≤
    pointMass J BH I.card x+pointMass J' BK (I.card-2) x
  have eH : pointMass J' BH (I.card-2) x = pointMass J' AH (I.card-2) x := eq H
  have eK : pointMass J' BK (I.card-2) x = pointMass J' AK (I.card-2) x := eq K
  rw [eH,eK,l,h]
  omega

end ParallelBases
