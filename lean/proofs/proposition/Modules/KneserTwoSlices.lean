import KneserSlice

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

theorem deficit_forces_both {A B : Set G} {H K : AddSubgroup G} [Finite H]
    (fA : A.Finite) (fB : B.Finite) (hk : K ≤ H) {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (deficit : (saturated H (A ∪ B)).ncard+(saturated K (A ∩ addCoset H a)).ncard+
      (saturated K (B ∩ addCoset H b)).ncard < (saturated K (A ∪ B)).ncard+Nat.card H) :
    (A ∩ addCoset H b).Nonempty ∧ (B ∩ addCoset H a).Nonempty ∧
      addCoset H a ≠ addCoset H b := by
  have emptyS : ∀ S : Set G, ¬ S.Nonempty → (saturated K S).ncard = 0 := by
    intro S e
    rw [Set.not_nonempty_iff_eq_empty.mp e]
    simp [saturated]
  have bAtA : (B ∩ addCoset H a).Nonempty := by
    by_contra h
    have g := gap_of_slice hk fA fB ha
    rw [emptyS _ h,add_zero] at g
    omega
  have aAtB : (A ∩ addCoset H b).Nonempty := by
    by_contra h
    have g := gap_of_slice hk fB fA hb
    rw [Set.union_comm B A,emptyS _ h,add_zero] at g
    omega
  refine ⟨aAtB,bAtA,?_⟩
  intro eq
  have g := gap_of_slice hk fA fB ha
  rw [eq] at g deficit
  omega

theorem strict_slice_round {A B : Set G} {H K : AddSubgroup G} [Finite H]
    (fA : A.Finite) (fB : B.Finite) (hk : K ≤ H) {a b : G}
    (deficit : (saturated H (A ∪ B)).ncard+(saturated K (A ∩ addCoset H a)).ncard+
      (saturated K (B ∩ addCoset H b)).ncard < (saturated K (A ∪ B)).ncard+Nat.card H) :
    (A ∩ addCoset H a).ncard+(B ∩ addCoset H b).ncard+Nat.card K ≤ Nat.card H := by
  let _ : Finite K := Finite.of_injective
    (fun x : K => (⟨x.val,hk x.property⟩ : H))
    (fun _ _ h => Subtype.ext (congrArg (fun x : H => x.val) h))
  have mon := Set.ncard_le_ncard (saturated_mono hk (S := A ∪ B) Subset.rfl)
    (saturated_finite H (fA.union fB))
  have step : (saturated K (A ∩ addCoset H a)).ncard+
      (saturated K (B ∩ addCoset H b)).ncard < Nat.card H := by omega
  have mul : Nat.card K ∣ (saturated K (A ∩ addCoset H a)).ncard+
      (saturated K (B ∩ addCoset H b)).ncard := by
    rw [saturation_card,saturation_card,← Nat.mul_add]
    exact dvd_mul_right _ _
  have large := round_cell_bound (Nat.card_pos (α := K)) mul (ncard_dvd_coset hk) step
  have la := Set.ncard_le_ncard (subset_saturated K (A ∩ addCoset H a))
    (saturated_finite K (fA.subset Set.inter_subset_left))
  have lb := Set.ncard_le_ncard (subset_saturated K (B ∩ addCoset H b))
    (saturated_finite K (fB.subset Set.inter_subset_left))
  omega

theorem raw_slice_holes {A B : Set G} {H : AddSubgroup G} [Finite H]
    (fA : A.Finite) (fB : B.Finite) {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (ne : addCoset H a ≠ addCoset H b) :
    let U := addCoset H a \ ((A ∩ addCoset H a) ∪ (B ∩ addCoset H a))
    let V := addCoset H b \ ((A ∩ addCoset H b) ∪ (B ∩ addCoset H b))
    U.ncard+V.ncard+(A ∪ B).ncard ≤ (saturated H (A ∪ B)).ncard := by
  let U := addCoset H a \ ((A ∩ addCoset H a) ∪ (B ∩ addCoset H a))
  let V := addCoset H b \ ((A ∩ addCoset H b) ∪ (B ∩ addCoset H b))
  have hU : U ⊆ saturated H (A ∪ B) \ (A ∪ B) := by
    have h := holes_in_saturation (bot_le : (⊥ : AddSubgroup G) ≤ H) (B := B) ha
    simpa only [saturated_bot] using h
  have hV : V ⊆ saturated H (A ∪ B) \ (A ∪ B) := by
    have h := holes_in_saturation (bot_le : (⊥ : AddSubgroup G) ≤ H) (B := A) hb
    simpa only [saturated_bot,Set.union_comm] using h
  have uv : Disjoint U V := (intersects_coset_distinct ne).mono Set.sdiff_subset Set.sdiff_subset
  have sub := Set.union_subset hU hV
  have h := coset_gap (bot_le : (⊥ : AddSubgroup G) ≤ H) (fA.union fB)
    (fun _ p => (sub p).1) (Set.disjoint_left.mpr (fun _ p q => (sub p).2 (by simpa only [saturated_bot] using q)))
  rw [saturated_bot,Set.ncard_union_eq uv
    ((addCoset_finite H a).subset Set.sdiff_subset) ((addCoset_finite H b).subset Set.sdiff_subset)] at h
  exact h

end ParallelBases
