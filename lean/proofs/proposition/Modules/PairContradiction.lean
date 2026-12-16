import SlicePairs

namespace ParallelBases

open Set
open scoped Pointwise Classical

variable {G : Type} [AddCommGroup G]

theorem paired_caps_false {H L M₁ M₂ : AddSubgroup G}
    [Finite H] [Finite L] [Finite M₁] [Finite M₂]
    (lh : L ≤ H) (lm₁ : L ≤ M₁) (lm₂ : L ≤ M₂) (m₁h : M₁ ≤ H) (m₂h : M₂ ≤ H)
    {X Y U : Set G} (xf : X.Finite) (yf : Y.Finite)
    {a b : G} (distinct : addCoset H a ≠ addCoset H b)
    (xa : (X ∩ addCoset H a).Nonempty) (yb : (Y ∩ addCoset H b).Nonempty)
    (xb : (X ∩ addCoset H b).Nonempty) (ya : (Y ∩ addCoset H a).Nonempty)
    (p₁ : periodGroup (saturated L ((X ∩ addCoset H a)+(Y ∩ addCoset H b)+U)) = M₁)
    (p₂ : periodGroup (saturated L ((X ∩ addCoset H b)+(Y ∩ addCoset H a)+U)) = M₂)
    (c₁ : (saturated M₁ ((X ∩ addCoset H a)+(Y ∩ addCoset H b))).ncard+
      (sliceHoles H M₁ (X ∪ Y) a ∪ sliceHoles H M₁ (X ∪ Y) b).ncard + Nat.card M₁ < Nat.card H)
    (c₂ : (saturated M₂ ((X ∩ addCoset H b)+(Y ∩ addCoset H a))).ncard+
      (sliceHoles H M₂ (X ∪ Y) a ∪ sliceHoles H M₂ (X ∪ Y) b).ncard + Nat.card M₂ < Nat.card H)
    (c₀ : (saturated L (((X ∩ addCoset H a)+(Y ∩ addCoset H b)) ∪
        ((X ∩ addCoset H b)+(Y ∩ addCoset H a)))).ncard+
      (sliceHoles H L (X ∪ Y) a ∪ sliceHoles H L (X ∪ Y) b).ncard+Nat.card L < Nat.card H) : False := by
  let X₁ := X ∩ addCoset H a
  let X₂ := X ∩ addCoset H b
  let Y₁ := Y ∩ addCoset H b
  let Y₂ := Y ∩ addCoset H a
  let B₁ := X₁+Y₁
  let B₂ := X₂+Y₂
  let B := B₁ ∪ B₂
  let u := (sliceHoles H L (X ∪ Y) a).ncard
  let v := (sliceHoles H L (X ∪ Y) b).ncard
  have lower₁ : (saturated L X₁).ncard+(saturated L Y₁).ncard ≤
      (saturated L B₁).ncard+Nat.card M₁ :=
    saturated_pair_kneser (xf.subset Set.inter_subset_left) (yf.subset Set.inter_subset_left) xa yb
      ((period_saturate_pair X₁ Y₁ U).trans_eq p₁)
  have lower₂ : (saturated L X₂).ncard+(saturated L Y₂).ncard ≤
      (saturated L B₂).ncard+Nat.card M₂ :=
    saturated_pair_kneser (xf.subset Set.inter_subset_left) (yf.subset Set.inter_subset_left) xb ya
      ((period_saturate_pair X₂ Y₂ U).trans_eq p₂)
  have up₁ : (saturated M₁ X₁).ncard+(saturated M₁ Y₁).ncard < Nat.card H := by
    have h := saturated_pair_kneser (M := M₁) (xf.subset Set.inter_subset_left)
      (yf.subset Set.inter_subset_left) xa yb (by
        have e : saturated M₁ (B₁+U) = saturated L (B₁+U) := by
          have eq : M₁ ≤ periodGroup (saturated L (B₁+U)) := p₁.symm ▸ le_rfl
          exact le_antisymm (saturated_subset_of_period eq (subset_saturated L _))
            (saturated_mono lm₁ Set.Subset.rfl)
        have l := period_saturate_pair (L := M₁) X₁ Y₁ U
        rw [show X₁+Y₁ = B₁ from rfl,e,p₁] at l
        exact l)
    change (saturated M₁ B₁).ncard+_+Nat.card M₁ < Nat.card H at c₁
    change (saturated M₁ X₁).ncard+(saturated M₁ Y₁).ncard ≤
      (saturated M₁ B₁).ncard+Nat.card M₁ at h
    omega
  have up₂ : (saturated M₂ X₂).ncard+(saturated M₂ Y₂).ncard < Nat.card H := by
    have h := saturated_pair_kneser (M := M₂) (xf.subset Set.inter_subset_left)
      (yf.subset Set.inter_subset_left) xb ya (by
        have e : saturated M₂ (B₂+U) = saturated L (B₂+U) := by
          have eq : M₂ ≤ periodGroup (saturated L (B₂+U)) := p₂.symm ▸ le_rfl
          exact le_antisymm (saturated_subset_of_period eq (subset_saturated L _))
            (saturated_mono lm₂ Set.Subset.rfl)
        have l := period_saturate_pair (L := M₂) X₂ Y₂ U
        rw [show X₂+Y₂ = B₂ from rfl,e,p₂] at l
        exact l)
    change (saturated M₂ B₂).ncard+_+Nat.card M₂ < Nat.card H at c₂
    change (saturated M₂ X₂).ncard+(saturated M₂ Y₂).ncard ≤
      (saturated M₂ B₂).ncard+Nat.card M₂ at h
    omega
  have divSat (P : AddSubgroup G) (A : Set G) : Nat.card P ∣ (saturated P A).ncard := by
    rw [saturation_card]
    exact dvd_mul_right _ _
  have r₁ := pair_round_with_holes m₁h (divSat M₁ X₁) (divSat M₁ Y₁) up₁
  have r₂ := pair_round_with_holes m₂h (divSat M₂ X₂) (divSat M₂ Y₂) up₂
  have count_mono {P Q : AddSubgroup G} [Finite Q] (h : P ≤ Q) {A : Set G} (f : A.Finite) :
      (saturated P A).ncard ≤ (saturated Q A).ncard :=
    Set.ncard_le_ncard (saturated_mono h Set.Subset.rfl) (saturated_finite Q f)
  have ra := count_mono lm₁ (xf.subset (Set.inter_subset_left (s := X) (t := addCoset H a)))
  have rb := count_mono lm₁ (yf.subset (Set.inter_subset_left (s := Y) (t := addCoset H b)))
  have rc := count_mono lm₂ (xf.subset (Set.inter_subset_left (s := X) (t := addCoset H b)))
  have rd := count_mono lm₂ (yf.subset (Set.inter_subset_left (s := Y) (t := addCoset H a)))
  have fb : B.Finite := ((xf.subset Set.inter_subset_left).add (yf.subset Set.inter_subset_left)).union
    ((xf.subset Set.inter_subset_left).add (yf.subset Set.inter_subset_left))
  have b₁ := Set.ncard_le_ncard (saturated_mono (le_rfl : L ≤ L) (Set.subset_union_left (s := B₁) (t := B₂)))
    (saturated_finite L fb)
  have b₂ := Set.ncard_le_ncard (saturated_mono (le_rfl : L ≤ L) (Set.subset_union_right (s := B₁) (t := B₂)))
    (saturated_finite L fb)
  have eq := union_slice_hole_ncard (L := L) distinct (X ∪ Y)
  rw [eq] at c₀
  have cover₁ := finite_addCoset_filled (saturated_slice lh X a) (saturated_slice lh Y a)
  have cover₂ := finite_addCoset_filled (saturated_slice lh X b) (saturated_slice lh Y b)
  rw [← holes_pair (L := L)] at cover₁ cover₂
  change Nat.card H ≤ (saturated L X₁).ncard+(saturated L Y₂).ncard+u at cover₁
  change Nat.card H ≤ (saturated L X₂).ncard+(saturated L Y₁).ncard+v at cover₂
  change (saturated L B).ncard+ (u+v) + Nat.card L < Nat.card H at c₀
  change (saturated L B₁).ncard ≤ (saturated L B).ncard at b₁
  change (saturated L B₂).ncard ≤ (saturated L B).ncard at b₂
  change (saturated L X₁).ncard ≤ (saturated M₁ X₁).ncard at ra
  change (saturated L Y₁).ncard ≤ (saturated M₁ Y₁).ncard at rb
  change (saturated L X₂).ncard ≤ (saturated M₂ X₂).ncard at rc
  change (saturated L Y₂).ncard ≤ (saturated M₂ Y₂).ncard at rd
  omega

end ParallelBases
