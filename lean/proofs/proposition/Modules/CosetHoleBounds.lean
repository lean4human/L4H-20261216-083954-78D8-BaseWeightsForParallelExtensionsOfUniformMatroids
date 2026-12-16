import SliceSaturation

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {G : Type} [AddCommGroup G]

theorem holes_pair {H L : AddSubgroup G}
    (X Y : Set G) (a : G) :
    sliceHoles H L (X ∪ Y) a =
      addCoset H a \ (saturated L (X ∩ addCoset H a) ∪ saturated L (Y ∩ addCoset H a)) := by
  unfold sliceHoles
  rw [Set.union_inter_distrib_right,saturated_union]

theorem missing_slice_bound {H L : AddSubgroup G} [Finite H] (le : L ≤ H)
    {X Y : Set G} {a : G} (empty : Y ∩ addCoset H a = ∅) :
    Nat.card H ≤ (saturated L (X ∩ addCoset H a)).ncard +
      (sliceHoles H L (X ∪ Y) a).ncard := by
  rw [holes_pair (L := L),empty,show saturated L (∅ : Set G) = ∅ by simp [saturated],Set.union_empty]
  simpa only [Set.ncard_empty,add_zero,Set.union_empty] using
    (finite_addCoset_filled (saturated_slice le X a) (Set.empty_subset (addCoset H a)))

theorem same_coset_bound {H L : AddSubgroup G} [Finite H] (le : L ≤ H) (X Y : Set G)
    {a b : G} (eq : addCoset H a = addCoset H b) :
    Nat.card H ≤ (saturated L (X ∩ addCoset H a)).ncard + (saturated L (Y ∩ addCoset H b)).ncard +
      (sliceHoles H L (X ∪ Y) a ∪ sliceHoles H L (X ∪ Y) b).ncard := by
  have he : sliceHoles H L (X ∪ Y) a = sliceHoles H L (X ∪ Y) b := by
    unfold sliceHoles
    rw [eq]
  rw [he,Set.union_self,holes_pair (L := L),eq]
  exact finite_addCoset_filled (saturated_slice le X b) (saturated_slice le Y b)

theorem pair_round_with_holes {H L : AddSubgroup G} [Finite H] [Finite L] (le : L ≤ H)
    {u v : ℕ} (du : Nat.card L ∣ u) (dv : Nat.card L ∣ v)
    (lt : u+v < Nat.card H) :
    u+v+Nat.card L ≤ Nat.card H :=
  round_cell_bound Nat.card_pos (dvd_add du dv) (ncard_dvd_coset le) lt

theorem union_slice_hole_ncard {H L : AddSubgroup G} [Finite H]
    {a b : G} (ne : addCoset H a ≠ addCoset H b) (X : Set G) :
    (sliceHoles H L X a ∪ sliceHoles H L X b).ncard =
      (sliceHoles H L X a).ncard+(sliceHoles H L X b).ncard :=
  Set.ncard_union_eq ((intersects_coset_distinct ne).mono Set.sdiff_subset Set.sdiff_subset)
    ((addCoset_finite H a).subset Set.sdiff_subset) ((addCoset_finite H b).subset Set.sdiff_subset)

end ParallelBases
