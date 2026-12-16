import CosetHoleBounds

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {G : Type} [AddCommGroup G]

theorem add_subsets_mono {A B C D : Set G} (ab : A ⊆ B) (cd : C ⊆ D) :
    A+C ⊆ B+D := by
  intro x h
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp h
  exact Set.add_mem_add (ab ha) (cd hb)

theorem add_nonempty {A B : Set G} (ha : A.Nonempty) (hb : B.Nonempty) :
    (A+B).Nonempty := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,Set.add_mem_add ha hb⟩

theorem sliced_sum_periods {H : AddSubgroup G} {B B₀ U : Set G}
    (sub : B ⊆ B₀) (bn : B.Nonempty) (un : U.Nonempty) {x : G}
    (inside : B₀+U ⊆ addCoset H x) :
    let L := periodGroup (B₀+U)
    let D := saturated L (B+U)
    let M := periodGroup D
    D ⊆ B₀+U ∧ L ≤ M ∧ M ≤ H ∧ D = saturated M (B+U) := by
  let L := periodGroup (B₀+U)
  let D := saturated L (B+U)
  let M := periodGroup D
  have hd : D ⊆ B₀+U := saturated_subset_of_period le_rfl (add_subsets_mono sub Set.Subset.rfl)
  have lm : L ≤ M := saturation_period
  have dn : D.Nonempty := (add_nonempty bn un).mono (subset_saturated L _)
  have mh : M ≤ H := period_inside_coset dn (hd.trans inside)
  refine ⟨hd,lm,mh,?_⟩
  apply le_antisymm
  · exact saturated_mono lm Set.Subset.rfl
  · exact saturated_subset_of_period le_rfl (subset_saturated L _)

theorem slice_cross_present {H L : AddSubgroup G} [Finite H]
    (le : L ≤ H) {X Y : Set G} {a b : G}
    (cap : (saturated L (X ∩ addCoset H a)).ncard + (saturated L (Y ∩ addCoset H b)).ncard +
      (sliceHoles H L (X ∪ Y) a ∪ sliceHoles H L (X ∪ Y) b).ncard < Nat.card H) :
    (X ∩ addCoset H b).Nonempty ∧ (Y ∩ addCoset H a).Nonempty ∧ addCoset H a ≠ addCoset H b := by
  have fin (x : G) : (sliceHoles H L (X ∪ Y) x).Finite :=
    (addCoset_finite H x).subset Set.sdiff_subset
  have both := (fin a).union (fin b)
  have le₁ := Set.ncard_le_ncard (Set.subset_union_left
    (s := sliceHoles H L (X ∪ Y) a) (t := sliceHoles H L (X ∪ Y) b)) both
  have le₂ := Set.ncard_le_ncard (Set.subset_union_right
    (s := sliceHoles H L (X ∪ Y) a) (t := sliceHoles H L (X ∪ Y) b)) both
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have g := missing_slice_bound le (X := Y) h
    rw [Set.union_comm Y X] at g
    omega
  · by_contra! h
    have g := missing_slice_bound le (X := X) h
    omega
  · intro h
    have g := same_coset_bound le X Y h
    omega

end ParallelBases
