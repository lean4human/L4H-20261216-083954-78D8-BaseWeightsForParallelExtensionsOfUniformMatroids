import KneserPeriod

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

def isConvergent (A B C : Set G) : Prop :=
  C ⊆ A+B ∧ C.Nonempty ∧
    (A ∩ B).ncard+(saturated (periodGroup C) (A ∪ B)).ncard ≤ C.ncard+Nat.card (periodGroup C)

theorem holes_in_saturation {H K : AddSubgroup G} (hk : K ≤ H) {A B : Set G} {a : G}
    (hit : a ∈ A) :
    let X := A ∩ addCoset H a
    let Y := B ∩ addCoset H a
    addCoset H a \ (saturated K X ∪ saturated K Y) ⊆ saturated H (A ∪ B) \ saturated K (A ∪ B) := by
  dsimp only
  rintro x ⟨hx,hno⟩
  refine ⟨saturated_mem.mpr ⟨a,Or.inl hit,mem_addCoset.mp hx⟩,?_⟩
  intro hu
  obtain ⟨y,ym,xy⟩ := saturated_mem.mp hu
  have cy : y ∈ addCoset H a := by
    apply mem_addCoset.mpr
    convert H.sub_mem (mem_addCoset.mp hx) (hk xy) using 1
    abel
  rcases ym with hA | hB
  · exact hno (Or.inl (saturated_mem.mpr ⟨y,⟨hA,cy⟩,xy⟩))
  · exact hno (Or.inr (saturated_mem.mpr ⟨y,⟨hB,cy⟩,xy⟩))

theorem saturated_slice {H K : AddSubgroup G} (hk : K ≤ H) (A : Set G) (a : G) :
    saturated K (A ∩ addCoset H a) ⊆ addCoset H a := by
  intro x hx
  obtain ⟨y,hy,xy⟩ := saturated_mem.mp hx
  apply mem_addCoset.mpr
  simpa only [sub_add_sub_cancel] using H.add_mem (hk xy) (mem_addCoset.mp hy.2)

theorem gap_of_slice {H K : AddSubgroup G} [Finite H] (hk : K ≤ H) {A B : Set G}
    (fA : A.Finite) (fB : B.Finite) {a : G} (hit : a ∈ A) :
    Nat.card H + (saturated K (A ∪ B)).ncard ≤
      (saturated H (A ∪ B)).ncard
      + (saturated K (A ∩ addCoset H a)).ncard + (saturated K (B ∩ addCoset H a)).ncard := by
  let X := saturated K (A ∩ addCoset H a)
  let Y := saturated K (B ∩ addCoset H a)
  have cover := finite_addCoset_filled (saturated_slice hk A a) (saturated_slice hk B a)
  have holes := holes_in_saturation hk (B := B) hit
  have gap := coset_gap hk (fA.union fB) (fun _ x => (holes x).1)
    (Set.disjoint_left.mpr (fun _ x y => (holes x).2 y))
  change Nat.card H ≤ X.ncard+Y.ncard+(addCoset H a \ (X ∪ Y)).ncard at cover
  change (addCoset H a \ (X ∪ Y)).ncard+(saturated K (A ∪ B)).ncard ≤ _ at gap
  dsimp only [X,Y] at cover gap
  omega

theorem coset_no_period {H : AddSubgroup G} {A : Set G} (triv : periodGroup A = ⊥)
    (hn : H ≠ ⊥) : ∃ a ∈ A, ∃ q ∈ addCoset H a, q ∉ A := by
  by_contra! h
  apply hn
  refine le_antisymm ?_ bot_le
  rw [← triv]
  intro t ht
  apply (isPeriodGroup A t).mpr
  intro x
  constructor
  · intro mem
    apply h _ mem x
    apply mem_addCoset.mpr
    rw [show x-(t+x) = -t by abel]
    exact H.neg_mem ht
  · intro mem
    exact h x mem _ (mem_addCoset.mpr (by simpa only [add_sub_cancel_right] using ht))

end ParallelBases
