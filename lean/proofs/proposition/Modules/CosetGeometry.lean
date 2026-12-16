import Saturation
import Mathlib.Algebra.Group.Pointwise.Set.Finite

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

def addCoset (H : AddSubgroup G) (x : G) : Set G := saturated H {x}

theorem mem_addCoset {H : AddSubgroup G} {x y : G} :
    y ∈ addCoset H x ↔ y-x ∈ H := by simp [addCoset,saturated_mem]

theorem self_mem_addCoset (H : AddSubgroup G) (x : G) : x ∈ addCoset H x :=
  mem_addCoset.mpr (by simp)

theorem addCoset_finite (H : AddSubgroup G) [Finite H] (x : G) : (addCoset H x).Finite :=
  saturated_finite H (finite_singleton x)

theorem addCoset_card (H : AddSubgroup G) (x : G) : (addCoset H x).ncard = Nat.card H := by
  simp [addCoset,saturation_card]

theorem addCoset_equiv {H : AddSubgroup G} {x y : G} (hy : y ∈ addCoset H x) :
    addCoset H y = addCoset H x := by
  ext z
  simp only [mem_addCoset]
  have h := mem_addCoset.mp hy
  constructor
  · intro hp
    convert H.add_mem hp h using 1
    rw [sub_add_sub_cancel]
  · intro hp
    convert H.sub_mem hp h using 1
    rw [sub_sub_sub_cancel_right]

theorem intersects_coset_distinct {H : AddSubgroup G} {a b : G} (ne : addCoset H a ≠ addCoset H b) :
    Disjoint (addCoset H a) (addCoset H b) := by
  refine Set.disjoint_left.mpr (fun x ha hb => ne ?_)
  exact (addCoset_equiv ha).symm.trans (addCoset_equiv hb)

theorem pair_addCoset {H : AddSubgroup G} {a b x y : G}
    (hx : x ∈ addCoset H a) (hy : y ∈ addCoset H b) :
    x+y ∈ addCoset H (a+b) := by
  apply mem_addCoset.mpr
  rw [add_sub_add_comm]
  exact H.add_mem (mem_addCoset.mp hx) (mem_addCoset.mp hy)

theorem group_of_period {H : AddSubgroup G} {S : Set G} (le : H ≤ periodGroup S)
    {x y : G} (hy : y ∈ S) (mem : x ∈ addCoset H y) : x ∈ S := by
  have h : x-y ∈ periodGroup S := le (mem_addCoset.mp mem)
  have hx := ((isPeriodGroup S (x-y)).mp h y).mpr hy
  simpa only [sub_add_cancel] using hx

theorem period_inside_coset {H : AddSubgroup G} {D : Set G} {x : G}
    (nonempty : D.Nonempty) (sub : D ⊆ addCoset H x) : periodGroup D ≤ H := by
  intro g hg
  obtain ⟨d,hd⟩ := nonempty
  have gmem := mem_addCoset.mp (sub (((isPeriodGroup D g).mp hg d).mpr hd))
  have dmem := mem_addCoset.mp (sub hd)
  have aux := H.sub_mem gmem dmem
  rwa [add_sub_assoc,add_sub_cancel_right] at aux

theorem partial_coset_union_period {H : AddSubgroup G} {C D : Set G} {x : G}
    (HC : H ≤ periodGroup C) (disj : Disjoint C (addCoset H x))
    (nonempty : D.Nonempty) (inside : D ⊆ addCoset H x)
    (improper : ∃ b ∈ addCoset H x, b ∉ D) :
    periodGroup (C ∪ D) = periodGroup D := by
  apply le_antisymm
  · intro g hg
    have pa := (isPeriodGroup (C ∪ D) g).mp hg
    obtain ⟨b,hb,bD⟩ := improper
    have bC := fun m => Set.disjoint_left.mp disj m hb
    have bU : b ∉ C ∪ D := fun m => m.elim bC bD
    obtain ⟨a,ha⟩ := nonempty
    have inc := (pa a).mpr (Or.inr ha)
    have c : g+a ∉ C := by
      intro ca
      have ba : (g+b)-(g+a) ∈ H := by
        rw [add_sub_add_left_eq_sub]
        exact mem_addCoset.mp (by rwa [addCoset_equiv (inside ha)])
      exact bU ((pa b).mp (Or.inl (group_of_period HC ca (mem_addCoset.mpr ba))))
    have hgH : g ∈ H := by
      have p := mem_addCoset.mp (inside (inc.resolve_left c))
      have q := mem_addCoset.mp (inside ha)
      have h := H.sub_mem p q
      rwa [add_sub_assoc,add_sub_cancel_right] at h
    have pc := (isPeriodGroup C g).mp (HC hgH)
    apply (isPeriodGroup D g).mpr
    intro y
    constructor
    · intro hy
      have hn : y ∉ C := fun hc => Set.disjoint_left.mp disj ((pc y).mpr hc) (inside hy)
      exact ((pa y).mp (Or.inr hy)).resolve_left hn
    · intro hy
      have hn : g+y ∉ C := fun hc => Set.disjoint_left.mp disj ((pc y).mp hc) (inside hy)
      exact ((pa y).mpr (Or.inr hy)).resolve_left hn
  · intro g hg
    have h := period_inside_coset nonempty inside hg
    apply (isPeriodGroup (C ∪ D) g).mpr
    intro y
    exact or_congr ((isPeriodGroup C g).mp (HC h) y) ((isPeriodGroup D g).mp hg y)

end ParallelBases
