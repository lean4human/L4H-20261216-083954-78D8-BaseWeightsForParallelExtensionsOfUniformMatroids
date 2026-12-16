import KneserGap

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

theorem ncard_dvd_coset {H K : AddSubgroup G} (hk : K ≤ H) : Nat.card K ∣ Nat.card H := by
  have eq : saturated K (H : Set G) = H := by
    apply Set.Subset.antisymm _ (subset_saturated K _)
    rintro x hx
    obtain ⟨y,hy,hxy⟩ := saturated_mem.mp hx
    exact sub_add_cancel x y ▸ H.add_mem (hk hxy) hy
  have c := saturation_card K (H : Set G)
  rw [eq] at c
  exact ⟨_,c⟩

theorem slice_sum_inside {H : AddSubgroup G} (A B : Set G) (a b : G) :
    (A ∩ addCoset H a)+(B ∩ addCoset H b) ⊆ addCoset H (a+b) := by
  intro q h
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
  exact pair_addCoset hx.2 hy.2

theorem slice_deficit {A B C : Set G} {a b : G}
    (fA : A.Finite) (fB : B.Finite) (good : isConvergent A B C)
    (inclusion : ∀ C', isConvergent A B C' → ¬ periodGroup C' < periodGroup C)
    (missing : ∃ q ∈ addCoset (periodGroup C) (a+b), q ∉ A+B)
    (induct : let H := periodGroup C
      let X := A ∩ addCoset H a
      let Y := B ∩ addCoset H b
      let K := periodGroup (X+Y)
      (saturated K X).ncard+(saturated K Y).ncard ≤ (X+Y).ncard+Nat.card K)
    (ha : (A ∩ addCoset (periodGroup C) a).Nonempty)
    (hb : (B ∩ addCoset (periodGroup C) b).Nonempty) :
    let H := periodGroup C
    let X := A ∩ addCoset H a
    let Y := B ∩ addCoset H b
    let K := periodGroup (X+Y)
    (saturated H (A ∪ B)).ncard+(saturated K X).ncard+(saturated K Y).ncard <
      (saturated K (A ∪ B)).ncard+Nat.card H := by
  let H := periodGroup C
  let X := A ∩ addCoset H a
  let Y := B ∩ addCoset H b
  let D := X+Y
  let K := periodGroup D
  have ds : D ⊆ addCoset H (a+b) := slice_sum_inside A B a b
  have din : D ⊆ A+B := by
    intro q h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
    exact Set.add_mem_add hx.1 hy.1
  have dn : D.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,Set.add_mem_add hx hy⟩
  have fs : (A+B).Finite := fA.add fB
  have fd : D.Finite := fs.subset din
  have fc : C.Finite := fs.subset good.1
  have disj : Disjoint C (addCoset H (a+b)) := by
    obtain ⟨q,hq,hno⟩ := missing
    apply Set.disjoint_left.mpr
    intro x hc hx
    exact hno (good.1 (group_of_period le_rfl hc (by rwa [addCoset_equiv hx])))
  have hper : periodGroup (C ∪ D) = K :=
    partial_coset_union_period le_rfl disj dn ds (by
      obtain ⟨q,hq,hnot⟩ := missing
      exact ⟨q,hq,fun hm => hnot (din hm)⟩)
  have kh : K < H := by
    refine lt_of_le_of_ne (period_inside_coset dn ds) ?_
    intro eq
    obtain ⟨q,hq,no⟩ := missing
    obtain ⟨x,hx⟩ := dn
    have qx : q ∈ addCoset H x := by rwa [addCoset_equiv (ds hx)]
    exact no (din (group_of_period (show H ≤ periodGroup D from eq.symm.le) hx qx))
  have notconv : ¬ isConvergent A B (C ∪ D) :=
    fun h => inclusion (C ∪ D) h (by rw [hper]; exact kh)
  have ge : (C ∪ D).ncard+Nat.card K <
      (A ∩ B).ncard+(saturated K (A ∪ B)).ncard := by
    by_contra! h
    apply notconv
    exact ⟨Set.union_subset good.1 din,good.2.1.mono Set.subset_union_left,by rwa [hper]⟩
  have card := Set.ncard_union_eq (disj.mono_right ds) fc fd
  change (saturated K X).ncard+(saturated K Y).ncard ≤ D.ncard+Nat.card K at induct
  have hgood : (A ∩ B).ncard+(saturated H (A ∪ B)).ncard ≤ C.ncard+Nat.card H := good.2.2
  change (saturated H (A ∪ B)).ncard+(saturated K X).ncard+(saturated K Y).ncard <
    (saturated K (A ∪ B)).ncard+Nat.card H
  omega

end ParallelBases
