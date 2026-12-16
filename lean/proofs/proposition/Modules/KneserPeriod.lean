import KneserCounts

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

theorem add_saturated_eq (A B : Set G) (H : AddSubgroup G)
    (hp : H ≤ periodGroup (A+B)) : saturated H (A+B) = A+B := by
  apply Set.Subset.antisymm _ (subset_saturated H _)
  rintro x hx
  obtain ⟨y,hy,hxy⟩ := saturated_mem.mp hx
  exact group_of_period hp hy (mem_addCoset.mpr hxy)

theorem quotient_sum_aperiodic (A B : Set G) :
    let H := periodGroup (A+B)
    let π := QuotientAddGroup.mk' H
    periodGroup (π '' A+π '' B) = ⊥ := by
  dsimp only
  rw [← set_image_add (QuotientAddGroup.mk' (periodGroup (A+B)))]
  ext q
  exact (quotient_aperiodic (isPeriodGroup (A+B)) q).symm

theorem quotient_sum_card (A B : Set G) :
    let H := periodGroup (A+B)
    let π := QuotientAddGroup.mk' H
    (A+B).ncard = Nat.card H * (π '' A+π '' B).ncard := by
  dsimp only
  rw [← set_image_add (QuotientAddGroup.mk' (periodGroup (A+B)))]
  exact quotient_ncard (isPeriodGroup (A+B))

theorem singleton_card_bound (A B : Set G) (fa : A.Finite)
    (ha : A.Nonempty)
    (ak : A.ncard ≤ 1) :
    A.ncard+B.ncard ≤ (A+B).ncard+1 := by
  obtain ⟨a,ma⟩ := ha
  have eq : A = {a} := by
    have s := (Set.ncard_le_one fa).mp ak
    ext x
    constructor
    · exact fun h => s x h a ma
    · rintro rfl
      exact ma
  have shift : A+B = (a+·) '' B := by
    rw [eq]
    ext x
    constructor
    · intro h
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp h
      have ue : u = a := hu
      exact ⟨v,hv,by rw [ue]⟩
    · rintro ⟨v,hv,rfl⟩
      exact Set.add_mem_add (Set.mem_singleton a) hv
  rw [shift,translate_set_card,eq,Set.ncard_singleton,Nat.add_comm]

end ParallelBases
