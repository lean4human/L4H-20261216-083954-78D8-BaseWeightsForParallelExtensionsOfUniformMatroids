import ManySumsets

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem saturated_add_right (K : AddSubgroup G) (A B : Set G) :
    saturated K (A+B) = A+saturated K B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,key⟩ := saturated_mem.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hy
    refine Set.mem_add.mpr ⟨a,ha,x-a,saturated_mem.mpr ⟨b,hb,?_⟩,?_⟩
    · rwa [sub_sub]
    · rw [add_comm,sub_add_cancel]
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨z,hz,mean⟩ := saturated_mem.mp hb
    exact saturated_mem.mpr ⟨a+z,Set.add_mem_add ha hz,by rwa [add_sub_add_left_eq_sub]⟩

theorem full_kneser_relative {K : AddSubgroup G} [Finite K] (J : Finset ι) (A : ι → Finset G)
    (positive : J.Nonempty) (ne : ∀ i ∈ J, (A i).Nonempty)
    (aper : periodGroup (saturated K (fullSums J A)) = K) :
    (∑ i ∈ J, (saturated K (↑(A i) : Set G)).ncard) + Nat.card K ≤
      (saturated K (fullSums J A)).ncard + Nat.card K*J.card := by
  induction J using Finset.induction_on with
  | empty => exact (not_nonempty_empty positive).elim
  | insert i J hi ih =>
    by_cases caseJ : J.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp caseJ] at hi ne aper ⊢
      have e : fullSums ({i} : Finset ι) A = (A i : Set G) := by
        rw [show ({i} : Finset ι) = insert i ∅ from rfl, fullSums_insert A hi, fullSums_empty]
        ext x
        constructor
        · intro hx
          obtain ⟨a,ha,z,hz,rfl⟩ := Set.mem_add.mp hx
          have e : z = 0 := hz
          rwa [e,add_zero]
        · intro hx
          exact Set.mem_add.mpr ⟨x,hx,0,rfl,(add_zero x)⟩
      change (∑ j ∈ ({i} : Finset ι), (saturated K (↑(A j) : Set G)).ncard) + Nat.card K ≤
        (saturated K (fullSums ({i} : Finset ι) A)).ncard + Nat.card K*({i} : Finset ι).card
      rw [Finset.card_singleton,Finset.sum_singleton,Nat.mul_one,e]
    have jn : ∀ j ∈ J, (A j).Nonempty := fun j hj => ne j (Finset.mem_insert_of_mem hj)
    let U := fullSums J A
    let V := saturated K U
    let F : Set G := ↑(A i)
    have hF : F.Nonempty := ne i (Finset.mem_insert_self _ _)
    have hV : V.Nonempty := (fullSums_nonempty J A jn).mono (subset_saturated K U)
    have fV : V.Finite := saturated_finite K (fullSums_finite J A)
    have total : saturated K (fullSums (insert i J) A) = F+V := by
      rw [fullSums_insert A hi,saturated_add_right]
    have per : periodGroup (F+V) = K := total ▸ aper
    have pV : periodGroup V = K := by
      apply le_antisymm _ saturation_period
      calc
        periodGroup V ≤ periodGroup (F+V) := add_set_period_mono F V
        _ = K := per
    have recBound := ih caseJ jn pV
    have h := kneser (Finset.finite_toSet (A i)) fV hF hV
    change (saturated (periodGroup (F+V)) F).ncard+(saturated (periodGroup (F+V)) V).ncard ≤ _ at h
    rw [per] at h
    have satV : saturated K V = V := quotient_period_eq (pV ▸ isPeriodGroup V)
    rw [satV] at h
    change (saturated K F).ncard+V.ncard ≤ (F+V).ncard+Nat.card K at h
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,total,Nat.mul_add,Nat.mul_one]
    change (saturated K F).ncard+_+Nat.card K ≤ (F+V).ncard+_
    change _+Nat.card K ≤ V.ncard+_ at recBound
    omega

end ParallelBases
