import SumsetOperations

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G]

theorem proper_subgroup_card {H K : AddSubgroup G} (hk : H < K) [Finite K] :
    Nat.card H < Nat.card K := by
  have fin : (K : Set G).Finite := (show Finite K from inferInstance)
  exact Set.ncard_lt_ncard ⟨hk.le,fun ge => hk.not_ge ge⟩ fin

theorem coset_gap {H K : AddSubgroup G} [Finite K] (hk : H ≤ K)
    {A C : Set G} (fin : A.Finite) (sub : C ⊆ saturated K A)
    (none : Disjoint C (saturated H A)) :
    C.ncard + (saturated H A).ncard ≤ (saturated K A).ncard := by
  let _ : Finite H := Finite.of_injective
    (fun x : H => (⟨x.val,hk x.property⟩ : K))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K => x.val) h))
  have f := saturated_finite K fin
  have g := saturated_finite H fin
  have diff := Set.ncard_union_eq none (f.subset sub) g
  rw [← diff]
  exact Set.ncard_le_ncard (Set.union_subset sub (saturated_mono hk Subset.rfl)) f

theorem saturated_union (H : AddSubgroup G) (A B : Set G) :
    saturated H (A ∪ B) = saturated H A ∪ saturated H B := by
  simp only [saturated,Set.image_union,Set.preimage_union]

theorem finite_addCoset_filled {H : AddSubgroup G} [Finite H] {x : G}
    {A B : Set G} (ha : A ⊆ addCoset H x) (hb : B ⊆ addCoset H x) :
    Nat.card H ≤ A.ncard + B.ncard + (addCoset H x \ (A ∪ B)).ncard := by
  have fin := addCoset_finite H x
  have sub := Set.union_subset ha hb
  have df := Set.ncard_sdiff sub (fin.subset sub)
  have acl := Set.ncard_le_ncard sub fin
  have union_le : (A ∪ B).ncard ≤ A.ncard+B.ncard := Set.ncard_union_le _ _
  rw [addCoset_card] at df acl
  omega

theorem gap_arith {H x y u v a b c d : ℕ}
    (h1 : a+b+x ≤ H) (h2 : c+d+y ≤ H)
    (h3 : u+v+a+b < H+x) (h4 : u+v+c+d < H+y)
    (h5 : H ≤ a+d+u) (h6 : H ≤ c+b+v) : False := by
  omega

theorem round_cell_bound {h hA hB : ℕ} (p : 0 < h)
    (d0 : h ∣ hA) (d1 : h ∣ hB) (lt : hA < hB) : hA+h ≤ hB := by
  obtain ⟨a,rfl⟩ := d0
  obtain ⟨b,rfl⟩ := d1
  have less : a < b := (Nat.mul_lt_mul_left p).mp lt
  have le := Nat.mul_le_mul_left h (Nat.succ_le_of_lt less)
  simpa only [Nat.mul_succ,Nat.succ_eq_add_one] using le

end ParallelBases
