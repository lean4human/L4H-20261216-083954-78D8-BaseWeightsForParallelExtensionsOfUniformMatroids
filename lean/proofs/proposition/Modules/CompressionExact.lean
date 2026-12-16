import CompressionMass
import Mathlib.Tactic.Ring

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators

variable {ι G : Type}

theorem compressed_fiber_eq (A : ι → Finset G) {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (q : G) :
    (J.filter fun t => q ∈ compress A i j t).card = (J.filter fun t => q ∈ A t).card := by
  rw [count_pair_split hi hj ne,count_pair_split hi hj ne]
  have same : ((J.erase i |>.erase j).filter fun t => q ∈ compress A i j t) =
      ((J.erase i |>.erase j).filter fun t => q ∈ A t) := by
    apply Finset.filter_congr
    intro t ht
    rw [compress_other A (Finset.ne_of_mem_erase ((Finset.mem_erase.mp ht).2)) (Finset.ne_of_mem_erase ht)]
  rw [same,compress_first A ne,compress_second A]
  by_cases il : q ∈ A i <;> by_cases jl : q ∈ A j <;> simp [Finset.mem_inter,Finset.mem_union,il,jl]

theorem cappedCount_compress_exact (A : ι → Finset G) {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (k : ℕ) :
    cappedCount J (compress A i j) k = cappedCount J A k := by
  unfold cappedCount
  rw [compressed_support A hi hj ne]
  exact Finset.sum_congr rfl (fun q _ => congrArg (min k) (compressed_fiber_eq A hi hj ne q))

theorem compress_size_conserved (A : ι → Finset G) {i j : ι} (ne : i ≠ j) :
    (compress A i j i).card+(compress A i j j).card = (A i).card+(A j).card := by
  rw [compress_first A ne,compress_second A,add_comm]
  exact Finset.card_union_add_card_inter (A i) (A j)

theorem compress_square_grows (A : ι → Finset G) {i j : ι} (ne : i ≠ j)
    (left : ¬ A i ⊆ A j) (right : ¬ A j ⊆ A i) :
    (A i).card^2+(A j).card^2 < (compress A i j i).card^2+(compress A i j j).card^2 := by
  rw [compress_first A ne,compress_second A]
  have il : (A i ∩ A j).card < (A i).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro eq
    apply left
    rw [← eq]
    exact Finset.inter_subset_right
  have ir : (A i ∩ A j).card < (A j).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
    intro eq
    apply right
    rw [← eq]
    exact Finset.inter_subset_left
  have card := Finset.card_union_add_card_inter (A i) (A j)
  have hl : 0 < ((A i).card : ℤ) - (A i ∩ A j).card := sub_pos.mpr (by exact_mod_cast il)
  have hr : 0 < ((A j).card : ℤ) - (A i ∩ A j).card := sub_pos.mpr (by exact_mod_cast ir)
  have conservation : ((A i ∪ A j).card : ℤ) + (A i ∩ A j).card = (A i).card+(A j).card := by
    exact_mod_cast card
  have id : ((A i ∪ A j).card : ℤ)^2+((A i ∩ A j).card : ℤ)^2 -
      (((A i).card : ℤ)^2+((A j).card : ℤ)^2) =
      2 * (((A i).card : ℤ) - (A i ∩ A j).card)*(((A j).card : ℤ) - (A i ∩ A j).card) := by
    have eq : ((A i ∪ A j).card : ℤ) = (A i).card+(A j).card-(A i ∩ A j).card :=
      eq_sub_of_add_eq conservation
    rw [eq]
    ring
  have pos := Int.mul_pos (Int.mul_pos (show (0:ℤ)<2 by decide) hl) hr
  have growth := sub_pos.mp (id.symm ▸ pos)
  exact_mod_cast (growth.trans_eq (add_comm _ _))

end ParallelBases
