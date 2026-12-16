import CompressionChoice

namespace ParallelBases

open Finset Set
open scoped Classical Pointwise BigOperators

variable {ι G : Type}

theorem sum_erase_pair {M : Type} [AddCommMonoid M] {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (f : ι → M) :
    ∑ t ∈ J, f t = (∑ t ∈ (J.erase i).erase j, f t)+f i+f j := by
  have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  rw [← Finset.sum_erase_add J f hi, ← Finset.sum_erase_add (J.erase i) f hj']
  ac_rfl

theorem compress_totals (A : ι → Finset G) {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    (left : ¬ A i ⊆ A j) (right : ¬ A j ⊆ A i) :
    (∑ t ∈ J, (compress A i j t).card) = (∑ t ∈ J, (A t).card) ∧
      ∑ t ∈ J, (A t).card^2 < ∑ t ∈ J, (compress A i j t).card^2 := by
  have rest (t : ι) (ht : t ∈ (J.erase i).erase j) : compress A i j t = A t :=
    compress_other _ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
  constructor
  · rw [sum_erase_pair hi hj ne,sum_erase_pair hi hj ne]
    have eq := Finset.sum_congr rfl (fun t ht => congrArg Finset.card (rest t ht))
    have both := compress_size_conserved A ne
    omega
  · rw [sum_erase_pair hi hj ne,sum_erase_pair hi hj ne]
    have eq := Finset.sum_congr rfl (fun t ht => congrArg (fun s : Finset G => s.card^2) (rest t ht))
    have more := compress_square_grows A ne left right
    omega

theorem square_bound (J : Finset ι) (A : ι → Finset G) :
    (∑ t ∈ J, (A t).card^2) ≤ (∑ t ∈ J, (A t).card)^2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    have expansion (x y : ℕ) : (x+y)^2 = x^2+y^2+2*x*y := by ring
    rw [expansion]
    omega

end ParallelBases
