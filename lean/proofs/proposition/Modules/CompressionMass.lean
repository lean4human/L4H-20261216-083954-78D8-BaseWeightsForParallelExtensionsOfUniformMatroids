import PatternReindex

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G Q : Type}

theorem cappedCount_compressed [DecidableEq Q] (f : G → Q) (A : ι → Finset G) {J : Finset ι}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (k : ℕ) :
    cappedCount J (fun t => ((compress A i j) t).image f) k ≤
      cappedCount J (fun t => (A t).image f) k := by
  unfold cappedCount
  rw [cappedCount_map_support f J (compress A i j),cappedCount_map_support f J A,
    compressed_support A hi hj ne]
  exact Finset.sum_le_sum (fun q _ => min_le_min_left k (compressed_fiber_le f A hi hj ne q))

theorem weightedMass_compressed [AddCommGroup G] (H : AddSubgroup G) (A : ι → Finset G) {J : Finset ι}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (k : ℕ) :
    weightedMass H J (compress A i j) k ≤ weightedMass H J A k := by
  unfold weightedMass
  apply Nat.mul_le_mul_left
  exact cappedCount_compressed (QuotientAddGroup.mk' H) A hi hj ne k

end ParallelBases
