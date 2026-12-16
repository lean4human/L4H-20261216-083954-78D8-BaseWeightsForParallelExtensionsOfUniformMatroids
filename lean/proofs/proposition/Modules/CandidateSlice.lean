import TailGrowth

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem candidate_slice_deficit {K : AddSubgroup G} {J : Finset ι} {B : ι → Finset G}
    {k : ℕ} {S C₀ C D : Set G} (fS : S.Finite)
    (good : patternCandidate K J B k S C₀ C)
    (min : ∀ C', patternCandidate K J B k S C₀ C' → ¬ periodGroup C' < periodGroup C)
    {s : G} (dn : D.Nonempty) (dc : D ⊆ addCoset (periodGroup C) s)
    (ds : D ⊆ S) (disj : Disjoint C (addCoset (periodGroup C) s))
    (missing : ∃ x ∈ addCoset (periodGroup C) s, x ∉ S) :
    let H := periodGroup C
    let L := periodGroup D
    L < H ∧ D.ncard < S.ncard ∧
    D.ncard + weightedMass H J B k + Nat.card H + Nat.card L*k <
      weightedMass L J B k + Nat.card H*k + Nat.card L := by
  let H := periodGroup C
  let L := periodGroup D
  have unionP : periodGroup (C ∪ D) = L :=
    partial_coset_union_period le_rfl disj dn dc (by
      obtain ⟨q,hq,no⟩ := missing
      exact ⟨q,hq,fun hh => no (ds hh)⟩)
  have proper : L < H := by
    refine lt_of_le_of_ne (period_inside_coset dn dc) ?_
    intro eq
    obtain ⟨x,hx⟩ := dn
    obtain ⟨q,hq,no⟩ := missing
    have qx : q ∈ addCoset H x := by rwa [addCoset_equiv (dc hx)]
    exact no (ds (group_of_period (show H ≤ periodGroup D from eq.symm.le) hx qx))
  have u := Set.ncard_union_eq (disj.mono_right dc) (fS.subset good.2.2.1) (fS.subset ds)
  have sub := Set.union_subset good.2.2.1 ds
  have le := Set.ncard_le_ncard sub fS
  have pos := (Set.ncard_pos (fS.subset good.2.2.1)).mpr good.1
  have neg : (C ∪ D).ncard+Nat.card L*k+weightedMass K J B k <
      weightedMass L J B k+Nat.card L+Nat.card K*k := by
    by_contra! b
    refine min (C∪D) ⟨good.1.mono Set.subset_union_left,good.2.1.trans Set.subset_union_left,sub,?_⟩ ?_
    · rw [unionP]
      exact b
    · rw [unionP]
      exact proper
  have cv : weightedMass H J B k+Nat.card H+Nat.card K*k ≤
    C.ncard+Nat.card H*k+weightedMass K J B k := good.2.2.2
  rw [u] at neg le
  refine ⟨proper,by omega,?_⟩
  change D.ncard+weightedMass H J B k+Nat.card H+Nat.card L*k <
    weightedMass L J B k+Nat.card H*k+Nat.card L
  omega

end ParallelBases
