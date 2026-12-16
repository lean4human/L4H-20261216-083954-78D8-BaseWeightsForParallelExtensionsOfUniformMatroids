import HoleMass

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem tail_card_growth {H L : AddSubgroup G} [Finite L] (le : L ≤ H)
    {J : Finset ι} {A : ι → Finset G} {q : (G ⧸ H) →₀ ℕ}
    (ne : (patternedSums (QuotientAddGroup.mk' H) J A q).Nonempty)
    (per : periodGroup (saturated L (patternedSums (QuotientAddGroup.mk' H) J A q)) = L)
    (ind : let A' (i : ι) := (saturated_finite L (Finset.finite_toSet (A i))).toFinset
      (patternedSums (QuotientAddGroup.mk' H) J A' q).Nonempty →
      patternBound H J A' q) :
    let U := patternedSums (QuotientAddGroup.mk' H) J A q
    let k := patternWeight q
    weightedMass L J A k + Nat.card L + Nat.card H*k ≤
      (saturated L U).ncard + Nat.card L*k + weightedMass H J A k := by
  let U := patternedSums (QuotientAddGroup.mk' H) J A q
  let A' (i : ι) := (saturated_finite L (Finset.finite_toSet (A i))).toFinset
  by_cases zero : patternWeight q = 0
  · have eq : U = {0} := zero_patterned _ _ _ _ zero
    change weightedMass L J A (patternWeight q) + Nat.card L + Nat.card H*patternWeight q ≤
      (saturated L U).ncard + Nat.card L*patternWeight q + weightedMass H J A (patternWeight q)
    rw [eq,zero]
    change _ ≤ (addCoset L 0).ncard + _ + _
    rw [addCoset_card]
    simp [weightedMass,cappedCount_zero]
  · have eq : patternedSums (QuotientAddGroup.mk' H) J A' q = saturated L U := by
      have h := pattern_saturate_finite le J A q
      change patternedSums (QuotientAddGroup.mk' H) J A' q =
        saturated L U ∩ (if patternWeight q = 0 then {0} else Set.univ) at h
      rwa [ite_eq_right zero,Set.inter_univ] at h
    have hn : (patternedSums (QuotientAddGroup.mk' H) J A' q).Nonempty :=
      eq.symm ▸ ne.mono (subset_saturated L U)
    have b := ind hn
    unfold patternBound at b
    dsimp only at b
    rw [eq,per] at b
    have sL : weightedMass L J A' (patternWeight q) = weightedMass L J A (patternWeight q) :=
      weightedMass_saturate le_rfl J A _
    have sH : weightedMass H J A' (patternWeight q) = weightedMass H J A (patternWeight q) :=
      weightedMass_saturate le J A _
    rwa [sL,sH] at b

theorem slice_growth_lower {H L : AddSubgroup G} [Finite L] (le : L ≤ H)
    {T : Finset ι} {A : ι → Finset G} {q : (G ⧸ H) →₀ ℕ} {B D : Set G}
    (bfin : B.Finite) (bn : B.Nonempty)
    (ne : (patternedSums (QuotientAddGroup.mk' H) T A q).Nonempty)
    (he : D = saturated L (B + patternedSums (QuotientAddGroup.mk' H) T A q))
    (per : periodGroup D = L)
    (ind : let A' (i : ι) := (saturated_finite L (Finset.finite_toSet (A i))).toFinset
      (patternedSums (QuotientAddGroup.mk' H) T A' q).Nonempty →
      patternBound H T A' q) :
    let k := patternWeight q
    (saturated L B).ncard + weightedMass L T A k + Nat.card H*k ≤
      D.ncard + Nat.card L*k + weightedMass H T A k := by
  let U := patternedSums (QuotientAddGroup.mk' H) T A q
  let V := saturated L U
  have sum : D = B+V := he.trans (saturated_add_right L B U)
  have pV : periodGroup V = L := by
    refine le_antisymm ?_ saturation_period
    calc
      periodGroup V ≤ periodGroup (B+V) := add_set_period_mono _ _
      _ = L := sum ▸ per
  have fV : V.Finite := saturated_finite L (patternedSums_finite _ _ _ _)
  have vne : V.Nonempty := ne.mono (subset_saturated L _)
  have h := kneser bfin fV bn vne
  have eq : periodGroup (B+V) = L := sum ▸ per
  have sat : saturated L V = V := quotient_period_eq (pV ▸ isPeriodGroup V)
  rw [eq,← sum,sat] at h
  have ht := tail_card_growth le ne pV ind
  dsimp only at ht ⊢
  change weightedMass L T A (patternWeight q)+Nat.card L+Nat.card H*patternWeight q ≤
    V.ncard+Nat.card L*patternWeight q+weightedMass H T A (patternWeight q) at ht
  omega

end ParallelBases
