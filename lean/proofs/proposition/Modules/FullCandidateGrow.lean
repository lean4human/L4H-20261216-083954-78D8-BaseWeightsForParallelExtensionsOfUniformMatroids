import FullPatternCandidate

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem candidate_grows {K : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} {C₀ C : Set G}
    (good : patternCandidate K J A (patternWeight p)
      (patternedSums (QuotientAddGroup.mk' K) J A p) C₀ C)
    (nonzero : periodGroup C ≠ ⊥)
    (aper : periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p) = ⊥)
    (smaller : ∀ (L : AddSubgroup G) [Finite L] (q : (G ⧸ L) →₀ ℕ),
      (patternedSums (QuotientAddGroup.mk' L) J A q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' L) J A q).ncard <
        (patternedSums (QuotientAddGroup.mk' K) J A p).ncard →
      patternBound L J A q) :
    ∃ C', patternCandidate K J A (patternWeight p)
      (patternedSums (QuotientAddGroup.mk' K) J A p) C₀ C' ∧ periodGroup C' < periodGroup C := by
  let S := patternedSums (QuotientAddGroup.mk' K) J A p
  let H := periodGroup C
  have fin : S.Finite := patternedSums_finite _ _ _ _
  let _ : Finite H := period_finite (fin.subset good.2.2.1) good.1
  obtain ⟨s,hs,b,hb,bn⟩ := coset_no_period aper nonzero
  have Hle : H ≤ K := period_inside_coset good.1
    (good.2.2.1.trans (patternedSums_sameCoset p hs))
  obtain ⟨ψ,comm⟩ := cast_quotient_factor Hle
  obtain ⟨q,hq,qsub,weight⟩ := pattern_cut (coarse := ⇑ψ) (refineLabel := ⇑(QuotientAddGroup.mk' H)) comm hs
  let D := patternedSums (QuotientAddGroup.mk' H) J A q
  let L := periodGroup D
  have dn : D.Nonempty := ⟨s,hq⟩
  have inside : D ⊆ addCoset H s := patternedSums_sameCoset q hq
  have disj : Disjoint C (addCoset H s) := by
    refine Set.disjoint_left.mpr (fun x hx hxs => bn (good.2.2.1 ?_))
    exact group_of_period le_rfl hx (by rwa [addCoset_equiv hxs])
  have per : periodGroup (C ∪ D) = L :=
    partial_coset_union_period le_rfl disj dn inside ⟨b,hb,fun h => bn (qsub h)⟩
  have proper : L < H := by
    apply lt_of_le_of_ne (period_inside_coset dn inside)
    intro eq
    exact bn (qsub (group_of_period (show H ≤ periodGroup D from eq.symm.le) hq hb))
  have lt : D.ncard < S.ncard := by
    have u := Set.ncard_union_eq (disj.mono_right inside) (fin.subset good.2.2.1) (fin.subset qsub)
    have le := Set.ncard_le_ncard (Set.union_subset good.2.2.1 qsub) fin
    have pos := (Set.ncard_pos (fin.subset good.2.2.1)).mpr good.1
    change (C ∪ D).ncard = C.ncard+D.ncard at u
    change (C ∪ D).ncard ≤ S.ncard at le
    omega
  have pweight : patternWeight q = patternWeight p := by
    rw [← weight,patternWeight_mapDomain]
  have bound := smaller H q dn lt
  let k := patternWeight p
  have u := Set.ncard_union_eq (disj.mono_right inside) (fin.subset good.2.2.1) (fin.subset qsub)
  change weightedMass L J A (patternWeight q)+Nat.card L+Nat.card H*patternWeight q ≤
    D.ncard+Nat.card L*patternWeight q+weightedMass H J A (patternWeight q) at bound
  rw [pweight] at bound
  have hgood : weightedMass H J A k+Nat.card H+Nat.card K*k ≤
    C.ncard+Nat.card H*k+weightedMass K J A k := good.2.2.2
  refine ⟨C ∪ D,⟨good.1.mono Set.subset_union_left,good.2.1.trans Set.subset_union_left,
    Set.union_subset good.2.2.1 qsub,?_⟩,per ▸ proper⟩
  change weightedMass (periodGroup (C ∪ D)) J A k+Nat.card (periodGroup (C ∪ D))+Nat.card K*k ≤
    (C ∪ D).ncard+Nat.card (periodGroup (C ∪ D))*k+weightedMass K J A k
  rw [per,u]
  change weightedMass L J A k+Nat.card L+Nat.card H*k ≤
    D.ncard+Nat.card L*k+weightedMass H J A k at bound
  omega

end ParallelBases
