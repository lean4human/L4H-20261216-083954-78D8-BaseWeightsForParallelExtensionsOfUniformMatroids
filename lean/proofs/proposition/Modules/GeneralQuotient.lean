import RestrictedMass

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

def patternBound (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) : Prop :=
  let S := patternedSums (QuotientAddGroup.mk' K) J A p
  let H := periodGroup S
  let k := patternWeight p
  weightedMass H J A k + Nat.card H + Nat.card K*k ≤ S.ncard + Nat.card H*k + weightedMass K J A k

theorem patterned_quotient_bound {K : AddSubgroup G} (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (hn : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty)
    (ih : let H := periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p)
      let L := K.map (QuotientAddGroup.mk' H)
      ∀ (B : ι → Finset (G ⧸ H)) (q : ((G ⧸ H) ⧸ L) →₀ ℕ),
      (patternedSums (QuotientAddGroup.mk' L) J B q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' L) J B q).ncard <
        (patternedSums (QuotientAddGroup.mk' K) J A p).ncard →
      patternBound L J B q)
    (nontrivial : periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p) ≠ ⊥) :
    patternBound K J A p := by
  let S := patternedSums (QuotientAddGroup.mk' K) J A p
  let H := periodGroup S
  let π := QuotientAddGroup.mk' H
  let L := K.map π
  let B (i : ι) := (A i).image π
  have Hle : H ≤ K := by
    obtain ⟨a,ha⟩ := hn
    exact period_inside_coset ⟨a,ha⟩ (patternedSums_sameCoset p ha)
  let e := QuotientAddGroup.quotientQuotientEquivQuotient H K Hle
  let q := Finsupp.mapDomain e.symm p
  let T := patternedSums (QuotientAddGroup.mk' L) J B q
  have image : T = π '' S := patterned_double_quotient Hle J A p
  have tf : T.Finite := patternedSums_finite _ _ _ _
  have tn : T.Nonempty := image.symm ▸ hn.image _
  let _ : Finite H := period_finite (patternedSums_finite _ _ _ _) hn
  have mulT : S.ncard = Nat.card H * T.ncard := by
    rw [image]
    exact quotient_ncard (isPeriodGroup S)
  have lt : T.ncard < S.ncard := by
    rw [mulT]
    have pos := (Set.ncard_pos tf).mpr tn
    simpa only [Nat.one_mul] using (Nat.mul_lt_mul_right pos).mpr (period_nontrivial_card nontrivial)
  have hb := ih B q tn lt
  have isbot : periodGroup T = ⊥ := by
    rw [image]
    exact periodGroup_unique (quotient_aperiodic (isPeriodGroup S))
  have weight : patternWeight q = patternWeight p := patternWeight_mapDomain _ _
  change _ + _ + _ ≤ _ + _ + _ at hb
  change weightedMass (periodGroup T) J B (patternWeight q)+Nat.card (periodGroup T)+
    Nat.card L*patternWeight q ≤ T.ncard+Nat.card (periodGroup T)*patternWeight q+
      weightedMass L J B (patternWeight q) at hb
  rw [weight,isbot,bottom_card,Nat.one_mul] at hb
  let k := patternWeight p
  have eqMass : weightedMass H J A k = Nat.card H * weightedMass (⊥ : AddSubgroup (G ⧸ H)) J B k := by
    have mapbot : H.map π = ⊥ := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact (QuotientAddGroup.eq_zero_iff a).mpr ha
      · intro hx
        have eq : x = 0 := hx
        subst x
        exact AddSubgroup.zero_mem _
    have h := mass_saturate_mul (le_rfl : H ≤ H) J A k
    change weightedMass H J A k = Nat.card H * weightedMass (H.map π) J B k at h
    rwa [mapbot] at h
  have eqMassK : weightedMass K J A k = Nat.card H * weightedMass L J B k :=
    mass_saturate_mul Hle J A k
  have eqCardK : Nat.card K = Nat.card H * Nat.card L := by
    have eq : saturated H (K : Set G) = K := by
      apply Set.Subset.antisymm _ (subset_saturated H _)
      rintro x hx
      obtain ⟨a,ha,hxa⟩ := saturated_mem.mp hx
      have h := K.add_mem (Hle hxa) ha
      rwa [sub_add_cancel] at h
    have h := saturation_card H (K : Set G)
    rw [eq] at h
    exact h
  change weightedMass H J A k+Nat.card H+Nat.card K*k ≤ S.ncard+Nat.card H*k+weightedMass K J A k
  rw [eqMass,eqMassK,eqCardK,mulT]
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] using (Nat.mul_le_mul_left (Nat.card H) hb)

end ParallelBases
