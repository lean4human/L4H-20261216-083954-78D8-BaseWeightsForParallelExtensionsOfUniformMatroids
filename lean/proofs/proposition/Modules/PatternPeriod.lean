import PatternRefine
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem mass_saturate_mul {H K : AddSubgroup G} (le : H ≤ K) (J : Finset ι)
    (A : ι → Finset G) (k : ℕ) :
    weightedMass K J A k =
      Nat.card H * weightedMass (K.map (QuotientAddGroup.mk' H)) J
        (fun i => (A i).image (QuotientAddGroup.mk' H)) k := by
  let π := QuotientAddGroup.mk' H
  let K' := K.map π
  let ψ := QuotientAddGroup.mk' K'
  let e := QuotientAddGroup.quotientQuotientEquivQuotient H K le
  have eqC : Nat.card K = Nat.card H * Nat.card K' := by
    have hc : saturated H (K : Set G) = K := by
      apply Set.Subset.antisymm _ (subset_saturated H _)
      rintro x hx
      obtain ⟨y,hy,hxy⟩ := saturated_mem.mp hx
      have h := K.add_mem (le hxy) hy
      rwa [sub_add_cancel] at h
    have h := saturation_card H (K : Set G)
    rw [hc] at h
    exact h
  have hImg (i : ι) :
      (A i).image (QuotientAddGroup.mk' K) = (((A i).image π).image ψ).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨ψ (π a),Finset.mem_image.mpr
        ⟨π a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩,rfl⟩
    · intro hx
      obtain ⟨_,hm,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,hEq⟩ := Finset.mem_image.mp hm
      obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a,ha,congrArg e ((congrArg ψ ea).trans hEq)⟩
  have cap : cappedCount J (fun i => (A i).image (QuotientAddGroup.mk' K)) k =
      cappedCount J (fun i => (((A i).image π).image ψ)) k := by
    exact cappedCount_injective e e.injective J _ k (fun i x => by rw [hImg]; exact Finset.mem_image)
  change Nat.card K * cappedCount J (fun i => (A i).image (QuotientAddGroup.mk' K)) k =
    Nat.card H * (Nat.card K' * cappedCount J (fun i => (((A i).image π).image ψ)) k)
  rw [eqC,cap,Nat.mul_assoc]

theorem patterned_double_quotient {H K : AddSubgroup G} (le : H ≤ K) (J : Finset ι)
    (A : ι → Finset G) (p : (G ⧸ K) →₀ ℕ) :
    let π := QuotientAddGroup.mk' H
    let K' := K.map π
    let e := QuotientAddGroup.quotientQuotientEquivQuotient H K le
    let p' := Finsupp.mapDomain e.symm p
    patternedSums (QuotientAddGroup.mk' K') J (fun i => (A i).image π) p' =
      π '' patternedSums (QuotientAddGroup.mk' K) J A p := by
  dsimp only
  let π := QuotientAddGroup.mk' H
  let K' := K.map π
  let ψ := QuotientAddGroup.mk' K'
  let e := QuotientAddGroup.quotientQuotientEquivQuotient H K le
  let p' := Finsupp.mapDomain e.symm p
  have ec : ⇑e.symm ∘ (QuotientAddGroup.mk' K) = ⇑ψ ∘ π := by
    funext g
    apply e.injective
    exact e.apply_symm_apply _
  have com (I : Finset ι) (f : ι → G) :
      weightPattern (⇑ψ ∘ π) I f = p' ↔ weightPattern (QuotientAddGroup.mk' K) I f = p := by
    rw [← ec,← weightPattern_map]
    exact ⟨fun h => Finsupp.mapDomain_injective e.symm.injective h,congrArg (Finsupp.mapDomain e.symm)⟩
  have eq : patternedSums (⇑ψ ∘ π) J A p' = patternedSums (QuotientAddGroup.mk' K) J A p := by
    ext x
    constructor
    · rintro ⟨I,hI,f,hf,hp,hs⟩
      exact ⟨I,hI,f,hf,(com I f).mp hp,hs⟩
    · rintro ⟨I,hI,f,hf,hp,hs⟩
      exact ⟨I,hI,f,hf,(com I f).mpr hp,hs⟩
  change patternedSums (⇑ψ) J (fun i => (A i).image π) p' =
    π '' patternedSums (QuotientAddGroup.mk' K) J A p
  exact (patternedSums_project π (⇑ψ) J A p').trans (congrArg (fun S => π '' S) eq)

end ParallelBases
