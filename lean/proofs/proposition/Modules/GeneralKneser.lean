import GeneralPatternBound
import ParallelReduction

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

theorem top_selectedSums {G : Type} [AddCommGroup G] {m : ℕ} (k : ℕ)
    (A : Fin m → Finset G) :
    patternedSums (QuotientAddGroup.mk' (⊤ : AddSubgroup G)) Finset.univ A
      (Finsupp.single 0 k) = selectedSums k A := by
  let π := QuotientAddGroup.mk' (⊤ : AddSubgroup G)
  have eq (g : G) : π g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr (AddSubgroup.mem_top _)
  have count (I : Finset (Fin m)) (f : Fin m → G) :
      weightPattern π I f = Finsupp.single (0 : G ⧸ (⊤ : AddSubgroup G)) I.card := by
    unfold weightPattern
    simp only [eq]
    change (∑ _ ∈ I, Finsupp.singleAddHom 0 (1:ℕ)) = Finsupp.singleAddHom 0 I.card
    rw [← map_sum]
    simp
  ext s
  constructor
  · rintro ⟨I,_,f,hf,hp,h⟩
    have c : I.card = k := by
      rw [count] at hp
      simpa using congrFun (congrArg DFunLike.coe hp) 0
    exact ⟨I,c,f,hf,h⟩
  · rintro ⟨I,c,f,hf,h⟩
    refine ⟨I,Finset.subset_univ _,f,hf,?_,h⟩
    rw [count,c]

theorem top_mass {G : Type} [AddCommGroup G] {m k : ℕ}
    (km : k ≤ m) (kp : 0 < k) (A : Fin m → Finset G) (nonempty : ∀ j, (A j).Nonempty) :
    weightedMass (⊤ : AddSubgroup G) Finset.univ A k = Nat.card (⊤ : AddSubgroup G) * k := by
  let π := QuotientAddGroup.mk' (⊤ : AddSubgroup G)
  have eq (i : Fin m) : (A i).image π = {0} := by
    obtain ⟨x,hx⟩ := nonempty i
    ext q
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_singleton.mpr ((QuotientAddGroup.eq_zero_iff a).mpr (AddSubgroup.mem_top _))
    · intro h
      rw [Finset.mem_singleton.mp h]
      exact Finset.mem_image.mpr ⟨x,hx,(QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.mem_top _)⟩
  let J : Finset (Fin m) := Finset.univ
  have hs : J.biUnion (fun i => (A i).image π) = {0} := by
    ext q
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      rwa [eq] at hi
    · intro h
      let i : Fin m := ⟨0,kp.trans_le km⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(eq i).symm ▸ h⟩
  have hc : J.filter (fun i => (0 : G ⧸ (⊤ : AddSubgroup G)) ∈ (A i).image π) = J := by
    apply Finset.filter_eq_self.mpr
    intro i _
    rw [eq i]
    exact Finset.mem_singleton_self _
  change Nat.card (⊤ : AddSubgroup G) * cappedCount J (fun i => (A i).image π) k = _
  congr 1
  unfold cappedCount
  rw [hs,Finset.sum_singleton,hc,show J.card = m by simp [J],min_eq_left km]

theorem generalized_aperiodic : AperiodicSumBound := by
  intro G _ m k A kp km ne aper
  let K : AddSubgroup G := ⊤
  let J : Finset (Fin m) := Finset.univ
  let p : (G ⧸ K) →₀ ℕ := Finsupp.single 0 k
  let S := patternedSums (QuotientAddGroup.mk' K) J A p
  have eq : S = selectedSums k A := top_selectedSums k A
  have pn : patternWeight p = k := Finsupp.sum_single_index rfl
  have nonempty : S.Nonempty := eq.symm ▸ selectedSums_nonempty km ne
  have hs : periodGroup S = ⊥ := by rw [eq]; exact periodGroup_unique aper
  have h := generalized_induction S.ncard (∑ i ∈ J, (A i).card) _ J.card G K (Or.inr rfl)
    (Fin m) J A p nonempty rfl rfl rfl rfl
  change weightedMass (periodGroup S) J A (patternWeight p)+Nat.card (periodGroup S)+
    Nat.card K*patternWeight p ≤ S.ncard+Nat.card (periodGroup S)*patternWeight p+
      weightedMass K J A (patternWeight p) at h
  rw [pn,hs,weightedMass_bot,bottom_card,Nat.one_mul,top_mass km (by omega) A ne] at h
  change cappedCount J A k+1+Nat.card K*k ≤ S.ncard+k+Nat.card K*k at h
  change cappedCount J A k+1-k ≤ (selectedSums k A).ncard
  rw [← eq]
  omega

end ParallelBases
