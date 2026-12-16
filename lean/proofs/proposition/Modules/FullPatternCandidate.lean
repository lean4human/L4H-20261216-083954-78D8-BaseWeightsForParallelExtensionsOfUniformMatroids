import PatternFullCut

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem full_cut_candidate {K : AddSubgroup G} [Finite K] (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (weight : patternWeight p = J.card)
    (hn : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty) :
    ∃ C, patternCandidate K J A (patternWeight p)
      (patternedSums (QuotientAddGroup.mk' K) J A p) ∅ C := by
  obtain ⟨s,I,sub,f,hf,pat,sum⟩ := hn
  have all := witness_uses_all sub pat weight
  subst I
  let B := restrictFamily A K f
  let C := fullSums J B
  let H := periodGroup C
  have ne (i : ι) (hi : i ∈ J) : (B i).Nonempty :=
    ⟨f i,Finset.mem_filter.mpr ⟨hf i hi,self_mem_addCoset K (f i)⟩⟩
  have cn : C.Nonempty := fullSums_nonempty J B ne
  have sub0 : C ⊆ patternedSums (QuotientAddGroup.mk' K) J A p := by
    change fullSums J (restrictFamily A K f) ⊆ _
    rw [← restrictFamily_full J A f hf,pat]
    exact pattern_subsums _ _ _ (fun i _ => Finset.filter_subset _ _)
  have period_le : H ≤ K := by
    have ha : s ∈ patternedSums (QuotientAddGroup.mk' K) J A p :=
      ⟨J,Finset.Subset.rfl,f,hf,pat,sum⟩
    exact period_inside_coset cn (sub0.trans (patternedSums_sameCoset p ha))
  let _ : Finite H := period_finite (fullSums_finite J B) cn
  refine ⟨C,cn,Set.empty_subset _,sub0,?_⟩
  by_cases jn : J.Nonempty
  · have h₁ := relative_manySets J B jn ne (H := H) rfl
    have h₂ := mass_restrict_loss period_le J A f
    have h₃ := restrictFamily_mass_at_top K J A f hf
    change weightedMass H J B J.card+Nat.card H ≤ C.ncard+Nat.card H*J.card at h₁
    change weightedMass H J A J.card+weightedMass K J B J.card ≤
      weightedMass K J A J.card+weightedMass H J B J.card at h₂
    change weightedMass K J B J.card = Nat.card K*J.card at h₃
    change weightedMass H J A (patternWeight p)+Nat.card H+Nat.card K*patternWeight p ≤
      C.ncard+Nat.card H*patternWeight p+weightedMass K J A (patternWeight p)
    rw [weight]
    omega
  · have eq := Finset.not_nonempty_iff_eq_empty.mp jn
    have cz : C = {0} := by
      change fullSums J B = {0}
      rw [eq,fullSums_empty]
    have hz : H = ⊥ := period_singleton_zero (G := G) ▸ (by rw [show H = periodGroup C from rfl,cz])
    change weightedMass H J A (patternWeight p)+Nat.card H+Nat.card K*patternWeight p ≤
      C.ncard+Nat.card H*patternWeight p+weightedMass K J A (patternWeight p)
    rw [weight,eq,Finset.card_empty,hz,cz,Set.ncard_singleton,bottom_card]
    simp [weightedMass,cappedCount_zero]

end ParallelBases
