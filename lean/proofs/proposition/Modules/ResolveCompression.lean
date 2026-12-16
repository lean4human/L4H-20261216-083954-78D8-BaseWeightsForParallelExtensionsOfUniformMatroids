import ClosePairedSlices

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem resolve_compression {K : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    (aper : periodGroup (patternedSums (QuotientAddGroup.mk' K) J A p) = ⊥)
    (nonempty : (patternedSums (QuotientAddGroup.mk' K) J (compress A i j) p).Nonempty)
    (smallerProof : patternBound K J (compress A i j) p)
    (smallerSize : ∀ (H : AddSubgroup G) [Finite H] (A' : ι → Finset G) (q : (G ⧸ H) →₀ ℕ),
      (patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A' q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A' q).ncard <
        (patternedSums (QuotientAddGroup.mk' K) J A p).ncard →
      patternBound H ((J.erase i).erase j) A' q) :
    patternBound K J A p := by
  let S := patternedSums (QuotientAddGroup.mk' K) J A p
  let B := compress A i j
  let C₀ := patternedSums (QuotientAddGroup.mk' K) J B p
  have fin : S.Finite := patternedSums_finite _ _ _ _
  have start : patternCandidate K J B (patternWeight p) S C₀ C₀ :=
    patternCandidate_initial (compress_sums_subset hi hj ne p) nonempty smallerProof
  obtain ⟨C,cv,min⟩ := choose_pattern_candidate fin ⟨C₀,start⟩
  let H := periodGroup C
  have bm := weightedMass_compressed K A hi hj ne (patternWeight p)
  have b0 : weightedMass (⊥ : AddSubgroup G) J B (patternWeight p) =
      weightedMass (⊥ : AddSubgroup G) J A (patternWeight p) := by
    exact (weightedMass_bot _ _ _).trans ((cappedCount_compress_exact A hi hj ne _).trans (weightedMass_bot _ _ _).symm)
  by_cases h0 : H = ⊥
  · exact patternCandidate_bot cv h0 aper b0 bm
  exfalso
  let _ : Finite H := period_finite (fin.subset cv.2.2.1) cv.1
  obtain ⟨s,hs,x,hx,xn⟩ := coset_no_period aper h0
  have kh : H ≤ K := period_inside_coset cv.1 (cv.2.2.1.trans (patternedSums_sameCoset p hs))
  obtain ⟨φ,fac⟩ := cast_quotient_factor kh
  obtain ⟨I,IJ,f,mem,pat,sum⟩ := hs
  let π := QuotientAddGroup.mk' H
  let q := weightPattern π I f
  have hs' : s ∈ patternedSums (⇑π) J A q := ⟨I,IJ,f,mem,rfl,sum⟩
  have inside : patternedSums (⇑π) J A q ⊆ addCoset H s := patternedSums_sameCoset q hs'
  have img : Finsupp.mapDomain φ q = p := by
    change Finsupp.mapDomain φ (weightPattern π I f) = p
    rw [weightPattern_map,show (φ ∘ π) = ⇑(QuotientAddGroup.mk' K) from funext fac]
    exact pat
  have disj : Disjoint C (addCoset H s) := by
    refine Set.disjoint_left.mpr (fun y hy hys => xn (cv.2.2.1 ?_))
    exact group_of_period le_rfl hy (by rwa [addCoset_equiv hys])
  have none : ¬ (patternedSums (⇑π) J B q).Nonempty :=
    same_pattern_forbidden hi hj ne inside C disj cv.2.1 φ fac img
  have both := forces_pair hj IJ mem none
  have wk : patternWeight p = I.card := by rw [← pat,patternWeight_card]
  have cI : patternCandidate K J B I.card S C₀ C := wk ▸ cv
  have mI (D : Set G) (h : patternCandidate K J B I.card S C₀ D) :
      ¬ periodGroup D < H := min D (wk.symm ▸ h)
  have hsub : patternedSums (⇑π) J A q ⊆ S ∩ addCoset H s := by
    intro z hz
    refine ⟨?_,inside hz⟩
    have hq := pattern_refinement φ (⇑π) J q hz
    rw [show (φ ∘ π) = ⇑(QuotientAddGroup.mk' K) from funext fac,img] at hq
    exact hq
  exact close_paired_slices both.1 both.2 ne IJ mem none fin cI mI rfl
    ⟨x,hx,xn⟩ disj hsub (fun A' q h small => smallerSize H A' q h small)

end ParallelBases
