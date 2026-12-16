import PairContradiction

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem close_paired_slices {K H : AddSubgroup G} [Finite H] {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty)
    {S C₀ C : Set G} (fS : S.Finite)
    (good : patternCandidate K J (compress A i j) I.card S C₀ C)
    (min : ∀ C', patternCandidate K J (compress A i j) I.card S C₀ C' → ¬ periodGroup C' < H)
    (per : periodGroup C = H)
    {s : G} (missing : ∃ x ∈ addCoset H s, x ∉ S) (disj : Disjoint C (addCoset H s))
    (sums_sub : patternedSums (QuotientAddGroup.mk' H) J A
      (weightPattern (QuotientAddGroup.mk' H) I f) ⊆ S ∩ addCoset H s)
    (ind : ∀ (A' : ι → Finset G) (q : (G ⧸ H) →₀ ℕ),
      (patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A' q).Nonempty →
      (patternedSums (QuotientAddGroup.mk' H) ((J.erase i).erase j) A' q).ncard < S.ncard →
      patternBound H ((J.erase i).erase j) A' q) : False := by
  let π := QuotientAddGroup.mk' H
  let q := weightPattern π ((I.erase i).erase j) f
  let U := patternedSums π ((J.erase i).erase j) A q
  let X : Set G := ↑(A i)
  let Y : Set G := ↑(A j)
  let a := f i
  let b := f j
  let X₁ := X ∩ addCoset H a
  let X₂ := X ∩ addCoset H b
  let Y₁ := Y ∩ addCoset H b
  let Y₂ := Y ∩ addCoset H a
  let B₁ := X₁+Y₁
  let B₂ := X₂+Y₂
  let B := B₁∪B₂
  obtain ⟨tm,tpat,tw⟩ := quot_pattern_erase_transfer (H := H) ne sub hf hi hj
  have un : U.Nonempty := ⟨_,tm⟩
  have wk : patternWeight q+2 = I.card := tw.trans (patternWeight_card _ _ _)
  have fX : X.Finite := Finset.finite_toSet _
  have fY : Y.Finite := Finset.finite_toSet _
  have xa : X₁.Nonempty := ⟨a,hf i hi,self_mem_addCoset H a⟩
  have yb : Y₁.Nonempty := ⟨b,hf j hj,self_mem_addCoset H b⟩
  have b1n : B₁.Nonempty := add_nonempty xa yb
  have b1f : B₁.Finite := (fX.subset Set.inter_subset_left).add (fY.subset Set.inter_subset_left)
  have b2f : B₂.Finite := (fX.subset Set.inter_subset_left).add (fY.subset Set.inter_subset_left)
  have b1u : B₁+U ⊆ S ∩ addCoset H s := by
    apply Set.Subset.trans _ sums_sub
    change B₁+U ⊆ patternedSums (⇑π) J A _
    rw [tpat]
    exact pattern_pair_sums (sub hi) (sub hj) ne q
  have b2u : B₂+U ⊆ S ∩ addCoset H s := by
    apply Set.Subset.trans _ sums_sub
    change B₂+U ⊆ patternedSums (⇑π) J A _
    rw [tpat,add_comm (Finsupp.single (π a) 1) _]
    exact pattern_pair_sums (sub hi) (sub hj) ne q
  have cap {D : Set G} (df : D.Finite) (dn : D.Nonempty) {L : AddSubgroup G} [Finite L]
      (le : L ≤ H) (ds : saturated L (D+U) ⊆ S ∩ addCoset H s)
      (e : periodGroup (saturated L (D+U)) = L) :
      (saturated L D).ncard+(sliceHoles H L (X∪Y) a ∪ sliceHoles H L (X∪Y) b).ncard+
        Nat.card L < Nat.card H := by
    have c := slice_cap hi hj ne sub hf none fS good min per missing disj df dn wk un le
      ⟨ds.trans Set.inter_subset_left,ds.trans Set.inter_subset_right,e⟩ (fun hn lt => ind _ q hn lt)
    simpa only [Finset.coe_union] using c
  let L₁ := periodGroup (B₁+U)
  have le₁ : L₁ ≤ H := period_inside_coset (add_nonempty b1n un) (b1u.trans Set.inter_subset_right)
  let _ : Finite L₁ := period_finite ((b1f.add (patternedSums_finite _ _ _ _))) (add_nonempty b1n un)
  have e₁ : saturated L₁ (B₁+U) = B₁+U := quotient_period_eq (isPeriodGroup _)
  have k₁ := cap b1f b1n le₁ (e₁.symm ▸ b1u) (congrArg periodGroup e₁)
  have kl₁ := saturated_pair_kneser (L := L₁) (M := L₁)
    (fX.subset (Set.inter_subset_left (s := X) (t := addCoset H a)))
    (fY.subset (Set.inter_subset_left (s := Y) (t := addCoset H b))) xa yb (by
      have h := period_saturate_pair (L := L₁) X₁ Y₁ U
      change _ ≤ periodGroup (saturated L₁ (B₁+U)) at h
      rwa [e₁] at h)
  have under : (saturated L₁ X₁).ncard+(saturated L₁ Y₁).ncard+
      (sliceHoles H L₁ (X∪Y) a ∪ sliceHoles H L₁ (X∪Y) b).ncard < Nat.card H := by
    change (saturated L₁ X₁).ncard+(saturated L₁ Y₁).ncard ≤ (saturated L₁ B₁).ncard+Nat.card L₁ at kl₁
    omega
  obtain ⟨xb,ya,distinct⟩ := slice_cross_present le₁ under
  have b2n : B₂.Nonempty := add_nonempty xb ya
  have bf : B.Finite := b1f.union b2f
  have bn : B.Nonempty := b1n.mono Set.subset_union_left
  have bu : B+U ⊆ S ∩ addCoset H s := by
    intro x hx
    obtain ⟨b,hb,u,hu,rfl⟩ := Set.mem_add.mp hx
    exact hb.elim (fun h => b1u (Set.add_mem_add h hu)) (fun h => b2u (Set.add_mem_add h hu))
  let L := periodGroup (B+U)
  let M₁ := periodGroup (saturated L (B₁+U))
  let M₂ := periodGroup (saturated L (B₂+U))
  have lH : L ≤ H := period_inside_coset (add_nonempty bn un) (bu.trans Set.inter_subset_right)
  let _ : Finite L := period_finite (bf.add (patternedSums_finite _ _ _ _)) (add_nonempty bn un)
  obtain ⟨ds₁,lm₁,m₁h,de₁⟩ := sliced_sum_periods Set.subset_union_left b1n un (bu.trans Set.inter_subset_right)
  obtain ⟨ds₂,lm₂,m₂h,de₂⟩ := sliced_sum_periods Set.subset_union_right b2n un (bu.trans Set.inter_subset_right)
  have ds₁' : saturated L (B₁+U) ⊆ B+U := ds₁
  have ds₂' : saturated L (B₂+U) ⊆ B+U := ds₂
  have de₁' : saturated L (B₁+U) = saturated M₁ (B₁+U) := de₁
  have de₂' : saturated L (B₂+U) = saturated M₂ (B₂+U) := de₂
  let _ : Finite M₁ := period_finite (fS.subset (ds₁'.trans (bu.trans Set.inter_subset_left)))
    ((add_nonempty b1n un).mono (subset_saturated L _))
  let _ : Finite M₂ := period_finite (fS.subset (ds₂'.trans (bu.trans Set.inter_subset_left)))
    ((add_nonempty b2n un).mono (subset_saturated L _))
  have ke : saturated L (B+U) = B+U := quotient_period_eq (isPeriodGroup _)
  have c₀ := cap bf bn lH (ke.symm ▸ bu) (congrArg periodGroup ke)
  have c₁ := cap b1f b1n m₁h (de₁' ▸ ds₁'.trans bu) (congrArg periodGroup de₁'.symm)
  have c₂ := cap b2f b2n m₂h (de₂' ▸ ds₂'.trans bu) (congrArg periodGroup de₂'.symm)
  exact paired_caps_false lH lm₁ lm₂ m₁h m₂h fX fY distinct xa yb xb ya rfl rfl c₁ c₂ c₀

end ParallelBases
