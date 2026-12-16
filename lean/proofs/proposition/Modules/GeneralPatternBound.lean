import PatternInduction

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

theorem generalized_induction (N T D m : ℕ) : InductionBound N T D m := by
  induction N using Nat.strong_induction_on generalizing T D m with
  | h N recN =>
    induction T using Nat.strong_induction_on generalizing D m with
    | h T recT =>
      induction D using Nat.strong_induction_on generalizing m with
      | h D recD =>
        induction m using Nat.strong_induction_on with
        | h m recM =>
          intro G _ K valid ι J A p hn sumN sumT sumD num
          let S := patternedSums (QuotientAddGroup.mk' K) J A p
          let H := periodGroup S
          have small {Q : Type} [AddCommGroup Q] (L : AddSubgroup Q) (v : Finite L ∨ L = ⊤)
              {ι' : Type} (J' : Finset ι') (B : ι' → Finset Q) (q : (Q ⧸ L) →₀ ℕ)
              (h : (patternedSums (QuotientAddGroup.mk' L) J' B q).Nonempty)
              (lt : (patternedSums (QuotientAddGroup.mk' L) J' B q).ncard < S.ncard) :
              patternBound L J' B q := by
            have eq : S.ncard = N := sumN
            rw [eq] at lt
            exact recN _ lt _ _ _ Q L v ι' J' B q h rfl rfl rfl rfl
          by_cases zero : patternWeight p = 0
          · exact patternBound_zero K J A p zero
          by_cases aper : H = ⊥
          swap
          · exact patterned_quotient_bound J A p hn
              (fun B q h lt => small _ (finite_or_top_map valid) J B q h lt) aper
          have nle : patternWeight p ≤ J.card := by
            obtain ⟨s,I,sub,f,hf,eq,hs⟩ := hn
            rw [← eq,patternWeight_card]
            exact Finset.card_le_card sub
          by_cases full : patternWeight p = J.card
          · rcases valid with fK | top
            · let _ : Finite K := fK
              exact full_candidate_resolves J A p full hn aper (fun L hL q h lt =>
                small L (Or.inl hL) J A q h lt)
            · subst K
              have ne : J.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (full ▸ zero))
              exact patternBound_full_fixed _ J A p full ne (top_fixed J A) hn
          have less := nle.lt_of_ne full
          rcases compression_or_redundant less hn with ⟨i,hi,red⟩ | ⟨i,hi,j,hj,ne,ni,nj,next⟩
          · have hs := delete_redundant_sums (label := ⇑(QuotientAddGroup.mk' K)) less red
            have next := hs.symm ▸ hn
            let J' := J.erase i
            let T' := ∑ i ∈ J', (A i).card
            have nt := Finset.sum_erase_add J (fun i => (A i).card) hi
            have nc := Finset.card_erase_add_one hi
            change T'+(A i).card = _ at nt
            change J'.card+1 = J.card at nc
            apply bound_erase hi less red
            by_cases ni : (A i).card = 0
            · have tc : T' = T := by omega
              have ds := Finset.sum_erase_add J (fun i => (A i).card^2) hi
              rw [ni,Nat.zero_pow (by decide : 0 < (2:ℕ)),add_zero] at ds
              have measure : T^2-(∑ i ∈ J', (A i).card^2) = D := by
                change (∑ i ∈ J', (A i).card^2) = _ at ds
                rw [ds]
                exact sumD
              exact recM J'.card (by omega) G K valid ι J' A p next
                ((congrArg Set.ncard hs).trans sumN) tc measure rfl
            · have tc : T' < T := by omega
              exact recT T' tc _ _ G K valid ι J' A p next ((congrArg Set.ncard hs).trans sumN) rfl rfl rfl
          · let B := compress A i j
            let S' := patternedSums (QuotientAddGroup.mk' K) J B p
            have csub : S' ⊆ S := compress_sums_subset hi hj ne p
            have cn : S'.ncard ≤ S.ncard := Set.ncard_le_ncard csub (patternedSums_finite _ _ _ _)
            apply resolve_compression hi hj ne aper next
            · by_cases lt : S'.ncard < S.ncard
              · exact small K valid J B p next lt
              have hN : S'.ncard = N := (le_antisymm cn (Nat.le_of_not_gt lt)).trans sumN
              have sizes := compress_totals A hi hj ne ni nj
              have hT : ∑ i ∈ J, (B i).card = T := sizes.1.trans sumT
              let d' := T^2-(∑ i ∈ J, (B i).card^2)
              have d : d' < D := by
                have cap := square_bound J B
                rw [hT] at cap
                dsimp only [d']
                have lt' := sizes.2
                change (∑ i ∈ J, (A i).card^2) < ∑ i ∈ J, (B i).card^2 at lt'
                omega
              exact recD d' d m G K valid ι J B p next hN hT rfl num
            · exact fun L hL B' q h lt => small L (Or.inl hL) _ B' q h lt

end ParallelBases
