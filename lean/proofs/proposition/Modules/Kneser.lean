import KneserAperiodic

namespace ParallelBases

open Set
open scoped Pointwise Classical

theorem kneser_at (N : ℕ) : KneserAt N := by
  induction N using Nat.strong_induction_on with
  | h N prev =>
    intro G _ A B fA fB ha hb measure
    let H := periodGroup (A+B)
    change (saturated H A).ncard+(saturated H B).ncard ≤ (A+B).ncard+Nat.card H
    by_cases zero : H = ⊥
    · rw [zero,saturated_bot,saturated_bot,bottom_card]
      by_cases small : A.ncard ≤ 1
      · exact singleton_card_bound A B fA ha small
      obtain ⟨t,common,proper⟩ := exists_shift fA (Nat.lt_of_not_ge small) fB zero
      let B' := (t+·) '' B
      have cardB' : B'.ncard = B.ncard := translate_set_card t B
      have shift : A+B' = (t+·) '' (A+B) := translate_set_add t A B
      have sc : (A+B').ncard = (A+B).ncard := by rw [shift,translate_set_card]
      have aper : periodGroup (A+B') = ⊥ := by rw [shift,period_translate]; exact zero
      have previous (n : ℕ) (hn : n < (A+B').ncard + A.ncard) : KneserAt n :=
        prev n (by rwa [sc,measure] at hn)
      have bound := normalized_aperiodic fA (fB.image _) aper common proper previous
      change A.ncard+B'.ncard ≤ (A+B').ncard+1 at bound
      rwa [sc,cardB'] at bound
    · let _ : Finite H := period_finite (fA.add fB) (by
        obtain ⟨a,am⟩ := ha
        obtain ⟨b,bm⟩ := hb
        exact ⟨a+b,Set.add_mem_add am bm⟩)
      let π := QuotientAddGroup.mk' H
      let X := π '' A
      let Y := π '' B
      have fX : X.Finite := fA.image _
      have fY : Y.Finite := fB.image _
      have hX : X.Nonempty := ha.image _
      have hY : Y.Nonempty := hb.image _
      have apos : 0 < (X+Y).ncard := by
        apply (Set.ncard_pos (fX.add fY)).mpr
        obtain ⟨a,am⟩ := hX
        obtain ⟨b,bm⟩ := hY
        exact ⟨a+b,Set.add_mem_add am bm⟩
      have qcard : (A+B).ncard = Nat.card H * (X+Y).ncard := quotient_sum_card A B
      have qaper : periodGroup (X+Y) = ⊥ := quotient_sum_aperiodic A B
      have hc := period_nontrivial_card zero
      have less : (X+Y).ncard < (A+B).ncard := by
        rw [qcard]
        simpa only [Nat.one_mul] using (Nat.mul_lt_mul_right apos).mpr hc
      have al : X.ncard ≤ A.ncard := Set.ncard_image_le fA
      have lm : (X+Y).ncard+X.ncard < N :=
        measure ▸ Nat.add_lt_add_of_lt_of_le less al
      have ih := prev _ lm (G ⧸ H) X Y fX fY hX hY rfl
      rw [qaper,saturated_bot,saturated_bot,bottom_card] at ih
      rw [saturation_card,saturation_card,qcard]
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left (Nat.card H) ih

theorem kneser {G : Type} [AddCommGroup G] {A B : Set G}
    (fA : A.Finite) (fB : B.Finite) (ha : A.Nonempty) (hb : B.Nonempty) :
    (saturated (periodGroup (A+B)) A).ncard+(saturated (periodGroup (A+B)) B).ncard ≤
      (A+B).ncard+Nat.card (periodGroup (A+B)) :=
  kneser_at _ G A B fA fB ha hb rfl

end ParallelBases
