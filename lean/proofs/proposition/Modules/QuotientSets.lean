import ParallelSums

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G]

theorem quotient_period_eq {S : Set G} {H : AddSubgroup G} (period : periods369 S H) :
    (QuotientAddGroup.mk' H) ⁻¹' ((QuotientAddGroup.mk' H) '' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    have hmem : y-x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp eq
    have hn : x-y ∈ H := by
      simpa only [neg_sub] using H.neg_mem hmem
    have hx := ((period (x-y)).mp hn y).mpr hy
    simpa only [sub_add_cancel] using hx
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem quotient_aperiodic {S : Set G} {H : AddSubgroup G} (period : periods369 S H) :
    periods369 ((QuotientAddGroup.mk' H) '' S)
      (⊥ : AddSubgroup (G ⧸ H)) := by
  let π := QuotientAddGroup.mk' H
  have sat : π ⁻¹' (π '' S) = S := quotient_period_eq period
  intro q
  constructor
  · intro q0
    have : q = 0 := q0
    simp [this]
  · intro h
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H q
    have hH : x ∈ H := by
      apply (period x).mpr
      intro y
      have translated : π (x+y) ∈ π '' S ↔ π y ∈ π '' S := by
        rw [map_add]
        exact h (π y)
      have memZ (z : G) : π z ∈ π '' S ↔ z ∈ S := by
        change z ∈ π ⁻¹' (π '' S) ↔ z ∈ S
        rw [sat]
      exact (memZ _).symm.trans (translated.trans (memZ _))
    exact QuotientAddGroup.eq_zero_iff x |>.mpr hH

theorem saturated_quotient_ncard {S : Set G} {H : AddSubgroup G}
    (period : ∀ h ∈ H, ∀ x, x ∈ S → h+x ∈ S) :
    S.ncard = Nat.card H * (((QuotientAddGroup.mk' H) '' S).ncard) := by
  classical
  let π := QuotientAddGroup.mk' H
  let Q := π '' S
  have ex (q : Q) : ∃ a, a ∈ S ∧ π a = q.val := q.property
  choose s hs sp using ex
  let f (p : H × Q) : S := ⟨p.1.val+s p.2,period p.1.val p.1.property _ (hs p.2)⟩
  have pi_f (p : H × Q) : π (f p).val = p.2.val := by
    change π (p.1.val+s p.2) = p.2.val
    rw [map_add,sp]
    have hz : π p.1.val = 0 := (QuotientAddGroup.eq_zero_iff p.1.val).mpr p.1.property
    rw [hz,zero_add]
  have inj : Function.Injective f := by
    intro p q eq
    have he : π (f p).val = π (f q).val := congrArg (fun z : S => π z.val) eq
    rw [pi_f,pi_f] at he
    have qeq : p.2 = q.2 := Subtype.ext he
    apply Prod.ext
    · apply Subtype.ext
      have h : p.1.val+s p.2 = q.1.val+s q.2 := congrArg Subtype.val eq
      rw [qeq] at h
      exact add_right_cancel h
    · exact qeq
  have surj : Function.Surjective f := by
    intro x
    let q : Q := ⟨π x.val,⟨x.val,x.property,rfl⟩⟩
    have hx : x.val-s q ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (sp q).symm
    refine ⟨(⟨x.val-s q,hx⟩,q),Subtype.ext ?_⟩
    change x.val-s q+s q = x.val
    exact sub_add_cancel _ _
  change Nat.card S = Nat.card H * Nat.card Q
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm

theorem quotient_ncard {S : Set G} {H : AddSubgroup G} (period : periods369 S H) :
    S.ncard = Nat.card H * (((QuotientAddGroup.mk' H) '' S).ncard) :=
  saturated_quotient_ncard (fun h hh x hx => ((period h).mp hh x).mpr hx)

theorem selectedSums_map {m k : ℕ} {Q : Type} [AddCommGroup Q]
    (A : Fin m → Finset G) (f : G →+ Q) :
    selectedSums k (fun j => (A j).image f) = f '' selectedSums k A := by
  ext q
  constructor
  · rintro ⟨I,hI,v,hv,sum⟩
    have ex (i : Fin m) : ∃ g, i ∈ I → g ∈ A i ∧ f g = v i := by
      by_cases h : i ∈ I
      · obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp (hv i h)
        exact ⟨g,fun _ => ⟨hg,eq⟩⟩
      · exact ⟨0,fun hi => (h hi).elim⟩
    choose g hg using ex
    refine ⟨∑ i ∈ I, g i,⟨I,hI,g,fun i hi => (hg i hi).1,rfl⟩,?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i hi => (hg i hi).2)).trans sum
  · rintro ⟨a,⟨I,hI,v,hv,sum⟩,eq⟩
    refine ⟨I,hI,f ∘ v,fun j hj => Finset.mem_image.mpr ⟨v j,hv j hj,rfl⟩,?_⟩
    change ∑ j ∈ I, f (v j) = q
    rw [← map_sum,sum,eq]

end ParallelBases
