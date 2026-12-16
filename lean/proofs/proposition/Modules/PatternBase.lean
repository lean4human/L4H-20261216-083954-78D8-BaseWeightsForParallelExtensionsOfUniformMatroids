import MassUncapped

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators Pointwise

variable {ι G Q : Type} [AddCommGroup G]

theorem zero_patterned (label : G → Q) (J : Finset ι) (A : ι → Finset G)
    (p : Q →₀ ℕ) (zero : patternWeight p = 0) :
    patternedSums label J A p = {0} := by
  have pz : p = 0 := by
    ext x
    by_contra hx
    have mem := Finsupp.mem_support_iff.mpr hx
    have h := Finset.single_le_sum (f := fun q => p q) (fun _ _ => Nat.zero_le _) mem
    exact hx (Nat.eq_zero_of_le_zero (le_trans h (show p.sum (fun _ k => k) ≤ 0 from zero.le)))
  ext x
  constructor
  · rintro ⟨I,_,f,_,hp,hs⟩
    have e : I.card = 0 := by rw [← patternWeight_card label I f,hp,zero]
    rw [Finset.card_eq_zero.mp e,Finset.sum_empty] at hs
    exact hs.symm
  · intro h
    have eq : x = 0 := h
    exact ⟨∅,Finset.empty_subset _,fun _ => 0,by simp,by simp [weightPattern,pz],
      Finset.sum_empty.trans eq.symm⟩

theorem period_singleton_zero : periodGroup ({0} : Set G) = ⊥ := by
  ext x
  constructor
  · intro h
    have h0 := (isPeriodGroup ({0} : Set G) x).mp h 0
    have hm := h0.mpr (Set.mem_singleton 0)
    change x = 0
    simpa only [add_zero,Set.mem_singleton_iff] using hm
  · intro h
    have h0 : x = 0 := h
    subst x
    exact AddSubgroup.zero_mem _

theorem patternBound_zero (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (zero : patternWeight p = 0) :
    patternBound K J A p := by
  unfold patternBound
  dsimp only
  rw [zero,zero_patterned _ _ _ _ zero,period_singleton_zero]
  simp [weightedMass,cappedCount_zero]

theorem patternBound_full_fixed (K : AddSubgroup G) (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (weight : patternWeight p = J.card) (jn : J.Nonempty)
    (fixed : ∀ i ∈ J, ∀ a ∈ A i, ∀ b ∈ A i,
      (QuotientAddGroup.mk' K) a = (QuotientAddGroup.mk' K) b)
    (hn : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty) :
    patternBound K J A p := by
  let H := periodGroup (fullSums J A)
  have eq := fullSums_eq_pattern J A p weight fixed hn
  have full : (fullSums J A).Nonempty := eq ▸ hn
  let _ : Finite H := period_finite (fullSums_finite J A) full
  have ne : ∀ i ∈ J, (A i).Nonempty := by
    obtain ⟨x,f,hf,_⟩ := full
    exact fun i hi => ⟨f i,hf i hi⟩
  have bound := relative_manySets J A jn ne (H := H) rfl
  have mass : weightedMass K J A J.card = Nat.card K * J.card := by
    unfold weightedMass
    rw [cappedCount_at_card]
    congr 1
    rw [show J.card = ∑ _i ∈ J, (1:ℕ) from Finset.card_eq_sum_ones J]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨a,ha⟩ := ne i hi
    apply Finset.card_eq_one.mpr
    refine ⟨(QuotientAddGroup.mk' K) a,?_⟩
    ext q
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_singleton.mpr (fixed i hi b hb a ha)
    · intro h
      rw [Finset.mem_singleton.mp h]
      exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  unfold patternBound
  dsimp only
  rw [eq,weight,mass]
  exact Nat.add_le_add_right bound _

end ParallelBases
