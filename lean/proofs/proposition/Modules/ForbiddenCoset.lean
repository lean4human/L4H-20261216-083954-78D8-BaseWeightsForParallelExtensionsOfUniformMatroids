import PatternTail

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem impossible_intersection {H : AddSubgroup G} {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (ji : i ≠ j) (hi : i ∈ I) (hj : j ∈ I)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty) :
    ∀ a ∈ (A i ∩ A j), (QuotientAddGroup.mk' H) a ≠ (QuotientAddGroup.mk' H) (f i) ∧
      (QuotientAddGroup.mk' H) a ≠ (QuotientAddGroup.mk' H) (f j) := by
  let π := QuotientAddGroup.mk' H
  intro a ha
  have p := Finset.mem_inter.mp ha
  have aux (u v : G) (hu : u ∈ A i ∩ A j) (hv : v ∈ A i ∪ A j)
      (sum : Finsupp.single (π u) 1+Finsupp.single (π v) 1 =
        Finsupp.single (π (f i)) 1+Finsupp.single (π (f j)) 1) : False := by
    apply none
    let I' := (I.erase i).erase j
    let J' := (J.erase i).erase j
    obtain ⟨hm,e,_⟩ := quot_pattern_erase_transfer (H := H) ji sub hf hi hj
    have r : patternedSums (⇑π) J' A (weightPattern (⇑π) I' f) =
        patternedSums (⇑π) J' (compress A i j) (weightPattern (⇑π) I' f) := by
      apply pattern_set_consistency
      intro l hl
      symm
      exact compress_other A (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
    have hm' : (∑ t ∈ I', f t) ∈
        patternedSums (⇑π) J' (compress A i j) (weightPattern (⇑π) I' f) := by
      rw [← r]
      exact hm
    have first : u ∈ compress A i j i := by rwa [compress_first A ji]
    have last : v ∈ compress A i j j := by rwa [compress_second A]
    have jj : j ∈ J.erase i := Finset.mem_erase.mpr ⟨ji.symm, sub hj⟩
    have includeH := index_insert_pattern (⇑π) (sub hi) first
      (index_insert_pattern (⇑π) jj last hm')
    rw [← add_assoc,sum,← e] at includeH
    exact ⟨_,includeH⟩
  constructor
  · intro eq
    exact aux a (f j) ha (Finset.mem_union.mpr (Or.inr (hf j hj)))
      (by change π a = π (f i) at eq; rw [eq])
  · intro eq
    exact aux a (f i) ha (Finset.mem_union.mpr (Or.inl (hf i hi)))
      (by change π a = π (f j) at eq; rw [eq,add_comm])

theorem tail_hits_contained {H : AddSubgroup G} {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (ne : i ≠ j) (hi : i ∈ I) (hj : j ∈ I)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty) :
    ∀ l ∈ (J.erase i).erase j, ∀ a ∈ A l, l ∉ I →
      (QuotientAddGroup.mk' H) a ≠ (QuotientAddGroup.mk' H) (f i) ∧
      (QuotientAddGroup.mk' H) a ≠ (QuotientAddGroup.mk' H) (f j) := by
  let π := QuotientAddGroup.mk' H
  intro l hl a ha li
  let I' := (I.erase i).erase j
  let J' := (J.erase i).erase j
  let q := weightPattern (⇑π) I' f
  obtain ⟨hm,e,_⟩ := quot_pattern_erase_transfer (H := H) ne sub hf hi hj
  have change_tail : (∑ t ∈ I', f t) ∈ patternedSums (⇑π)
      (J'.erase l) (compress A i j) q := by
    refine ⟨I',?_,f,?_,rfl,rfl⟩
    · intro t ht
      obtain ⟨tj,h1⟩ := Finset.mem_erase.mp ht
      obtain ⟨ti,h2⟩ := Finset.mem_erase.mp h1
      exact Finset.mem_erase.mpr ⟨fun eq => li (eq ▸ h2),Finset.mem_erase.mpr
        ⟨tj,Finset.mem_erase.mpr ⟨ti,sub h2⟩⟩⟩
    · intro t ht
      rw [compress_other A (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)]
      exact hf t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
  have left : a ∈ compress A i j l := by
    rw [compress_other A (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)]
    exact ha
  have hn : J' ⊆ J.erase j := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ht,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)⟩
  have aux (v : G) (hv : v ∈ A i ∪ A j)
      (same : Finsupp.single (π v) 1+Finsupp.single (π a) 1 =
        Finsupp.single (π (f i)) 1+Finsupp.single (π (f j)) 1) : False := by
    apply none
    have h₁ := index_insert_pattern (⇑π) hl left change_tail
    have h₂ := patternedSums_erase_subset (⇑π) (compress A i j) hn _ h₁
    have hv' : v ∈ compress A i j j := by rwa [compress_second A]
    have h₃ := index_insert_pattern (⇑π) (sub hj) hv' h₂
    have ep : weightPattern (⇑π) I f = Finsupp.single (π (f i)) 1+Finsupp.single (π (f j)) 1+q := e
    rw [← add_assoc,same,← ep] at h₃
    exact ⟨_,h₃⟩
  constructor
  · intro eq
    exact aux (f j) (Finset.mem_union.mpr (Or.inr (hf j hj)))
      (by change π a = π (f i) at eq; rw [eq,add_comm])
  · intro eq
    exact aux (f i) (Finset.mem_union.mpr (Or.inl (hf i hi)))
      (by change π a = π (f j) at eq; rw [eq])

end ParallelBases
