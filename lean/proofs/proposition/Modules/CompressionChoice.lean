import DeleteRedundant

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G Q : Type} [AddCommGroup G]

theorem choose_removable {label : G → Q} {J : Finset ι} {A : ι → Finset G}
    {p : Q →₀ ℕ} (less : patternWeight p < J.card)
    (hn : (patternedSums label J A p).Nonempty) :
    ∃ i ∈ J, (patternedSums label (J.erase i) A p).Nonempty ∧
      ∀ j ∈ J, (patternedSums label (J.erase j) A p).Nonempty → (A i).card ≤ (A j).card := by
  let C := J.filter (fun i => (patternedSums label (J.erase i) A p).Nonempty)
  have ne : C.Nonempty := by
    obtain ⟨s,I,hs,f,hf,pat,sum⟩ := hn
    have ex : ∃ i ∈ J, i ∉ I := by
      by_contra! no
      have le := Finset.card_le_card no
      rw [← pat,patternWeight_card] at less
      omega
    obtain ⟨i,hi,ni⟩ := ex
    have ss : I ⊆ J.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun eq => ni (eq ▸ hj),hs hj⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,⟨s,I,ss,f,hf,pat,sum⟩⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C (fun j => (A j).card) ne
  obtain ⟨mi,hn⟩ := Finset.mem_filter.mp hi
  exact ⟨i,mi,hn,fun j hj h => hmin j (Finset.mem_filter.mpr ⟨hj,h⟩)⟩

theorem erase_replace {label : G → Q} {J : Finset ι} {A : ι → Finset G}
    {p : Q →₀ ℕ} {i j : ι} (hi : i ∈ J) (ne : i ≠ j) (asub : A j ⊆ A i) :
    patternedSums label (J.erase i) A p ⊆ patternedSums label (J.erase j) A p := by
  rintro _ ⟨I,sub,f,hf,rfl,rfl⟩
  refine patternedSums_reindex_mem f (Equiv.swap i j) ?_ ?_
  · intro t ht
    have ti : t ≠ i := Finset.ne_of_mem_erase (sub ht)
    by_cases tj : t = j
    · subst t
      rw [Equiv.swap_apply_right]
      exact Finset.mem_erase.mpr ⟨ne,hi⟩
    · rw [Equiv.swap_apply_of_ne_of_ne ti tj]
      exact Finset.mem_erase.mpr ⟨tj,Finset.mem_of_mem_erase (sub ht)⟩
  · intro t ht
    have ti : t ≠ i := Finset.ne_of_mem_erase (sub ht)
    by_cases tj : t = j
    · subst t
      rw [Equiv.swap_apply_right]
      exact asub (hf j ht)
    · rw [Equiv.swap_apply_of_ne_of_ne ti tj]
      exact hf t ht

theorem compression_or_redundant {label : G → Q} {J : Finset ι} {A : ι → Finset G}
    {p : Q →₀ ℕ} (less : patternWeight p < J.card) (hn : (patternedSums label J A p).Nonempty) :
    (∃ i ∈ J, ∀ j ∈ J, A i ⊆ A j) ∨
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ¬ A i ⊆ A j ∧ ¬ A j ⊆ A i ∧
      (patternedSums label J (compress A i j) p).Nonempty := by
  obtain ⟨i,hi,feas,min⟩ := choose_removable less hn
  by_cases red : ∀ j ∈ J, A i ⊆ A j
  · exact Or.inl ⟨i,hi,red⟩
  push Not at red
  obtain ⟨j,hj,ni⟩ := red
  have ne : i ≠ j := fun e => ni (by rw [e])
  have nj : ¬ A j ⊆ A i := by
    intro asub
    have feas2 := feas.mono (erase_replace hi ne asub)
    have lt : (A j).card < (A i).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨asub,fun eq => ni eq.symm.le⟩)
    exact (min j hj feas2).not_gt lt
  exact Or.inr ⟨i,hi,j,hj,ne,ni,nj,feas.mono (omit_first_compress label J _ (j := j))⟩

end ParallelBases
