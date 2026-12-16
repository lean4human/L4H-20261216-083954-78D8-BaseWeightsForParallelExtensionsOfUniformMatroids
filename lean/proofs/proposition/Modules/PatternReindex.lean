import PatternCompression

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G Q : Type} [AddCommGroup G]

theorem patternedSums_reindex_mem {label : G → Q} {J I : Finset ι} {A : ι → Finset G}
    (f : ι → G) (e : Equiv.Perm ι) (sub : ∀ i ∈ I, e i ∈ J) (mem : ∀ i ∈ I, f i ∈ A (e i)) :
    (∑ i ∈ I, f i) ∈ patternedSums label J A (weightPattern label I f) := by
  refine ⟨I.map e.toEmbedding,?_,f ∘ e.symm,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact sub j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa only [Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using mem j hj
  · simp only [weightPattern,Finset.sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  · simp only [Finset.sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]

theorem compress_sums_subset {label : G → Q} {J : Finset ι} {A : ι → Finset G}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (p : Q →₀ ℕ) :
    patternedSums label J (compress A i j) p ⊆ patternedSums label J A p := by
  rintro s ⟨I,sub,f,hf,rfl,rfl⟩
  have hleft (ih : i ∈ I) : f i ∈ A i ∧ f i ∈ A j := by
    have h := hf i ih
    rw [compress_first A ne] at h
    exact Finset.mem_inter.mp h
  have hright (jh : j ∈ I) : f j ∈ A i ∨ f j ∈ A j := by
    have h := hf j jh
    rw [compress_second A] at h
    exact Finset.mem_union.mp h
  have rest (t : ι) (ht : t ∈ I) (ti : t ≠ i) (tj : t ≠ j) : f t ∈ A t := by
    have hm := hf t ht
    rwa [compress_other A ti tj] at hm
  by_cases stay : j ∈ I → f j ∈ A j
  · refine ⟨I,sub,f,?_,rfl,rfl⟩
    intro t ht
    by_cases te : t = i
    · subst t
      exact (hleft ht).1
    by_cases te' : t = j
    · subst t
      exact stay ht
    · exact rest t ht te te'
  · push Not at stay
    obtain ⟨jI,not_mem⟩ := stay
    have jm := (hright jI).resolve_right not_mem
    refine patternedSums_reindex_mem f (Equiv.swap i j) ?_ ?_
    · intro t ht
      by_cases te : t = i
      · subst t
        simpa only [Equiv.swap_apply_left] using hj
      by_cases te' : t = j
      · subst t
        simpa only [Equiv.swap_apply_right] using hi
      · simpa only [Equiv.swap_apply_of_ne_of_ne te te'] using sub ht
    · intro t ht
      by_cases te : t = i
      · subst t
        simpa only [Equiv.swap_apply_left] using (hleft ht).2
      by_cases te' : t = j
      · subst t
        simpa only [Equiv.swap_apply_right] using jm
      · simpa only [Equiv.swap_apply_of_ne_of_ne te te'] using rest t ht te te'

end ParallelBases
