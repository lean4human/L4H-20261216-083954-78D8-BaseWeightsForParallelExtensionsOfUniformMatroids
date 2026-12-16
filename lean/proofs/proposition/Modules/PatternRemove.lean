import CompressionExact

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators Pointwise

variable {ι G Q : Type} [AddCommGroup G]

theorem index_insert_pattern (label : G → Q) {A : ι → Finset G} {J : Finset ι}
    {p : Q →₀ ℕ} {i : ι} (hi : i ∈ J) {a s : G}
    (ha : a ∈ A i) (hs : s ∈ patternedSums label (J.erase i) A p) :
    a+s ∈ patternedSums label J A (Finsupp.single (label a) 1+p) := by
  obtain ⟨I,sub,f,hf,hp,h⟩ := hs
  have ni : i ∉ I := fun h => Finset.notMem_erase i J (sub h)
  let g := Function.update f i a
  have upd (j : ι) (hj : j ∈ I) : g j = f j :=
    Function.update_of_ne (show j ≠ i from fun eq => ni (eq ▸ hj)) ..
  refine ⟨insert i I,Finset.insert_subset hi (sub.trans (Finset.erase_subset _ _)),g,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [g,Function.update_self] using ha
    · rw [upd j hj]
      exact hf j hj
  · change (∑ j ∈ insert i I, Finsupp.single (label (g j)) 1) = _
    rw [Finset.sum_insert ni]
    have e : (∑ j ∈ I, Finsupp.single (label (g j)) 1) = p := by
      calc
        _ = weightPattern label I f := Finset.sum_congr rfl (fun t ht => by rw [upd t ht])
        _ = p := hp
    rw [e]
    simp only [g,Function.update_self]
  · rw [Finset.sum_insert ni,show g i = a from Function.update_self ..]
    exact congrArg (a+·) ((Finset.sum_congr rfl upd).trans h)

theorem index_erase_pattern (label : G → Q) {A : ι → Finset G} {J I : Finset ι}
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ i ∈ I, f i ∈ A i) {i : ι} :
    (∑ j ∈ I.erase i, f j) ∈ patternedSums label (J.erase i) A
      (weightPattern label (I.erase i) f) := by
  refine ⟨I.erase i,?_,f,fun j hj => hf j (Finset.mem_of_mem_erase hj),rfl,rfl⟩
  intro j hj
  exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj,sub (Finset.mem_of_mem_erase hj)⟩

theorem patternedSums_erase_subset (label : G → Q) (A : ι → Finset G) {J I : Finset ι}
    (h : I ⊆ J) (p : Q →₀ ℕ) : patternedSums label I A p ⊆ patternedSums label J A p := by
  rintro _ ⟨L,sub,f,hf,hp,sum⟩
  exact ⟨L,sub.trans h,f,hf,hp,sum⟩

theorem pattern_set_consistency {A B : ι → Finset G} (label : G → Q) (J : Finset ι)
    (p : Q →₀ ℕ) (h : ∀ i ∈ J, A i = B i) :
    patternedSums label J A p = patternedSums label J B p := by
  apply Set.Subset.antisymm
  · exact pattern_subsums label J p (fun i hi => (h i hi).le)
  · exact pattern_subsums label J p (fun i hi => (h i hi).symm.le)

theorem omit_first_compress {A : ι → Finset G} (label : G → Q) (J : Finset ι)
    (p : Q →₀ ℕ) {i j : ι} :
    patternedSums label (J.erase i) A p ⊆ patternedSums label J (compress A i j) p := by
  refine (pattern_subsums label (J.erase i) p ?_).trans
    (patternedSums_erase_subset _ _ (Finset.erase_subset _ _) _)
  intro t ht
  by_cases eq : t = j
  · subst t
    rw [compress_second A]
    exact Finset.subset_union_right
  · rw [compress_other A (Finset.ne_of_mem_erase ht) eq]

end ParallelBases
