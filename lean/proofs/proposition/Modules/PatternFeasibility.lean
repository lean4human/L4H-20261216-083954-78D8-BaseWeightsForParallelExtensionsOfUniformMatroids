import PatternRemove

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators Pointwise

variable {ι G Q : Type} [AddCommGroup G]

theorem forces_pair {label : G → Q} {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (hj : j ∈ J)
    {f : ι → G} (sub : I ⊆ J) (mem : ∀ t ∈ I, f t ∈ A t)
    (forbidden : ¬ (patternedSums label J (compress A i j) (weightPattern label I f)).Nonempty) :
    i ∈ I ∧ j ∈ I := by
  by_cases both : i ∈ I ∧ j ∈ I
  · exact both
  · exfalso
    apply forbidden
    by_cases iI : i ∈ I
    · have jI : j ∉ I := fun h => both ⟨iI,h⟩
      refine ⟨∑ t ∈ I, f t,patternedSums_reindex_mem f (Equiv.swap i j) ?_ ?_⟩
      · intro t ht
        by_cases tI : t = i
        · subst t
          rwa [Equiv.swap_apply_left]
        · have tJ : t ≠ j := fun he => jI (he ▸ ht)
          rw [Equiv.swap_apply_of_ne_of_ne tI tJ]
          exact sub ht
      · intro t ht
        by_cases tI : t = i
        · subst t
          rw [Equiv.swap_apply_left,compress_second A]
          exact Finset.mem_union.mpr (Or.inl (mem i ht))
        · have tJ : t ≠ j := fun he => jI (he ▸ ht)
          rw [Equiv.swap_apply_of_ne_of_ne tI tJ,compress_other A tI tJ]
          exact mem t ht
    · have h : I ⊆ J.erase i := by
        intro t ht
        exact Finset.mem_erase.mpr ⟨fun eq => iI (eq ▸ ht),sub ht⟩
      exact ⟨_,omit_first_compress label J _ (j := j) ⟨I,h,f,mem,rfl,rfl⟩⟩

theorem pair_deletion_eq {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (ne : i ≠ j) (hi : i ∈ I) (hj : j ∈ I)
    {f : ι → G} (label : G → Q) (sub : I ⊆ J) (mem : ∀ q ∈ I, f q ∈ A q) :
    let J' := (J.erase i).erase j
    let I' := (I.erase i).erase j
    let p := weightPattern label I f
    let q := weightPattern label I' f
    p = Finsupp.single (label (f i)) 1 + Finsupp.single (label (f j)) 1 + q ∧
    (∑ x ∈ I', f x) ∈ patternedSums label J' A q ∧
    q.sum (fun _ k => k) + 2 = p.sum (fun _ k => k) := by
  have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have er_sub : I.erase i ⊆ J.erase i := by
    intro t ht
    obtain ⟨h,hm⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨h,sub hm⟩
  have x := weightPattern_erase label I f hi
  have y := weightPattern_erase label (I.erase i) f hj'
  have a := Finset.card_erase_add_one hi
  have b := Finset.card_erase_add_one hj'
  dsimp only
  refine ⟨?_,index_erase_pattern label er_sub (fun t ht => mem t (Finset.mem_of_mem_erase ht)),?_⟩
  · rw [← x,← y]
    ac_rfl
  · change patternWeight (weightPattern label ((I.erase i).erase j) f) + 2 =
      patternWeight (weightPattern label I f)
    rw [patternWeight_card,patternWeight_card]
    omega

end ParallelBases
