import PatternMass

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type}

noncomputable def compress (A : ι → Finset G) (i j : ι) :
    ι → Finset G :=
  Function.update (Function.update A i (A i ∩ A j)) j (A i ∪ A j)

theorem compress_first (A : ι → Finset G) {i j : ι} (ne : i ≠ j) :
    compress A i j i = A i ∩ A j := by simp [compress,Function.update_of_ne ne]

theorem compress_second (A : ι → Finset G) (i j : ι) :
    compress A i j j = A i ∪ A j := by simp [compress]

theorem compress_other (A : ι → Finset G) {i j t : ι} (hi : t ≠ i) (hj : t ≠ j) :
    compress A i j t = A t := by simp [compress,Function.update_of_ne hi,Function.update_of_ne hj]

theorem count_pair_split {J : Finset ι} {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    (p : ι → Prop) [DecidablePred p] :
    (J.filter p).card =
      ((J.erase i |>.erase j).filter p).card + (if p i then 1 else 0) + (if p j then 1 else 0) := by
  have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have x (a : ι) (S : Finset ι) (h : a ∈ S) :
      (S.filter p).card = ((S.erase a).filter p).card+(if p a then 1 else 0) := by
    have hide : a ∉ (S.erase a).filter p := fun hm =>
      Finset.notMem_erase a S (Finset.mem_filter.mp hm).1
    conv_lhs => rw [← Finset.insert_erase h,Finset.filter_insert]
    by_cases pa : p a <;> simp [pa,hide]
  rw [x i J hi,x j (J.erase i) hj']
  omega

theorem compressed_fiber_le {Q : Type} [DecidableEq Q] (f : G → Q) (A : ι → Finset G) {J : Finset ι}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (q : Q) :
    (J.filter fun t => q ∈ (compress A i j t).image f).card ≤ (J.filter fun t => q ∈ (A t).image f).card := by
  rw [count_pair_split hi hj ne,count_pair_split hi hj ne]
  have same : ((J.erase i |>.erase j).filter fun t => q ∈ (compress A i j t).image f) =
      ((J.erase i |>.erase j).filter fun t => q ∈ (A t).image f) := by
    apply Finset.filter_congr
    intro t ht
    rw [compress_other A (Finset.ne_of_mem_erase ((Finset.mem_erase.mp ht).2)) (Finset.ne_of_mem_erase ht)]
  rw [same,compress_first A ne,compress_second A,Finset.image_union]
  have intersection := Finset.image_inter_subset f (A i) (A j)
  by_cases il : q ∈ (A i).image f <;> by_cases jl : q ∈ (A j).image f
  · by_cases both : q ∈ ((A i) ∩ (A j)).image f <;> simp only [Finset.mem_union,il,jl,both,
      true_or,ite_true,ite_false,Nat.add_zero,Nat.le_succ,Nat.le_refl]
  · have nt : q ∉ ((A i) ∩ (A j)).image f := fun h => jl (Finset.mem_inter.mp (intersection h)).2
    simp [il,jl,nt,Finset.mem_union]
  · have nt : q ∉ ((A i) ∩ (A j)).image f := fun h => il (Finset.mem_inter.mp (intersection h)).1
    simp [il,jl,nt,Finset.mem_union]
  · have nt : q ∉ ((A i) ∩ (A j)).image f := fun h => il (Finset.mem_inter.mp (intersection h)).1
    simp [il,jl,nt,Finset.mem_union]

theorem compressed_support (A : ι → Finset G) {J : Finset ι}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    J.biUnion (compress A i j) = J.biUnion A := by
  ext x
  constructor
  · intro h
    obtain ⟨t,ht,hm⟩ := Finset.mem_biUnion.mp h
    by_cases u : t = i
    · subst t
      rw [compress_first A ne] at hm
      exact Finset.mem_biUnion.mpr ⟨i,hi,(Finset.mem_inter.mp hm).1⟩
    by_cases v : t = j
    · subst t
      rw [compress_second A] at hm
      rcases Finset.mem_union.mp hm with il | jl
      · exact Finset.mem_biUnion.mpr ⟨i,hi,il⟩
      · exact Finset.mem_biUnion.mpr ⟨j,hj,jl⟩
    · exact Finset.mem_biUnion.mpr ⟨t,ht,by rwa [compress_other A u v] at hm⟩
  · intro h
    obtain ⟨t,ht,hm⟩ := Finset.mem_biUnion.mp h
    by_cases u : t = i
    · subst t
      exact Finset.mem_biUnion.mpr ⟨j,hj,by rw [compress_second A]; exact Finset.mem_union.mpr (Or.inl hm)⟩
    by_cases v : t = j
    · subst t
      exact Finset.mem_biUnion.mpr ⟨j,hj,by rw [compress_second A]; exact Finset.mem_union.mpr (Or.inr hm)⟩
    · exact Finset.mem_biUnion.mpr ⟨t,ht,by rwa [compress_other A u v]⟩

end ParallelBases
