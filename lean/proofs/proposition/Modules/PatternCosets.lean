import WeightPatterns

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]

noncomputable def patternSum : (Q →₀ ℕ) →+ Q :=
  Finsupp.liftAddHom (fun q => multiplesHom Q q)

theorem patternSum_weights (f : G →+ Q) (I : Finset ι) (g : ι → G) :
    patternSum (weightPattern f I g) = f (∑ i ∈ I, g i) := by
  unfold weightPattern
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [patternSum,one_nsmul]

theorem patternedSums_sameCoset {J : Finset ι} {A : ι → Finset G} {K : AddSubgroup G}
    (p : (G ⧸ K) →₀ ℕ) {x : G} (hx : x ∈ patternedSums (QuotientAddGroup.mk' K) J A p) :
    patternedSums (QuotientAddGroup.mk' K) J A p ⊆ addCoset K x := by
  rintro y ⟨I,_,u,_,hpu,hsu⟩
  obtain ⟨I',_,v,_,hpv,hsv⟩ := hx
  have hu := patternSum_weights (QuotientAddGroup.mk' K) I u
  have hv := patternSum_weights (QuotientAddGroup.mk' K) I' v
  rw [hpu,hsu] at hu
  rw [hpv,hsv] at hv
  exact mem_addCoset.mpr (QuotientAddGroup.eq_iff_sub_mem.mp (hu.symm.trans hv))

omit [AddCommGroup Q] in theorem patternedSums_finite (label : G → Q) (J : Finset ι) (A : ι → Finset G) (p : Q →₀ ℕ) :
    (patternedSums label J A p).Finite := by
  let U := J.biUnion A
  let F := fun f : J → Option U => ∑ i : J, (f i).elim 0 Subtype.val
  apply (Set.finite_range F).subset
  rintro s ⟨I,sub,f,hf,_,es⟩
  let a (i : J) : Option U := if hi : i.val ∈ I then
    some ⟨f i.val,Finset.mem_biUnion.mpr ⟨i.val,i.property,hf i.val hi⟩⟩ else none
  refine ⟨a,?_⟩
  rw [← es]
  change ∑ i : J, (a i).elim 0 Subtype.val = _
  have aux (i : J) : (a i).elim 0 Subtype.val = if i.val ∈ I then f i.val else 0 := by
    by_cases hi : i.val ∈ I <;> simp [a,hi]
  simp only [aux]
  have eq : J.filter (· ∈ I) = I := by
    ext j
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  change (∑ i ∈ J.attach, if i.val ∈ I then f i.val else 0) = _
  rw [Finset.sum_attach J (fun i => if i ∈ I then f i else 0),← Finset.sum_filter,eq]

end ParallelBases
