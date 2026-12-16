import ParallelRanks

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators

variable {n m k : ℕ} {M : Matroid (Fin n)} {c : Fin n → Fin m}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q]

noncomputable def classWeights (c : Fin n → Fin m) (w : Fin n → G) (i : Fin m) : Finset G :=
  (Finset.univ.filter fun j => c j = i).image w

noncomputable def classSupport (A : Fin m → Finset G) : Finset G :=
  Finset.univ.biUnion A

noncomputable def selectedSums (k : ℕ) (A : Fin m → Finset G) : Set G :=
  {s | ∃ I : Finset (Fin m), I.card = k ∧ ∃ f : Fin m → G,
    (∀ i ∈ I, f i ∈ A i) ∧ ∑ i ∈ I, f i = s}

omit [AddCommGroup G] in theorem classWeights_mem (w : Fin n → G) (i : Fin m) (g : G) :
    g ∈ classWeights c w i ↔ ∃ j, c j = i ∧ w j = g := by
  simp [classWeights]

theorem selectedSums_eq
    (base : ∀ B : Set (Fin n), M.IsBase B ↔ B.ncard = k ∧ Set.InjOn c B)
    (w : Fin n → G) :
    selectedSums k (classWeights c w) = sums369 M w := by
  ext s
  constructor
  · rintro ⟨I,ic,f,hf,fs⟩
    have ex (i : I) : ∃ j, c j = i.val ∧ w j = f i.val :=
      (classWeights_mem w i.val (f i.val)).mp (hf i.val i.property)
    choose g hcg hwg using ex
    let B := I.attach.image g
    have gi : Function.Injective g := fun i j h => Subtype.ext
      ((hcg i).symm.trans ((congrArg c h).trans (hcg j)))
    have bc : (↑B : Set (Fin n)).ncard = k := by
      rw [Set.ncard_coe_finset,show B = I.attach.image g from rfl,
        Finset.card_image_of_injective I.attach gi,Finset.card_attach,ic]
    have bi : Set.InjOn c (↑B : Set (Fin n)) := by
      intro x hx y hy eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg g (Subtype.ext ((hcg i).symm.trans (eq.trans (hcg j))))
    refine ⟨B,(base _).mpr ⟨bc,bi⟩,?_⟩
    dsimp [B]
    rw [Finset.sum_image gi.injOn]
    calc
      ∑ i ∈ I.attach, w (g i) = ∑ i ∈ I.attach, f i.val :=
        Finset.sum_congr rfl (fun i _ => hwg i)
      _ = s := by rw [Finset.sum_attach,fs]
  · rintro ⟨B,hB,bs⟩
    obtain ⟨bc,bi⟩ := (base _).mp hB
    by_cases nb : Nonempty (Fin n)
    swap
    · have empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i _ => nb ⟨i⟩)
      subst B
      simp only [Set.ncard_coe_finset,Finset.card_empty,Finset.sum_empty] at bc bs
      exact ⟨∅,bc,fun _ => 0,fun i hi => (Finset.notMem_empty i hi).elim,by simpa using bs⟩
    let _ : Nonempty (Fin n) := nb
    let pre := Function.invFunOn c (↑B : Set (Fin n))
    have left (i : Fin n) (hi : i ∈ B) : pre (c i) = i :=
      bi.leftInvOn_invFunOn hi
    refine ⟨B.image c,?_,w ∘ pre,?_,?_⟩
    · rw [Finset.card_image_of_injOn,← Set.ncard_coe_finset]
      · exact bc
      · exact bi
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (classWeights_mem w _ _).mpr ⟨j,rfl,by simp [left j hj]⟩
    · rw [Finset.sum_image bi]
      calc
        ∑ j ∈ B, (w ∘ pre) (c j) = ∑ j ∈ B, w j :=
          Finset.sum_congr rfl (fun j hj => congrArg w (left j hj))
        _ = s := bs

omit [AddCommGroup G] in theorem classSupport_eq (w : Fin n → G) :
    classSupport (classWeights c w) = Finset.univ.image w := by
  ext g
  simp only [classSupport,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,classWeights_mem]
  constructor
  · rintro ⟨i,j,_,hj⟩
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨c j,j,rfl,hj⟩

omit [AddCommGroup G] in theorem classes_for_weight (w : Fin n → G) (g : G) :
    (c '' (w ⁻¹' {g})).ncard =
      (Finset.univ.filter fun j => g ∈ classWeights c w j).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Set.mem_image,Set.mem_preimage,Set.mem_singleton_iff,Finset.mem_coe,
    Finset.mem_filter,Finset.mem_univ,true_and,classWeights_mem]
  exact exists_congr (fun _ => and_comm)

omit [AddCommGroup G] in theorem rankSum_eq
    (ind : ∀ X, M.Indep X ↔ X.ncard ≤ k ∧ Set.InjOn c X) (w : Fin n → G) :
    rankSum369 M w = ∑ g ∈ classSupport (classWeights c w),
      min k (Finset.univ.filter fun j => g ∈ classWeights c w j).card := by
  rw [classSupport_eq]
  unfold rankSum369
  exact Finset.sum_congr rfl (fun g _ => by rw [rank_eq_image ind,classes_for_weight])

theorem classWeights_map (f : G →+ Q) (w : Fin n → G) :
    classWeights c (f ∘ w) = fun j => (classWeights c w j).image f := by
  funext j
  simp only [classWeights,Finset.image_image]

end ParallelBases
