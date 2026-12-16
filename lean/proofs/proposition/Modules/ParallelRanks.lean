import Target

namespace ParallelBases

open Set Finset
open scoped Classical BigOperators

variable {n m k : ℕ} {M : Matroid (Fin n)} {c : Fin n → Fin m}

theorem class_select (X : Set (Fin n)) {Y : Set (Fin m)} (sub : Y ⊆ c '' X) :
    ∃ I ⊆ X, Set.InjOn c I ∧ c '' I = Y := by
  have ex : ∀ j : Y, ∃ i : Fin n, i ∈ X ∧ c i = j.val :=
    fun j => sub j.property
  choose f hf hcf using ex
  let I := Set.range f
  refine ⟨I,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact hf j
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg f (Subtype.ext ((hcf i).symm.trans (eq.trans (hcf j))))
  · ext j
    constructor
    · rintro ⟨_,⟨b,rfl⟩,eq⟩
      exact (eq.symm.trans (hcf b)) ▸ b.property
    · intro hj
      exact ⟨f ⟨j,hj⟩,Set.mem_range_self _,hcf ⟨j,hj⟩⟩

theorem rank_eq_image
    (ind : ∀ X, M.Indep X ↔ X.ncard ≤ k ∧ Set.InjOn c X)
    (X : Set (Fin n)) : (M.eRk X).toNat = min k (c '' X).ncard := by
  let r := min k (c '' X).ncard
  obtain ⟨B,hB⟩ := M.exists_isBasis' X
  have Bcard : B.ncard = (M.eRk X).toNat := by rw [Set.ncard_def,hB.encard_eq_eRk]
  have hbi := (ind B).mp hB.indep
  have upper : (M.eRk X).toNat ≤ r := by
    rw [← Bcard]
    exact le_min hbi.1 (hbi.2.ncard_image ▸ Set.ncard_le_ncard (Set.image_mono hB.subset))
  have er : (r:ℕ∞) ≤ (c '' X).encard := by
    rw [← (Set.toFinite (c '' X)).cast_ncard_eq]
    exact_mod_cast min_le_right k (c '' X).ncard
  obtain ⟨Y,sub,Ycard⟩ := Set.exists_subset_encard_eq er
  obtain ⟨I,isub,inj,image⟩ := class_select X sub
  have ic : I.ncard = r := by
    rw [← inj.ncard_image,image,Set.ncard_def,Ycard,ENat.toNat_natCast]
  have ii : M.Indep I := (ind I).mpr ⟨ic ▸ min_le_left k (c '' X).ncard,inj⟩
  have q := M.eRk_mono isub
  have le := ENat.toNat_le_toNat q (M.isRkFinite_set X).eRk_lt_top.ne
  rw [ii.eRk_eq_encard,← Set.ncard_def,ic] at le
  exact le_antisymm upper le

theorem eRank_parallel (ground : M.E = Set.univ) (surj : Function.Surjective c) (km : k ≤ m)
    (ind : ∀ X, M.Indep X ↔ X.ncard ≤ k ∧ Set.InjOn c X) :
    M.eRank.toNat = k := by
  rw [← M.eRk_ground,ground,rank_eq_image ind,Set.image_univ,surj.range_eq,Set.ncard_univ]
  simpa using km

theorem base_iff_select (ground : M.E = Set.univ) (surj : Function.Surjective c) (km : k ≤ m)
    (ind : ∀ X, M.Indep X ↔ X.ncard ≤ k ∧ Set.InjOn c X) {B : Set (Fin n)} :
    M.IsBase B ↔ B.ncard = k ∧ Set.InjOn c B := by
  have rank := eRank_parallel ground surj km ind
  have card (S : Set (Fin n)) (h : M.IsBase S) : S.ncard = k := by
    rw [Set.ncard_def,h.encard_eq_eRank,rank]
  constructor
  · intro h
    exact ⟨card B h,((ind B).mp h.indep).2⟩
  · rintro ⟨h,inj⟩
    obtain ⟨C,hC,sub⟩ := ((ind B).mpr ⟨h.le,inj⟩).exists_isBase_superset
    have e : B = C := Set.eq_of_subset_of_ncard_le sub (by rw [h,card C hC])
    exact e ▸ hC

end ParallelBases
