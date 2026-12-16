import ResolveCompression

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

def InductionBound (N T D m : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (K : AddSubgroup G), (Finite K ∨ K = ⊤) →
  ∀ (ι : Type) (J : Finset ι) (A : ι → Finset G) (p : (G ⧸ K) →₀ ℕ),
    (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty →
    (patternedSums (QuotientAddGroup.mk' K) J A p).ncard = N →
    (∑ i ∈ J, (A i).card) = T →
    T^2-(∑ i ∈ J, (A i).card^2) = D → J.card = m → patternBound K J A p

theorem finite_or_top_map {H K : AddSubgroup G} (valid : Finite K ∨ K = ⊤) :
    Finite (K.map (QuotientAddGroup.mk' H)) ∨ K.map (QuotientAddGroup.mk' H) = ⊤ := by
  rcases valid with f | h
  · left
    let _ : Finite K := f
    let π := QuotientAddGroup.mk' H
    let mapK : K → K.map π := fun x => ⟨π x,AddSubgroup.mem_map.mpr ⟨x,x.property,rfl⟩⟩
    exact Finite.of_surjective mapK (fun y => by
      obtain ⟨x,hx,hxy⟩ := AddSubgroup.mem_map.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩)
  · right
    rw [h]
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    exact AddSubgroup.mem_map.mpr ⟨y,AddSubgroup.mem_top _,rfl⟩

theorem top_fixed (J : Finset ι) (A : ι → Finset G) :
    ∀ i ∈ J, ∀ a ∈ A i, ∀ b ∈ A i, (QuotientAddGroup.mk' (⊤ : AddSubgroup G)) a =
      (QuotientAddGroup.mk' (⊤ : AddSubgroup G)) b :=
  fun _ _ _ _ _ _ => QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_top _)

theorem bound_erase {K : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} {i : ι} (hi : i ∈ J) (less : patternWeight p < J.card)
    (red : ∀ j ∈ J, A i ⊆ A j) (h : patternBound K (J.erase i) A p) :
    patternBound K J A p := by
  unfold patternBound at h ⊢
  dsimp only at h ⊢
  rw [delete_redundant_sums less red,weightedMass_erase_redundant _ _ _ hi less red,
    weightedMass_erase_redundant _ _ _ hi less red] at h
  exact h

end ParallelBases
