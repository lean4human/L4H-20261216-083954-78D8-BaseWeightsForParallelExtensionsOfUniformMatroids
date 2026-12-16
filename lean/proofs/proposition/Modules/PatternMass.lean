import PatternProjection
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G Q : Type} [AddCommGroup G]

noncomputable def cappedCount [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) (k : ℕ) : ℕ :=
  ∑ x ∈ J.biUnion A, min k (J.filter (fun i => x ∈ A i)).card

noncomputable def weightedMass (H : AddSubgroup G) (J : Finset ι) (A : ι → Finset G) (k : ℕ) : ℕ :=
  Nat.card H * cappedCount J (fun i => (A i).image (QuotientAddGroup.mk' H)) k

theorem cappedCount_zero [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) : cappedCount J A 0 = 0 := by
  simp [cappedCount]

theorem cappedCount_le [DecidableEq Q] (J : Finset ι) {A B : ι → Finset Q} (h : ∀ i ∈ J, A i ⊆ B i) (k : ℕ) :
    cappedCount J A k ≤ cappedCount J B k := by
  unfold cappedCount
  have sub : J.biUnion A ⊆ J.biUnion B := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,h i hi hm⟩
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  intro x _
  apply min_le_min_left
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ij,ix⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨ij,h i ij ix⟩

omit [AddCommGroup G] in theorem cappedCount_map_support [DecidableEq G] [DecidableEq Q]
    (f : G → Q) (J : Finset ι) (A : ι → Finset G) :
    J.biUnion (fun i => (A i).image f) = (J.biUnion A).image f := by
  ext q
  constructor
  · intro h
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨g,Finset.mem_biUnion.mpr ⟨i,hi,hg⟩,rfl⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hg
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨g,hm,rfl⟩⟩

omit [AddCommGroup G] in theorem cappedCount_injective [DecidableEq G] [DecidableEq Q] (f : G → Q) (hf : Function.Injective f)
    (J : Finset ι) (A : ι → Finset G) (k : ℕ) {B : ι → Finset Q}
    (hB : ∀ i x, x ∈ B i ↔ ∃ g ∈ A i, f g = x) :
    cappedCount J B k = cappedCount J A k := by
  have b : B = fun i => (A i).image f := funext (fun i => Finset.ext
    (fun x => (hB i x).trans Finset.mem_image.symm))
  subst B
  unfold cappedCount
  rw [cappedCount_map_support f J A,Finset.sum_image hf.injOn]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => Finset.mem_image.trans
    ⟨fun ⟨x,h,e⟩ => (hf e) ▸ h,fun h => ⟨q,h,rfl⟩⟩

theorem weightedMass_bot (J : Finset ι) (A : ι → Finset G) (k : ℕ) :
    weightedMass (⊥ : AddSubgroup G) J A k = cappedCount J A k := by
  unfold weightedMass
  rw [bottom_card,Nat.one_mul]
  exact cappedCount_injective _ (fun a b h => sub_eq_zero.mp (QuotientAddGroup.eq_iff_sub_mem.mp h))
    J A k (fun _ _ => Finset.mem_image)

theorem cappedCount_ge_selection [DecidableEq Q] (J I : Finset ι) (A : ι → Finset Q) (f : ι → Q)
    (sub : I ⊆ J) (mem : ∀ i ∈ I, f i ∈ A i) :
    I.card ≤ cappedCount J A I.card := by
  unfold cappedCount
  have ht : I.image f ⊆ J.biUnion A := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_biUnion.mpr ⟨i,sub hi,mem i hi⟩
  calc
    I.card = ∑ q ∈ I.image f, (I.filter fun i => f i = q).card := Finset.card_eq_sum_card_image f I
    _ ≤ _ := ?_
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _))
  intro q _
  apply le_min (Finset.card_filter_le _ _)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ii,iq⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨sub ii,iq ▸ mem i ii⟩

theorem weightedMass_nonempty {K : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} (nonempty : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty) :
    Nat.card K * patternWeight p ≤ weightedMass K J A (patternWeight p) := by
  obtain ⟨_,I,sub,f,hf,pat,_⟩ := nonempty
  have card : I.card = patternWeight p := by rw [← pat,patternWeight_card]
  unfold weightedMass
  apply Nat.mul_le_mul_left
  rw [← card]
  exact cappedCount_ge_selection J I _ ((QuotientAddGroup.mk' K) ∘ f) sub
    (fun i hi => Finset.mem_image.mpr ⟨f i,hf i hi,rfl⟩)

end ParallelBases
