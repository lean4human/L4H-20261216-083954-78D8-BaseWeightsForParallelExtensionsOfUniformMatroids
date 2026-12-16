import PatternCandidate

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem saturated_sdiff_restrict {H K : AddSubgroup G} (le : H ≤ K) (A : Set G) (x : G) :
    saturated H (A \ addCoset K x) = saturated H A \ addCoset K x := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,hm,h⟩ := saturated_mem.mp hy
    refine ⟨saturated_mem.mpr ⟨a,hm.1,h⟩,?_⟩
    intro hx
    apply hm.2
    apply mem_addCoset.mpr
    have he := K.sub_mem (mem_addCoset.mp hx) (le h)
    convert he using 1
    abel
  · rintro ⟨hy,hno⟩
    obtain ⟨a,hm,h⟩ := saturated_mem.mp hy
    refine saturated_mem.mpr ⟨a,⟨hm,?_⟩,h⟩
    intro ha
    apply hno
    exact mem_addCoset.mpr (by
      simpa only [sub_add_sub_cancel] using K.add_mem (le h) (mem_addCoset.mp ha))

theorem saturated_restrict {H K : AddSubgroup G} (le : H ≤ K) (A : Set G) (x : G) :
    saturated H (A ∩ addCoset K x) = saturated H A ∩ addCoset K x := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,hm,h⟩ := saturated_mem.mp hy
    exact ⟨saturated_mem.mpr ⟨a,hm.1,h⟩,
      mem_addCoset.mpr (by simpa only [sub_add_sub_cancel] using K.add_mem (le h) (mem_addCoset.mp hm.2))⟩
  · rintro ⟨hy,hx⟩
    obtain ⟨a,hm,h⟩ := saturated_mem.mp hy
    refine saturated_mem.mpr ⟨a,⟨hm,mem_addCoset.mpr ?_⟩,h⟩
    have he := K.sub_mem (mem_addCoset.mp hx) (le h)
    convert he using 1
    abel

theorem restrict_loss_le {H K : AddSubgroup G} (le : H ≤ K) [Finite K]
    (A : Set G) (fA : A.Finite) (x : G) :
    (saturated H A).ncard + (saturated K (A ∩ addCoset K x)).ncard ≤
      (saturated K A).ncard + (saturated H (A ∩ addCoset K x)).ncard := by
  let _ : Finite H := Finite.of_injective
    (fun y : H => (⟨y.val,le y.property⟩ : K))
    (fun _ _ eq => Subtype.ext (congrArg (fun t : K => t.val) eq))
  have exH := saturated_finite H fA
  have exK := saturated_finite K fA
  have eqH := Set.ncard_sdiff (Set.inter_subset_left (s := saturated H A) (t := addCoset K x))
    (exH.subset Set.inter_subset_left)
  have eqK := Set.ncard_sdiff (Set.inter_subset_left (s := saturated K A) (t := addCoset K x))
    (exK.subset Set.inter_subset_left)
  have md := Set.ncard_le_ncard (saturated_mono le (S := A \ addCoset K x) Set.Subset.rfl)
    (saturated_finite K (fA.subset Set.sdiff_subset))
  rw [saturated_sdiff_restrict le,saturated_sdiff_restrict le_rfl] at md
  have hH : (saturated H A \ addCoset K x).ncard =
      (saturated H A).ncard - (saturated H A ∩ addCoset K x).ncard := by
    convert eqH using 2
    ext t
    simp [and_comm]
  have hK : (saturated K A \ addCoset K x).ncard =
      (saturated K A).ncard - (saturated K A ∩ addCoset K x).ncard := by
    convert eqK using 2
    ext t
    simp [and_comm]
  rw [hH,hK] at md
  rw [saturated_restrict le,saturated_restrict le_rfl]
  have hh := Set.ncard_le_ncard (Set.inter_subset_left (s := saturated H A) (t := addCoset K x)) exH
  have hk := Set.ncard_le_ncard (Set.inter_subset_left (s := saturated K A) (t := addCoset K x)) exK
  omega

noncomputable def restrictFamily (A : ι → Finset G) (H : AddSubgroup G) (f : ι → G) : ι → Finset G :=
  fun i => (A i).filter (· ∈ addCoset H (f i))

theorem restrictFamily_coe (A : ι → Finset G) (K : AddSubgroup G) (f : ι → G) (i : ι) :
    (↑(restrictFamily A K f i) : Set G) = (↑(A i) : Set G) ∩ addCoset K (f i) := by
  ext x
  exact Finset.mem_filter

theorem mass_restrict_loss {H K : AddSubgroup G} (le : H ≤ K) [Finite K] (J : Finset ι)
    (A : ι → Finset G) (f : ι → G) :
    weightedMass H J A J.card + weightedMass K J (restrictFamily A K f) J.card ≤
      weightedMass K J A J.card + weightedMass H J (restrictFamily A K f) J.card := by
  simp only [weightedMass_at_card,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [restrictFamily_coe]
  exact restrict_loss_le le _ (Finset.finite_toSet _) (f i)

end ParallelBases
