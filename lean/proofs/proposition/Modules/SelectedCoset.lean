import PointwiseRefine

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem sat_restrict_member {H K : AddSubgroup G} (le : K ≤ H)
    {A : Set G} {a x : G} (hx : x ∈ addCoset H a) :
    x ∈ saturated K A ↔ x ∈ saturated K (A ∩ addCoset H a) := by
  rw [saturated_restrict le]
  exact ⟨fun h => ⟨h,hx⟩,And.left⟩

theorem compressed_coset_counts {H K : AddSubgroup G} (le : K ≤ H) [Finite K]
    {J I : Finset ι} {A : ι → Finset G} {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {f : ι → G} (sub : I ⊆ J) (hf : ∀ t ∈ I, f t ∈ A t)
    (none : ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j)
      (weightPattern (QuotientAddGroup.mk' H) I f)).Nonempty)
    {a x : G} (label : a = f i ∨ a = f j) (hx : x ∈ addCoset H a) :
    let J' := (J.erase i).erase j
    let k := I.card
    let B := compress A i j
    let BK (t : ι) := (saturated_finite K (Finset.finite_toSet (B t))).toFinset
    let AK (t : ι) := (saturated_finite K (Finset.finite_toSet (A t))).toFinset
    pointMass J BK k x = pointMass J' AK (k-2) x + (if x ∈ BK j then 1 else 0) := by
  dsimp only
  let J' := (J.erase i).erase j
  let I' := (I.erase i).erase j
  let B := compress A i j
  let BK (t : ι) := (saturated_finite K (Finset.finite_toSet (B t))).toFinset
  let AK (t : ι) := (saturated_finite K (Finset.finite_toSet (A t))).toFinset
  have xeq : (QuotientAddGroup.mk' H) x = (QuotientAddGroup.mk' H) a :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (mem_addCoset.mp hx)
  have not_first : x ∉ BK i := by
    intro h
    have hs : x ∈ saturated K (↑(B i) : Set G) := (Set.Finite.mem_toFinset _).mp h
    obtain ⟨u,hu,hd⟩ := saturated_mem.mp hs
    have hu' : u ∈ A i ∩ A j := by
      change u ∈ B i at hu
      simpa only [B,compress_first A ne] using hu
    have un := impossible_intersection ne hi hj sub hf none u hu'
    have e : (QuotientAddGroup.mk' H) u = (QuotientAddGroup.mk' H) x :=
      (QuotientAddGroup.eq_iff_sub_mem.mpr (le hd)).symm
    rcases label with he | he
    · exact un.1 (e.trans (xeq.trans (congrArg (QuotientAddGroup.mk' H) he)))
    · exact un.2 (e.trans (xeq.trans (congrArg (QuotientAddGroup.mk' H) he)))
  have eq : (J'.filter (fun t => x ∈ BK t)) = J'.filter (fun t => x ∈ AK t) := by
    apply Finset.filter_congr
    intro t ht
    have hB : B t = A t :=
      compress_other _ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
    exact (Set.Finite.mem_toFinset _).trans ((by rw [hB] : x ∈ saturated K (↑(B t) : Set G) ↔
      x ∈ saturated K (↑(A t) : Set G)).trans (Set.Finite.mem_toFinset _).symm)
  have tail : (J'.filter fun t => x ∈ AK t).card ≤ I.card-2 := by
    have bound : (J'.filter fun t => x ∈ AK t) ⊆ I' := by
      intro t ht
      obtain ⟨tj,tx⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase tj,
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase tj),?_⟩⟩
      by_contra hn
      have h : x ∈ saturated K (↑(A t) : Set G) := (Set.Finite.mem_toFinset _).mp tx
      obtain ⟨u,hu,hd⟩ := saturated_mem.mp h
      have un := tail_hits_contained ne hi hj sub hf none t tj u (Finset.mem_coe.mp hu) hn
      have e : (QuotientAddGroup.mk' H) u = (QuotientAddGroup.mk' H) x :=
        (QuotientAddGroup.eq_iff_sub_mem.mpr (le hd)).symm
      rcases label with he | he
      · exact un.1 (e.trans (xeq.trans (congrArg (QuotientAddGroup.mk' H) he)))
      · exact un.2 (e.trans (xeq.trans (congrArg (QuotientAddGroup.mk' H) he)))
    have i1 := Finset.card_erase_add_one hi
    have i2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ I.erase i)
    have b := Finset.card_le_card bound
    change I'.card+1 = (I.erase i).card at i2
    omega
  change pointMass J BK I.card x = pointMass J' AK (I.card-2) x + _
  unfold pointMass
  rw [count_pair_split (sub hi) (sub hj) ne,eq,ite_eq_right not_first,add_zero,min_eq_right tail]
  rw [min_eq_right]
  have kge := Finset.card_erase_add_one hi
  have k2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ I.erase i)
  split <;> omega

end ParallelBases
