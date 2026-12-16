import ForbiddenCoset

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G Q : Type} [AddCommGroup G]

noncomputable def pointMass [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) (k : ℕ) (q : Q) : ℕ :=
  min k (J.filter (fun i => q ∈ A i)).card

theorem pointMass_zero [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) (k : ℕ) {q : Q}
    (h : q ∉ J.biUnion A) : pointMass J A k q = 0 := by
  have empty : (J.filter fun i => q ∈ A i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨ij,iq⟩ := Finset.mem_filter.mp hi
    exact h (Finset.mem_biUnion.mpr ⟨i,ij,iq⟩)
  simp [pointMass,empty]

theorem pointMass_on_cover [DecidableEq Q] (J : Finset ι) (A : ι → Finset Q) (k : ℕ) {U : Finset Q}
    (h : J.biUnion A ⊆ U) : cappedCount J A k = ∑ g ∈ U, pointMass J A k g := by
  apply Finset.sum_subset h
  exact fun _ _ hn => pointMass_zero J A k hn

theorem pointMass_pair_increment {k r n : ℕ} (rle : r ≤ 2) (kn : 2 ≤ k) :
    min k (n+r) - min (k-2) n = min 2 (r+(n-(k-2))) := by
  by_cases h : n ≤ k-2
  · have kr : n+r ≤ k := by omega
    rw [min_eq_right kr,min_eq_right h,Nat.sub_eq_zero_of_le h,add_zero,min_eq_right rle]
    omega
  · have h' : k-2 ≤ n := by omega
    rw [min_eq_left h']
    by_cases nr : n+r ≤ k
    · rw [min_eq_right nr,min_eq_right (show r+(n-(k-2)) ≤ 2 by omega)]
      omega
    · rw [min_eq_left (show k ≤ n+r by omega),min_eq_left (show 2 ≤ r+(n-(k-2)) by omega)]
      omega

theorem pointMass_pair {k n r : ℕ} (rle : r ≤ 2) (kn : 2 ≤ k) :
    min (k-2) n + min 2 (r+(n-(k-2))) = min k (n+r) := by
  have h := pointMass_pair_increment (n := n) rle kn
  have le : min (k-2) n ≤ min k (n+r) :=
    min_le_min (Nat.sub_le _ _) (Nat.le_add_right _ _)
  omega

theorem saturatedFamilyWeights {H : AddSubgroup G} [Finite H] (J : Finset ι)
    (A : ι → Finset G) (k : ℕ) :
    weightedMass H J A k =
      cappedCount J (fun i => (saturated_finite H (Finset.finite_toSet (A i))).toFinset) k := by
  let π := QuotientAddGroup.mk' H
  let B (i : ι) := (saturated_finite H (Finset.finite_toSet (A i))).toFinset
  let U := J.biUnion B
  let T := J.biUnion (fun i => (A i).image π)
  have bmem (i : ι) (x : G) : x ∈ B i ↔ π x ∈ (A i).image π := by
    constructor
    · intro h
      have s : x ∈ saturated H (↑(A i) : Set G) := (Set.Finite.mem_toFinset _).mp h
      obtain ⟨y,hy,e⟩ := s
      exact Finset.mem_image.mpr ⟨y,hy,e⟩
    · intro h
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
      exact (Set.Finite.mem_toFinset _).mpr ⟨y,hy,e⟩
  have uT : ∀ x, x ∈ U ↔ π x ∈ T := by
    intro x
    simp only [U,T,Finset.mem_biUnion,bmem]
  have fiberCard (q : G ⧸ H) (hq : q ∈ T) : (U.filter fun x => π x = q).card = Nat.card H := by
    obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective H q
    have e : (↑(U.filter fun x => π x = q) : Set G) = addCoset H a := by
      ext x
      change x ∈ U.filter (fun x => π x = q) ↔ _
      rw [Finset.mem_filter,uT,mem_addCoset,← QuotientAddGroup.eq_iff_sub_mem]
      change (π x ∈ T ∧ π x = q) ↔ π x = π a
      rw [ha]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hq,he⟩⟩
    rw [← Set.ncard_coe_finset,e,addCoset_card]
  have pEq (x : G) :
      pointMass J B k x = pointMass J (fun i => (A i).image π) k (π x) := by
    unfold pointMass
    congr 2
    exact Finset.filter_congr (fun i _ => bmem i x)
  change Nat.card H * cappedCount J (fun i => (A i).image π) k =
    ∑ g ∈ U, pointMass J B k g
  let P := pointMass J (fun i => (A i).image π) k
  rw [show cappedCount J (fun i => (A i).image π) k = ∑ q ∈ T, P q from rfl,Finset.mul_sum]
  have maps : (↑U : Set G).MapsTo π (↑T : Set (G ⧸ H)) := fun x hx => (uT x).mp hx
  calc
    _ = ∑ q ∈ T, ∑ x ∈ U.filter (fun x => π x = q), pointMass J B k x := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_const_nat (fun x hx =>
        (pEq x).trans (congrArg P (Finset.mem_filter.mp hx).2)),fiberCard q hq]
    _ = _ := Finset.sum_fiberwise_of_maps_to maps _

end ParallelBases
