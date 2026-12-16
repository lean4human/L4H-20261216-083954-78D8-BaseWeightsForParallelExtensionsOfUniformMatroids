import MassPointwise

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem pointMass_mono {Q : Type} [DecidableEq Q] (J : Finset ι) (A B : ι → Finset Q)
    (le : ∀ i ∈ J, A i ⊆ B i) (k : ℕ) (q : Q) :
    pointMass J A k q ≤ pointMass J B k q := by
  unfold pointMass
  apply min_le_min_left
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ij,iq⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨ij,le i ij iq⟩

theorem sat_mem_mono {H K : AddSubgroup G} (le : H ≤ K) {A : Finset G} {x : G}
    {fH : (saturated H (↑A : Set G)).Finite} {fK : (saturated K (↑A : Set G)).Finite}
    (mem : x ∈ fH.toFinset) : x ∈ fK.toFinset :=
  (Set.Finite.mem_toFinset _).mpr (saturated_mono le Set.Subset.rfl ((Set.Finite.mem_toFinset _).mp mem))

theorem pair_increment_mono {H K : AddSubgroup G} [Finite H] [Finite K] (le : H ≤ K)
    (A : ι → Finset G) {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) {k : ℕ} (k2 : 2 ≤ k) (x : G) :
    let J' := (J.erase i).erase j
    let A' (t : ι) := (saturated_finite H (Finset.finite_toSet (A t))).toFinset
    let B' (t : ι) := (saturated_finite K (Finset.finite_toSet (A t))).toFinset
    pointMass J A' k x + pointMass J' B' (k-2) x ≤
      pointMass J B' k x + pointMass J' A' (k-2) x := by
  dsimp only
  let L := (J.erase i).erase j
  let AH (t : ι) := (saturated_finite H (Finset.finite_toSet (A t))).toFinset
  let AK (t : ι) := (saturated_finite K (Finset.finite_toSet (A t))).toFinset
  let nH := (L.filter (fun t => x ∈ AH t)).card
  let nK := (L.filter (fun t => x ∈ AK t)).card
  let rH := (if x ∈ AH i then (1:ℕ) else 0) + (if x ∈ AH j then (1:ℕ) else 0)
  let rK := (if x ∈ AK i then (1:ℕ) else 0) + (if x ∈ AK j then (1:ℕ) else 0)
  have rz (p : Prop) [Decidable p] : (if p then (1:ℕ) else 0) ≤ 1 := by split <;> omega
  have rH2 : rH ≤ 2 := Nat.add_le_add (rz (x ∈ AH i)) (rz (x ∈ AH j))
  have rK2 : rK ≤ 2 := Nat.add_le_add (rz (x ∈ AK i)) (rz (x ∈ AK j))
  have rle (t : ι) : (if x ∈ AH t then (1:ℕ) else 0) ≤ (if x ∈ AK t then (1:ℕ) else 0) := by
    by_cases h : x ∈ AH t
    · have h' : x ∈ AK t := sat_mem_mono le h
      rw [ite_eq_left h,ite_eq_left h']
    · simp only [ite_eq_right h,Nat.zero_le]
  have rr : rH ≤ rK := Nat.add_le_add (rle i) (rle j)
  have nn : nH ≤ nK := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm,sat_mem_mono le hx⟩
  have recH : (J.filter (fun t => x ∈ AH t)).card = nH+rH := by
    rw [count_pair_split hi hj ne]
    exact Nat.add_assoc _ _ _
  have recK : (J.filter (fun t => x ∈ AK t)).card = nK+rK := by
    rw [count_pair_split hi hj ne]
    exact Nat.add_assoc _ _ _
  change pointMass J AH k x + pointMass L AK (k-2) x ≤
    pointMass J AK k x + pointMass L AH (k-2) x
  unfold pointMass
  rw [recH,recK]
  have a := pointMass_pair (n := nH) rH2 k2
  have b := pointMass_pair (n := nK) rK2 k2
  have inc := min_le_min_left 2 (Nat.add_le_add rr (Nat.sub_le_sub_right nn (k-2)))
  change min (k-2) nH+min 2 (rH+(nH-(k-2))) = min k (nH+rH) at a
  change min (k-2) nK+min 2 (rK+(nK-(k-2))) = min k (nK+rK) at b
  change min k (nH+rH)+min (k-2) nK ≤ min k (nK+rK)+min (k-2) nH
  omega

end ParallelBases
