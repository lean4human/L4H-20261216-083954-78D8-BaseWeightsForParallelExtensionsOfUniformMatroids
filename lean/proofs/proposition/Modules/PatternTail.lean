import CompressionMeasure

namespace ParallelBases

open Finset Set
open scoped Pointwise Classical BigOperators

variable {ι G : Type} [AddCommGroup G]

theorem pattern_pair_sums {H : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) {a b : G} (q : (G ⧸ H) →₀ ℕ) :
    let π := QuotientAddGroup.mk' H
    let X := (↑(A i) : Set G) ∩ addCoset H a
    let Y := (↑(A j) : Set G) ∩ addCoset H b
    (X+Y)+patternedSums π ((J.erase i).erase j) A q ⊆
      patternedSums π J A (Finsupp.single (π a) 1+Finsupp.single (π b) 1+q) := by
  dsimp only
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨a',ha',b',hb',rfl⟩ := Set.mem_add.mp hy
  have hA : (QuotientAddGroup.mk' H) a' = (QuotientAddGroup.mk' H) a :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (mem_addCoset.mp ha'.2)
  have hB : (QuotientAddGroup.mk' H) b' = (QuotientAddGroup.mk' H) b :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (mem_addCoset.mp hb'.2)
  rw [← hA,← hB]
  exact pattern_replace hi hj ne ha'.1 hb'.1 (Set.add_mem_add (Set.mem_singleton _) hz)

theorem same_pattern_forbidden {K H : AddSubgroup G} {J : Finset ι} {A : ι → Finset G}
    {p : (G ⧸ K) →₀ ℕ} {q : (G ⧸ H) →₀ ℕ} {i j : ι} (hi : i ∈ J) (hj : j ∈ J)
    (ne : i ≠ j) {s : G}
    (inside : patternedSums (QuotientAddGroup.mk' H) J A q ⊆ addCoset H s)
    (C : Set G) (disjoint : Disjoint C (addCoset H s))
    (subset : patternedSums (QuotientAddGroup.mk' K) J (compress A i j) p ⊆ C)
    (φ : G ⧸ H →+ G ⧸ K)
    (factor : ∀ g, φ ((QuotientAddGroup.mk' H) g) = (QuotientAddGroup.mk' K) g)
    (mapped : Finsupp.mapDomain φ q = p) :
    ¬ (patternedSums (QuotientAddGroup.mk' H) J (compress A i j) q).Nonempty := by
  rintro ⟨x,hx⟩
  have hC := pattern_refinement φ (QuotientAddGroup.mk' H) J q hx
  rw [show (φ ∘ QuotientAddGroup.mk' H) = ⇑(QuotientAddGroup.mk' K) from funext factor,mapped] at hC
  exact Set.disjoint_left.mp disjoint (subset hC) (inside (compress_sums_subset hi hj ne q hx))

theorem quot_pattern_erase_transfer {H : AddSubgroup G} {J I : Finset ι} {A : ι → Finset G}
    {i j : ι} (ne : i ≠ j) {f : ι → G} (sub : I ⊆ J) (hf : ∀ x ∈ I, f x ∈ A x)
    (hi : i ∈ I) (hj : j ∈ I) :
    let J' := (J.erase i).erase j
    let I' := (I.erase i).erase j
    let π := QuotientAddGroup.mk' H
    let q := weightPattern π I' f
    (∑ x ∈ I', f x) ∈ patternedSums π J' A q ∧
      weightPattern π I f = Finsupp.single (π (f i)) 1 + Finsupp.single (π (f j)) 1+q ∧
      patternWeight q+2 = patternWeight (weightPattern π I f) := by
  obtain ⟨hp,hm,hk⟩ := pair_deletion_eq ne hi hj (QuotientAddGroup.mk' H) sub hf
  exact ⟨hm,hp,hk⟩

end ParallelBases
