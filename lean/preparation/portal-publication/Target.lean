import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

def sums369 {n : ℕ} {G : Type} [AddCommGroup G]
    (M : Matroid (Fin n)) (w : Fin n → G) : Set G :=
  {s | ∃ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ∧ ∑ i ∈ B, w i = s}

def periods369 {G : Type} [AddCommGroup G] (S : Set G) (H : AddSubgroup G) : Prop :=
  ∀ g, g ∈ H ↔ ∀ x, g + x ∈ S ↔ x ∈ S

noncomputable def rankSum369 {n : ℕ} {G : Type} (M : Matroid (Fin n)) (v : Fin n → G) : ℕ :=
  ∑ g ∈ Finset.univ.image v, (M.eRk (v ⁻¹' {g})).toNat

def parallel369 {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  ∃ (m k : ℕ) (c : Fin n → Fin m), Function.Surjective c ∧ k ≤ m ∧
    ∀ X : Set (Fin n), M.Indep X ↔ X.ncard ≤ k ∧ Set.InjOn c X

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ → parallel369 M →
    ∀ (G : Type) [AddCommGroup G] (w : Fin n → G) (H : AddSubgroup G),
      periods369 (sums369 M w) H →
      Nat.card H * (rankSum369 M ((QuotientAddGroup.mk' H) ∘ w) + 1 - M.eRank.toNat)
        ≤ (sums369 M w).ncard