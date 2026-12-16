import GeneralQuotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G : Type} [AddCommGroup G]

def fullSums (J : Finset ι) (A : ι → Finset G) : Set G :=
  {s | ∃ f : ι → G, (∀ i ∈ J, f i ∈ A i) ∧ ∑ i ∈ J, f i = s}

theorem fullSums_empty (A : ι → Finset G) : fullSums ∅ A = {0} := by
  ext s
  constructor
  · rintro ⟨f,_,hs⟩
    exact (show (0:G) = s from by simpa only [Finset.sum_empty] using hs).symm
  · intro hs
    exact ⟨fun _ => 0,by simp,Finset.sum_empty.trans hs.symm⟩

theorem fullSums_insert (A : ι → Finset G) {J : Finset ι} {i : ι} (h : i ∉ J) :
    fullSums (insert i J) A = (A i : Set G)+fullSums J A := by
  ext x
  constructor
  · rintro ⟨f,hf,total⟩
    refine Set.mem_add.mpr ⟨f i,hf i (Finset.mem_insert_self _ _),∑ j ∈ J, f j,
      ⟨f,fun j hj => hf j (Finset.mem_insert_of_mem hj),rfl⟩,?_⟩
    exact (Finset.sum_insert h).symm.trans total
  · intro hx
    obtain ⟨a,ha,s,⟨f,hf,total⟩,rfl⟩ := Set.mem_add.mp hx
    let g := Function.update f i a
    have gmem (j : ι) (hj : j ∈ J) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun eq => h (eq ▸ hj)) ..
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simpa only [g,Function.update_self] using (Finset.mem_coe.mp ha)
      · rw [gmem j hm]
        exact hf j hm
    · rw [Finset.sum_insert h,show g i = a from Function.update_self ..]
      exact congrArg (a+·) ((Finset.sum_congr rfl gmem).trans total)

theorem fullSums_finite (J : Finset ι) (A : ι → Finset G) : (fullSums J A).Finite := by
  induction J using Finset.induction_on with
  | empty => rw [fullSums_empty]; exact finite_singleton _
  | insert i J h ih => rw [fullSums_insert A h]; exact (Finset.finite_toSet _).add ih

theorem fullSums_nonempty (J : Finset ι) (A : ι → Finset G)
    (h : ∀ i ∈ J, (A i).Nonempty) : (fullSums J A).Nonempty := by
  have ex (i : ι) : ∃ a : G, i ∈ J → a ∈ A i := by
    by_cases hi : i ∈ J
    · obtain ⟨a,ha⟩ := h i hi
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun hy => (hi hy).elim⟩
  choose a ha using ex
  exact ⟨∑ i ∈ J, a i,a,ha,rfl⟩

theorem fullSums_eq_pattern {K : AddSubgroup G} (J : Finset ι) (A : ι → Finset G)
    (p : (G ⧸ K) →₀ ℕ) (weight : patternWeight p = J.card)
    (fixed : ∀ i ∈ J, ∀ a ∈ A i, ∀ b ∈ A i, (QuotientAddGroup.mk' K) a = (QuotientAddGroup.mk' K) b)
    (hn : (patternedSums (QuotientAddGroup.mk' K) J A p).Nonempty) :
    patternedSums (QuotientAddGroup.mk' K) J A p = fullSums J A := by
  let π := QuotientAddGroup.mk' K
  have all {I : Finset ι} {f : ι → G} (sub : I ⊆ J) (e : weightPattern π I f = p) : I = J := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [← weight,← e,patternWeight_card]
  ext x
  constructor
  · rintro ⟨I,sub,f,hf,hp,hx⟩
    have eq := all sub hp
    subst I
    exact ⟨f,hf,hx⟩
  · rintro ⟨f,hf,hx⟩
    obtain ⟨s,I,sub,g,hg,hp,_⟩ := hn
    have eq := all sub hp
    subst I
    refine ⟨J,Finset.Subset.rfl,f,hf,?_,hx⟩
    exact (patternWeight_congr π J (fun i hi => fixed i hi _ (hf i hi) _ (hg i hi))).trans hp

end ParallelBases
