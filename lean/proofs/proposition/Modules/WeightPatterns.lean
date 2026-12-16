import Kneser
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {ι G Q R : Type} [AddCommGroup G]

noncomputable def weightPattern (label : G → Q) (I : Finset ι) (f : ι → G) : Q →₀ ℕ :=
  ∑ i ∈ I, Finsupp.single (label (f i)) 1

noncomputable def patternWeight (p : Q →₀ ℕ) : ℕ := p.sum (fun _ k => k)

def patternedSums (label : G → Q) (J : Finset ι) (A : ι → Finset G) (p : Q →₀ ℕ) : Set G :=
  {s | ∃ I ⊆ J, ∃ f : ι → G, (∀ i ∈ I, f i ∈ A i) ∧
    weightPattern label I f = p ∧ ∑ i ∈ I, f i = s}

omit [AddCommGroup G] in theorem patternWeight_congr (label : G → Q) (I : Finset ι) {f g : ι → G}
    (h : ∀ i ∈ I, label (f i) = label (g i)) :
    weightPattern label I f = weightPattern label I g :=
  Finset.sum_congr rfl (fun i hi => by rw [h i hi])

omit [AddCommGroup G] in theorem patternWeight_card (label : G → Q) (I : Finset ι) (f : ι → G) :
    patternWeight (weightPattern label I f) = I.card := by
  simp only [patternWeight,weightPattern]
  rw [← Finsupp.sum_finsetSum_index (h := fun (_ : Q) k => k) (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

omit [AddCommGroup G] in theorem weightPattern_map (q : Q → R) (label : G → Q) (I : Finset ι) (f : ι → G) :
    Finsupp.mapDomain q (weightPattern label I f) = weightPattern (q ∘ label) I f := by
  change (Finsupp.mapDomain.addMonoidHom q) (∑ i ∈ I, Finsupp.single (label (f i)) 1) = _
  rw [map_sum]
  unfold weightPattern
  exact Finset.sum_congr rfl (fun _ _ => Finsupp.mapDomain_single)

omit [AddCommGroup G] in theorem weightPattern_erase (label : G → Q) (I : Finset ι) (f : ι → G) {i : ι} (hi : i ∈ I) :
    weightPattern label (I.erase i) f + Finsupp.single (label (f i)) 1 = weightPattern label I f :=
  Finset.sum_erase_add I (fun j => Finsupp.single (label (f j)) 1) hi

theorem pattern_subsums {A B : ι → Finset G} (label : G → Q) (J : Finset ι) (p : Q →₀ ℕ)
    (h : ∀ i ∈ J, A i ⊆ B i) : patternedSums label J A p ⊆ patternedSums label J B p := by
  rintro s ⟨I,hI,f,hf,eq,sum⟩
  exact ⟨I,hI,f,fun i hi => h i (hI hi) (hf i hi),eq,sum⟩

theorem pattern_refinement {A : ι → Finset G} (q : Q → R) (label : G → Q) (J : Finset ι)
    (p : Q →₀ ℕ) :
    patternedSums label J A p ⊆ patternedSums (q ∘ label) J A (Finsupp.mapDomain q p) := by
  rintro s ⟨I,hI,f,hf,eq,sum⟩
  exact ⟨I,hI,f,hf,(weightPattern_map q label I f).symm.trans (congrArg (Finsupp.mapDomain q) eq),sum⟩

omit [AddCommGroup G] in theorem constant_pattern (I : Finset ι) (f : ι → G) :
    weightPattern (fun _ => ()) I f = Finsupp.single () I.card := by
  unfold weightPattern
  change (∑ _ ∈ I, Finsupp.singleAddHom () 1) = Finsupp.singleAddHom () I.card
  rw [← map_sum]
  simp

theorem patternedSums_constant {m k : ℕ} (A : Fin m → Finset G) :
    patternedSums (fun _ => ()) Finset.univ A (Finsupp.single () k) = selectedSums k A := by
  ext s
  constructor
  · rintro ⟨I,_,f,hf,eq,sum⟩
    have card : I.card = k := by
      simpa [constant_pattern] using congrFun (congrArg DFunLike.coe eq) ()
    exact ⟨I,card,f,hf,sum⟩
  · rintro ⟨I,rfl,f,hf,sum⟩
    exact ⟨I,Finset.subset_univ _,f,hf,constant_pattern I f,sum⟩

end ParallelBases
