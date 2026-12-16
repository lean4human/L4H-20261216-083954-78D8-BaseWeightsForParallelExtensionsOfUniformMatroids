import PatternFeasibility
import Mathlib.Algebra.Group.Pointwise.Set.Finite

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {ι G Q R : Type} [AddCommGroup G]

theorem pattern_cut {label : G → Q} {refineLabel : G → R} {coarse : R → Q}
    (comm : ∀ g, coarse (refineLabel g) = label g) {J : Finset ι} {A : ι → Finset G}
    {p : Q →₀ ℕ} {x : G} (hx : x ∈ patternedSums label J A p) :
    ∃ q : R →₀ ℕ, x ∈ patternedSums refineLabel J A q ∧
      patternedSums refineLabel J A q ⊆ patternedSums label J A p ∧
      Finsupp.mapDomain coarse q = p := by
  obtain ⟨I,hI,f,hf,hp,hs⟩ := hx
  let q := weightPattern refineLabel I f
  have e : (coarse ∘ refineLabel) = label := funext comm
  have eq : Finsupp.mapDomain coarse q = p := by
    rw [show q = weightPattern refineLabel I f from rfl,weightPattern_map,e]
    exact hp
  refine ⟨q,⟨I,hI,f,hf,rfl,hs⟩,?_,eq⟩
  intro s sm
  have sub := pattern_refinement coarse refineLabel J q sm
  rwa [e,eq] at sub

theorem pattern_replace {label : G → Q} {A : ι → Finset G} {J : Finset ι}
    {p : Q →₀ ℕ} {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    {a b : G} (ha : a ∈ A i) (hb : b ∈ A j) :
    ({a+b} : Set G) + patternedSums label ((J.erase i).erase j) A p ⊆
      patternedSums label J A (Finsupp.single (label a) 1 + Finsupp.single (label b) 1 + p) := by
  rintro x hx
  obtain ⟨t,ht,s,hs,rfl⟩ := Set.mem_add.mp hx
  have e : t = a+b := ht
  subst t
  have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have mem := index_insert_pattern label hi ha (index_insert_pattern label hj' hb hs)
  simpa only [add_assoc] using mem

theorem pattern_saturate_finite {H K : AddSubgroup G} (le : H ≤ K) [Finite H]
    (J : Finset ι) (A : ι → Finset G) (p : (G ⧸ K) →₀ ℕ) :
    let A' (i : ι) := (saturated_finite H (Finset.finite_toSet (A i))).toFinset
    patternedSums (QuotientAddGroup.mk' K) J A' p =
      saturated H (patternedSums (QuotientAddGroup.mk' K) J A p) ∩
        (if patternWeight p = 0 then {0} else Set.univ) := by
  dsimp only
  let π := QuotientAddGroup.mk' K
  let A' (i : ι) := (saturated_finite H (Finset.finite_toSet (A i))).toFinset
  have mem (i : ι) (g : G) : g ∈ A' i ↔ ∃ y ∈ A i, g-y ∈ H := by
    rw [show g ∈ A' i ↔ g ∈ saturated H (↑(A i) : Set G) from Set.Finite.mem_toFinset _]
    exact saturated_mem
  ext x
  change x ∈ patternedSums (⇑π) J A' p ↔ _
  constructor
  · rintro ⟨I,sub,f,hf,pat,sum⟩
    have pos (i : ι) : ∃ y, i ∈ I → y ∈ A i ∧ f i-y ∈ H := by
      by_cases hi : i ∈ I
      · obtain ⟨y,hy,h⟩ := (mem i (f i)).mp (hf i hi)
        exact ⟨y,fun _ => ⟨hy,h⟩⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose g hg using pos
    have label (i : ι) (hi : i ∈ I) : π (f i) = π (g i) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (le (hg i hi).2)
    refine ⟨saturated_mem.mpr ⟨∑ i ∈ I, g i,⟨I,sub,g,fun i hi => (hg i hi).1,
      (patternWeight_congr _ _ label).symm.trans pat,rfl⟩,?_⟩,?_⟩
    · rw [← sum,← Finset.sum_sub_distrib]
      exact H.sum_mem (fun i hi => (hg i hi).2)
    · by_cases zero : patternWeight p = 0
      · rw [ite_eq_left zero]
        have h : I.card = 0 := by rw [← patternWeight_card (⇑π) I f,pat,zero]
        simpa [Finset.card_eq_zero.mp h] using sum.symm
      · simp [zero]
  · rintro ⟨hx,caseZero⟩
    obtain ⟨s,⟨I,sub,f,hf,pat,sum⟩,diff⟩ := saturated_mem.mp hx
    by_cases zero : patternWeight p = 0
    · have xz : x = 0 := by simpa [zero] using caseZero
      have h : I.card = 0 := by rw [← patternWeight_card (⇑π) I f,pat,zero]
      subst x
      refine ⟨∅,Finset.empty_subset _,f,by simp,?_,Finset.sum_empty⟩
      rw [Finset.card_eq_zero.mp h] at pat
      exact pat
    · have pos : 0 < I.card := by
        rw [← patternWeight_card (⇑π) I f,pat]
        exact Nat.pos_of_ne_zero zero
      obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
      let g := Function.update f i ((x-s)+f i)
      have same (j : ι) (hj : j ≠ i) : g j = f j := Function.update_of_ne hj ..
      have changei : g i = (x-s)+f i := Function.update_self ..
      refine ⟨I,sub,g,?_,?_,?_⟩
      · intro j hj
        apply (mem j (g j)).mpr
        refine ⟨f j,hf j hj,?_⟩
        by_cases eq : j = i
        · subst j
          simpa only [changei,add_sub_cancel_right] using diff
        · rw [same j eq,sub_self]
          exact H.zero_mem
      · refine (patternWeight_congr _ _ (fun j _ => ?_)).trans pat
        by_cases eq : j = i
        · subst j
          rw [changei,map_add,(show π (x-s) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (le diff)),zero_add]
        · rw [same j eq]
      · change ∑ j ∈ I, Function.update f i ((x-s)+f i) j = x
        rw [Finset.sum_update_of_mem hi]
        have eq := Finset.sum_erase_add I f hi
        rw [Finset.sdiff_singleton_eq_erase]
        rw [show (x-s+f i)+(∑ j ∈ I.erase i, f j) =
            (x-s)+((∑ j ∈ I.erase i, f j)+f i) by abel]
        rw [eq,sum,sub_add_cancel]

end ParallelBases
