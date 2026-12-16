import CosetGeometry
import Mathlib.Tactic.Abel

namespace ParallelBases

open Set
open scoped Classical Pointwise

variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q]

theorem set_image_add (f : G →+ Q) (A B : Set G) :
    f '' (A+B) = f '' A+f '' B := by
  ext q
  constructor
  · rintro ⟨_,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    rw [map_add]
    exact Set.add_mem_add ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  · intro h
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp h
    exact ⟨a+b,Set.add_mem_add ha hb,map_add f a b⟩

theorem add_set_period_mono (A B : Set G) :
    periodGroup B ≤ periodGroup (A+B) := by
  intro a ha
  have act (v : G) (hv : v ∈ periodGroup B) {x : G} (hx : x ∈ A+B) :
      v+x ∈ A+B := by
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_add.mp hx
    rw [add_left_comm]
    exact Set.add_mem_add hp ((hv q).mpr hq)
  intro x
  constructor
  · intro h
    have hn := act (-a) ((periodGroup B).neg_mem ha) h
    simpa only [← add_assoc,neg_add_cancel,zero_add] using hn
  · exact act a ha

theorem translate_set_add (t : G) (A B : Set G) :
    A + (t+·) '' B = (t+·) '' (A+B) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp h
    exact ⟨a+b,Set.add_mem_add ha hb,add_left_comm _ _ _⟩
  · rintro ⟨_,h,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp h
    change t+(a+b) ∈ A+(t+·) '' B
    rw [add_left_comm]
    exact Set.add_mem_add ha ⟨b,hb,rfl⟩

theorem translate_set_card (t : G) (A : Set G) :
    ((t+·) '' A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (fun _ _ => add_left_cancel)

theorem setadd_inter_union_subset (A B : Set G) : A ∩ B + (A ∪ B) ⊆ A+B := by
  intro x h
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp h
  rcases hb with hb | hb
  · exact Set.mem_add.mpr ⟨b,hb,a,ha.2,add_comm _ _⟩
  · exact Set.add_mem_add ha.1 hb

theorem exists_shift {A B : Set G} (fA : A.Finite) (hA : 1 < A.ncard) (hB : B.Finite)
    (aper : periodGroup (A+B) = ⊥) :
    ∃ t : G, (A ∩ (t+·) '' B).Nonempty ∧ A ∩ (t+·) '' B ⊂ A := by
  obtain ⟨a,ha,a',ha',ne⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
    by_contra! all
    have single : A.Subsingleton := fun a ha b hb => all a ha b hb
    exact (((Set.ncard_le_one fA).mpr single).not_gt hA)
  have ng : a'-a ∉ periodGroup B := by
    intro hp
    have h := add_set_period_mono A B hp
    rw [aper] at h
    exact ne (sub_eq_zero.mp (show a'-a = 0 from h)).symm
  have missed : ∃ b ∈ B, a'-a+b ∉ B := by
    by_contra! no
    let t := a'-a
    have sub : (t+·) '' B ⊆ B := by
      rintro _ ⟨y,hy,rfl⟩
      exact no y hy
    have eq : (t+·) '' B = B :=
      Set.eq_of_subset_of_ncard_le sub (by rw [translate_set_card]) hB
    apply ng
    intro x
    constructor
    · intro tx
      have hx : t+x ∈ (t+·) '' B := eq.symm ▸ tx
      obtain ⟨y,hy,ey⟩ := hx
      exact (add_left_cancel ey) ▸ hy
    · exact no x
  obtain ⟨b,hb,diff⟩ := missed
  let t := a-b
  have ta : t+b = a := sub_add_cancel _ _
  have h : a ∈ A ∩ (t+·) '' B := ⟨ha,b,hb,ta⟩
  have ahead : a' ∉ (t+·) '' B := by
    rintro ⟨y,hy,eq⟩
    apply diff
    have ye : a'-a+b = y := by
      change t+y = a' at eq
      rw [← eq]
      dsimp [t]
      abel
    exact ye.symm ▸ hy
  exact ⟨t,⟨a,h⟩,Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left,fun h => ahead (show a' ∈ A ∩ _ from h.symm ▸ ha').2⟩⟩

end ParallelBases
