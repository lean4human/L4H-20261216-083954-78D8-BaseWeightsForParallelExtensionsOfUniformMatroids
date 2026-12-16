import QuotientSets
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

namespace ParallelBases

open Set Finset
open scoped Classical Pointwise BigOperators

variable {G : Type} [AddCommGroup G]

def periodGroup (S : Set G) : AddSubgroup G where
  carrier := {a | ∀ x, a+x ∈ S ↔ x ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [add_assoc,ha (b+x),hb x]
  neg_mem' := by
    intro a ha x
    have h := ha (-a+x)
    simpa only [← add_assoc,add_neg_cancel,zero_add] using h.symm

theorem isPeriodGroup (S : Set G) : periods369 S (periodGroup S) := fun _ => Iff.rfl

theorem translate_image (t : G) (A : Finset G) :
    (↑(A.image (t+·)) : Set G) = (t+·) '' (↑A : Set G) := by
  ext x
  exact Finset.mem_image

theorem translate_card (t : G) (A : Finset G) : (A.image (t+·)).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ => add_left_cancel)

theorem period_translate (t : G) (S : Set G) : periodGroup ((t+·) '' S) = periodGroup S := by
  have mem (x : G) : x ∈ (t+·) '' S ↔ x-t ∈ S := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [add_sub_cancel_left] using hy
    · intro h
      exact ⟨x-t,h,by change t+(x-t) = x; rw [add_comm,sub_add_cancel]⟩
  ext a
  change (∀ x, a+x ∈ (t+·) '' S ↔ x ∈ (t+·) '' S) ↔ _
  simp only [mem,add_sub_assoc]
  constructor
  · intro h x
    simpa only [add_sub_cancel_right] using h (x+t)
  · intro h x
    exact h (x-t)

theorem period_sum_mono (A B : Finset G) :
    periodGroup (↑B : Set G) ≤ periodGroup (↑(A+B) : Set G) := by
  intro a ha
  change ∀ x, a+x ∈ (A+B) ↔ x ∈ A+B
  have carry (v : G) (hv : v ∈ periodGroup (↑B : Set G)) :
      ∀ x, x ∈ A+B → v+x ∈ A+B := by
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp hx
    have mem : v+q ∈ B := (hv q).mpr hq
    exact Finset.mem_add.mpr ⟨p,hp,v+q,mem,by rw [add_left_comm]⟩
  intro x
  constructor
  · intro h
    have hn := carry (-a) ((periodGroup (↑B : Set G)).neg_mem ha) (a+x) h
    simpa only [← add_assoc,neg_add_cancel,zero_add] using hn
  · exact carry a ha x

theorem period_finite {S : Set G} (hs : S.Finite) (nonempty : S.Nonempty) :
    Finite (periodGroup S) := by
  obtain ⟨a,ha⟩ := nonempty
  let _ : Finite S := hs
  let f (p : periodGroup S) : S := ⟨p.val+a,(p.property a).mpr ha⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)))

theorem period_nonempty_sum {A B : Finset G} (ha : A.Nonempty) (hb : B.Nonempty) :
    (A+B).Nonempty := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩⟩

theorem period_nontrivial_card {H : AddSubgroup G} [Finite H] (ne : H ≠ ⊥) :
    1 < Nat.card H := by
  obtain ⟨h,hH,h0⟩ : ∃ h ∈ H, h ≠ (0:G) := by
    by_contra! all
    apply ne
    exact le_antisymm (fun x hx => all x hx) bot_le
  let _ : Nontrivial H := ⟨⟨⟨h,hH⟩,0,fun h => h0 (congrArg Subtype.val h)⟩⟩
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end ParallelBases
