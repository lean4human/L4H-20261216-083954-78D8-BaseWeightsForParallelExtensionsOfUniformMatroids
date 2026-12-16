import SliceCombination

namespace ParallelBases

open Set Finset
open scoped Pointwise Classical BigOperators

variable {G : Type} [AddCommGroup G]

theorem saturation_idem_le {L H : AddSubgroup G} (le : L ≤ H) (X : Set G) :
    saturated H (saturated L X) = saturated H X := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha,h⟩ := saturated_mem.mp hx
    obtain ⟨b,hb,hh⟩ := saturated_mem.mp ha
    exact saturated_mem.mpr ⟨b,hb,by simpa only [sub_add_sub_cancel] using H.add_mem h (le hh)⟩
  · exact saturated_mono le_rfl (subset_saturated L X)

theorem saturated_subset_of_period {L : AddSubgroup G} {X Y : Set G}
    (le : L ≤ periodGroup Y) (sub : X ⊆ Y) : saturated L X ⊆ Y := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := saturated_mem.mp hx
  exact group_of_period le (sub hy) (mem_addCoset.mpr eq)

theorem period_saturate_pair {L : AddSubgroup G} (A B T : Set G) :
    periodGroup (saturated L (A+B)) ≤ periodGroup (saturated L (A+B+T)) := by
  rw [add_comm (A+B) T,saturated_add_right L T (A+B)]
  exact add_set_period_mono T _

theorem saturation_sum_pair (L : AddSubgroup G) (X Y : Set G) :
    saturated L X+saturated L Y = saturated L (X+Y) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
    obtain ⟨u,hu,he⟩ := saturated_mem.mp hx
    obtain ⟨v,hv,hf⟩ := saturated_mem.mp hy
    exact saturated_mem.mpr ⟨u+v,Set.add_mem_add hu hv,by
      rw [add_sub_add_comm]; exact L.add_mem he hf⟩
  · intro h
    obtain ⟨t,ht,eq⟩ := saturated_mem.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp ht
    exact Set.mem_add.mpr ⟨x,subset_saturated L X hx,z-x,
      saturated_mem.mpr ⟨y,hy,by rwa [sub_sub]⟩,by rw [add_comm,sub_add_cancel]⟩

theorem saturated_pair_kneser {L M : AddSubgroup G} [Finite L] [Finite M]
    {X Y : Set G} (xf : X.Finite) (yf : Y.Finite) (xn : X.Nonempty) (yn : Y.Nonempty)
    (le : periodGroup (saturated L (X+Y)) ≤ M) :
    (saturated L X).ncard+(saturated L Y).ncard ≤ (saturated L (X+Y)).ncard+Nat.card M := by
  let P := saturated L X
  let Q := saturated L Y
  let C := P+Q
  let H := periodGroup C
  have hc : C = saturated L (X+Y) := saturation_sum_pair L X Y
  have hh : H ≤ M := by
    change periodGroup C ≤ M
    rwa [hc]
  let _ : Finite H := Finite.of_injective
    (fun t : H => (⟨t.val,hh t.property⟩ : M))
    (fun _ _ e => Subtype.ext (congrArg (fun t : M => t.val) e))
  have h := kneser (saturated_finite L xf) (saturated_finite L yf)
    (xn.mono (subset_saturated L X)) (yn.mono (subset_saturated L Y))
  have m := Nat.card_le_card_of_injective
    (fun t : H => (⟨t.val,hh t.property⟩ : M))
    (fun _ _ e => Subtype.ext (congrArg (fun t : M => t.val) e))
  have hp := Set.ncard_le_ncard (subset_saturated H P) (saturated_finite H (saturated_finite L xf))
  have hq := Set.ncard_le_ncard (subset_saturated H Q) (saturated_finite H (saturated_finite L yf))
  change (saturated H P).ncard+(saturated H Q).ncard ≤ C.ncard+Nat.card H at h
  change P.ncard+Q.ncard ≤ _
  rw [← hc]
  omega

end ParallelBases
