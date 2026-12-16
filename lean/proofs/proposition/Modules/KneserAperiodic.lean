import KneserTwoSlices

namespace ParallelBases

open Set
open scoped Pointwise Classical

def KneserAt (N : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (A B : Set G), A.Finite → B.Finite → A.Nonempty → B.Nonempty →
    (A+B).ncard+A.ncard = N →
    (saturated (periodGroup (A+B)) A).ncard+(saturated (periodGroup (A+B)) B).ncard ≤
      (A+B).ncard+Nat.card (periodGroup (A+B))

variable {G : Type} [AddCommGroup G]

theorem bottom_card : Nat.card (⊥ : AddSubgroup G) = 1 := by
  let e : (⊥ : AddSubgroup G) ≃ Unit :=
    ⟨fun _ => (),fun _ => 0,fun x => Subtype.ext (show (0:G) = x.val from (show x.val = 0 from x.property).symm),
      fun x => Subsingleton.elim _ _⟩
  rw [Nat.card_congr e]
  simp

theorem minimal_convergent {A B : Set G} (fA : A.Finite) (fB : B.Finite)
    (ex : ∃ C, isConvergent A B C) :
    ∃ C, isConvergent A B C ∧ ∀ C', isConvergent A B C' → ¬ periodGroup C' < periodGroup C := by
  let P (n : ℕ) := ∃ C, isConvergent A B C ∧ Nat.card (periodGroup C) = n
  have ep : ∃ n, P n := by
    obtain ⟨C,h⟩ := ex
    exact ⟨_,C,h,rfl⟩
  obtain ⟨C,hC,he⟩ := Nat.find_spec ep
  refine ⟨C,hC,fun C' h' le => ?_⟩
  let _ : Finite (periodGroup C) := period_finite ((fA.add fB).subset hC.1) hC.2.1
  have card := proper_subgroup_card le
  exact card.not_ge (he ▸ Nat.find_min' ep (show P (Nat.card (periodGroup C')) from ⟨C',h',rfl⟩))

theorem slice_step {A B C : Set G} (fA : A.Finite) (fB : B.Finite)
    (good : isConvergent A B C)
    (minimal : ∀ C', isConvergent A B C' → ¬ periodGroup C' < periodGroup C)
    (smaller : ∀ n < (A+B).ncard+A.ncard, KneserAt n)
    {a b : G} (missing : ∃ q ∈ addCoset (periodGroup C) (a+b), q ∉ A+B)
    (ha : (A ∩ addCoset (periodGroup C) a).Nonempty)
    (hb : (B ∩ addCoset (periodGroup C) b).Nonempty) :
    let H := periodGroup C
    let X := A ∩ addCoset H a
    let Y := B ∩ addCoset H b
    let K := periodGroup (X+Y)
    K ≤ H ∧
      (saturated H (A ∪ B)).ncard+(saturated K X).ncard+(saturated K Y).ncard <
         (saturated K (A ∪ B)).ncard+Nat.card H ∧
      X.ncard+Y.ncard ≤ (X+Y).ncard+Nat.card K ∧
      (X+Y).ncard+C.ncard ≤ (A+B).ncard := by
  let H := periodGroup C
  let X := A ∩ addCoset H a
  let Y := B ∩ addCoset H b
  let K := periodGroup (X+Y)
  have fs := fA.add fB
  have xin : X ⊆ A := Set.inter_subset_left
  have yin : Y ⊆ B := Set.inter_subset_left
  have din : X+Y ⊆ A+B := by
    intro q h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
    exact Set.add_mem_add (xin hx) (yin hy)
  have disjoint : Disjoint C (X+Y) := by
    obtain ⟨q,hq,hn⟩ := missing
    apply Set.disjoint_left.mpr
    intro x hc hd
    have hx := slice_sum_inside A B a b hd
    exact hn (good.1 (group_of_period le_rfl hc (by rwa [addCoset_equiv hx])))
  have pair := Set.ncard_union_eq disjoint (fs.subset good.1) (fs.subset din)
  have union := Set.ncard_le_ncard (Set.union_subset good.1 din) fs
  have cpositive := (Set.ncard_pos (fs.subset good.1)).mpr good.2.1
  have measure : (X+Y).ncard+X.ncard < (A+B).ncard+A.ncard := by
    have xb := Set.ncard_le_ncard xin fA
    omega
  have ind := smaller _ measure G X Y (fA.subset xin) (fB.subset yin) ha hb rfl
  have hn : (X+Y).Nonempty := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,Set.add_mem_add hx hy⟩
  have le := period_inside_coset hn (slice_sum_inside A B a b)
  have defic := slice_deficit fA fB good minimal missing ind ha hb
  have xSat := period_finite (fs.subset din) hn
  let _ : Finite K := xSat
  have xle := Set.ncard_le_ncard (subset_saturated K X) (saturated_finite K (fA.subset xin))
  have yle := Set.ncard_le_ncard (subset_saturated K Y) (saturated_finite K (fB.subset yin))
  change (saturated K X).ncard+(saturated K Y).ncard ≤ (X+Y).ncard+Nat.card K at ind
  have bounded : (X+Y).ncard+C.ncard ≤ (A+B).ncard := by
    rw [← Nat.add_comm C.ncard, ← pair]
    exact union
  exact ⟨le,defic, (Nat.add_le_add xle yle).trans ind,bounded⟩

theorem normalized_aperiodic {A B : Set G} (fA : A.Finite) (fB : B.Finite)
    (aper : periodGroup (A+B) = ⊥) (common : (A ∩ B).Nonempty) (proper : A ∩ B ⊂ A)
    (smaller : ∀ n < (A+B).ncard+A.ncard, KneserAt n) :
    A.ncard+B.ncard ≤ (A+B).ncard+1 := by
  let C₀ := A ∩ B + (A ∪ B)
  have fs := fA.add fB
  have fI := fA.subset (Set.inter_subset_left (s := A) (t := B))
  have fU := fA.union fB
  have c0sub : C₀ ⊆ A+B := setadd_inter_union_subset A B
  have nonemptyU : (A ∪ B).Nonempty :=
    common.mono (Set.inter_subset_left.trans Set.subset_union_left)
  have n0 : C₀.Nonempty := by
    obtain ⟨x,hx⟩ := common
    exact ⟨x+x,Set.add_mem_add hx (Or.inl hx.1)⟩
  have c0small : C₀.ncard+(A ∩ B).ncard < (A+B).ncard+A.ncard :=
    Nat.add_lt_add_of_le_of_lt (Set.ncard_le_ncard c0sub fs) (Set.ncard_lt_ncard proper fA)
  have conv0 : isConvergent A B C₀ := by
    refine ⟨c0sub,n0,?_⟩
    have step := smaller _ c0small G (A ∩ B) (A ∪ B) fI fU common nonemptyU rfl
    have f := period_finite (fs.subset c0sub) n0
    let _ : Finite (periodGroup C₀) := f
    have le := Set.ncard_le_ncard (subset_saturated (periodGroup C₀) (A ∩ B))
      (saturated_finite (periodGroup C₀) fI)
    exact (Nat.add_le_add_right le _).trans step
  obtain ⟨C,good,minimal⟩ := minimal_convergent fA fB ⟨C₀,conv0⟩
  let H := periodGroup C
  let _ : Finite H := period_finite (fs.subset good.1) good.2.1
  have split := Set.ncard_union_add_ncard_inter A B fA fB
  by_cases isbot : H = ⊥
  · have prop := good.2.2
    change (A ∩ B).ncard+(saturated H (A ∪ B)).ncard ≤ C.ncard+Nat.card H at prop
    rw [isbot,saturated_bot,bottom_card] at prop
    have le := Set.ncard_le_ncard good.1 fs
    omega
  by_contra! bad
  obtain ⟨g,hg,q,hq,hno⟩ := coset_no_period aper isbot
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hg
  have miss : ∃ q ∈ addCoset H (a+b), q ∉ A+B := ⟨q,hq,hno⟩
  let A₁ := A ∩ addCoset H a
  let A₂ := A ∩ addCoset H b
  let B₁ := B ∩ addCoset H b
  let B₂ := B ∩ addCoset H a
  let K₁ := periodGroup (A₁+B₁)
  let K₂ := periodGroup (A₂+B₂)
  obtain ⟨l1,def1,r1,s1⟩ := slice_step fA fB good minimal smaller miss
    ⟨a,ha,self_mem_addCoset H a⟩ ⟨b,hb,self_mem_addCoset H b⟩
  obtain ⟨a2,b2,ne⟩ := deficit_forces_both fA fB l1 ha hb def1
  have miss' : ∃ q ∈ addCoset H (b+a), q ∉ A+B := by rwa [add_comm b a]
  obtain ⟨l2,def2,r2,s2⟩ := slice_step fA fB good minimal smaller miss' a2 b2
  have d1 : A₁.ncard+B₁.ncard+Nat.card K₁ ≤ Nat.card H := strict_slice_round fA fB l1 def1
  have d2 : A₂.ncard+B₂.ncard+Nat.card K₂ ≤ Nat.card H := strict_slice_round fA fB l2 def2
  let U := addCoset H a \ (A₁ ∪ B₂)
  let V := addCoset H b \ (A₂ ∪ B₁)
  have holes : U.ncard+V.ncard+(A ∪ B).ncard ≤ (saturated H (A ∪ B)).ncard :=
    raw_slice_holes fA fB ha hb ne
  have cov₁ : Nat.card H ≤ A₁.ncard+B₂.ncard+U.ncard :=
    finite_addCoset_filled Set.inter_subset_right Set.inter_subset_right
  have cov₂ : Nat.card H ≤ A₂.ncard+B₁.ncard+V.ncard :=
    finite_addCoset_filled Set.inter_subset_right Set.inter_subset_right
  change A₁.ncard+B₁.ncard ≤ (A₁+B₁).ncard+Nat.card K₁ at r1
  change A₂.ncard+B₂.ncard ≤ (A₂+B₂).ncard+Nat.card K₂ at r2
  change (A₁+B₁).ncard+C.ncard ≤ (A+B).ncard at s1
  change (A₂+B₂).ncard+C.ncard ≤ (A+B).ncard at s2
  have hgood : (A ∩ B).ncard+(saturated H (A ∪ B)).ncard ≤ C.ncard+Nat.card H := good.2.2
  have p1 : U.ncard+V.ncard+A₁.ncard+B₁.ncard < Nat.card H+Nat.card K₁ := by omega
  have p2 : U.ncard+V.ncard+A₂.ncard+B₂.ncard < Nat.card H+Nat.card K₂ := by omega
  exact gap_arith d1 d2 p1 p2 cov₁ cov₂

end ParallelBases
