module

public import FiveMinus.PlaneMapGraph
public import TauCeti.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

/-! Short cycles separate the angular sectors between their two darts at
a vertex. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm Finset TauCeti
open scoped Classical

variable {D : Type*} {M : RotationSystem D} [Fintype D]

namespace Cycle

variable {I : Type*} [Fintype I] (C : M.Cycle I)

theorem rimLeft_image (S : M.Sphere) (i : I) {v : (C.leftSide i).Vertex}
    (hv : v ∈ (C.leftDisc S i).rim) :
    C.sideVertex (C.cut.component (C.leftRim i)) v ∈ Set.range (M.tail ∘ C.forward) := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
  have hf := (C.cut.restrict_face_eq_iff (C.cut.component (C.leftRim i))).mp d.property
  obtain ⟨j, hj⟩ := (C.leftRim_face_iff i).mp hf
  refine ⟨j, ?_⟩
  have htail := C.sideVertex_tail (C.cut.component (C.leftRim i)) d.val
  exact (congrArg (fun e => M.tail (C.originalDart e)) hj).trans htail.symm

theorem rimRight_image (S : M.Sphere) (i : I) {v : (C.rightSide i).Vertex}
    (hv : v ∈ (C.rightDisc S i).rim) :
    C.sideVertex (C.cut.component (C.rightRim i)) v ∈ Set.range (M.tail ∘ C.forward) := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
  have hf := (C.cut.restrict_face_eq_iff (C.cut.component (C.rightRim i))).mp d.property
  obtain ⟨j, hj⟩ := (C.rightRim_face_iff i).mp hf
  refine ⟨C.next j, ?_⟩
  have htail := C.sideVertex_tail (C.cut.component (C.rightRim i)) d.val
  exact ((C.path j).symm.trans (congrArg (fun e => M.tail (C.originalDart e)) hj)).trans htail.symm

theorem positiveLeft_of_head (S : M.Sphere) (i : I) {d : D}
    (hside : C.cut.component (.inl d) = C.cut.component (C.leftRim i))
    (hoff : M.head d ∉ Set.range (M.tail ∘ C.forward)) : 0 < (C.leftDisc S i).order := by
  let e : C.cut.ComponentDarts (C.cut.component (C.leftRim i)) := ⟨.inl d, hside⟩
  let v := (C.leftSide i).head e
  refine Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro hv
  apply hoff
  have h := C.rimLeft_image S i hv
  have he : C.sideVertex (C.cut.component (C.leftRim i)) v = M.head d :=
    C.sideVertex_head (C.cut.component (C.leftRim i)) e
  exact he ▸ h

theorem positiveRight_of_head (S : M.Sphere) (i : I) {d : D}
    (hside : C.cut.component (.inl d) = C.cut.component (C.rightRim i))
    (hoff : M.head d ∉ Set.range (M.tail ∘ C.forward)) : 0 < (C.rightDisc S i).order := by
  let e : C.cut.ComponentDarts (C.cut.component (C.rightRim i)) := ⟨.inl d, hside⟩
  let v := (C.rightSide i).head e
  refine Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro hv
  apply hoff
  have h := C.rimRight_image S i hv
  have he : C.sideVertex (C.cut.component (C.rightRim i)) v = M.head d :=
    C.sideVertex_head (C.cut.component (C.rightRim i)) e
  exact he ▸ h

omit [Fintype D] in
theorem left_turn_side (i : I) :
    C.cut.component (.inl (M.rot (C.forward i))) = C.cut.component (C.leftRim i) := by
  rw [← C.cutRot_left]
  exact C.cut.component_eq_rot _

omit [Fintype D] in
theorem right_turn_side (i : I) :
    C.cut.component (.inl (M.rot (C.incoming i))) = C.cut.component (C.rightRim i) := by
  unfold incoming
  rw [← C.cutRot_right]
  exact (C.cut.component_eq_rot _).trans
    (C.cut.same_component_of_sameFace (C.rightRim_sameFace (C.next.symm i) i))

omit [Fintype D] in
theorem noncycle_step_same_side {d : D} (hf : d ∉ Set.range C.forward)
    (hi : d ∉ Set.range C.incoming) :
    C.cut.component (.inl (M.rot d)) = C.cut.component (.inl d) := by
  rw [← C.cutRot_other' hf hi]
  exact C.cut.component_eq_rot _

omit [Fintype D] in
theorem spoke_off_cycle {d : D} (i : I) (ht : M.tail d = M.tail (C.forward i))
    (hf : d ≠ C.forward i) (hi : d ≠ C.incoming i) :
    d ∉ Set.range C.forward ∧ d ∉ Set.range C.incoming := by
  constructor
  · rintro ⟨j, rfl⟩
    exact hf (congrArg C.forward (C.distinct ht))
  · rintro ⟨j, rfl⟩
    rw [C.tail_incoming] at ht
    exact hi (congrArg C.incoming (C.distinct ht))

end Cycle

/-- The smaller area bound implies that a short cycle through an interior
vertex has a side containing no vertices off the cycle. -/
def EmptySideThrough (M : RotationSystem D) (S : M.Sphere) (v : M.Vertex) : Prop :=
  ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I),
    Fintype.card I ≤ 4 → M.tail (C.forward i) = v →
    (C.leftDisc S i).order = 0 ∨ (C.rightDisc S i).order = 0

/-- The five outgoing spokes in their vertex rotation. Positions zero and
two are the flanks of the splitting position at one. -/
structure FiveSpokes (M : RotationSystem D) where
  spoke : Fin 5 ↪ D
  next : ∀ i, M.rot (spoke i) = spoke (i + 1)
  distinctHeads : Function.Injective (M.head ∘ spoke)
  central : ∀ i, M.tail (spoke i) = M.tail (spoke 0)
  noLoop : ∀ i, M.head (spoke i) ≠ M.tail (spoke 0)

namespace FiveSpokes

variable (L : FiveSpokes M)

def center : M.Vertex := M.tail (L.spoke 0)
def neighbor (i : Fin 5) : M.Vertex := M.head (L.spoke i)

omit [Fintype D] in
theorem neighbor_ne {i j : Fin 5} (h : i ≠ j) : L.neighbor i ≠ L.neighbor j :=
  fun he => h (L.distinctHeads he)

omit [Fintype D] in
theorem spoke_ne {i j : Fin 5} (h : i ≠ j) : L.spoke i ≠ L.spoke j :=
  fun he => h (L.spoke.injective he)

theorem no_cut_between_flanks (S : M.Sphere) {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hShort : Fintype.card I ≤ 4) (hFirst : C.forward i = L.spoke 0)
    (hLast : C.incoming i = L.spoke 2)
    (hLeft : L.neighbor 1 ∉ Set.range (M.tail ∘ C.forward))
    (hRight : L.neighbor 3 ∉ Set.range (M.tail ∘ C.forward) ∨
      L.neighbor 4 ∉ Set.range (M.tail ∘ C.forward))
    (hEmpty : EmptySideThrough M S L.center) : False := by
  have hl := C.left_turn_side i
  rw [hFirst, L.next 0] at hl
  have hr := C.right_turn_side i
  rw [hLast, L.next 2] at hr
  have hlpos := C.positiveLeft_of_head S i hl hLeft
  have hrpos : 0 < (C.rightDisc S i).order := by
    rcases hRight with h | h
    · exact C.positiveRight_of_head S i hr h
    · obtain ⟨hf, hi⟩ := C.spoke_off_cycle i (d := L.spoke 3)
        ((L.central 3).trans (congrArg M.tail hFirst).symm)
        (by rw [hFirst]; exact L.spoke_ne (by decide)) (by rw [hLast]; exact L.spoke_ne (by decide))
      have hr' := C.noncycle_step_same_side hf hi
      rw [L.next 3] at hr'
      exact C.positiveRight_of_head S i (hr'.trans hr) h
  rcases hEmpty C i hShort (congrArg M.tail hFirst) with h | h
  · omega
  · omega

end FiveSpokes

/-- Form a short simple cycle from directed sides in cyclic order. -/
def Cycle.ofShortDarts {n : ℕ} (length : 3 ≤ n)
    (forward : Fin n → D) (distinct : Function.Injective (M.tail ∘ forward))
    (chain : ∀ i, M.head (forward i) = M.tail (forward (finRotate n i)))
    (noTwo : ∀ i, finRotate n (finRotate n i) ≠ i) : M.Cycle (Fin n) where
  next := finRotate n
  next_connected := fun i j => TauCeti.isCycleOn_finRotate.2 (Set.mem_univ i) (Set.mem_univ j)
  length := by simpa using length
  forward := ⟨forward, fun _ _ he => distinct (congrArg M.tail he)⟩
  distinct := distinct
  path := chain
  noReverse := by
    intro i j he
    change forward i = M.rev (forward j) at he
    have h₁ : i = finRotate n j := distinct (by
      change M.tail (forward i) = M.tail (forward (finRotate n j))
      rw [he, ← chain j]
      rfl)
    have h₂ : j = finRotate n i := distinct (by
      change M.tail (forward j) = M.tail (forward (finRotate n i))
      rw [← chain i, he, head, M.rev_invol])
    exact noTwo i (by rw [← h₂, ← h₁])

end FiveMinus.PlaneMap.RotationSystem
