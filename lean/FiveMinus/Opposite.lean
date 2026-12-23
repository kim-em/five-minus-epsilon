module

public import FiveMinus.DiscFrame
public import FiveMinus.Mirror

@[expose] public section

/-! The two sides of a cycle have the same boundary names in opposite order. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Cycle
open SimpleGraph
open scoped Classical
universe u v
variable {D : Type u} {I : Type v} [Fintype D] [Fintype I] {M : RotationSystem D}
  (C : M.Cycle I) (h : M.Sphere) (i : I)

abbrev LSide := C.cut.component (C.leftRim i)
abbrev RSide := C.cut.component (C.rightRim i)

abbrev Len := (C.leftDisc h i).rimLength

theorem has_index (a : Fin (C.Len h i)) :
    ∃ j, C.leftRim j = ((C.leftDisc h i).dart a).val :=
  (C.leftRim_face_iff i).mp ((C.cut.restrict_face_eq_iff _).mp ((C.leftDisc h i).dart_face a))

def index (a : Fin (C.Len h i)) := (C.has_index h i a).choose

theorem index_spec (a : Fin (C.Len h i)) :
    C.leftRim (C.index h i a) = ((C.leftDisc h i).dart a).val :=
  (C.has_index h i a).choose_spec

theorem index_inj : Function.Injective (C.index h i) := by
  intro a b e
  apply (C.leftDisc h i).dart.injective
  apply Subtype.ext
  rw [← C.index_spec h i a, ← C.index_spec h i b, e]

theorem index_next (a b : Fin (C.Len h i)) (e : a.val + 1 = b.val) :
    C.next (C.index h i a) = C.index h i b := by
  have step : C.cut.facePerm ((C.leftDisc h i).dart a).val =
      ((C.leftDisc h i).dart b).val := congrArg Subtype.val ((C.leftDisc h i).next_dart a b e)
  rw [← C.index_spec h i a, ← C.index_spec h i b, facePerm_cut, cutFace_left] at step
  exact Sum.inl.inj (Sum.inr.inj step)

def opp (a : Fin (C.Len h i)) : C.cut.ComponentDarts (C.RSide i) :=
  ⟨C.rightRim (C.next.symm (C.index h i a)),
    C.cut.same_component_of_sameFace (C.rightRim_sameFace _ _)⟩

theorem opp_tail (a : Fin (C.Len h i)) :
    C.sideVertex (C.RSide i) ((C.rightSide i).tail (C.opp h i a)) =
      M.tail (C.forward (C.index h i a)) := by
  change M.tail (C.forward (C.next (C.next.symm (C.index h i a)))) = _
  rw [C.next.apply_symm_apply]

theorem left_tail (a : Fin (C.Len h i)) :
    C.sideVertex (C.LSide i) ((C.leftDisc h i).boundaryVertex a) =
      M.tail (C.forward (C.index h i a)) := by
  change C.originalTail ((C.leftDisc h i).dart a).val = _
  rw [← C.index_spec h i a]
  exact C.tail_incoming _

def oppositeBoundary : Fin (C.Len h i) ↪ (C.rightSide i).Vertex where
  toFun a := (C.rightSide i).tail (C.opp h i a)
  inj' := by
    intro a b e
    have eq := congrArg (C.sideVertex (C.RSide i)) e
    rw [C.opp_tail h i a, C.opp_tail h i b] at eq
    exact C.index_inj h i (C.distinct eq)

def oppositeFront : (C.rightSide i).Front (C.Len h i) where
  sphere := (C.rightDisc h i).sphere
  length := (C.leftDisc h i).length
  dart := ⟨fun a => C.opp h i a.rev, fun _ _ e =>
    Fin.rev_injective ((C.oppositeBoundary h i).injective (congrArg (C.rightSide i).tail e))⟩
  next_dart := by
    intro a b e
    have hn := C.index_next h i b.rev a.rev (by simp only [Fin.val_rev]; omega)
    apply Subtype.ext
    change C.cut.facePerm (C.rightRim (C.next.symm (C.index h i a.rev))) =
      C.rightRim (C.next.symm (C.index h i b.rev))
    rw [facePerm_cut, cutFace_right]
    rw [← hn, C.next.symm_apply_apply]
  inj := fun _ _ e => Fin.rev_injective ((C.oppositeBoundary h i).injective e)

def oppositeFrame : Book.Frame.{max u v} (C.rightSide i).underlyingGraph
    (C.oppositeBoundary h i) := by
  have eq : (C.oppositeFront h i).boundaryVertex ∘ Fin.rev = C.oppositeBoundary h i := by
    funext a
    change (C.oppositeBoundary h i) a.rev.rev = _
    rw [Fin.rev_rev]
  exact eq ▸ (C.oppositeFront h i).frame.mirror

end FiveMinus.PlaneMap.RotationSystem.Cycle
