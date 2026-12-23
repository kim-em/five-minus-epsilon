module

public import FiveMinus.PlaneMapLift

@[expose] public section

/-! A cycle in the interior of a cut disc encloses the same faces in the host. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Cycle

open Equiv Equiv.Perm
open scoped Classical

universe u v w

variable {D : Type u} [Fintype D] {M : RotationSystem D}
variable {I : Type v} [Fintype I] (C : M.Cycle I) (hM : M.Sphere) (i : I)
variable {J : Type w} [Fintype J]


variable (B : (C.leftSide i).Cycle J) (j : J)

/-- View a cycle in the left cut disc as a cycle in the original map. -/
abbrev liftLeftCycle : M.Cycle J :=
  C.liftSideCycle hM (C.cut.component (C.leftRim i)) B

private theorem reversed_offCycle {X : Type*} {N : RotationSystem X} (K : N.Cycle J)
    {x : X} (hx : x ∉ Set.range K.forward) (hy : N.rev x ∉ Set.range K.forward) :
    K.cut.component (.inl (N.rev x)) = K.cut.component (.inl x) := by
  have h := K.cut.component_eq_rev (.inl x)
  change K.cut.component (K.cutRev (.inl x)) = _ at h
  rwa [K.cutRev_other hx hy] at h

private def nestedLabel (x : D) : Prop :=
  ∃ hx : C.cut.component (.inl x) = C.cut.component (C.leftRim i),
    B.cut.component (.inl ⟨.inl x, hx⟩) = B.cut.component (B.leftRim j)

omit [Fintype D] in
private theorem nestedLabel_facePerm (x : D) :
    nestedLabel C i B j (M.facePerm x) ↔ nestedLabel C i B j x := by
  have hx := C.cut.component_eq_facePerm (.inl x)
  rw [C.facePerm_cut, C.cutFace_old] at hx
  have step (p : C.cut.component (.inl x) = C.cut.component (C.leftRim i)) :
      B.cut.component (.inl ⟨.inl (M.facePerm x), hx.trans p⟩) =
        B.cut.component (.inl ⟨.inl x, p⟩) := by
    have e := B.cut.component_eq_facePerm (.inl ⟨.inl x, p⟩)
    rw [B.facePerm_cut, B.cutFace_old] at e
    have faceStep : (C.leftSide i).facePerm ⟨.inl x, p⟩ =
        ⟨.inl (M.facePerm x), hx.trans p⟩ := by
      apply Subtype.ext
      unfold leftSide
      rw [C.cut.restrict_facePerm]
      simp only [subtypePerm_apply, C.facePerm_cut, C.cutFace_old]
    rwa [faceStep] at e
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨hx.symm.trans p, (step _).symm.trans hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨hx.trans p, (step _).trans hp⟩

include hM in
private theorem nestedLabel_of_sideDart
    (outside : B.faceComponent (C.leftOutside i) ≠ B.cut.component (B.leftRim j))
    (d : C.cut.ComponentDarts (C.cut.component (C.leftRim i))) :
    nestedLabel C i B j (C.originalDart d.val) ↔
      B.cut.component (.inl d) = B.cut.component (B.leftRim j) := by
  obtain ⟨d | (k | k), hd⟩ := d
  · exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨hd, e⟩⟩
  · apply iff_of_false
    · intro ⟨haveLeft, _⟩
      change C.cut.component (.inl (C.forward k)) = C.cut.component (C.leftRim i) at haveLeft
      rw [C.cut_component_forward] at haveLeft
      exact C.cut_separates hM i k haveLeft.symm
    · intro e
      apply outside
      rw [show C.leftOutside i = (C.leftSide i).face ⟨C.leftRim k, hd⟩ by
        apply (C.cut.restrict_face_eq_iff (C.cut.component (C.leftRim i))).mpr
        exact C.cut.face_eq_iff.mpr (C.leftRim_sameFace i k)]
      exact e
  · exact (C.cut_separates hM i k hd.symm).elim

private theorem nestedLabel_rev
    (outside : B.faceComponent (C.leftOutside i) ≠ B.cut.component (B.leftRim j))
    {x : D} (hx : x ∉ Set.range (C.liftLeftCycle hM i B).forward)
    (hy : M.rev x ∉ Set.range (C.liftLeftCycle hM i B).forward) :
    nestedLabel C i B j (M.rev x) ↔ nestedLabel C i B j x := by
  have go {y : D} (h₁ : y ∉ Set.range (C.liftLeftCycle hM i B).forward) (h₂ : M.rev y ∉ Set.range (C.liftLeftCycle hM i B).forward) :
      nestedLabel C i B j y → nestedLabel C i B j (M.rev y) := by
    rintro ⟨hd, he⟩
    let d : C.cut.ComponentDarts (C.cut.component (C.leftRim i)) := ⟨.inl y, hd⟩
    have hB₁ : d ∉ Set.range B.forward := by
      rintro ⟨k, hk⟩
      exact h₁ ⟨k, congrArg (fun a : C.cut.ComponentDarts (C.cut.component (C.leftRim i)) => C.originalDart a.val) hk⟩
    have hB₂ : (C.leftSide i).rev d ∉ Set.range B.forward := by
      rintro ⟨k, hk⟩
      apply h₂
      refine ⟨k, ?_⟩
      change C.originalDart (B.forward k).val = M.rev y
      rw [hk]
      exact C.originalDart_rev d.val
    have target := (nestedLabel_of_sideDart C hM i B j outside ((C.leftSide i).rev d)).mpr
      ((reversed_offCycle B hB₁ hB₂).trans he)
    change nestedLabel C i B j (C.originalDart (C.cut.rev d.val)) at target
    rw [C.originalDart_rev] at target
    exact target
  refine ⟨fun h => ?_, go hx hy⟩
  have hh := go (y := M.rev x) hy (by rwa [M.rev_invol]) h
  rw [M.rev_invol] at hh
  exact hh

set_option maxHeartbeats 600000 in
/-- The inner faces of a nested side correspond to the same original faces in the host. -/
theorem liftSideCycle_faceComponent
    (outside : B.faceComponent (C.leftOutside i) ≠ B.cut.component (B.leftRim j))
    (f : M.Face) :
    (C.liftLeftCycle hM i B).faceComponent f =
      (C.liftLeftCycle hM i B).cut.component ((C.liftLeftCycle hM i B).leftRim j) ↔
      ∃ hf : C.faceComponent f = C.cut.component (C.leftRim i),
        B.faceComponent (C.originalFaceEmbedding (C.cut.component (C.leftRim i)) ⟨f, hf⟩) = B.cut.component (B.leftRim j) := by
  let A := C.liftLeftCycle hM i B
  obtain ⟨x, rfl⟩ := M.face_surjective f
  simp only [faceComponent_face, originalFaceEmbedding_face]
  let R : M.Retained :=
    { darts := {x | x ∈ Set.range A.forward ∨ M.rev x ∈ Set.range A.forward}
      rev_mem := fun x => by
        change M.rev x ∈ Set.range A.forward ∨ M.rev (M.rev x) ∈ Set.range A.forward ↔ _
        rw [M.rev_invol]
        exact or_comm }
  let first : R.Dart := ⟨A.forward j, Or.inl ⟨j, rfl⟩⟩
  obtain ⟨a, ha⟩ := R.reaches_retained hM.1 first x
  have label := R.preserves_of_fillingReach (nestedLabel C i B j) (by
    intro y z step
    cases step with
    | face => exact propext (nestedLabel_facePerm C i B j y).symm
    | discarded hy =>
      exact propext (nestedLabel_rev C hM i B j outside (fun h => hy (Or.inl h))
        (fun h => hy (Or.inr h))).symm) ha
  have host := R.preserves_of_fillingReach (fun y => A.cut.component (.inl y)) (by
    intro y z step
    cases step with
    | face =>
      have e := A.cut.component_eq_facePerm (.inl y)
      simpa only [A.facePerm_cut, A.cutFace_old] using e.symm
    | discarded hy =>
      exact (reversed_offCycle A (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))).symm) ha
  change A.cut.component (.inl x) = _ ↔ nestedLabel C i B j x
  rw [host, label]
  rcases a.property with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [← hk, A.cut_component_forward]
    change A.cut.component (A.rightRim k) = A.cut.component (A.leftRim j) ↔
      nestedLabel C i B j (C.originalDart (B.forward k).val)
    rw [nestedLabel_of_sideDart C hM i B j outside, B.cut_component_forward]
    exact iff_of_false (fun e => A.cut_separates hM j k e.symm)
      (fun e => B.cut_separates (Disc.sphere (C.leftDisc hM i)) j k e.symm)
  · have eq : a.val = M.rev (A.forward k) := by rw [hk, M.rev_invol]
    rw [eq, A.cut_component_reverse]
    change A.cut.component (A.leftRim k) = A.cut.component (A.leftRim j) ↔
      nestedLabel C i B j (M.rev (C.originalDart (B.forward k).val))
    rw [← C.originalDart_rev (B.forward k).val]
    change _ ↔ nestedLabel C i B j (C.originalDart ((C.leftSide i).rev (B.forward k)).val)
    rw [nestedLabel_of_sideDart C hM i B j outside, B.cut_component_reverse]
    exact iff_of_true (A.cut.same_component_of_sameFace (A.leftRim_sameFace k j))
      (B.cut.same_component_of_sameFace (B.leftRim_sameFace k j))

/-- An interior subdivision cycle has equal perimeter in the chart and host. -/
theorem liftSideCycle_rimLength :
    ((C.liftLeftCycle hM i B).leftDisc hM j).rimLength = (B.leftDisc (Disc.sphere (C.leftDisc hM i)) j).rimLength :=
  ((C.liftLeftCycle hM i B).leftSide_perimeter j).trans (B.leftSide_perimeter j).symm

/-- The area of an interior subdivision cycle agrees with its lifted host cycle. -/
theorem liftSideCycle_area
    (outside : B.faceComponent (C.leftOutside i) ≠ B.cut.component (B.leftRim j)) :
    ((C.liftLeftCycle hM i B).leftDisc hM j).area = (B.leftDisc (Disc.sphere (C.leftDisc hM i)) j).area := by
  rw [(C.liftLeftCycle hM i B).left_area_eq_faceCount, B.left_area_eq_faceCount, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  apply Fintype.card_congr
  let l := C.leftInnerFaces hM i
  let pred (f : (C.leftSide i).Face) := B.faceComponent f = B.cut.component (B.leftRim j)
  refine (Equiv.subtypeEquivRight (liftSideCycle_faceComponent C hM i B j outside)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeExists
    (fun f => C.faceComponent f = C.cut.component (C.leftRim i))
    (fun f => pred (C.originalFaceEmbedding (C.cut.component (C.leftRim i)) f))).symm.trans ?_
  refine (Equiv.subtypeEquiv l
    (p := fun f => pred (C.originalFaceEmbedding (C.cut.component (C.leftRim i)) f))
    (q := fun f => pred f.val) (fun _ => Iff.rfl)).trans ?_
  apply Equiv.subtypeSubtypeEquivSubtype
  intro f hf
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ f⟩
  intro e
  apply outside
  change f = C.leftOutside i at e
  rw [← e]
  exact hf

end FiveMinus.PlaneMap.RotationSystem.Cycle
