module

public import FiveMinus.PlaneMapDisc

@[expose] public section

/-! Renumber and reverse a cycle without changing its corresponding filling. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti
open scoped Classical

universe u v w

variable {D : Type u} {E : Type v} {M : RotationSystem D} {N : RotationSystem E}

theorem component_eq_iff_of_equiv (e : D ≃ E)
    (hr : ∀ d, e (M.rot d) = N.rot (e d)) (he : ∀ d, e (M.rev d) = N.rev (e d))
    {a b : D} : M.component a = M.component b ↔ N.component (e a) = N.component (e b) := by
  constructor
  · exact M.eq_of_sameComponent (f := fun d => N.component (e d))
      (fun d => (congrArg N.component (hr d)).trans (N.component_eq_rot (e d)))
      (fun d => (congrArg N.component (he d)).trans (N.component_eq_rev (e d)))
  · have backRot (d : E) : e.symm (N.rot d) = M.rot (e.symm d) :=
      e.injective (by rw [Equiv.apply_symm_apply, hr, Equiv.apply_symm_apply])
    have backRev (d : E) : e.symm (N.rev d) = M.rev (e.symm d) :=
      e.injective (by rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply])
    intro h
    have h' := N.eq_of_sameComponent (f := fun d => M.component (e.symm d))
      (fun d => (congrArg M.component (backRot d)).trans (M.component_eq_rot (e.symm d)))
      (fun d => (congrArg M.component (backRev d)).trans (M.component_eq_rev (e.symm d))) h
    simpa only [Equiv.symm_apply_apply] using h'

namespace Cycle

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J] (C : M.Cycle I) (e : J ≃ I)

/-- Reverse the orientation of a cycle and use a new set of labels. -/
def reverseNumbered : M.Cycle J where
  next := e.symm.permCongr C.next.symm
  next_connected i j :=
    (sameCycle_permCongr_iff C.next.symm e.symm).mpr ((C.next_connected (e i) (e j)).inv)
  length := (Fintype.card_congr e).symm ▸ C.length
  forward := ⟨fun i => M.rev (C.forward (e i)), fun _ _ h =>
    e.injective (C.forward.injective (M.rev.injective h))⟩
  distinct := by
    intro i j h
    change M.head (C.forward (e i)) = M.head (C.forward (e j)) at h
    rw [C.path, C.path] at h
    exact e.injective (C.next.injective (C.distinct h))
  path i := by
    change M.tail (M.rev (M.rev (C.forward (e i)))) =
      M.head (C.forward (e ((e.symm.permCongr C.next.symm) i)))
    rw [M.rev_invol, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, C.path,
      Equiv.apply_symm_apply]
  noReverse := by
    intro i j h
    change M.rev (C.forward (e i)) = M.rev (M.rev (C.forward (e j))) at h
    rw [M.rev_invol] at h
    exact C.noReverse _ _ h.symm

private def cutReverseDarts : (C.reverseNumbered e).CutDarts ≃ C.CutDarts :=
  Equiv.sumCongr (Equiv.refl D) ((Equiv.sumCongr e e).trans (Equiv.sumComm I I))

private theorem cutReverseDarts_left (i : J) :
    C.cutReverseDarts e ((C.reverseNumbered e).leftRim i) = C.rightRim (e i) := rfl

private theorem cutReverseDarts_right (i : J) :
    C.cutReverseDarts e ((C.reverseNumbered e).rightRim i) = C.leftRim (e i) := rfl

private theorem reverseNumbered_next (i : J) :
    e ((C.reverseNumbered e).next i) = C.next.symm (e i) := by
  change e (e.symm (C.next.symm (e i))) = C.next.symm (e i)
  rw [Equiv.apply_symm_apply]

private theorem reverseNumbered_next_symm (i : J) :
    e ((C.reverseNumbered e).next.symm i) = C.next (e i) :=
  C.next.symm.injective (by rw [← C.reverseNumbered_next e, Equiv.apply_symm_apply, Equiv.symm_apply_apply])

private theorem cutReverseDarts_facePerm (d : (C.reverseNumbered e).CutDarts) :
    C.cutReverseDarts e ((C.reverseNumbered e).cut.facePerm d) =
      C.cut.facePerm (C.cutReverseDarts e d) := by
  rw [facePerm_cut, facePerm_cut]
  rcases d with d | (i | i)
  · rfl
  · change C.cutReverseDarts e ((C.reverseNumbered e).cutFace ((C.reverseNumbered e).leftRim i)) =
      C.cutFace (C.cutReverseDarts e ((C.reverseNumbered e).leftRim i))
    rw [cutFace_left, cutReverseDarts_left, cutReverseDarts_left, cutFace_right, reverseNumbered_next]
  · change C.cutReverseDarts e ((C.reverseNumbered e).cutFace ((C.reverseNumbered e).rightRim i)) =
      C.cutFace (C.cutReverseDarts e ((C.reverseNumbered e).rightRim i))
    rw [cutFace_right, cutReverseDarts_right, cutReverseDarts_right, cutFace_left, reverseNumbered_next_symm]

private theorem cutReverseDarts_rev (d : (C.reverseNumbered e).CutDarts) :
    C.cutReverseDarts e ((C.reverseNumbered e).cutRev d) = C.cutRev (C.cutReverseDarts e d) := by
  let B := C.reverseNumbered e
  rcases d with d | (i | i)
  · change C.cutReverseDarts e (B.cutRev (.inl d)) = C.cutRev (.inl d)
    by_cases hf : d ∈ Set.range C.forward
    · obtain ⟨j, rfl⟩ := hf
      let i := e.symm j
      have he : M.rev (B.forward i) = C.forward j := by
        change M.rev (M.rev (C.forward (e i))) = C.forward j
        rw [M.rev_invol, Equiv.apply_symm_apply]
      rw [← he, B.cutRev_reverse, C.cutReverseDarts_left]
      rw [he, C.cutRev_forward]
      exact congrArg C.rightRim (e.apply_symm_apply j)
    · by_cases hb : M.rev d ∈ Set.range C.forward
      · obtain ⟨j, hj⟩ := hb
        have he : B.forward (e.symm j) = d := by
          change M.rev (C.forward (e (e.symm j))) = d
          rw [Equiv.apply_symm_apply, hj, M.rev_invol]
        rw [← he, B.cutRev_forward, C.cutReverseDarts_right, he]
        have h' : d = M.rev (C.forward j) := by rw [hj, M.rev_invol]
        rw [h', C.cutRev_reverse, Equiv.apply_symm_apply]
      · have back {a : D} : a ∈ Set.range B.forward → M.rev a ∈ Set.range C.forward := by
          rintro ⟨j, rfl⟩
          exact ⟨e j, (M.rev_invol (C.forward (e j))).symm⟩
        rw [B.cutRev_other (mt back hb) (fun h => hf (M.rev_invol d ▸ back h)), C.cutRev_other hf hb]
        rfl
  · change C.cutReverseDarts e (B.cutRev (B.leftRim i)) = C.cutRev (C.cutReverseDarts e (B.leftRim i))
    rw [B.cutRev_left, C.cutReverseDarts_left, C.cutRev_right]
    change Sum.inl (M.rev (M.rev (C.forward (e i)))) = Sum.inl (C.forward (e i))
    rw [M.rev_invol]
  · change C.cutReverseDarts e (B.cutRev (B.rightRim i)) = C.cutRev (C.cutReverseDarts e (B.rightRim i))
    rw [B.cutRev_right, C.cutReverseDarts_right, C.cutRev_left]
    rfl

private theorem cutReverseDarts_rot (d : (C.reverseNumbered e).CutDarts) :
    C.cutReverseDarts e ((C.reverseNumbered e).cut.rot d) =
      C.cut.rot (C.cutReverseDarts e d) := by
  change C.cutReverseDarts e ((C.reverseNumbered e).cutFace ((C.reverseNumbered e).cutRev d)) =
    C.cutFace (C.cutRev (C.cutReverseDarts e d))
  rw [← facePerm_cut, C.cutReverseDarts_facePerm, C.cutReverseDarts_rev, C.facePerm_cut]

theorem reverseNumbered_faceComponent (F : M.Face) (i : J) :
    (C.reverseNumbered e).faceComponent F =
        (C.reverseNumbered e).cut.component ((C.reverseNumbered e).leftRim i) ↔
      C.faceComponent F = C.cut.component (C.rightRim (e i)) := by
  obtain ⟨d, rfl⟩ := M.face_surjective F
  exact component_eq_iff_of_equiv (C.cutReverseDarts e) (C.cutReverseDarts_rot e) (C.cutReverseDarts_rev e)

theorem reverseNumbered_area [Fintype D] (hM : M.Sphere) (i : J) :
    ((C.reverseNumbered e).leftDisc hM i).area = (C.rightDisc hM (e i)).area := by
  rw [(C.reverseNumbered e).left_area_eq_faceCount hM i, C.right_area_eq_faceCount hM (e i)]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, C.reverseNumbered_faceComponent e]

theorem reverseNumbered_rimLength [Fintype D] (hM : M.Sphere) (i : J) :
    ((C.reverseNumbered e).leftDisc hM i).rimLength = (C.rightDisc hM (e i)).rimLength :=
  ((C.reverseNumbered e).leftSide_perimeter i).trans
    ((Fintype.card_congr e).trans (C.rightSide_perimeter (e i)).symm)

theorem reverseNumbered_order [Fintype D] (hM : M.Sphere) (i : J)
    (triLeft : ((C.reverseNumbered e).leftDisc hM i).Triangulated)
    (triRight : (C.rightDisc hM (e i)).Triangulated) :
    ((C.reverseNumbered e).leftDisc hM i).order = (C.rightDisc hM (e i)).order := by
  have hl := Disc.triangulated_area _ triLeft
  have hr := Disc.triangulated_area _ triRight
  rw [C.reverseNumbered_area e hM i, C.reverseNumbered_rimLength e hM i] at hl
  omega

end Cycle

end FiveMinus.PlaneMap.RotationSystem
