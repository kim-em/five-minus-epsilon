module

public import FiveMinus.PlaneMapSkeleton

@[expose] public section

/-! Smoothing an interior path with two edges. The two boundary traces are
obtained by skipping the two darts of the path on each side. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti
open scoped Classical

variable {D : Type*} (M : RotationSystem D)

/-- The central vertex of a retained path has only the two path darts.
The outgoing continuation at each end is a retained dart. -/
structure SmoothPath (M : RotationSystem D) where
  p : D
  q : D
  distinct : M.tail p ≠ M.head q
  leftCenter : M.head p ≠ M.tail p
  rightCenter : M.tail q ≠ M.head q
  central₁ : M.rot (M.rev p) = q
  central₂ : M.rot q = M.rev p
  leaveRight : M.rot (M.rev q) ≠ M.rev q
  leaveLeft : M.rot p ≠ p

namespace SmoothPath

variable {M} (P : SmoothPath M)

theorem middleTail : M.tail P.q = M.head P.p := by
  rw [← P.central₁, M.tail_rot]
  rfl

theorem p_ne_q : P.p ≠ P.q := fun h =>
  P.leftCenter (P.middleTail.symm.trans (congrArg M.tail h).symm)

theorem p_ne_rev_q : P.p ≠ M.rev P.q := fun h => P.distinct (congrArg M.tail h)

theorem rev_p_ne_q : M.rev P.p ≠ P.q := by
  intro h
  have hh : M.tail P.p = M.head P.q := by
    change M.tail P.p = M.tail (M.rev P.q)
    rw [← h, M.rev_invol]
  exact P.distinct hh

theorem rev_p_ne_rev_q : M.rev P.p ≠ M.rev P.q := fun h => P.p_ne_q (M.rev.injective h)

def kept (d : D) : Prop := d ≠ P.p ∧ d ≠ M.rev P.p ∧ d ≠ P.q ∧ d ≠ M.rev P.q

theorem rev_kept (d : D) : P.kept (M.rev d) ↔ P.kept d := by
  have h₁ : M.rev d = P.p ↔ d = M.rev P.p :=
    ⟨fun h => M.rev.injective (h.trans (M.rev_invol P.p).symm), by rintro rfl; exact M.rev_invol _⟩
  have h₂ : M.rev d = P.q ↔ d = M.rev P.q :=
    ⟨fun h => M.rev.injective (h.trans (M.rev_invol P.q).symm), by rintro rfl; exact M.rev_invol _⟩
  simp only [kept, ne_eq, h₁, h₂, M.rev.injective.eq_iff]
  tauto

def retained : M.Retained where
  darts := {d | P.kept d}
  rev_mem := P.rev_kept

abbrev Kept := P.retained.Dart

theorem kept_left_exit : P.kept (M.rot P.p) := by
  have htail := M.tail_rot P.p
  refine ⟨P.leaveLeft, ?_, ?_, ?_⟩
  · intro h
    exact P.leftCenter ((congrArg M.tail h).symm.trans htail)
  · intro h
    exact P.leftCenter (P.middleTail.symm.trans ((congrArg M.tail h).symm.trans htail))
  · intro h
    exact P.distinct (htail.symm.trans (congrArg M.tail h))

theorem kept_right_exit : P.kept (M.rot (M.rev P.q)) := by
  have htail := M.tail_rot (M.rev P.q)
  refine ⟨?_, ?_, ?_, P.leaveRight⟩
  · intro h
    exact P.distinct ((congrArg M.tail h).symm.trans htail)
  · intro h
    exact P.rightCenter (P.middleTail.trans ((congrArg M.tail h).symm.trans htail))
  · intro h
    exact P.rightCenter ((congrArg M.tail h).symm.trans htail)

theorem kept_left_pred : P.kept (M.rot.symm P.p) := by
  have ht : M.tail (M.rot.symm P.p) = M.tail P.p := by
    rw [← M.tail_rot (M.rot.symm P.p), Equiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact P.leaveLeft ((congrArg M.rot h).symm.trans (M.rot.apply_symm_apply _))
  · intro h
    exact P.leftCenter ((congrArg M.tail h).symm.trans ht)
  · intro h
    exact P.leftCenter (P.middleTail.symm.trans ((congrArg M.tail h).symm.trans ht))
  · intro h
    exact P.distinct (ht.symm.trans (congrArg M.tail h))

theorem kept_right_pred : P.kept (M.rot.symm (M.rev P.q)) := by
  have ht : M.tail (M.rot.symm (M.rev P.q)) = M.tail (M.rev P.q) := by
    rw [← M.tail_rot (M.rot.symm (M.rev P.q)), Equiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact P.distinct ((congrArg M.tail h).symm.trans ht)
  · intro h
    exact P.rightCenter (P.middleTail.trans ((congrArg M.tail h).symm.trans ht))
  · intro h
    exact P.rightCenter ((congrArg M.tail h).symm.trans ht)
  · intro h
    exact P.leaveRight ((congrArg M.rot h).symm.trans (M.rot.apply_symm_apply _))

def leftPred : P.Kept := ⟨M.rot.symm P.p, P.kept_left_pred⟩
def rightPred : P.Kept := ⟨M.rot.symm (M.rev P.q), P.kept_right_pred⟩
def leftExit : P.Kept := ⟨M.rot P.p, P.kept_left_exit⟩
def rightExit : P.Kept := ⟨M.rot (M.rev P.q), P.kept_right_exit⟩

theorem different_preds : P.leftPred ≠ P.rightPred := by
  intro h
  exact P.p_ne_rev_q (M.rot.symm.injective (congrArg Subtype.val h))

@[simp] theorem face_forward : M.facePerm P.p = P.q := P.central₁

@[simp] theorem face_backward : M.facePerm (M.rev P.q) = M.rev P.p := by
  change M.rot (M.rev (M.rev P.q)) = _
  rw [M.rev_invol, P.central₂]

@[simp] theorem face_leave_right : M.facePerm P.q = P.rightExit.val := rfl

@[simp] theorem face_leave_left : M.facePerm (M.rev P.p) = P.leftExit.val := by
  change M.rot (M.rev (M.rev P.p)) = _
  rw [M.rev_invol]
  rfl

variable [Finite D]

def split : P.Kept ⊕ {d : D // ¬ P.kept d} ≃ D :=
  Equiv.sumCompl (fun d => d ∈ P.retained.darts)

def onSum (p : Perm D) : Perm (P.Kept ⊕ {d : D // ¬ P.kept d}) := P.split.symm.permCongr p

def skip (p : Perm D) : Perm P.Kept := (P.onSum p).firstReturnInl

omit [Finite D] in
theorem onSum_step_kept (p : Perm D) (a : P.Kept ⊕ {d : D // ¬ P.kept d}) (b : P.Kept)
    (h : p (P.split a) = b.val) : P.onSum p a = .inl b := by
  apply P.split.injective
  change P.split (P.split.symm (p (P.split a))) = b.val
  rw [Equiv.apply_symm_apply, h]

omit [Finite D] in
theorem onSum_step_gone (p : Perm D) (a : P.Kept ⊕ {d : D // ¬ P.kept d})
    (b : {d : D // ¬ P.kept d}) (h : p (P.split a) = b.val) : P.onSum p a = .inr b := by
  apply P.split.injective
  change P.split (P.split.symm (p (P.split a))) = b.val
  rw [Equiv.apply_symm_apply, h]

theorem skip_one (p : Perm D) {a b : P.Kept} (h : p a.val = b.val) : P.skip p a = b :=
  (P.onSum p).firstReturnInl_apply_of_apply_inl (P.onSum_step_kept p (.inl a) b h)

theorem skip_two (p : Perm D) {a b : P.Kept} (z : D) (hz : ¬ P.kept z)
    (h₁ : p a.val = z) (h₂ : p z = b.val) : P.skip p a = b :=
  (P.onSum p).firstReturnInl_apply_of_apply_inr
    (P.onSum_step_gone p (.inl a) ⟨z, hz⟩ h₁)
    (P.onSum_step_kept p (.inr ⟨z, hz⟩) b h₂)

theorem skip_three (p : Perm D) {a b : P.Kept} (z t : D) (hz : ¬ P.kept z) (ht : ¬ P.kept t)
    (h₁ : p a.val = z) (h₂ : p z = t) (h₃ : p t = b.val) :
    P.skip p a = b := by
  let σ := P.onSum p
  have h₁' : σ (.inl a) = .inr ⟨z, hz⟩ := P.onSum_step_gone p (.inl a) ⟨z, hz⟩ h₁
  have h₂' : σ (.inr ⟨z, hz⟩) = .inr ⟨t, ht⟩ := P.onSum_step_gone p (.inr ⟨z, hz⟩) ⟨t, ht⟩ h₂
  have h₃' : σ (.inr ⟨t, ht⟩) = .inl b := P.onSum_step_kept p (.inr ⟨t, ht⟩) b h₃
  have h2 : (σ ^ 2) (.inl a) = .inr ⟨t, ht⟩ := by rw [pow_two, Equiv.Perm.mul_apply, h₁', h₂']
  have h3 : (σ ^ 3) (.inl a) = .inl b := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, Equiv.Perm.mul_apply, h2, h₃']
  have hle := σ.returnTimeInl_le (a := a) (k := 3) (by decide) (by simp [h3])
  have hpos := σ.returnTimeInl_pos a
  have hn₁ : σ.returnTimeInl a ≠ 1 := by
    intro h
    have ht := σ.isLeft_pow_returnTimeInl_apply a
    simp [h, h₁'] at ht
  have hn₂ : σ.returnTimeInl a ≠ 2 := by
    intro h
    have ht := σ.isLeft_pow_returnTimeInl_apply a
    simp [h, h2] at ht
  have htime : σ.returnTimeInl a = 3 := by omega
  have hc := σ.inl_firstReturnInl_apply a
  rw [htime, h3] at hc
  exact Sum.inl_injective hc

theorem skip_sameCycle_iff (p : Perm D) (a b : P.Kept) :
    (P.skip p).SameCycle a b ↔ p.SameCycle a.val b.val := by
  unfold skip
  rw [(P.onSum p).sameCycle_firstReturnInl_iff]
  exact (p.sameCycle_permCongr_iff P.split.symm).trans Iff.rfl

/-- Contract the path by skipping its darts in the face cycles. -/
def map : RotationSystem P.Kept where
  rot := P.skip M.facePerm * P.retained.map.rev
  rev := P.retained.map.rev
  rev_invol := P.retained.map.rev_invol
  rev_ne := P.retained.map.rev_ne

@[simp] theorem map_facePerm : P.map.facePerm = P.skip M.facePerm := by
  apply Equiv.ext
  intro d
  change (P.skip M.facePerm) (P.retained.map.rev (P.retained.map.rev d)) =
    (P.skip M.facePerm) d
  rw [P.retained.map.rev_invol]

theorem map_rot (d : P.Kept) : P.map.rot d = P.skip M.facePerm (P.retained.map.rev d) := rfl

theorem retained_rot : P.retained.map.rot = P.skip M.rot := rfl

theorem retained_left_turn : P.retained.map.rot P.leftPred = P.leftExit := by
  rw [P.retained_rot]
  exact P.skip_two M.rot P.p (by simp [kept]) (M.rot.apply_symm_apply _) rfl

theorem retained_right_turn : P.retained.map.rot P.rightPred = P.rightExit := by
  rw [P.retained_rot]
  exact P.skip_two M.rot (M.rev P.q) (by simp [kept]) (M.rot.apply_symm_apply _) rfl

theorem map_left_turn : P.map.rot P.leftPred = P.rightExit := by
  rw [P.map_rot]
  exact P.skip_three M.facePerm P.p P.q (by simp [kept]) (by simp [kept])
    (by change M.rot (M.rev (M.rev (M.rot.symm P.p))) = P.p
        rw [M.rev_invol, Equiv.apply_symm_apply])
    P.face_forward P.face_leave_right

theorem map_right_turn : P.map.rot P.rightPred = P.leftExit := by
  rw [P.map_rot]
  exact P.skip_three M.facePerm (M.rev P.q) (M.rev P.p) (by simp [kept]) (by simp [kept])
    (by change M.rot (M.rev (M.rev (M.rot.symm (M.rev P.q)))) = M.rev P.q
        rw [M.rev_invol, Equiv.apply_symm_apply])
    P.face_backward P.face_leave_left

theorem map_turn_eq (d : P.Kept) (hl : d ≠ P.leftPred) (hr : d ≠ P.rightPred) :
    P.map.rot d = P.retained.map.rot d := by
  have hkeep : P.kept (M.rot d.val) := by
    have hd := d.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hl (Subtype.ext (M.rot.injective (h.trans (M.rot.apply_symm_apply _).symm)))
    · intro h
      exact hd.2.2.1 (M.rot.injective (h.trans P.central₂.symm))
    · intro h
      exact hd.2.1 (M.rot.injective (h.trans P.central₁.symm))
    · intro h
      exact hr (Subtype.ext (M.rot.injective (h.trans (M.rot.apply_symm_apply _).symm)))
  let dst : P.Kept := ⟨M.rot d.val, hkeep⟩
  rw [P.map_rot, P.retained_rot, P.skip_one M.rot (b := dst) rfl]
  apply P.skip_one
  change M.rot (M.rev (M.rev d.val)) = M.rot d.val
  rw [M.rev_invol]

/-- The new vertex rotation splices the two end rotations at their turns
across the contracted path. -/
theorem map_rot_splice : P.map.rot = P.retained.map.rot * Equiv.swap P.leftPred P.rightPred := by
  apply Equiv.ext
  intro d
  by_cases hl : d = P.leftPred
  · subst d
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact P.map_left_turn.trans P.retained_right_turn.symm
  by_cases hr : d = P.rightPred
  · subst d
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact P.map_right_turn.trans P.retained_left_turn.symm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hl hr]
  exact P.map_turn_eq d hl hr

theorem faces_eq_iff (a b : P.Kept) : P.map.face a = P.map.face b ↔ M.face a.val = M.face b.val := by
  rw [P.map.face_eq_iff, M.face_eq_iff, P.map_facePerm]
  exact P.skip_sameCycle_iff M.facePerm a b

def faceEmbedding : P.map.Face ↪ M.Face where
  toFun := Quotient.lift (fun d : P.Kept => M.face d.val) (fun a b h =>
    (P.faces_eq_iff a b).mp (Quotient.sound h))
  inj' := by
    intro a b h
    obtain ⟨x, rfl⟩ := P.map.face_surjective a
    obtain ⟨y, rfl⟩ := P.map.face_surjective b
    exact (P.faces_eq_iff x y).mpr h

@[simp] theorem faceEmbedding_face (d : P.Kept) : P.faceEmbedding (P.map.face d) = M.face d.val := rfl

theorem faceEmbedding_surjective : Function.Surjective P.faceEmbedding := by
  intro f
  obtain ⟨d, rfl⟩ := M.face_surjective f
  by_cases hd : P.kept d
  · exact ⟨P.map.face ⟨d, hd⟩, rfl⟩
  have hright : M.face P.rightExit.val = M.face P.p := by
    simpa only [P.face_forward, P.face_leave_right] using
      (M.face_facePerm (M.facePerm P.p)).trans (M.face_facePerm P.p)
  have hleft : M.face P.leftExit.val = M.face (M.rev P.q) := by
    simpa only [P.face_backward, P.face_leave_left] using
      (M.face_facePerm (M.facePerm (M.rev P.q))).trans (M.face_facePerm (M.rev P.q))
  simp only [kept, ne_eq, not_and_or, not_not] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨P.map.face P.rightExit, hright⟩
  · exact ⟨P.map.face P.leftExit, hleft.trans (by simpa only [P.face_backward] using
      (M.face_facePerm (M.rev P.q)).symm)⟩
  · exact ⟨P.map.face P.rightExit, hright.trans (by simpa only [P.face_forward] using
      (M.face_facePerm P.p).symm)⟩
  · exact ⟨P.map.face P.leftExit, hleft⟩

def faceEquiv : P.map.Face ≃ M.Face :=
  Equiv.ofBijective P.faceEmbedding ⟨P.faceEmbedding.injective, P.faceEmbedding_surjective⟩

end SmoothPath

end FiveMinus.PlaneMap.RotationSystem
