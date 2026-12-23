module

public import FiveMinus.ChargesPath

@[expose] public section

/-! The face and vertex counts of path smoothing. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.SmoothPath

open Equiv Equiv.Perm Finset TauCeti
open scoped BigOperators Classical

variable {D : Type*} {M : RotationSystem D} (P : M.SmoothPath) [Fintype D]

omit [Fintype D] in
theorem face_pq : M.face P.q = M.face P.p := by
  simpa only [P.face_forward] using M.face_facePerm P.p

omit [Fintype D] in
theorem face_rev_pq : M.face (M.rev P.p) = M.face (M.rev P.q) := by
  simpa only [P.face_backward] using M.face_facePerm (M.rev P.q)

def removed : Finset D := {P.p, P.q, M.rev P.p, M.rev P.q}

omit [Fintype D] in
theorem mem_removed {d : D} : d ∈ P.removed ↔ ¬ P.kept d := by
  simp only [removed, Finset.mem_insert, Finset.mem_singleton, kept, ne_eq, not_and_or, not_not]
  tauto

omit [Fintype D] in
theorem card_removed : P.removed.card = 4 := by
  unfold removed
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [P.rev_p_ne_rev_q]
  · simp [P.rev_p_ne_q.symm, (M.rev_ne P.q).symm]
  · simp [P.p_ne_q, P.p_ne_rev_q, (M.rev_ne P.p).symm]

omit [Fintype D] in
/-- On each side exactly two darts of the path are removed. If the two
transitions belong to one face, both pairs are removed from that face. -/
theorem removed_on_face (f : M.Face) :
    (P.removed.filter fun d => M.face d = f).card =
      (if M.face P.p = f then 2 else 0) + (if M.face (M.rev P.q) = f then 2 else 0) := by
  rw [Finset.card_filter]
  unfold removed
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    P.face_pq, P.face_rev_pq]
  · split_ifs <;> decide
  · simp [P.rev_p_ne_rev_q]
  · simp [P.rev_p_ne_q.symm, (M.rev_ne P.q).symm]
  · simp [P.p_ne_q, P.p_ne_rev_q, (M.rev_ne P.p).symm]

def keptFaceEquiv (f : P.map.Face) :
    {d : P.Kept // P.map.face d = f} ≃ {d : {x : D // M.face x = P.faceEquiv f} // P.kept d.val} where
  toFun x := ⟨⟨x.val.val, by
    change M.face x.val.val = P.faceEmbedding f
    rw [← P.faceEmbedding_face, x.property]⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, by
    apply P.faceEquiv.injective
    exact x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def removedFaceEquiv (f : M.Face) :
    {d : {x : D // M.face x = f} // ¬ P.kept d.val} ≃
      {d : D // d ∈ P.removed.filter fun x => M.face x = f} where
  toFun d := ⟨d.val.val, Finset.mem_filter.mpr ⟨P.mem_removed.mpr d.property, d.val.property⟩⟩
  invFun d := ⟨⟨d.val, (Finset.mem_filter.mp d.property).2⟩,
    P.mem_removed.mp (Finset.mem_filter.mp d.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem perimeter (f : P.map.Face) :
    M.perimeter (P.faceEquiv f) = P.map.perimeter f +
      (if M.face P.p = P.faceEquiv f then 2 else 0) +
      (if M.face (M.rev P.q) = P.faceEquiv f then 2 else 0) := by
  have hkeep := Fintype.card_congr (P.keptFaceEquiv f)
  have hremove := (Fintype.card_congr (P.removedFaceEquiv (P.faceEquiv f))).trans (Fintype.card_coe _)
  have hpart := Fintype.card_subtype_compl
    (fun d : {x : D // M.face x = P.faceEquiv f} => P.kept d.val)
  change P.map.perimeter f = _ at hkeep
  have hle := Fintype.card_subtype_le (fun d : {x : D // M.face x = P.faceEquiv f} => P.kept d.val)
  change _ = M.perimeter (P.faceEquiv f) - _ at hpart
  change _ ≤ M.perimeter (P.faceEquiv f) at hle
  rw [← hkeep] at hle
  rw [← hkeep, hremove, P.removed_on_face] at hpart
  omega

theorem map_turns_different_faces (simple : ∀ f, P.map.SimpleFace f)
    (sameVertex : P.map.tail P.leftExit = P.map.tail P.rightExit) :
    M.face P.p ≠ M.face (M.rev P.q) := by
  intro h
  have hright : M.face P.rightExit.val = M.face P.p := by
    rw [← P.face_leave_right, M.face_facePerm, P.face_pq]
  have hleft : M.face P.leftExit.val = M.face (M.rev P.q) := by
    rw [← P.face_leave_left, M.face_facePerm, P.face_rev_pq]
  have hs := (P.faces_eq_iff P.leftExit P.rightExit).mpr (hleft.trans (h.symm.trans hright.symm))
  have exits := simple (P.map.face P.rightExit) hs rfl sameVertex
  exact P.p_ne_rev_q (M.rot.injective (congrArg Subtype.val exits))

/-- Multiplying by a transposition of distinct orbits joins exactly those
two orbits, leaving the others unchanged. -/
theorem sameCycle_splice {A : Type*} [Finite A] [DecidableEq A] (σ : Perm A) {a b x y : A} (h : ¬ σ.SameCycle a b) :
    (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  have hinv : (σ * Equiv.swap a b)⁻¹ = Equiv.swap a b * σ⁻¹ := by
    rw [mul_inv_rev, Equiv.Perm.inv_def, Equiv.symm_swap]
  have hn : ¬ σ⁻¹.SameCycle a b := fun hh => h hh.of_inv
  have hab := sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    ((σ⁻¹ : Perm A).injective.mem_periodicPts b) hn
  constructor
  · intro hs
    have hi := hs.inv
    rw [hinv] at hi
    simpa using hi.sameCycle_or_of_swap_mul
  · intro hs
    have hm : (Equiv.swap a b * σ⁻¹).SameCycle x y := by
      rcases hs with hxy | ⟨hx, hy⟩
      · exact hab.swap_mul_of_sameCycle hxy.inv
      · have hx' := hx.elim (fun hx => hab.swap_mul_of_sameCycle hx.inv)
          (fun hx => (hab.swap_mul_of_sameCycle hx.inv).trans hab.symm)
        have hy' := hy.elim (fun hy => hab.swap_mul_of_sameCycle hy.inv)
          (fun hy => (hab.swap_mul_of_sameCycle hy.inv).trans hab.symm)
        exact hx'.trans hy'.symm
    rw [← hinv] at hm
    exact hm.of_inv

omit [Fintype D] in
@[simp] theorem leftPred_tail : M.tail P.leftPred.val = M.tail P.p := by
  change M.tail (M.rot.symm P.p) = M.tail P.p
  rw [← M.tail_rot (M.rot.symm P.p), Equiv.apply_symm_apply]

omit [Fintype D] in
@[simp] theorem rightPred_tail : M.tail P.rightPred.val = M.head P.q := by
  change M.tail (M.rot.symm (M.rev P.q)) = M.tail (M.rev P.q)
  rw [← M.tail_rot (M.rot.symm (M.rev P.q)), Equiv.apply_symm_apply]

/-- A contraction identifies the two end vertices and keeps the names of
all other vertices that still have darts. -/
def collapse (v : M.Vertex) : M.Vertex :=
  if v = M.head P.q then M.tail P.p else v

omit [Fintype D] in
theorem collapse_eq_iff (u v : M.Vertex) :
    P.collapse u = P.collapse v ↔
      u = v ∨ ((u = M.tail P.p ∨ u = M.head P.q) ∧
        (v = M.tail P.p ∨ v = M.head P.q)) := by
  unfold collapse
  by_cases hu : u = M.head P.q <;> by_cases hv : v = M.head P.q <;>
    simp [hu, hv, eq_comm] <;> (intro h₁ h₂; exact h₁.trans h₂.symm)

theorem map_tail_eq_iff (a b : P.Kept) :
    P.map.tail a = P.map.tail b ↔ P.collapse (M.tail a.val) = P.collapse (M.tail b.val) := by
  have hne : ¬ P.retained.map.rot.SameCycle P.leftPred P.rightPred := by
    rw [← P.retained.map.tail_eq_iff, P.retained.tail_eq_iff, leftPred_tail, rightPred_tail]
    exact P.distinct
  rw [P.map.tail_eq_iff, P.map_rot_splice, P.collapse_eq_iff]
  apply (sameCycle_splice (x := a) (y := b) _ hne).trans
  simp only [← P.retained.map.tail_eq_iff, P.retained.tail_eq_iff, leftPred_tail, rightPred_tail]

theorem sameVertex_exits : P.map.tail P.leftExit = P.map.tail P.rightExit := by
  apply (P.map_tail_eq_iff _ _).mpr
  apply (P.collapse_eq_iff _ _).mpr
  exact Or.inr ⟨Or.inl (M.tail_rot P.p), Or.inr (M.tail_rot (M.rev P.q))⟩

theorem faceCount : P.map.faceCount = M.faceCount := by
  rw [P.map.faceCount_eq, M.faceCount_eq]
  exact Fintype.card_congr P.faceEquiv

theorem edgeCount : P.map.edgeCount + 2 = M.edgeCount := by
  have hkeep := Fintype.card_subtype_compl (fun d : D => P.kept d)
  change _ = Fintype.card D - Fintype.card P.Kept at hkeep
  have hle := Fintype.card_subtype_le (fun d : D => P.kept d)
  change Fintype.card P.Kept ≤ Fintype.card D at hle
  have hremove : Fintype.card {d : D // ¬ P.kept d} = P.removed.card :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => P.mem_removed.symm))).trans
      (Fintype.card_coe _)
  rw [hremove, P.card_removed, P.map.card_darts, M.card_darts] at hkeep
  rw [P.map.card_darts, M.card_darts] at hle
  omega

end FiveMinus.PlaneMap.RotationSystem.SmoothPath
