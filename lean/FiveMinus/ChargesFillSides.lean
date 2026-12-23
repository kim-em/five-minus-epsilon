module

public import FiveMinus.ChargesShortCycles
public import FiveMinus.PlaneMapFillings

@[expose] public section

/-! A discarded spoke lies in the filling on the corresponding side of the
restored path. Its head is an interior vertex of that filling if absent from
the retained skeleton. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (F : S.Facial) (sphere : M.Sphere)

theorem owner_after_retained (d : S.Dart) :
    F.faceOwner sphere (M.face (M.rot d.val)) = S.map.face (S.map.rev d) := by
  rw [← F.faceOwner_retained sphere (S.map.rev d)]
  change F.faceOwner sphere (M.face (M.rot d.val)) =
    F.faceOwner sphere (M.face (M.rev d.val))
  have he : M.facePerm (M.rev d.val) = M.rot d.val := by
    change M.rot (M.rev (M.rev d.val)) = _
    rw [M.rev_invol]
  rw [← he, M.face_facePerm]

theorem owner_after_discarded (d : D) (h : d ∉ S.darts) :
    F.faceOwner sphere (M.face (M.rot d)) = F.faceOwner sphere (M.face d) := by
  have he : M.facePerm (M.rev d) = M.rot d := by
    change M.rot (M.rev (M.rev d)) = _
    rw [M.rev_invol]
  rw [← he, M.face_facePerm]
  exact (F.faceOwner_eq_of_reach sphere (Relation.EqvGen.rel _ _ (FillingStep.discarded (S := S) d h))).symm

/-- The actual interior vertices of the local filling, with their original
host names. -/
def fillingInterior (f : S.map.Face) : Finset M.Vertex :=
  (Finset.univ \ (F.filling sphere f).rim).map
    ((F.fillingCycle f).sideVertexEmbedding sphere
      ((F.fillingCycle f).cut.component ((F.fillingCycle f).rightRim (fillingIndex f))))

theorem fillingInterior_card (f : S.map.Face) :
    (F.fillingInterior sphere f).card = (F.filling sphere f).order := by
  exact Finset.card_map _

theorem head_mem_fillingInterior (f : S.map.Face) (d : D)
    (owner : F.faceOwner sphere (M.face d) = f)
    (notRetained : ∀ p : S.Dart, M.tail p.val ≠ M.head d) :
    M.head d ∈ F.fillingInterior sphere f := by
  let C := F.fillingCycle f
  let i := fillingIndex f
  have hside : C.cut.component (.inl d) = C.cut.component (C.rightRim i) :=
    (F.faceOwner_eq_iff sphere f (M.face d)).mp owner
  let e : C.cut.ComponentDarts (C.cut.component (C.rightRim i)) := ⟨.inl d, hside⟩
  let v := (C.rightSide i).head e
  have hv : C.sideVertex (C.cut.component (C.rightRim i)) v = M.head d := C.sideVertex_head _ e
  have hnot : v ∉ (F.filling sphere f).rim := by
    intro hh
    have h := C.rimRight_image sphere i (v := v) hh
    obtain ⟨j, hj⟩ := h
    exact notRetained j.val (hj.trans hv)
  exact Finset.mem_map.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hv⟩

/-- The x-side is the face entered after the first flank. After the second
flank the next two discarded spokes belong to the yz-side. -/
theorem split_face_owners (a b : S.Dart) {x y z : D}
    (ax : M.rot a.val = x) (by' : M.rot b.val = y) (yz : M.rot y = z)
    (discardY : y ∉ S.darts) :
    F.faceOwner sphere (M.face x) = S.map.face (S.map.rev a) ∧
      F.faceOwner sphere (M.face y) = S.map.face (S.map.rev b) ∧
      F.faceOwner sphere (M.face z) = S.map.face (S.map.rev b) := by
  have hx := F.owner_after_retained sphere a
  have hy := F.owner_after_retained sphere b
  have hz := F.owner_after_discarded sphere y discardY
  rw [ax] at hx
  rw [by'] at hy
  rw [yz] at hz
  exact ⟨hx, hy, hz.trans hy⟩

/-- The face owner is constant around an omitted vertex, because all its
incident edges can be crossed inside one filling. -/
theorem face_owner_omitted_vertex {d e : D} (same : M.tail d = M.tail e)
    (noRetained : ∀ p : S.Dart, M.tail p.val ≠ M.tail d) :
    F.faceOwner sphere (M.face d) = F.faceOwner sphere (M.face e) := by
  let label (a : D) : S.map.Face :=
    if M.tail a = M.tail d then F.faceOwner sphere (M.face a) else F.faceOwner sphere (M.face d)
  have hrot (a : D) : label (M.rot a) = label a := by
    unfold label
    rw [M.tail_rot]
    split
    next ha =>
      apply F.owner_after_discarded sphere
      intro h
      exact noRetained ⟨a, h⟩ ha
    next _ => rfl
  have h := (M.tail_eq_iff.mp same).apply_eq_of_apply_eq hrot
  simpa [label, same.symm] using h

/-- A singleton filling contains every neighbour of its interior vertex
on the retained skeleton. -/
theorem neighbor_retained_at_singleton (hs : M.SimpleEdges) {d e : D}
    (same : M.tail d = M.tail e)
    (noRetained : ∀ p : S.Dart, M.tail p.val ≠ M.tail d)
    {f : S.map.Face} (owner : F.faceOwner sphere (M.face d) = f)
    (singleton : (F.filling sphere f).order = 1) :
    ∃ p : S.Dart, M.tail p.val = M.head e := by
  classical
  by_contra! nh
  have noEdge : d ∉ S.darts := fun h => noRetained ⟨d, h⟩ rfl
  have hrev := F.faceOwner_eq_of_reach sphere (Relation.EqvGen.rel _ _ (FillingStep.discarded (S := S) d noEdge))
  have hin₁ : M.tail d ∈ F.fillingInterior sphere f := by
    have ht : M.head (M.rev d) = M.tail d := congrArg M.tail (M.rev_invol d)
    rw [← ht]
    exact F.head_mem_fillingInterior sphere f (M.rev d) (hrev.symm.trans owner)
      (fun p hp => noRetained p (hp.trans ht))
  have hin₂ : M.head e ∈ F.fillingInterior sphere f :=
    F.head_mem_fillingInterior sphere f e
      ((F.face_owner_omitted_vertex sphere same noRetained).symm.trans owner) nh
  have hc := (F.fillingInterior_card sphere f).trans singleton
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  rw [hx] at hin₁ hin₂
  exact hs.noLoop e (same.symm.trans ((Finset.mem_singleton.mp hin₁).trans
    (Finset.mem_singleton.mp hin₂).symm))

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
