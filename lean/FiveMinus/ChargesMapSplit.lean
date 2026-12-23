module

public import FiveMinus.ChargesActualCounts

@[expose] public section

/-! Form the exact two-face configuration from the restored skeleton and
its smoothed map. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open Split Equiv Finset
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (F : S.Facial) (P : M.Disc) (keep : ∀ d, M.face d = P.outside → d ∈ S.darts)
variable (path : S.map.SmoothPath)

abbrev xFace := S.map.face (S.map.rev path.q)
abbrev yzFace := S.map.face path.p
def oldLength (f : S.map.Face) : ℕ := path.map.perimeter (path.faceEquiv.symm f)

theorem new_perimeter (f : S.map.Face) :
    S.map.perimeter f = oldLength path f +
      (if yzFace path = f then 2 else 0) + (if xFace path = f then 2 else 0) := by
  simpa [oldLength, Equiv.apply_symm_apply] using path.perimeter (path.faceEquiv.symm f)

variable (xInner : xFace path ≠ S.outsideFace P keep)
variable (yzInner : yzFace path ≠ S.outsideFace P keep)
variable (simple : ∀ f, path.map.SimpleFace f)

include F xInner yzInner in
theorem old_rim_length : oldLength path (S.outsideFace P keep) = P.rimLength := by
  have h := new_perimeter path (S.outsideFace P keep)
  simpa [F.outside_perimeter P keep, xInner, yzInner] using h.symm

def identifiedDisc : path.map.Disc where
  sphere := path.sphere (F.sphere P.sphere)
  outside := path.faceEquiv.symm (S.outsideFace P keep)
  simple := simple _
  length := by
    change 3 ≤ oldLength path (S.outsideFace P keep)
    rw [F.old_rim_length P keep path xInner yzInner]
    exact P.length

theorem identified_order :
    (F.restoredDisc P keep).order = (F.identifiedDisc P keep path xInner yzInner simple).order + 2 := by
  have hv := path.vertexCount
  have hj := (F.restoredDisc P keep).order_add_rimLength
  have hh := (F.identifiedDisc P keep path xInner yzInner simple).order_add_rimLength
  change _ + oldLength path (S.outsideFace P keep) = _ at hh
  rw [F.old_rim_length P keep path xInner yzInner] at hh
  rw [F.restored_rimLength P keep] at hj
  omega

theorem identified_edges :
    (Filling.ofDisc (F.restoredDisc P keep)).nonBoundaryEdges =
      (Filling.ofDisc (F.identifiedDisc P keep path xInner yzInner simple)).nonBoundaryEdges + 2 := by
  have he : (path.map.edgeCount : ℤ) + 2 = S.map.edgeCount := by exact_mod_cast path.edgeCount
  rw [Filling.ofDisc_nonBoundaryEdges, Filling.ofDisc_nonBoundaryEdges, F.restored_rimLength P keep]
  change _ = (path.map.edgeCount : ℤ) - (oldLength path (S.outsideFace P keep) : ℤ) + 2
  rw [F.old_rim_length P keep path xInner yzInner]
  omega

def convertedFace (f : S.map.Face) : Split.Face where
  oldLength := oldLength path f
  filling := Filling.ofDisc (F.filling P.sphere f)

theorem identified_longFaces :
    (Filling.ofDisc (F.identifiedDisc P keep path xInner yzInner simple)).longFaces =
      ∑ f ∈ (F.restoredDisc P keep).innerFaces, (F.convertedFace P path f).long := by
  unfold Filling.ofDisc
  rw [Finset.card_filter]
  apply Finset.sum_equiv path.faceEquiv
  · intro f
    change (f ∈ Finset.univ.erase (path.faceEquiv.symm (S.outsideFace P keep))) ↔
      path.faceEquiv f ∈ Finset.univ.erase (S.outsideFace P keep)
    simp [← path.faceEquiv.eq_symm_apply]
  · intro f _
    simp [Split.Face.long, convertedFace, oldLength]

/-- The path smoothing and the actual face partition supply all the equalities
in the numerical splitting argument. -/
def restorationCounts : RestorationCounts S.map.Face where
  result := Filling.ofDisc P
  restored := Filling.ofDisc (F.restoredDisc P keep)
  identified := Filling.ofDisc (F.identifiedDisc P keep path xInner yzInner simple)
  faces := (F.restoredDisc P keep).innerFaces
  x := xFace path
  yz := yzFace path
  face := F.convertedFace P path
  xMem := Finset.mem_erase.mpr ⟨xInner, Finset.mem_univ _⟩
  yzMem := Finset.mem_erase.mpr ⟨yzInner, Finset.mem_univ _⟩
  distinct := (path.map_turns_different_faces simple path.sameVertex_exits).symm
  orderRestore := F.identified_order P keep path xInner yzInner simple
  edgesRestore := F.identified_edges P keep path xInner yzInner simple
  orderFill := F.order_partition P keep
  edgesFill := F.edge_partition P keep
  longFill := F.long_partition P keep
  longIdentified := F.identified_longFaces P keep path xInner yzInner simple

include simple in
theorem restored_x_length :
    (F.filling P.sphere (xFace path)).rimLength = oldLength path (xFace path) + 2 := by
  have h := new_perimeter path (xFace path)
  rw [F.filling_rimLength]
  have hne := path.map_turns_different_faces simple path.sameVertex_exits
  simpa [hne] using h

include simple in
theorem restored_yz_length :
    (F.filling P.sphere (yzFace path)).rimLength = oldLength path (yzFace path) + 2 := by
  have h := new_perimeter path (yzFace path)
  rw [F.filling_rimLength]
  have hne := path.map_turns_different_faces simple path.sameVertex_exits
  simpa [hne.symm] using h

/-- Once each proper filling has its inductive bound, exact path and face
counts give the valid splitting configuration. The empty enlarged faces
must each supply the two discarded chords. -/
theorem configuration_valid
    (hPositive : 1 ≤ (F.identifiedDisc P keep path xInner yzInner simple).order)
    (hIdentified : (Filling.ofDisc (F.identifiedDisc P keep path xInner yzInner simple)).Induction)
    (hInduction : ∀ f ∈ (F.restoredDisc P keep).innerFaces,
      (Filling.ofDisc (F.filling P.sphere f)).Induction)
    (hLengths : ∀ f ∈ (F.restoredDisc P keep).innerFaces, ∀ g ∈ (F.filling P.sphere f).innerFaces,
      3 ≤ (F.fillingMap f).perimeter g)
    (hxChords : (F.filling P.sphere (xFace path)).order = 0 →
      2 ≤ (F.filling P.sphere (xFace path)).deficiency)
    (hyzChords : (F.filling P.sphere (yzFace path)).order = 0 →
      2 ≤ (F.filling P.sphere (yzFace path)).deficiency) :
    (F.restorationCounts P keep path xInner yzInner simple).config.Valid := by
  classical
  let R := F.restorationCounts P keep path xInner yzInner simple
  apply R.valid hPositive hIdentified
  · refine ⟨hInduction _ R.xMem, ?_, hxChords⟩
    change (Filling.ofDisc (F.filling P.sphere (xFace path))).TriangulatedDeficiency
      (oldLength path (xFace path) + 2)
    rw [← F.restored_x_length P path simple]
    exact Filling.ofDisc_triangleEq _ (hLengths _ R.xMem)
  · refine ⟨hInduction _ R.yzMem, ?_, hyzChords⟩
    change (Filling.ofDisc (F.filling P.sphere (yzFace path))).TriangulatedDeficiency
      (oldLength path (yzFace path) + 2)
    rw [← F.restored_yz_length P path simple]
    exact Filling.ofDisc_triangleEq _ (hLengths _ R.yzMem)
  · intro f hf
    exact hInduction f (R.mem_unchanged_iff.mp hf).1
  · intro f hf
    obtain ⟨hmem, hxf, hyf⟩ := R.mem_unchanged_iff.mp hf
    have hx := hxf.symm
    have hyz := hyf.symm
    have hp := new_perimeter path f
    change xFace path ≠ f at hx
    change yzFace path ≠ f at hyz
    have hl : S.map.perimeter f = oldLength path f := by simpa [hx, hyz] using hp
    change (Filling.ofDisc (F.filling P.sphere f)).TriangulatedDeficiency (oldLength path f)
    rw [← hl, ← F.filling_rimLength]
    exact Filling.ofDisc_triangleEq _ (hLengths _ hmem)

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
