module

public import FiveMinus.ChargesActualSplit

@[expose] public section

/-! Both the identified map and every inside filling are strictly smaller
than the host in edge count. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Discharge Split Finset
open Retained.Facial
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P)

theorem identified_edges_lt : S.path.map.edgeCount < M.edgeCount := by
  have hcard := Fintype.card_le_of_injective (Subtype.val : R.retained.Dart → D) Subtype.val_injective
  rw [R.retained.map.card_darts, M.card_darts] at hcard
  have he := S.path.edgeCount
  omega

include S in
theorem restored_perimeter_lt (f : R.retained.map.Face) :
    R.retained.map.perimeter f < R.retained.map.edgeCount := by
  let J := R.retained.map
  let out := R.retained.outsideFace P S.retainedRim
  have xy : xFace S.path ≠ yzFace S.path :=
    (S.path.map_turns_different_faces S.simple S.path.sameVertex_exits).symm
  let test : Finset J.Face := {xFace S.path, yzFace S.path, out}
  have ht : test.card = 3 := by
    change (insert (xFace S.path) {yzFace S.path, out} : Finset J.Face).card = 3
    have hxo : xFace S.path ≠ out := S.xInside
    have hyo : yzFace S.path ≠ out := S.yzInside
    rw [Finset.card_insert_of_notMem (by simp [xy, hxo]), Finset.card_pair hyo]
  have hf := Finset.card_le_card (Finset.subset_univ test)
  rw [ht, Finset.card_univ, ← J.faceCount_eq] at hf
  have hEuler := (S.facial.sphere P.sphere).2
  change (J.vertexCount : ℤ) - J.edgeCount + J.faceCount = 2 at hEuler
  have hlen := Fintype.card_le_of_injective (fun d : {d // J.face d = f} => J.tail d.val)
    (fun a b h => Subtype.ext (S.facial.simple f a.property b.property h))
  rw [← J.vertexCount_eq] at hlen
  change J.perimeter f ≤ J.vertexCount at hlen
  change J.perimeter f < J.edgeCount
  omega

theorem filling_nonBoundary_nonneg (f : R.retained.map.Face) :
    0 ≤ (Filling.ofDisc (S.facial.filling P.sphere f)).nonBoundaryEdges := by
  rw [Filling.ofDisc_nonBoundaryEdges]
  have he := Finset.card_le_card (Finset.subset_univ (S.facial.filling P.sphere f).rimEdges)
  rw [(S.facial.filling P.sphere f).card_rimEdges, Finset.card_univ,
    ← (S.facial.fillingMap f).edgeCount_eq] at he
  exact sub_nonneg.mpr (by exact_mod_cast he)

theorem filling_edges_lt {f : R.retained.map.Face} (hf : f ∈ (S.facial.restoredDisc P S.retainedRim).innerFaces) :
    (S.facial.fillingMap f).edgeCount < M.edgeCount := by
  have h := S.facial.edge_partition P S.retainedRim
  have hg := Finset.single_le_sum (f := fun g =>
    (Filling.ofDisc (S.facial.filling P.sphere g)).nonBoundaryEdges)
    (fun g _ => S.filling_nonBoundary_nonneg g) hf
  rw [Filling.ofDisc_nonBoundaryEdges, Filling.ofDisc_nonBoundaryEdges,
    S.facial.restored_rimLength P S.retainedRim] at h
  rw [Filling.ofDisc_nonBoundaryEdges, S.facial.filling_rimLength] at hg
  have ht := S.restored_perimeter_lt f
  omega

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
