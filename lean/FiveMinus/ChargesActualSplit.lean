module

public import FiveMinus.ChargesMapSplit
public import FiveMinus.ChargesSmoothedFaces
public import FiveMinus.ChargesSplitPlacement
public import FiveMinus.Numbering

@[expose] public section

/-! The exact splitting configuration from the chosen degree-five vertex
and its restored critical skeleton. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge Split Finset
open Retained.Facial
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored) (P : M.Disc)

local instance (priority := 2000) : DecidableEq M.Vertex := Classical.decEq _

structure SplitGeometry (R : M.Restored) (P : M.Disc) where
  simpleEdges : M.SimpleEdges
  spokes : FiveSpokes M
  center : spokes.center = R.v
  a : spokes.neighbor 0 = R.a
  b : spokes.neighbor 2 = R.b
  centerInterior : R.v ∉ P.rim
  aInterior : R.a ∉ P.rim
  bInterior : R.b ∉ P.rim
  xInterior : spokes.neighbor 1 ∉ P.rim
  yzInterior : spokes.neighbor 3 ∉ P.rim ∨ spokes.neighbor 4 ∉ P.rim
  tri₀ : M.perimeter (M.face (spokes.spoke 1)) = 3
  tri₁ : M.perimeter (M.face (spokes.spoke 2)) = 3
  retainedRim : ∀ d, M.face d = P.outside → d ∈ R.retained.darts
  rimLive : P.rim ⊆ R.identified.live
  nonisolated : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y
  deleted : ∀ x ∈ R.identified.live, (Restored.deleted R.identified x).Preconnected
  minimum : ∀ x ∈ R.identified.live, x ∉ P.rim → 5 ≤ (R.identified.test.neighbors x).card
  originalMinimum : ∀ x, x ∉ P.rim → 5 ≤ (R.original.test.neighbors x).card
  innerLengths : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f

namespace SplitGeometry

variable {R P} (S : R.SplitGeometry P)

include S in
theorem facial : R.retained.Facial := R.facial P.sphere S.simpleEdges S.nonisolated S.deleted

abbrev path := R.path S.simpleEdges

theorem simple : ∀ f, S.path.map.SimpleFace f :=
  R.smoothed_faces S.simpleEdges P.sphere S.facial S.nonisolated S.deleted

theorem spoke_owner_inside {i : Fin 5} {f : R.retained.map.Face}
    (owner : S.facial.faceOwner P.sphere (M.face (S.spokes.spoke i)) = f) :
    f ≠ R.retained.outsideFace P S.retainedRim := by
  intro h
  have h' := (S.facial.faceOwner_outside_iff P S.retainedRim _).mp (owner.trans h)
  exact S.centerInterior ((@Finset.mem_image _ _ (fun a b => Quotient.decidableEq a b) _ _ _).mpr ⟨⟨_, h'⟩, Finset.mem_univ _,
    (S.spokes.central i).trans S.center⟩)

theorem owners :
    S.facial.faceOwner P.sphere (M.face (S.spokes.spoke 1)) = xFace S.path ∧
      S.facial.faceOwner P.sphere (M.face (S.spokes.spoke 3)) = yzFace S.path ∧
      S.facial.faceOwner P.sphere (M.face (S.spokes.spoke 4)) = yzFace S.path :=
  R.split_owners S.simpleEdges S.spokes S.center S.a S.b S.facial P.sphere

theorem xInside : xFace S.path ≠ R.retained.outsideFace P S.retainedRim :=
  S.spoke_owner_inside S.owners.1

theorem yzInside : yzFace S.path ≠ R.retained.outsideFace P S.retainedRim :=
  S.spoke_owner_inside S.owners.2.1

def identifiedDisc : S.path.map.Disc :=
  S.facial.identifiedDisc P S.retainedRim S.path S.xInside S.yzInside S.simple

theorem identifiedOrder : S.identifiedDisc.order = (R.identified.interior P.rim).card := by
  have he := Fintype.card_congr (R.graphIso S.simpleEdges S.nonisolated).toEquiv
  rw [← S.path.map.vertexCount_eq, Fintype.card_of_finset' R.identified.live (fun _ => Iff.rfl)] at he
  have ho := S.identifiedDisc.order_add_rimLength
  rw [show S.identifiedDisc.rimLength = P.rimLength from
    S.facial.old_rim_length P S.retainedRim S.path S.xInside S.yzInside] at ho
  unfold SupportedGraph.interior
  have hsum := Finset.card_sdiff_add_card_eq_card S.rimLive
  rw [P.rim_card] at hsum
  omega

theorem positive : 1 ≤ S.identifiedDisc.order := by
  rw [S.identifiedOrder]
  exact Finset.one_le_card.mpr ⟨R.b, by
    unfold SupportedGraph.interior
    exact (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr
      ⟨R.liveB, S.bInterior⟩⟩

def counts : RestorationCounts R.retained.map.Face :=
  S.facial.restorationCounts P S.retainedRim S.path S.xInside S.yzInside S.simple

abbrev config := S.counts.config

theorem valid (smallerIdentified : (Filling.ofDisc S.identifiedDisc).Induction)
    (smallerFillings : ∀ f ∈ (S.facial.restoredDisc P S.retainedRim).innerFaces,
      (Filling.ofDisc (S.facial.filling P.sphere f)).Induction) : S.config.Valid := by
  apply S.facial.configuration_valid P S.retainedRim S.path S.xInside S.yzInside S.simple
    S.positive smallerIdentified smallerFillings
  · intro f hf g hg
    let q := (S.facial.insideFaces P.sphere f).symm ⟨g, hg⟩
    have hq : q.val ∈ P.innerFaces := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro he
      have h₀ := q.property
      rw [he] at h₀
      have h₁ := (S.facial.faceOwner_outside_iff P S.retainedRim P.outside).mpr rfl
      exact (Finset.mem_erase.mp hf).1 (h₀.symm.trans h₁)
    have h := S.facial.insideFaces_perimeter P.sphere f q
    change (S.facial.fillingMap f).perimeter ((S.facial.insideFaces P.sphere f)
      ((S.facial.insideFaces P.sphere f).symm ⟨g, hg⟩)).val = M.perimeter q.val at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm ▸ S.innerLengths _ hq
  · exact R.x_empty_two S.simpleEdges S.spokes S.center S.a S.b S.facial P.sphere S.tri₀ S.tri₁
  · exact R.yz_empty_two S.simpleEdges S.spokes S.center S.a S.b S.facial P.sphere

abbrev x := S.spokes.neighbor 1
abbrev y := S.spokes.neighbor 3
abbrev z := S.spokes.neighbor 4
abbrev xFilling := S.facial.filling P.sphere (xFace S.path)
abbrev yzFilling := S.facial.filling P.sphere (yzFace S.path)
abbrev xVertices := S.facial.fillingInterior P.sphere (xFace S.path)
abbrev yzVertices := S.facial.fillingInterior P.sphere (yzFace S.path)

def xChords : ℕ :=
  if h : S.x ∈ S.xVertices then
    (S.xFilling.singletonChords
      ((S.facial.fillingCycle (xFace S.path)).side_simpleEdges P.sphere S.simpleEdges _)
      ((S.facial.mem_fillingInterior P.sphere _).mp h).choose).card
  else 0

theorem xPlacement (h : S.x ∉ R.identified.live) : S.x ∈ S.xVertices :=
  R.omitted_spoke_placement S.spokes S.center S.a S.facial P.sphere (i := 1)
    (by decide) h S.owners.1

theorem xOffRimNeighbors (hid : S.identifiedDisc.order = 1) (hx : S.xFilling.order = 1) :
    R.original.test.neighbors S.x \ P.rim = {R.a, R.v, R.b} := by
  have ho := S.identifiedOrder.symm.trans hid
  have hn : S.x ≠ R.b := fun h => S.spokes.neighbor_ne (by decide : (1 : Fin 5) ≠ 2)
    (h.trans S.b.symm)
  have hm := fun hl => hn (SupportedGraph.only_interior ho R.liveB S.bInterior hl S.xInterior)
  exact R.x_off_rim_neighbors S.simpleEdges S.spokes S.center S.a S.b S.facial P.sphere
    S.aInterior S.centerInterior S.bInterior ho (S.xPlacement hm) hx S.tri₀ S.tri₁

/-- The neighborhood and singleton chord counts come from the host map,
the retained skeleton and the two actual enlarged fillings. -/
def placement : SupportedGraph.SplitPlacement R.original R.identified P.rim R.a R.v R.b
    S.x S.y S.z S.config where
  below := R.below
  liveB := R.liveB
  bInterior := S.bInterior
  minimum := S.minimum
  originalMinimum := S.originalMinimum
  identifiedOrder := S.identifiedOrder
  aNotCenter := R.leftEdge.ne.symm
  bNotCenter := R.rightEdge.ne.symm
  xNeB := fun h => S.spokes.neighbor_ne (by decide : (1 : Fin 5) ≠ 2) (h.trans S.b.symm)
  yNeB := fun h => S.spokes.neighbor_ne (by decide : (3 : Fin 5) ≠ 2) (h.trans S.b.symm)
  zNeB := fun h => S.spokes.neighbor_ne (by decide : (4 : Fin 5) ≠ 2) (h.trans S.b.symm)
  xInterior := S.xInterior
  yzInterior := S.yzInterior
  xFlanks := R.flank_neighbors S.spokes S.a S.b S.tri₀ S.tri₁
  xCenter := R.center_neighbor S.spokes S.center 1
  yCenter := R.center_neighbor S.spokes S.center 3
  zCenter := R.center_neighbor S.spokes S.center 4
  onlyA := by
    obtain ⟨w, h, _, h'⟩ := R.onlyA
    exact ⟨w, h, h'⟩
  onlyB := by
    obtain ⟨w, h, _, h'⟩ := R.onlyB
    exact ⟨w, h, h'⟩
  xVertices := S.xVertices
  yzVertices := S.yzVertices
  xCard := S.facial.fillingInterior_card P.sphere _
  yzCard := S.facial.fillingInterior_card P.sphere _
  xPlacement := S.xPlacement
  yPlacement := fun _ h => R.omitted_spoke_placement S.spokes S.center S.a S.facial P.sphere (i := 3)
    (by decide) h S.owners.2.1
  zPlacement := fun _ h => R.omitted_spoke_placement S.spokes S.center S.a S.facial P.sphere (i := 4)
    (by decide) h S.owners.2.2
  xChords := S.xChords
  xDeficiency := by
    intro hx ho
    have u := ((S.facial.mem_fillingInterior P.sphere _).mp hx).choose_spec
    change S.xFilling.deficiency = _ + (S.xChords : ℤ) - 3
    rw [xChords, dite_eq_left hx]
    exact R.singleton_chords_degree S.simpleEdges S.facial P.sphere _ u.1 u.2 ho
  ySingleton := fun hy ho => R.yz_singleton_deficiency S.simpleEdges S.spokes S.center S.a S.b
    S.facial P.sphere (i := 3) (j := 4) (by decide) (by decide) (by decide) hy S.owners.2.2 ho
  zSingleton := fun hz ho => R.yz_singleton_deficiency S.simpleEdges S.spokes S.center S.a S.b
    S.facial P.sphere (i := 4) (j := 3) (by decide) (by decide) (by decide) hz S.owners.2.1 ho
  xOffRimNeighbors := S.xOffRimNeighbors
  aNeB := R.endsNe

end SplitGeometry
end FiveMinus.PlaneMap.RotationSystem.Restored
