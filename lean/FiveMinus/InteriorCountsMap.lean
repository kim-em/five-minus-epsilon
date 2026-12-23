module

public import FiveMinus.InteriorCounts
public import FiveMinus.InteriorCountsEdges

@[expose] public section

/-! Assemble the geometric counts and the local witnesses for discharging. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors
open Finset
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

/-- The local geometric inputs to discharging, expressed in the numbered interior map. -/
structure LocalIncidences (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f) (noFour : P.NoFourFives) where
  deepSplit : ∀ w ∈ P.actualCounts.deepFives, ∀ i,
    ((P.actualLayout hs noniso simple len).sectors (P.actualGraph noFour)).Complete w i →
      let J := P.actualIdentification hs noniso
      let G := P.actualGraph noFour
      SplitWitness P.actualCounts (J.link G w (i + 4)) (J.link G w i) (J.link G w (i + 1))
        (P.actualCounts.degree (J.link G w (i + 2)) = 5 ∨ P.actualCounts.degree (J.link G w (i + 3)) = 5)
  singleSplit : ∀ i (hw : P.actualCounts.visit i ∈ P.actualCounts.singleFives),
    (∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter (P.core.map.face
      ((P.actualLayout hs noniso simple len).singleDarts (P.actualGraph noFour) i hw j).val) = 3) →
      let link := (P.actualLayout hs noniso simple len).singleLink (P.actualGraph noFour) i hw
      SplitWitness P.actualCounts (link 0) (link 1) (link 2) (P.actualCounts.degree (link 3) = 5) ×
        SplitWitness P.actualCounts (link 1) (link 2) (link 3) (P.actualCounts.degree (link 0) = 5)
  shortFaces : ShortFaces (P.actualIdentification hs noniso)
  flatExclusion : ∀ W : DoubleWheel P.actualCounts,
    (∀ v ∈ W.vertices, v ∉ P.actualCounts.marked) → False

/-- A nonempty chordless disc supplies the counts and the embedded incidences
used by the discharging theorem. -/
def mapIncidences (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f) (noFour : P.NoFourFives)
    (chordless : P.NoRimChords) (positive : 0 < P.order)
    (minimum : ∀ i : Fin P.order, 5 ≤ P.actualDegree i)
    (localData : P.LocalIncidences hs noniso simple len noFour) :
    MapIncidences P.rimLength P.order M.edgeCount P.actualLongFaces where
  visits := P.outerVisits
  faces := P.longIntact.card
  Darts := P.core.Dart
  finiteDarts := inferInstance
  M := P.core.map
  C := P.actualCounts
  G := P.actualGraph noFour
  J := P.actualIdentification hs noniso
  A := P.actualLayout hs noniso simple len
  edgeEq := P.edgeCount_add_contacts hs chordless
  insideEdges := rfl
  longEq := rfl
  component := P.actualComponents_pos noniso positive
  minimum := minimum
  euler := P.core_counts.1
  outerCount := P.core_counts.2.1
  outerVisit := P.actualOuterVisit noniso
  minLength := P.longCore_ge_four
  boundedFaces := P.longIntact_le
  corners := P.actualCorners hs noniso simple len
  deepSplit := localData.deepSplit
  singleSplit := localData.singleSplit
  shortFaces := localData.shortFaces
  flatExclusion := localData.flatExclusion

end FiveMinus.PlaneMap.RotationSystem.Disc
