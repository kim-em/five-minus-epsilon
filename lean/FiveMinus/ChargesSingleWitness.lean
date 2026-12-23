module

public import FiveMinus.ChargesCriticalSplit
public import FiveMinus.InteriorCountsSpokes

@[expose] public section

/-! The two split positions of a single-contact five give the pair of
witnesses used in counting single contacts. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors Finset SimpleGraph
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

/-- The original cyclic order is pin, first, second, third, fourth. -/
theorem Critical.singleSplitWitness (crit : P.Critical) (smaller : SmallerDiscs.{u} M.edgeCount)
    (chordless : P.NoRimChords) (L : M.FiveSpokes)
    {a b c d : Fin P.order}
    (first : L.neighbor 1 = P.number (.inr a)) (second : L.neighbor 2 = P.number (.inr b))
    (third : L.neighbor 3 = P.number (.inr c)) (fourth : L.neighbor 4 = P.number (.inr d))
    (pin : L.neighbor 0 ∈ P.rim) (center : L.center ∉ P.rim)
    (degree : Fintype.card {d : D // M.tail d = L.center} = 5)
    (tri₂ : M.perimeter (M.face (L.spoke 2)) = 3) (tri₃ : M.perimeter (M.face (L.spoke 3)) = 3)
    (tri₄ : M.perimeter (M.face (L.spoke 4)) = 3) :
    Nonempty (SplitWitness P.actualCounts a b c (P.actualCounts.degree d = 5) ×
      SplitWitness P.actualCounts b c d (P.actualCounts.degree a = 5)) := by
  let X := L.cyclicShift 1
  let Y := L.cyclicShift 2
  have xCenter : X.center ∉ P.rim := by simpa [X] using center
  have yCenter : Y.center ∉ P.rim := by simpa [Y] using center
  have xDegree : Fintype.card {d : D // M.tail d = X.center} = 5 := by simpa [X] using degree
  have yDegree : Fintype.card {d : D // M.tail d = Y.center} = 5 := by simpa [Y] using degree
  have offX : X.neighbor 3 ∉ P.rim ∨ X.neighbor 4 ∉ P.rim :=
    Or.inl (fourth.symm ▸ P.number_off d)
  have offY : Y.neighbor 3 ∉ P.rim ∨ Y.neighbor 4 ∉ P.rim :=
    Or.inr (first.symm ▸ P.number_off a)
  have oppX : (X.neighbor 3 ∉ P.rim ∧ M.underlyingGraph.degree (X.neighbor 3) = 5 ∨
      X.neighbor 4 ∉ P.rim ∧ M.underlyingGraph.degree (X.neighbor 4) = 5) ↔ P.actualCounts.degree d = 5 := by
    change (L.neighbor 4 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 4) = 5 ∨
      L.neighbor 0 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 0) = 5) ↔ _
    rw [fourth, P.degree_five_interior_name]
    simp [pin]
  have oppY : (Y.neighbor 3 ∉ P.rim ∧ M.underlyingGraph.degree (Y.neighbor 3) = 5 ∨
      Y.neighbor 4 ∉ P.rim ∧ M.underlyingGraph.degree (Y.neighbor 4) = 5) ↔ P.actualCounts.degree a = 5 := by
    change (L.neighbor 0 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 0) = 5 ∨
      L.neighbor 1 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 1) = 5) ↔ _
    rw [first, P.degree_five_interior_name]
    simp [pin]
  obtain ⟨left⟩ := Critical.splitWitness P crit smaller crit.len chordless X first second third
    xCenter xDegree offX tri₂ tri₃ oppX
  obtain ⟨right⟩ := Critical.splitWitness P crit smaller crit.len chordless Y second third fourth
    yCenter yDegree offY tri₃ tri₄ oppY
  exact ⟨left, right⟩

theorem Critical.singlePairWitness (crit : P.Critical) (smaller : SmallerDiscs.{u} M.edgeCount)
    (noniso : P.NoIsolated) (noFour : P.NoFourFives) (chordless : P.NoRimChords)
    (i : Fin P.outerVisits) (hw : P.actualCounts.visit i ∈ P.actualCounts.singleFives)
    (tri : ∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter (P.core.map.face
      ((P.actualLayout crit.1 noniso crit.simple crit.len).singleDarts (P.actualGraph noFour) i hw j).val) = 3) :
    let link := (P.actualLayout crit.1 noniso crit.simple crit.len).singleLink (P.actualGraph noFour) i hw
    Nonempty (SplitWitness P.actualCounts (link 0) (link 1) (link 2) (P.actualCounts.degree (link 3) = 5) ×
      SplitWitness P.actualCounts (link 1) (link 2) (link 3) (P.actualCounts.degree (link 0) = 5)) := by
  let A := P.actualLayout crit.1 noniso crit.simple crit.len
  let G := P.actualGraph noFour
  let link := A.singleLink G i hw
  let T := P.singleSpokes crit.1 noniso noFour crit.simple crit.len i hw
  let L := T.cyclicShift 4
  have center : T.center = P.number (.inr (P.actualCounts.visit i)) :=
    P.singleSpokes_center crit.1 noniso noFour crit.simple crit.len i hw
  have centerOff : L.center ∉ P.rim := by
    rw [show L.center = T.center from T.cyclicShift_center 4, center]
    exact P.number_off _
  have deg : Fintype.card {d : D // M.tail d = L.center} = 5 := by
    rw [show L.center = T.center from T.cyclicShift_center 4]
    exact P.singleSpokes_degree crit.1 noniso noFour crit.simple crit.len i hw
  have first : L.neighbor 1 = P.number (.inr (link 0)) :=
    P.singleSpokes_neighbor crit.1 noniso noFour crit.simple crit.len i hw tri 0
  have second : L.neighbor 2 = P.number (.inr (link 1)) :=
    P.singleSpokes_neighbor crit.1 noniso noFour crit.simple crit.len i hw tri 1
  have third : L.neighbor 3 = P.number (.inr (link 2)) :=
    P.singleSpokes_neighbor crit.1 noniso noFour crit.simple crit.len i hw tri 2
  have fourth : L.neighbor 4 = P.number (.inr (link 3)) :=
    P.singleSpokes_neighbor crit.1 noniso noFour crit.simple crit.len i hw tri 3
  have pin : L.neighbor 0 ∈ P.rim :=
    P.singleSpokes_last_rim crit.1 noniso noFour crit.simple crit.len i hw tri
  have tri₂ : M.perimeter (M.face (L.spoke 2)) = 3 :=
    P.singleSpokes_triangle crit.1 noniso noFour crit.simple crit.len i hw tri 1 (by decide)
  have tri₃ : M.perimeter (M.face (L.spoke 3)) = 3 :=
    P.singleSpokes_triangle crit.1 noniso noFour crit.simple crit.len i hw tri 2 (by decide)
  have tri₄ : M.perimeter (M.face (L.spoke 4)) = 3 :=
    P.singleSpokes_triangle crit.1 noniso noFour crit.simple crit.len i hw tri 3 (by decide)
  exact Critical.singleSplitWitness crit smaller chordless L first second third fourth pin centerOff deg
    tri₂ tri₃ tri₄

end FiveMinus.PlaneMap.RotationSystem.Disc
