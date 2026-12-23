module

public import FiveMinus.ChargesSplitDegrees

@[expose] public section

/-! Once the faces are cut out, the local placement of the three discarded
spokes and the singleton edge counts give the splitting neighbourhood. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset Split
open scoped Classical

variable {V ι : Type*}

/-- The location of the discarded spokes in the face fillings of the
retained skeleton. Vertex names are those before the identification.
The singleton edge counts refer to the original neighbours of the vertex. -/
structure SplitPlacement (G H : SupportedGraph V) (rim : Finset V) (a v b x y z : V)
    (p : Configuration ι) where
  below : H.Below (G.merge v a b)
  liveB : b ∈ H.live
  bInterior : b ∉ rim
  minimum : ∀ w ∈ H.live, w ∉ rim → 5 ≤ (H.test.neighbors w).card
  originalMinimum : ∀ w, w ∉ rim → 5 ≤ (G.test.neighbors w).card
  identifiedOrder : p.identified.order = (H.interior rim).card
  aNotCenter : a ≠ v
  bNotCenter : b ≠ v
  xNeB : x ≠ b
  yNeB : y ≠ b
  zNeB : z ≠ b
  xInterior : x ∉ rim
  yzInterior : y ∉ rim ∨ z ∉ rim
  xFlanks : a ∈ G.test.neighbors x ∧ b ∈ G.test.neighbors x
  xCenter : v ∈ G.test.neighbors x
  yCenter : v ∈ G.test.neighbors y
  zCenter : v ∈ G.test.neighbors z
  onlyA : ∃ w, H.graph.Adj b w ∧ ¬ G.graph.Adj b w
  onlyB : ∃ w, H.graph.Adj b w ∧ ¬ G.graph.Adj a w
  xVertices : Finset V
  yzVertices : Finset V
  xCard : xVertices.card = p.xSide.filling.order
  yzCard : yzVertices.card = p.yzSide.filling.order
  xPlacement : x ∉ H.live → x ∈ xVertices
  yPlacement : y ∉ rim → y ∉ H.live → y ∈ yzVertices
  zPlacement : z ∉ rim → z ∉ H.live → z ∈ yzVertices
  xChords : ℕ
  xDeficiency : x ∈ xVertices → p.xSide.filling.order = 1 →
    p.xSide.filling.deficiency = ((G.test.neighbors x).card : ℤ) + xChords - 3
  ySingleton : y ∈ yzVertices → p.yzSide.filling.order = 1 →
    ∃ chords : ℕ, 1 ≤ chords ∧
      p.yzSide.filling.deficiency = ((G.test.neighbors y).card : ℤ) + chords - 3
  zSingleton : z ∈ yzVertices → p.yzSide.filling.order = 1 →
    ∃ chords : ℕ, 1 ≤ chords ∧
      p.yzSide.filling.deficiency = ((G.test.neighbors z).card : ℤ) + chords - 3
  xOffRimNeighbors : p.identified.order = 1 → p.xSide.filling.order = 1 →
    G.test.neighbors x \ rim = {a, v, b}
  aNeB : a ≠ b

namespace SplitPlacement

variable {G H : SupportedGraph V} {rim : Finset V} {a v b x y z : V} {p : Configuration ι}
variable (S : SplitPlacement G H rim a v b x y z p)

def OppositeFive (_ : SplitPlacement G H rim a v b x y z p) : Prop :=
  (y ∉ rim ∧ (G.test.neighbors y).card = 5) ∨ (z ∉ rim ∧ (G.test.neighbors z).card = 5)

include S in
theorem x_absent_of_six (h : (G.test.neighbors x).card = 6) : x ∉ H.live := by
  apply removed_of_degree_drop S.below (fun hx => S.minimum x hx S.xInterior)
  have := degree_drop_two S.xNeB S.aNotCenter S.bNotCenter S.xFlanks.1 S.xFlanks.2 S.xCenter
  omega

include S in
theorem absent_of_single_order (h : p.identified.order = 1) {w : V}
    (hr : w ∉ rim) (hne : w ≠ b) : w ∉ H.live := by
  intro hl
  exact hne (only_interior (S.identifiedOrder.symm.trans h) S.liveB S.bInterior hl hr)

theorem chosen_y_or_z (h : p.identified.order = 1 ∨ S.OppositeFive) :
    (y ∈ S.yzVertices ∧ y ∉ rim) ∨ (z ∈ S.yzVertices ∧ z ∉ rim) := by
  rcases h with h | (⟨hi, hd⟩ | ⟨hi, hd⟩)
  · rcases S.yzInterior with hy | hz
    · exact Or.inl ⟨S.yPlacement hy (S.absent_of_single_order h hy S.yNeB), hy⟩
    · exact Or.inr ⟨S.zPlacement hz (S.absent_of_single_order h hz S.zNeB), hz⟩
  · have hnot := removed_of_degree_drop S.below (fun hl => S.minimum y hl hi) (by
      have := degree_drop_one (a := a) S.yNeB S.yCenter
      omega)
    exact Or.inl ⟨S.yPlacement hi hnot, hi⟩
  · have hnot := removed_of_degree_drop S.below (fun hl => S.minimum z hl hi) (by
      have := degree_drop_one (a := a) S.zNeB S.zCenter
      omega)
    exact Or.inr ⟨S.zPlacement hi hnot, hi⟩

/-- The actual placement data imply all the local rational hypotheses of
the two-face splitting inequality. -/
def neighborhood : p.Neighborhood where
  xInside := x ∈ S.xVertices
  yzInteriorFive := S.OppositeFive
  xDegree := (G.test.neighbors x).card
  xChords := S.xChords
  xRimContacts := G.rimContacts rim x
  aRimContacts := G.rimContacts rim a
  bRimContacts := G.rimContacts rim b
  xInsideOfSix := fun h => S.xPlacement (S.x_absent_of_six h)
  xInsideOfOne := fun h => S.xPlacement (S.absent_of_single_order h S.xInterior S.xNeB)
  xNonempty := fun h => S.xCard ▸ Finset.one_le_card.mpr ⟨x, h⟩
  xSingleton := fun hx h => ⟨S.originalMinimum x S.xInterior, S.xDeficiency hx h⟩
  yzNonempty := by
    intro h
    obtain (⟨hy, _⟩ | ⟨hz, _⟩) := S.chosen_y_or_z h
    · exact S.yzCard ▸ Finset.one_le_card.mpr ⟨y, hy⟩
    · exact S.yzCard ▸ Finset.one_le_card.mpr ⟨z, hz⟩
  yzSingleton := by
    intro h hsingle
    obtain (⟨hy, hyr⟩ | ⟨hz, hzr⟩) := S.chosen_y_or_z h
    · obtain ⟨chords, hc, hd⟩ := S.ySingleton hy hsingle
      exact ⟨_, _, hc, ⟨S.originalMinimum y hyr, hd⟩⟩
    · obtain ⟨chords, hc, hd⟩ := S.zSingleton hz hsingle
      exact ⟨_, _, hc, ⟨S.originalMinimum z hzr, hd⟩⟩
  xDegreeOfOne := fun h hx =>
    degree_eq_three_add_contacts S.aNotCenter S.aNeB S.bNotCenter.symm (S.xOffRimNeighbors h hx)
  rimRepresentatives := fun h => singleton_identified_spokes S.below (S.identifiedOrder.symm.trans h)
    S.liveB S.bInterior (S.minimum b S.liveB S.bInterior) S.onlyA S.onlyB

end SplitPlacement
end FiveMinus.Discharge.SupportedGraph
