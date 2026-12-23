module

public import FiveMinus.InteriorCountsMap
public import FiveMinus.ChargesActualSplit
public import FiveMinus.ChargesReindexSplit

@[expose] public section

/-! Transfer actual restored configurations to the numbered discharging counts. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge FiveMinus.Split
open Equiv Finset SimpleGraph
open scoped Classical BigOperators

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem actualFilling_score (hs : M.SimpleEdges) (chordless : P.NoRimChords) :
    (Filling.ofDisc P).score = P.actualCounts.D := by
  have e : (M.edgeCount : ℝ) = P.rimLength + P.core.map.edgeCount +
      (∑ i, (P.pins i).card : ℕ) := by exact_mod_cast P.edgeCount_add_contacts hs chordless
  simp only [Filling.score, Filling.ofDisc, Disc.deficiency, DiscCounts.D, DiscCounts.d,
    DiscCounts.totalContact, actualCounts, actualLongFaces, Fintype.card_fin, Int.cast_sub,
    Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  linarith

theorem actualDegree_of_supported (hs : M.SimpleEdges) {G : SupportedGraph M.Vertex}
    (hg : G.graph = M.underlyingGraph) (i : Fin P.order) :
    (G.test.neighbors (P.number (.inr i))).card = P.actualDegree i :=
  (supported_neighbors_card hs hg _).trans (P.original_spoke_count hs i)

theorem pinCount_of_supported {G : SupportedGraph M.Vertex}
    (hg : G.graph = M.underlyingGraph) (i : Fin P.order) :
    G.rimContacts P.rim (P.number (.inr i)) = (P.pins i).card := by
  let A := G.test.neighbors (P.number (.inr i)) ∩ P.rim
  let f (j : ↥(P.pins i)) : ↥A := by
    have h : G.graph.Adj (P.number (.inr i)) (P.number (.inl j.val)) :=
      hg.symm ▸ (P.mem_pins i j.val).mp j.property
    exact ⟨P.number (.inl j.val),mem_inter.mpr
      ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨G.supported h.symm,h⟩,P.boundary_mem _⟩⟩
  let e := Equiv.ofBijective f (by
    constructor
    · intro a b h
      have he : P.number (.inl a.val) = P.number (.inl b.val) := congrArg Subtype.val h
      exact Subtype.ext (Sum.inl.inj (P.number.injective he))
    · intro x
      obtain ⟨hx,hrim⟩ := mem_inter.mp x.property
      obtain ⟨i', hi⟩ := P.number.surjective x.val
      cases i' with
      | inl j =>
        have h := (NamedTest.mem_neighbors _ _ _).mp hx |>.2
        have hj : P.graph.Adj (.inr i) (.inl j) := by
          change M.underlyingGraph.Adj (P.number (.inr i)) (P.number (.inl j))
          rw [hi, ← hg]
          exact h
        exact ⟨⟨j,(P.mem_pins i j).mpr hj⟩,Subtype.ext hi⟩
      | inr j => exact (P.number_off j (hi.symm ▸ hrim)).elim)
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe] at h
  unfold SupportedGraph.rimContacts
  calc
    _ = A.card := congrArg Finset.card (Finset.ext (by
      intro y
      simp only [A, mem_inter, NamedTest.mem_neighbors]))
    _ = _ := h.symm

theorem supported_interior_five_at_number (hs : M.SimpleEdges) {G : SupportedGraph M.Vertex}
    (hg : G.graph = M.underlyingGraph) (i : Fin P.order) :
    (P.number (.inr i) ∉ P.rim ∧ (G.test.neighbors (P.number (.inr i))).card = 5) ↔
      P.actualCounts.degree i = 5 := by
  rw [P.actualDegree_of_supported hs hg i]
  exact ⟨And.right, fun h => ⟨P.number_off i,h⟩⟩

theorem supported_no_interior_five_at_pin (G : SupportedGraph M.Vertex) (i : Fin P.rimLength) :
    ¬ (P.number (.inl i) ∉ P.rim ∧ (G.test.neighbors (P.number (.inl i))).card = 5) :=
  fun h => h.1 (P.boundary_mem i)

end FiveMinus.PlaneMap.RotationSystem.Disc

namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Discharge FiveMinus.Split
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P)

/-- A restored configuration with the smaller-disc bounds supplies the numbered splitting witness. -/
def actualWitness {a x b : Fin P.order} {oppositeFive : Prop}
    (chordless : P.NoRimChords)
    (nameA : R.a = P.number (.inr a)) (nameX : S.x = P.number (.inr x))
    (nameB : R.b = P.number (.inr b)) (opposite : S.placement.OppositeFive ↔ oppositeFive)
    (smallerIdentified : (Filling.ofDisc S.identifiedDisc).Induction)
    (smallerFillings : ∀ f ∈ (S.facial.restoredDisc P S.retainedRim).innerFaces,
      (Filling.ofDisc (S.facial.filling P.sphere f)).Induction) :
    SplitWitness P.actualCounts a x b oppositeFive :=
  SplitWitness.ofConfiguration S.config S.placement.neighborhood (S.valid smallerIdentified smallerFillings)
    (by change P.order = Fintype.card (Fin P.order); exact (Fintype.card_fin _).symm)
    (P.actualFilling_score S.simpleEdges chordless)
    (by change (R.original.test.neighbors S.x).card = P.actualDegree x
        rw [nameX]; exact P.actualDegree_of_supported S.simpleEdges R.originalGraph x)
    (by change R.original.rimContacts P.rim S.x = (P.pins x).card
        rw [nameX]; exact P.pinCount_of_supported R.originalGraph x)
    (by change R.original.rimContacts P.rim R.a = (P.pins a).card
        rw [nameA]; exact P.pinCount_of_supported R.originalGraph a)
    (by change R.original.rimContacts P.rim R.b = (P.pins b).card
        rw [nameB]; exact P.pinCount_of_supported R.originalGraph b)
    opposite

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
