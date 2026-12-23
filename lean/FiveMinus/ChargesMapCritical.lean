module

public import FiveMinus.ChargesMapCounts
public import FiveMinus.ChargesSingle
public import FiveMinus.ChargesFlatMap
public import FiveMinus.ChargesArea
public import FiveMinus.ChargesContact

@[expose] public section

/-! Assemble the area argument from an interior rotation system and local
identification witnesses. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.MapNeighbors

open FiveMinus.PlaneMap
open Finset
open scoped Classical

/-- The embedded interior graph and the numerical data inherited after
identifying the flanks of a complete position. -/
structure MapIncidences (k m edges long : ℕ) where
  visits : ℕ
  faces : ℕ
  Darts : Type*
  finiteDarts : Fintype Darts
  M : RotationSystem Darts
  C : DiscCounts (Fin m) (Fin visits) (Fin faces)
  G : InteriorGraph C
  J : Identification C M
  A : @FaceLayout Darts (Fin m) (Fin visits) (Fin faces) C M finiteDarts J
  edgeEq : edges = k + C.interiorEdges + C.totalContact
  insideEdges : C.interiorEdges = M.edgeCount
  longEq : long = C.longFaces
  component : 1 ≤ C.components
  minimum : ∀ v, 5 ≤ C.degree v
  euler : M.Euler = 2 * (C.components : ℤ)
  outerCount : A.outer.card = C.components
  outerVisit : ∀ v, 0 < C.contact v → ∃ i, C.visit i = v
  minLength : ∀ f, 4 ≤ C.length f
  boundedFaces : faces ≤ C.longFaces
  corners : ∀ f, C.corners f = Finset.univ.image (A.boundary f)
  deepSplit : ∀ w ∈ C.deepFives, ∀ i, (A.sectors G).Complete w i →
    SplitWitness C (J.link G w (i + 4)) (J.link G w i) (J.link G w (i + 1))
      (C.degree (J.link G w (i + 2)) = 5 ∨ C.degree (J.link G w (i + 3)) = 5)
  singleSplit : ∀ i (hw : C.visit i ∈ C.singleFives),
    (∀ j : Fin 4, j ≠ 0 → M.perimeter (M.face (A.singleDarts G i hw j).val) = 3) →
      let link := A.singleLink G i hw
      SplitWitness C (link 0) (link 1) (link 2) (C.degree (link 3) = 5) ×
        SplitWitness C (link 1) (link 2) (link 3) (C.degree (link 0) = 5)
  shortFaces : @ShortFaces Darts (Fin m) (Fin visits) (Fin faces) finiteDarts C M J
  flatExclusion : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False

attribute [instance] MapIncidences.finiteDarts

def MapIncidences.toEmbedded {k m edges long : ℕ} (I : MapIncidences k m edges long) :
    EmbeddedIncidences k m edges long := by
  letI := I.finiteDarts
  exact {
    visits := I.visits
    faces := I.faces
    triangles := I.A.triangles.card
    C := I.C
    G := I.G
    S := I.A.sectors I.G
    E := I.A.links I.G
    edgeEq := I.edgeEq
    insideEdges := (I.J.graph_edgeCount I.G).trans I.insideEdges.symm
    longEq := I.longEq
    component := I.component
    minimum := I.minimum
    euler := by simpa only [Fintype.card_fin] using I.A.euler I.euler I.insideEdges I.outerCount
    faceDegrees := by
      have h := I.A.faceDegrees
      rw [← I.insideEdges, Fintype.card_fin] at h
      exact_mod_cast h
    outerVisit := I.outerVisit
    minLength := I.minLength
    boundedFaces := I.boundedFaces
    corners := I.corners
    deepSplit := I.deepSplit
    singleVisit := fun i hw hrep hn =>
      let p := I.singleSplit i hw (I.A.single_sector_triangle I.G i hw hrep hn (fun f => by
        ext v
        rw [I.corners f]
        simp))
      I.A.singleVisit I.G i hw p.1 p.2
    radius := I.A.radius_of_flat_exclusion I.G
      (fun f => by
        ext v
        rw [I.corners f]
        simp) I.shortFaces I.minimum I.flatExclusion }

open Area in
theorem MapIncidences.bound {k m edges long : ℕ} (I : MapIncidences k m edges long) :
    283 / 100 + rho * m ≤ discountedDefect k m edges long := by
  let _ : DecidableEq (Fin m) := Classical.decEq _
  let W := I.toEmbedded
  have hscore : I.C.D = (discountedDefect k m edges long : ℝ) := by
    unfold DiscCounts.D DiscCounts.d discountedDefect defect
    rw [Fintype.card_fin]
    have he : (edges : ℝ) = k + (I.C.interiorEdges : ℝ) + I.C.totalContact := by
      exact_mod_cast I.edgeEq
    have hl : (long : ℝ) = I.C.longFaces := by exact_mod_cast I.longEq
    push_cast
    linarith
  by_contra! bad
  have badD : I.C.D < 2.83 + (1 / 320 : ℝ) * Fintype.card (Fin m) := by
    rw [hscore, Fintype.card_fin]
    have hc : (discountedDefect k m edges long : ℝ) < ((283 / 100 + rho * m : ℚ) : ℝ) := by
      exact_mod_cast bad
    norm_num [rho] at hc ⊢
    exact hc
  have exposedOuter := exposed_of_visit I.outerVisit
  have euler := euler_of_face_count (C := W.C) W.triangles
    (by simpa only [Fintype.card_fin] using W.euler)
    (by simpa only [Fintype.card_fin] using W.faceDegrees) W.minLength
  have handshake := I.G.degree_identity W.insideEdges
  have rules := (I.A.links I.G).splitRules badD I.deepSplit
  have charge := (I.A.links I.G).charge320 rules I.minimum exposedOuter I.minLength
    (by simpa using I.boundedFaces)
  have single := I.C.single_contacts_le exposedOuter
    (fun i hw hr hn hl hh => (W.singleVisit i hw hr hn).adjacent_contacts badD hl hh)
  have hB : I.C.exposed.card ≤ Fintype.card (Fin I.visits) :=
    (Finset.card_le_card exposedOuter).trans
      ((Finset.card_image_le (s := Finset.univ)).trans_eq Finset.card_univ)
  have single' : ((I.C.singleFives \ I.C.nontriangular).card : ℝ) ≤
      (∑ v, ((I.C.contact v - 2 : ℕ) : ℝ)) + 2 * (I.C.exposed \ I.C.fives).card +
      2 * ((Fintype.card (Fin I.visits) : ℝ) - I.C.exposed.card) := by
    have hc : ((I.C.singleFives \ I.C.nontriangular).card : ℝ) ≤
        (∑ v, ((I.C.contact v - 2 : ℕ) : ℝ)) + 2 * (I.C.exposed \ I.C.fives).card +
        2 * ((Fintype.card (Fin I.visits) - I.C.exposed.card : ℕ) : ℝ) := by exact_mod_cast single
    rwa [Nat.cast_sub hB] at hc
  have links := I.A.area_of_flat_exclusion I.G
    (fun f => by ext v; rw [I.corners f]; simp) I.shortFaces I.minimum I.flatExclusion exposedOuter
  exact (not_le_of_gt badD) (DiscCounts.area320 (I.A.sectors I.G)
    (fun f => by ext v; rw [I.corners f]; simp [FaceLayout.sectors]) I.component
    I.minimum euler handshake exposedOuter charge (by exact_mod_cast I.C.contact_budget)
    single' links)

end FiveMinus.Discharge.MapNeighbors
