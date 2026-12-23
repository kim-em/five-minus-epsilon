module

public import FiveMinus.ChargesMapCritical
public import FiveMinus.InteriorEuler
public import FiveMinus.RetentionDisc

@[expose] public section

/-! The discharging incidences obtained by deleting the rim of a disc. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open Equiv Equiv.Perm Finset SimpleGraph
open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

abbrev OuterDart := {d : P.core.Dart // P.core.map.face d ∈ P.core.outer}

def outerVisits : ℕ := Fintype.card P.OuterDart

def outerNumber : Fin P.outerVisits ≃ P.OuterDart :=
  (Fintype.equivFin _).symm

def outerNext : Equiv.Perm P.OuterDart :=
  P.core.map.facePerm.subtypePerm (fun d => by rw [P.core.map.face_facePerm])

def longIntact : Finset M.Face :=
  P.core.intact.filter (fun f => 4 ≤ M.perimeter f)

def longNumber : Fin P.longIntact.card ≃ ↥P.longIntact :=
  (Finset.equivFin _).symm

def longCore : Fin P.longIntact.card ↪ P.core.map.Face where
  toFun f := P.core.intactFace ⟨(P.longNumber f).val,(mem_filter.mp (P.longNumber f).property).1⟩
  inj' := by
    intro f g h
    exact P.longNumber.injective (Subtype.ext
      (congrArg (Subtype.val : ↥P.core.intact → M.Face) (P.core.intactFace.injective h)))

theorem longCore_not_outer (f : Fin P.longIntact.card) :
    P.longCore f ∉ P.core.outer :=
  P.core.intactFace_not_outer ⟨(P.longNumber f).val,(mem_filter.mp (P.longNumber f).property).1⟩

theorem longCore_len (f : Fin P.longIntact.card) :
    P.core.map.perimeter (P.longCore f) = M.perimeter (P.longNumber f).val :=
  P.core.intact_perimeter ⟨(P.longNumber f).val,(mem_filter.mp (P.longNumber f).property).1⟩

theorem longCore_ge_four (f : Fin P.longIntact.card) :
    4 ≤ P.core.map.perimeter (P.longCore f) := by
  rw [P.longCore_len]
  exact (mem_filter.mp (P.longNumber f).property).2

theorem not_outside_of_intact {f : M.Face} (h : f ∈ P.core.intact) : f ≠ P.outside := by
  rintro rfl
  have hd := (P.core.mem_intact _).mp h P.first (P.mem_boundaryDarts.mp P.first_mem)
  exact hd.1 (P.tail_rim (P.mem_boundaryDarts.mp P.first_mem))

def actualLongFaces : ℕ :=
  (P.innerFaces.filter fun f => 4 ≤ M.perimeter f).card

theorem longIntact_le : P.longIntact.card ≤ P.actualLongFaces := by
  apply Finset.card_le_card
  intro f hf
  obtain ⟨hi,hl⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨P.not_outside_of_intact hi,mem_univ _⟩,hl⟩

def actualDegree (i : Fin P.order) : ℕ :=
  (P.neighbors i).card + (P.pins i).card

/-- The finite lists record the actual degree in the disc, including rim neighbours. -/
theorem graph_degree_eq (i : Fin P.order) : P.graph.degree (.inr i) = P.actualDegree i := by
  let f : ↥(P.pins i) ⊕ ↥(P.neighbors i) → P.graph.neighborSet (.inr i)
    | .inl j => ⟨.inl j.val,(P.mem_pins i j.val).mp j.property⟩
    | .inr j => ⟨.inr j.val,(P.mem_neighbors i j.val).mp j.property⟩
  let e := Equiv.ofBijective f (by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      · have he := congrArg (Subtype.val : P.graph.neighborSet (.inr i) → _) h
        change Sum.inl a.val = Sum.inr b.val at he
        cases he
      · have he := congrArg (Subtype.val : P.graph.neighborSet (.inr i) → _) h
        change Sum.inr a.val = Sum.inl b.val at he
        cases he
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
    · rintro ⟨j,hj⟩
      cases j with
      | inl a => exact ⟨.inl ⟨a,(P.mem_pins i a).mpr hj⟩,rfl⟩
      | inr a => exact ⟨.inr ⟨a,(P.mem_neighbors i a).mpr hj⟩,rfl⟩)
  have h := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    P.graph.card_neighborSet_eq_degree] at h
  exact h.symm.trans (Nat.add_comm _ _)

def actualBoundary (f : Fin P.longIntact.card)
    (i : Fin (P.core.map.perimeter (P.longCore f))) : Fin P.order :=
  P.coreIndex (P.core.map.tail (FaceCycles.number P.core.map (P.longCore f) i).val)

def actualCounts : DiscCounts (Fin P.order) (Fin P.outerVisits) (Fin P.longIntact.card) where
  degree := P.actualDegree
  contact i := (P.pins i).card
  visit o := P.coreIndex (P.core.map.tail (P.outerNumber o).val)
  next := P.outerNumber.symm.permCongr P.outerNext
  length f := P.core.map.perimeter (P.longCore f)
  corners f := univ.image (P.actualBoundary f)
  neighbors := P.neighbors
  components := Fintype.card P.core.map.Component
  interiorEdges := P.core.map.edgeCount
  longFaces := P.actualLongFaces

def NoFourFives : Prop :=
  ∀ a b c d : Fin P.order, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    b ∈ P.neighbors a → c ∈ P.neighbors b → d ∈ P.neighbors c → a ∈ P.neighbors d →
    P.actualDegree a = 5 → P.actualDegree b = 5 → P.actualDegree c = 5 → P.actualDegree d = 5 → False

theorem actualGraph (noFour : P.NoFourFives) : InteriorGraph P.actualCounts where
  symmetric := fun v w h => (P.mem_neighbors w v).mpr ((P.mem_neighbors v w).mp h).symm
  loopless := fun v h => P.graph.irrefl ((P.mem_neighbors v v).mp h)
  degreeEq _ := rfl
  noFour := noFour

def actualIdentification (hs : M.SimpleEdges) (noniso : P.NoIsolated) :
    Identification P.actualCounts P.core.map where
  vertex := P.coreEquiv noniso
  atVertex := P.atVertex hs
  headEq _ _ := rfl

def actualLayout (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f) :
    FaceLayout P.actualCounts P.core.map (P.actualIdentification hs noniso) where
  outer := P.core.outer
  outerDart := P.outerNumber
  longFace := P.longCore
  lengthEq _ := rfl
  longNotOuter := P.longCore_not_outer
  otherTriangle := by
    intro f notOuter notLong
    obtain ⟨g,hg⟩ := P.core.classify_face P.core_counts.2.2 notOuter
    have hp : P.core.map.perimeter f = M.perimeter g.val := by
      rw [← hg]
      exact P.core.intact_perimeter g
    have hlo := len g.val
    rw [hp]
    by_contra! hne
    have hi : g.val ∈ P.longIntact := mem_filter.mpr ⟨g.property,by omega⟩
    let i := P.longNumber.symm ⟨g.val,hi⟩
    have he : P.longNumber i = ⟨g.val,hi⟩ := P.longNumber.apply_symm_apply _
    apply notLong i
    change P.core.intactFace ⟨(P.longNumber i).val,_⟩ = f
    exact (congrArg P.core.intactFace
      (Subtype.ext (congrArg (Subtype.val : ↥P.longIntact → M.Face) he))).trans hg
  simpleFour := fun f _ =>
    P.core.intact_simple ⟨(P.longNumber f).val,(mem_filter.mp (P.longNumber f).property).1⟩
      (simple _)
  visitEq _ := rfl
  nextEq := by
    intro o
    change (P.outerNumber (P.outerNumber.symm.permCongr P.outerNext o)).val =
      P.core.map.facePerm (P.outerNumber o).val
    simp only [permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl

theorem actualCorners (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f) (f : Fin P.longIntact.card) :
    P.actualCounts.corners f = univ.image ((P.actualLayout hs noniso simple len).boundary f) := rfl

theorem actualOuterVisit (noniso : P.NoIsolated) (i : Fin P.order)
    (h : 0 < P.actualCounts.contact i) : ∃ o, P.actualCounts.visit o = i := by
  obtain ⟨a,ha,hf⟩ := P.core_visit noniso h
  refine ⟨P.outerNumber.symm ⟨a,hf⟩, ?_⟩
  change P.coreIndex (P.core.map.tail (P.outerNumber (P.outerNumber.symm ⟨a,hf⟩)).val) = i
  rw [Equiv.apply_symm_apply]
  exact ha

theorem actualComponents_pos (noniso : P.NoIsolated) (positive : 0 < P.order) :
    1 ≤ P.actualCounts.components := by
  let i : Fin P.order := ⟨0,positive⟩
  obtain ⟨j,hj⟩ := noniso i
  obtain ⟨a,_,_⟩ := P.core_dart hj
  exact Fintype.card_pos_iff.mpr ⟨P.core.map.component a⟩

end FiveMinus.PlaneMap.RotationSystem.Disc
