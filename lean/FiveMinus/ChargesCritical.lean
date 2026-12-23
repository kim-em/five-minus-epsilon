module

public import FiveMinus.ChargesEmbedding
public import FiveMinus.Critical
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! Numerical splitting witnesses and incidence data for the discharging
argument in a critical disc. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V]
variable {C : DiscCounts V O F}

namespace InteriorGraph

/-- The undirected graph induced off the rim. -/
def graph (G : InteriorGraph C) : SimpleGraph V where
  Adj v w := w ∈ C.neighbors v
  symm := ⟨fun {_ _} => G.symmetric _ _⟩
  loopless := ⟨G.loopless⟩

theorem graph_neighbors (G : InteriorGraph C) (v : V) :
    G.graph.neighborFinset v = C.neighbors v := by
  ext w
  exact G.graph.mem_neighborFinset v w

theorem degree_identity (G : InteriorGraph C) (edgeCount : G.graph.edgeFinset.card = C.interiorEdges) :
    (∑ v, (C.degree v : ℝ)) = 2 * (C.interiorEdges : ℝ) + C.totalContact := by
  have deg : ∀ v, C.degree v = G.graph.degree v + C.contact v := by
    intro v
    simpa only [SimpleGraph.degree, G.graph_neighbors] using (G.degreeEq v).symm
  have h : (∑ v, C.degree v) = 2 * C.interiorEdges + ∑ v, C.contact v := by
    simp only [deg, Finset.sum_add_distrib, G.graph.sum_degrees_eq_twice_card_edges, edgeCount]
  exact_mod_cast h

end InteriorGraph

/-- A splitting configuration whose distinguished vertices and counts are
those of the surrounding disc. -/
structure SplitWitness (C : DiscCounts V O F) [Fintype O] [Fintype F]
    (a x b : V) (oppositeFive : Prop) where
  count : ℕ
  config : Split.Configuration (Fin count)
  localCounts : config.Neighborhood
  valid : config.Valid
  orderEq : config.result.order = Fintype.card V
  scoreEq : config.result.score = C.D
  xDegree : localCounts.xDegree = C.degree x
  xContacts : localCounts.xRimContacts = C.contact x
  aContacts : localCounts.aRimContacts = C.contact a
  bContacts : localCounts.bRimContacts = C.contact b
  opposite : localCounts.yzInteriorFive ↔ oppositeFive

variable [Fintype O] [Fintype F]

theorem SplitWitness.restrictions {a x b : V} {oppositeFive : Prop}
    (W : SplitWitness C a x b oppositeFive)
    (bad : C.D < 2.83 + (1 / 320 : ℝ) * Fintype.card V) :
    C.degree x ≠ 6 ∧ (oppositeFive → SplitContact C a x b) := by
  have hbad : W.config.result.score < 283 / 100 + Split.rho * W.config.result.order := by
    rw [W.orderEq, W.scoreEq]
    norm_num [Split.rho] at bad ⊢
    exact bad
  obtain ⟨hSix, hOpp⟩ := W.config.restrictions W.valid W.localCounts hbad
  refine ⟨by simpa only [W.xDegree] using hSix, ?_⟩
  intro h
  have out := hOpp (W.opposite.mpr h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [W.xDegree] using out.xFive
  · simpa only [W.xContacts] using out.xRim
  · simpa only [W.aContacts] using Nat.lt_of_succ_le out.aRim
  · simpa only [W.bContacts] using Nat.lt_of_succ_le out.bRim
  · simpa only [W.aContacts, W.bContacts] using out.combinedRim

namespace LinkEmbedding

variable {S : SectorIncidence C} {G : InteriorGraph C} (E : LinkEmbedding C S G)

/-- Build the splitting rules at complete positions from the genuine smaller
configurations supplied by restoring the identified path. -/
theorem splitRules (bad : C.D < 2.83 + (1 / 320 : ℝ) * Fintype.card V)
    (split : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i →
      SplitWitness C (E.link w (i + 4)) (E.link w i) (E.link w (i + 1))
        (C.degree (E.link w (i + 2)) = 5 ∨ C.degree (E.link w (i + 3)) = 5)) :
    E.SplitRules where
  noSix w hw i hc := ((split w hw i hc).restrictions bad).1
  split w hw i hc := ((split w hw i hc).restrictions bad).2

end LinkEmbedding

/-- At a single-contact five, index the four interior spokes starting just
after the pin. The two outer-walk neighbours are positions one and four. -/
structure SingleVisit (C : DiscCounts V O F) (i : O) where
  link : Fin 4 ↪ V
  left : C.visit (C.next i) = link 0
  right : C.visit (C.next.symm i) = link 3
  atTwo : SplitWitness C (link 0) (link 1) (link 2) (C.degree (link 3) = 5)
  atThree : SplitWitness C (link 1) (link 2) (link 3) (C.degree (link 0) = 5)

omit [Fintype O] [Fintype F] in
theorem mem_singleFives_iff {v : V} :
    v ∈ C.singleFives ↔ C.degree v = 5 ∧ C.contact v = 1 := by
  simp [DiscCounts.singleFives, DiscCounts.fives]

/-- The two local witnesses at one outer visit give exactly the pair used
in the single-contact argument. -/
def SingleVisit.splitPair {i : O} (S : SingleVisit C i)
    (left : C.visit (C.next i) ∈ C.singleFives) (right : C.visit (C.next.symm i) ∈ C.singleFives) :
    SinglePair (Fintype.card V) C.D := by
  rw [S.left, mem_singleFives_iff] at left
  rw [S.right, mem_singleFives_iff] at right
  exact {
    facesAtTwo := S.atTwo.count
    facesAtThree := S.atThree.count
    atTwo := S.atTwo.config
    atThree := S.atThree.config
    aroundTwo := S.atTwo.localCounts
    aroundThree := S.atThree.localCounts
    validAtTwo := S.atTwo.valid
    validAtThree := S.atThree.valid
    orderAtTwo := S.atTwo.orderEq
    orderAtThree := S.atThree.orderEq
    scoreAtTwo := S.atTwo.scoreEq
    scoreAtThree := S.atThree.scoreEq
    oppositeAtTwo := S.atTwo.opposite.mpr right.1
    oppositeAtThree := S.atThree.opposite.mpr left.1
    oneContactAtOne := S.atTwo.aContacts.trans left.2
    contactsAtThree := S.atTwo.bContacts.trans S.atThree.xContacts.symm }

omit [Fintype F] in
/-- The exposed vertices occur among the outer visits. -/
theorem exposed_of_visit (outerVisit : ∀ v, 0 < C.contact v → ∃ i, C.visit i = v) :
    C.exposed ⊆ C.outer := by
  intro v hv
  obtain ⟨o, ho⟩ := outerVisit v (Finset.mem_filter.mp hv).2
  exact Finset.mem_image.mpr ⟨o, Finset.mem_univ _, ho⟩

/-- Subtract the length-three faces from the face handshaking formula and
use Euler on the induced interior graph. -/
theorem euler_of_face_count (triangles : ℕ)
    (euler : (Fintype.card V : ℝ) - C.interiorEdges + triangles + Fintype.card F = C.components)
    (faceDegrees : 2 * (C.interiorEdges : ℝ) =
      Fintype.card O + 3 * triangles + ∑ f, (C.length f : ℝ))
    (minLength : ∀ f, 4 ≤ C.length f) :
    (C.interiorEdges : ℝ) = 3 * Fintype.card V - 3 * C.components - Fintype.card O - C.delta := by
  have hd : (C.delta : ℝ) = (∑ f, (C.length f : ℝ)) - 3 * Fintype.card F := by
    unfold DiscCounts.delta
    push_cast only [Nat.cast_sum]
    rw [show (∑ f, ((C.length f - 3 : ℕ) : ℝ)) = ∑ f, ((C.length f : ℝ) - 3) by
      exact Finset.sum_congr rfl fun f _ => by
        rw [Nat.cast_sub ((by decide : 3 ≤ 4).trans (minLength f))]
        norm_num]
    simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
  linarith

/-- Disc incidence data prior to calculating any payments. Euler is stated
on the induced interior graph, with its outer walks counted separately. -/
structure EmbeddedIncidences (k m edges long : ℕ) where
  visits : ℕ
  faces : ℕ
  triangles : ℕ
  C : DiscCounts (Fin m) (Fin visits) (Fin faces)
  G : InteriorGraph C
  S : SectorIncidence C
  E : LinkEmbedding C S G
  edgeEq : edges = k + C.interiorEdges + C.totalContact
  insideEdges : G.graph.edgeFinset.card = C.interiorEdges
  longEq : long = C.longFaces
  component : 1 ≤ C.components
  minimum : ∀ v, 5 ≤ C.degree v
  euler : (m : ℝ) - C.interiorEdges + triangles + faces = C.components
  faceDegrees : 2 * (C.interiorEdges : ℝ) =
    visits + 3 * triangles + ∑ f, (C.length f : ℝ)
  outerVisit : ∀ v, 0 < C.contact v → ∃ i, C.visit i = v
  minLength : ∀ f, 4 ≤ C.length f
  boundedFaces : faces ≤ C.longFaces
  corners : ∀ f, C.corners f = Finset.univ.image (S.boundary f)
  deepSplit : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i →
    SplitWitness C (E.link w (i + 4)) (E.link w i) (E.link w (i + 1))
      (C.degree (E.link w (i + 2)) = 5 ∨ C.degree (E.link w (i + 3)) = 5)
  singleVisit : ∀ i, C.visit i ∈ C.singleFives → C.visit i ∉ repeatedVertices C.visit →
    C.visit i ∉ C.nontriangular → SingleVisit C i
  radius : Covered C

end FiveMinus.Discharge
