module

public import FiveMinus.Star

@[expose] public section

/-! The four-fives obstruction for a rooted simple graph. The attachment sets are the actual
neighbours of a four-cycle outside that cycle. -/

namespace FiveMinus

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}

/-- Four distinct live vertices in cyclic order, each of degree five in the rooted graph. -/
structure FourCycle (G : SimpleGraph V) (s : Finset V) where
  vertex : Fin 4 ↪ V
  live : ∀ i, vertex i ∈ s
  step : ∀ i, G.Adj (vertex i) (vertex (i + 1))
  five : ∀ i, ((NamedTest.ofGraph G s).neighbors (vertex i)).card = 5

namespace FourCycle

variable (C : FourCycle G s)

abbrev initial (_ : FourCycle G s) : NamedTest V := NamedTest.ofGraph G s

def vertices : Finset V := univ.map C.vertex

omit [DecidableEq V] in
@[simp] theorem mem_vertices {x : V} : x ∈ C.vertices ↔ ∃ i, C.vertex i = x := by
  simp [vertices]

/-- The graph left after the four degree-five vertices are deleted. -/
def outside : NamedTest V := NamedTest.ofGraph G (s \ C.vertices)

@[simp] theorem mem_outside {x : V} : x ∈ C.outside.live ↔ x ∈ s ∧ x ∉ C.vertices := by
  simp [outside, NamedTest.ofGraph]

/-- A vertex outside the cycle which is adjacent to at least one of its vertices. -/
noncomputable def contacts : Finset V := by
  classical exact C.outside.live.filter (fun x => ∃ i, G.Adj (C.vertex i) x)

abbrev Contact := {x // x ∈ C.contacts}

abbrev contactEmbedding : C.Contact ↪ V := Function.Embedding.subtype _

@[simp] theorem mem_contacts {x : V} : x ∈ C.contacts ↔ x ∈ C.outside.live ∧
    ∃ i, G.Adj (C.vertex i) x := by
  classical simp [contacts]

theorem contact_live (p : C.Contact) : p.val ∈ C.outside.live := (C.mem_contacts.mp p.property).1

theorem contact_ne_vertex (p : C.Contact) (i : Fin 4) : p.val ≠ C.vertex i := by
  intro e
  exact (C.mem_outside.mp (C.contact_live p)).2 (C.mem_vertices.mpr ⟨i, e.symm⟩)

/-- The contacts of an individual cycle vertex. -/
noncomputable def attachments (i : Fin 4) : Finset C.Contact := by
  classical exact C.contacts.attach.filter (fun p => G.Adj (C.vertex i) p.val)

@[simp] theorem mem_attachments (i : Fin 4) (p : C.Contact) :
    p ∈ C.attachments i ↔ G.Adj (C.vertex i) p.val := by
  classical simp [attachments]

@[simp] theorem mem_map_attachments (i : Fin 4) (x : V) :
    x ∈ (C.attachments i).map C.contactEmbedding ↔
      x ∈ C.outside.live ∧ G.Adj (C.vertex i) x := by
  constructor
  · rintro hx
    rcases mem_map.mp hx with ⟨p, hp, rfl⟩
    exact ⟨C.contact_live p, (C.mem_attachments i p).mp hp⟩
  · rintro ⟨hx, ha⟩
    let p : C.Contact := ⟨x, C.mem_contacts.mpr ⟨hx, i, ha⟩⟩
    exact mem_map.mpr ⟨p, (C.mem_attachments i p).mpr ha, rfl⟩

theorem contact_neighbor {i : Fin 4} {p : C.Contact} (hp : p ∈ C.attachments i) :
    p.val ∈ (NamedTest.ofGraph G s).neighbors (C.vertex i) :=
  (NamedTest.mem_neighbors _ _ _).mpr ⟨(C.mem_outside.mp (C.contact_live p)).1,
    (C.mem_attachments i p).mp hp⟩

omit [DecidableEq V] in
theorem vertex_neighbor {i j : Fin 4} (h : G.Adj (C.vertex i) (C.vertex j)) :
    C.vertex j ∈ (NamedTest.ofGraph G s).neighbors (C.vertex i) :=
  (NamedTest.mem_neighbors _ _ _).mpr ⟨C.live j, h⟩

private theorem attachments_disjoint (i : Fin 4) (a : Finset V) (ha : a ⊆ C.vertices) :
    Disjoint ((C.attachments i).map C.contactEmbedding) a := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hxa
  exact (C.mem_outside.mp ((C.mem_map_attachments i x).mp hx).1).2 (ha hxa)

/-- The two cycle neighbours leave room for at most three external spokes. -/
theorem card_attachments_le_three (i : Fin 4) : (C.attachments i).card ≤ 3 := by
  classical
  let sides : Finset V := {C.vertex (i + 1), C.vertex (i + 3)}
  have distinct : C.vertex (i + 1) ≠ C.vertex (i + 3) := fun h => by
    have := C.vertex.injective h
    omega
  have previous : G.Adj (C.vertex i) (C.vertex (i + 3)) := by
    simpa only [show i + 3 + 1 = i by omega] using (C.step (i + 3)).symm
  have sidesOnCycle : sides ⊆ C.vertices := by
    intro x hx
    rcases (show x = C.vertex (i + 1) ∨ x = C.vertex (i + 3) from by simpa [sides] using hx)
      with rfl | rfl
    · exact C.mem_vertices.mpr ⟨_, rfl⟩
    · exact C.mem_vertices.mpr ⟨_, rfl⟩
  have sub : (C.attachments i).map C.contactEmbedding ∪ sides ⊆ C.initial.neighbors (C.vertex i) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
      exact C.contact_neighbor hp
    · rcases (show x = C.vertex (i + 1) ∨ x = C.vertex (i + 3) from by simpa [sides] using hx)
        with rfl | rfl
      · exact C.vertex_neighbor (C.step i)
      · exact C.vertex_neighbor previous
  have h := card_le_card sub
  rw [card_union_of_disjoint (C.attachments_disjoint i sides sidesOnCycle),
    card_map, show sides.card = 2 from card_pair distinct, C.five i] at h
  omega

/-- An attachment event drawn at the pivot by contraction of a spoke of the four-cycle region. -/
def contactEvent (p : C.Contact) (E U : Finset C.Contact) : NamedTest V :=
  C.outside.event p.val (E.map C.contactEmbedding) (U.map C.contactEmbedding)

/-- Geometric admissibility of the drawing with all spokes at a single contact. -/
structure AttachmentPlan (L : StarEvaluation V) : Prop where
  event : ∀ p E U, L.admissible (C.contactEvent p E U)

private theorem map_contact_subset (A : Finset C.Contact) :
    A.map C.contactEmbedding ⊆ C.outside.live := by
  intro x hx
  rcases mem_map.mp hx with ⟨p, _, rfl⟩
  exact C.contact_live p

/-- The abstract attachment algebra is the evaluation of actual tests on the graph outside
this four-cycle. -/
noncomputable def attachmentTests (L : StarEvaluation V) (h : C.AttachmentPlan L)
    (hinterior : C.vertex 3 ∉ L.rim) : AttachmentTests C.Contact where
  base := L.value C.outside
  event p E U := L.value (C.contactEvent p E U)
  star B := L.value (C.outside.star (C.vertex 3) (B.map C.contactEmbedding))
  empty_event p := by
    simp only [contactEvent, map_empty]
    exact L.event_empty _ (C.contact_live p)
  nonneg p E U := L.nonneg (h.event p E U)
  split p E U q := by
    simp only [contactEvent, map_insert]
    exact L.event_split _ (C.contact_live p) (C.contact_live q) (C.map_contact_subset E)
      (C.map_contact_subset U)
  empty_star := by
    simp only [map_empty]
    exact L.empty_star _ (fun hv => (C.mem_outside.mp hv).2 (C.mem_vertices.mpr ⟨3, rfl⟩))
      hinterior
  star_insert p B hp := by
    simp only [contactEvent, map_empty, map_insert]
    exact L.star_insert _ (fun hv => (C.mem_outside.mp hv).2 (C.mem_vertices.mpr ⟨3, rfl⟩))
      hinterior (C.contact_live p) (C.map_contact_subset B) (by simpa using hp)

end FourCycle
end FiveMinus
