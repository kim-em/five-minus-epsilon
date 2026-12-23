module

public import FiveMinus.ChargesMap
public import FiveMinus.ChargesSplitAccounting
public import FiveMinus.PlaneMapGraph

@[expose] public section

/-! Edge accounting for empty and singleton face fillings. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge.MapNeighbors
open Equiv Equiv.Perm Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem reverse_not_outside {d : D} (h : M.face d = P.outside) :
    M.face (M.rev d) ≠ P.outside := by
  intro hr
  have step : M.facePerm d = M.rev d :=
    P.simple ((M.face_facePerm d).trans h) hr (M.tail_facePerm d)
  have back : M.facePerm (M.rev d) = d :=
    P.simple ((M.face_facePerm (M.rev d)).trans hr) h
      ((M.tail_facePerm (M.rev d)).trans (congrArg M.tail (M.rev_invol d)))
  let σ := FaceCycles.step M P.outside
  let t : FaceCycles.Dart M P.outside := ⟨d, h⟩
  have cyc : σ.IsCycleOn (Finset.univ : Finset (FaceCycles.Dart M P.outside)) := by
    simpa using FaceCycles.cyclic M P.outside
  have twice : (σ ^ (2 : ℕ)) t = t := by
    apply Subtype.ext
    change M.facePerm (M.facePerm d) = d
    rw [step, back]
  have hd := (cyc.pow_apply_eq (Finset.mem_univ t)).mp twice
  rw [Finset.card_univ] at hd
  have hle : P.rimLength ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hl := P.length
  change 3 ≤ P.rimLength at hl
  omega

def rimEdgeEmbedding : {d : D // M.face d = P.outside} ↪ M.Edge where
  toFun d := M.edge d.val
  inj' := by
    intro d e he
    rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with h | h
    · exact Subtype.ext h
    · exact (P.reverse_not_outside e.property (h ▸ d.property)).elim

def rimEdges : Finset M.Edge := Finset.univ.map P.rimEdgeEmbedding

theorem card_rimEdges : P.rimEdges.card = P.rimLength := by
  unfold rimEdges
  rw [Finset.card_map, Finset.card_univ]
  rfl

theorem mem_rimEdges {d : D} : M.edge d ∈ P.rimEdges ↔
    M.face d = P.outside ∨ M.face (M.rev d) = P.outside := by
  constructor
  · intro h
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
    rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with h | h
    · exact Or.inl (h.symm ▸ e.property)
    · exact Or.inr (h ▸ e.property)
  · rintro (h | h)
    · exact Finset.mem_map.mpr ⟨⟨d, h⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨⟨M.rev d, h⟩, Finset.mem_univ _, M.edge_rev d⟩

def spokeEmbedding (hs : M.SimpleEdges) (x : M.Vertex) : {d : D // M.tail d = x} ↪ M.Edge where
  toFun d := M.edge d.val
  inj' := by
    intro d e he
    rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with h | h
    · exact Subtype.ext h
    · have h' : M.tail d.val = M.head e.val := congrArg M.tail h
      exact (hs.noLoop e.val (e.property.trans (d.property.symm.trans h'))).elim

def spokes (hs : M.SimpleEdges) (x : M.Vertex) : Finset M.Edge :=
  Finset.univ.map (spokeEmbedding hs x)

theorem card_spokes (hs : M.SimpleEdges) (x : M.Vertex) :
    (spokes hs x).card = Fintype.card {d : D // M.tail d = x} := by
  rw [spokes, Finset.card_map, Finset.card_univ]

theorem spokes_disjoint_rim (hs : M.SimpleEdges) {x : M.Vertex} (hx : x ∉ P.rim) :
    Disjoint P.rimEdges (spokes hs x) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨d, _, hd⟩ := Finset.mem_map.mp he'
  change M.edge d.val = e at hd
  rw [← hd, P.mem_rimEdges] at he
  apply hx
  rcases he with h | h
  · exact Finset.mem_image.mpr ⟨⟨d.val, h⟩, Finset.mem_univ _, d.property⟩
  · have ht : M.tail (M.facePerm (M.rev d.val)) = x :=
      (M.tail_facePerm _).trans ((congrArg M.tail (M.rev_invol d.val)).trans d.property)
    exact Finset.mem_image.mpr
      ⟨⟨M.facePerm (M.rev d.val), (M.face_facePerm _).trans h⟩, Finset.mem_univ _, ht⟩

def emptyChords : Finset M.Edge := Finset.univ \ P.rimEdges

def singletonChords (hs : M.SimpleEdges) (x : M.Vertex) : Finset M.Edge :=
  Finset.univ \ (P.rimEdges ∪ spokes hs x)

theorem empty_deficiency (horder : P.order = 0) :
    P.deficiency = P.emptyChords.card := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P.rimEdges)
  rw [P.card_rimEdges, Finset.card_univ, ← M.edgeCount_eq] at hc
  have hcast : (P.emptyChords.card : ℤ) + P.rimLength = M.edgeCount := by exact_mod_cast hc
  unfold RotationSystem.Disc.deficiency
  rw [horder]
  omega

theorem singleton_deficiency (hs : M.SimpleEdges) {x : M.Vertex} (hx : x ∉ P.rim)
    (horder : P.order = 1) :
    P.deficiency = (Fintype.card {d : D // M.tail d = x} : ℤ) + (P.singletonChords hs x).card - 3 := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.rimEdges ∪ spokes hs x))
  rw [Finset.card_union_of_disjoint (P.spokes_disjoint_rim hs hx), P.card_rimEdges,
    card_spokes, Finset.card_univ, ← M.edgeCount_eq] at hc
  have hcast : ((P.singletonChords hs x).card : ℤ) +
        (P.rimLength + Fintype.card {d : D // M.tail d = x}) = M.edgeCount := by exact_mod_cast hc
  unfold RotationSystem.Disc.deficiency
  rw [horder]
  norm_num
  linarith

end FiveMinus.PlaneMap.RotationSystem.Disc
