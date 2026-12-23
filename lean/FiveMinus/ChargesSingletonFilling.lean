module

public import FiveMinus.ChargesFillingChords
public import FiveMinus.PlaneMapFillingCounts
public import FiveMinus.ChargesIdentify

@[expose] public section

/-! An interior vertex of a face filling keeps its entire host star. An
additional discarded edge away from this vertex adds a singleton chord. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (F : S.Facial) (sphere : M.Sphere) (f : S.map.Face)

theorem mem_fillingInterior {x : M.Vertex} :
    x ∈ F.fillingInterior sphere f ↔
      ∃ v : (F.fillingMap f).Vertex, v ∉ (F.filling sphere f).rim ∧ F.fillingVertex sphere f v = x := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp h
    exact ⟨v, (Finset.mem_sdiff.mp hv).2, he⟩
  · rintro ⟨v, hv, he⟩
    exact Finset.mem_map.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, he⟩

theorem unused_of_mem_fillingInterior {x : M.Vertex}
    (h : x ∈ F.fillingInterior sphere f) : x ∉ Set.range S.vertexEmbedding := by
  obtain ⟨v, hv, he⟩ := (F.mem_fillingInterior sphere f).mp h
  rw [← he]
  exact F.fillingInterior_unused sphere f v hv

theorem filling_degree (v : (F.fillingMap f).Vertex) (hv : v ∉ (F.filling sphere f).rim) :
    Fintype.card {d // (F.fillingMap f).tail d = v} =
      Fintype.card {d // M.tail d = F.fillingVertex sphere f v} := by
  let C := F.fillingCycle f
  let c := C.cut.component (C.rightRim (fillingIndex f))
  let e := C.sideDartEmbedding sphere c
  let g (d : {d // (F.fillingMap f).tail d = v}) :
      {d // M.tail d = F.fillingVertex sphere f v} :=
    ⟨e d.val, (C.sideVertex_tail c d.val).symm.trans (congrArg (F.fillingVertex sphere f) d.property)⟩
  refine Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro x y he
    exact Subtype.ext (e.injective (congrArg Subtype.val he))
  · intro d
    obtain ⟨a, ha, hfa⟩ := F.fillingInterior_original_dart sphere f v hv
    have hna := ha.symm ▸ F.fillingInterior_unused sphere f v hv
    have hd := (F.faceOwner_eq_at_unused_vertex sphere (ha.trans d.property.symm) hna).symm.trans hfa
    let p := F.hostDart sphere f d.val hd
    have hp : (F.fillingMap f).tail p = v :=
      (F.fillingVertex sphere f).injective ((C.sideVertex_tail c p).trans d.property)
    exact ⟨⟨p, hp⟩, Subtype.ext rfl⟩

theorem discarded_singletonChord (hs : M.SimpleEdges)
    {v : (F.fillingMap f).Vertex} {d : D} (h : F.faceOwner sphere (M.face d) = f)
    (hd : d ∉ S.darts) (ht : M.tail d ≠ F.fillingVertex sphere f v)
    (hh : M.head d ≠ F.fillingVertex sphere f v) :
    (F.fillingMap f).edge (F.hostDart sphere f d h) ∈
      (F.filling sphere f).singletonChords
        ((F.fillingCycle f).side_simpleEdges sphere hs _) v := by
  let C := F.fillingCycle f
  let c := C.cut.component (C.rightRim (fillingIndex f))
  let p := F.hostDart sphere f d h
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  rcases Finset.mem_union.mp he with he | he
  · exact (Finset.mem_sdiff.mp (F.discarded_chord sphere f d h hd)).2 he
  · obtain ⟨q, _, he⟩ := Finset.mem_map.mp he
    change (F.fillingMap f).edge q.val = (F.fillingMap f).edge p at he
    rcases ((F.fillingMap f).rev_invol.sameCycle_iff _ _).mp
      ((F.fillingMap f).edge_eq_iff.mp he) with he | he
    · apply ht
      exact (C.sideVertex_tail c p).symm.trans
        (congrArg (F.fillingVertex sphere f) ((congrArg (F.fillingMap f).tail he).symm.trans q.property))
    · apply hh
      exact (C.sideVertex_head c p).symm.trans
        (congrArg (F.fillingVertex sphere f) ((congrArg (F.fillingMap f).tail he).symm.trans q.property))

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial

namespace FiveMinus.PlaneMap.RotationSystem
open FiveMinus.Discharge
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D}

theorem supported_neighbors_card (hs : M.SimpleEdges) {G : SupportedGraph M.Vertex}
    (graphEq : G.graph = M.underlyingGraph) (x : M.Vertex) :
    (G.test.neighbors x).card = Fintype.card {d : D // M.tail d = x} := by
  rw [← Fintype.card_coe]
  let g (d : {d : D // M.tail d = x}) : ↑(G.test.neighbors x) := by
    have h : G.graph.Adj x (M.head d.val) := graphEq.symm ▸
      ⟨fun e => hs.noLoop d.val (d.property.trans e), d.val, d.property, rfl⟩
    exact ⟨M.head d.val, (NamedTest.mem_neighbors _ _ _).mpr ⟨G.supported h.symm, h⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)).symm
  · intro a b he
    exact Subtype.ext (hs.unique (a.property.trans b.property.symm) (congrArg Subtype.val he))
  · intro y
    have h : M.underlyingGraph.Adj x y.val := graphEq ▸ ((NamedTest.mem_neighbors _ _ _).mp y.property).2
    obtain ⟨_, d, ht, hh⟩ := h
    exact ⟨⟨d, ht⟩, Subtype.ext hh⟩

end FiveMinus.PlaneMap.RotationSystem
