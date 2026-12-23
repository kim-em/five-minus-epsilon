module

public import FiveMinus.InteriorLayout

@[expose] public section

/-! Number the vertices of the interior graph by their original interior
names. Isolated interior vertices have already been excluded at this step. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open Equiv Finset SimpleGraph
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

def neighbors (i : Fin P.order) := univ.filter fun j : Fin P.order => P.graph.Adj (.inr i) (.inr j)
def pins (i : Fin P.order) := univ.filter fun j : Fin P.rimLength => P.graph.Adj (.inr i) (.inl j)

@[simp] theorem mem_neighbors (i j : Fin P.order) :
    j ∈ P.neighbors i ↔ P.graph.Adj (.inr i) (.inr j) := by simp [neighbors]

@[simp] theorem mem_pins (i : Fin P.order) (j : Fin P.rimLength) :
    j ∈ P.pins i ↔ P.graph.Adj (.inr i) (.inl j) := by simp [pins]

theorem number_off (i : Fin P.order) : P.number (.inr i) ∉ P.rim :=
  (mem_sdiff.mp (P.interior i).property).2

def NoIsolated := ∀ i : Fin P.order, (P.neighbors i).Nonempty

def coreIndex (x : P.core.map.Vertex) : Fin P.order :=
  P.interior.symm ⟨P.core.vertexEmbedding x,mem_sdiff.mpr ⟨mem_univ _,by
    obtain ⟨a,rfl⟩ := P.core.map.tail_surjective x
    exact a.property.1⟩⟩

theorem number_coreIndex (x : P.core.map.Vertex) :
    P.number (.inr (P.coreIndex x)) = P.core.vertexEmbedding x :=
  congrArg Subtype.val (P.interior.apply_symm_apply _)

theorem coreIndex_inj : Function.Injective P.coreIndex := by
  intro x y h
  apply P.core.vertexEmbedding.injective
  rw [← P.number_coreIndex,← P.number_coreIndex,h]

theorem coreIndex_tail (a : P.core.Dart) :
    P.number (.inr (P.coreIndex (P.core.map.tail a))) = M.tail a.val := P.number_coreIndex _

theorem coreIndex_head (a : P.core.Dart) :
    P.number (.inr (P.coreIndex (P.core.map.head a))) = M.head a.val := P.number_coreIndex _

theorem core_dart {i j : Fin P.order} (h : j ∈ P.neighbors i) :
    ∃ a : P.core.Dart, P.coreIndex (P.core.map.tail a) = i ∧ P.coreIndex (P.core.map.head a) = j := by
  obtain ⟨d,hd,he⟩ := P.graph_adj ((P.mem_neighbors _ _).mp h)
  let a : P.core.Dart := ⟨d,hd.symm ▸ P.number_off i,he.symm ▸ P.number_off j⟩
  exact ⟨a,Sum.inr.inj (P.number.injective ((P.coreIndex_tail a).trans hd)),
    Sum.inr.inj (P.number.injective ((P.coreIndex_head a).trans he))⟩

def coreEquiv (noniso : P.NoIsolated) : P.core.map.Vertex ≃ Fin P.order :=
  Equiv.ofBijective P.coreIndex ⟨P.coreIndex_inj,fun i => by
    obtain ⟨j,hj⟩ := noniso i
    obtain ⟨a,ha,_⟩ := P.core_dart hj
    exact ⟨_,ha⟩⟩

theorem core_neighbor (hs : M.SimpleEdges) (a : P.core.Dart) :
    P.coreIndex (P.core.map.head a) ∈ P.neighbors (P.coreIndex (P.core.map.tail a)) := by
  rw [P.mem_neighbors]
  change M.underlyingGraph.Adj (P.number _) (P.number _)
  rw [P.coreIndex_head,P.coreIndex_tail]
  exact ⟨hs.noLoop _,a.val,rfl,rfl⟩

def atVertex (hs : M.SimpleEdges) (i : Fin P.order) :
    {a : P.core.Dart // P.coreIndex (P.core.map.tail a) = i} ≃ ↥(P.neighbors i) :=
  Equiv.ofBijective (fun a => ⟨P.coreIndex (P.core.map.head a.val),
    show P.coreIndex (P.core.map.head a.val) ∈ P.neighbors i from
      (congrArg (fun j => P.coreIndex (P.core.map.head a.val) ∈ P.neighbors j) a.property).mp
        (P.core_neighbor hs a.val)⟩) (by
      constructor
      · intro a b e
        have ht := P.coreIndex_inj (a.property.trans b.property.symm)
        have hh := P.coreIndex_inj (show P.coreIndex (P.core.map.head a.val) =
          P.coreIndex (P.core.map.head b.val) from congrArg Subtype.val e)
        exact Subtype.ext (Subtype.ext (hs.unique ((P.core.tail_eq_iff _ _).mp ht)
          ((P.core.head_eq_iff _ _).mp hh)))
      · intro j
        obtain ⟨a,h,e⟩ := P.core_dart j.property
        exact ⟨⟨a,h⟩,Subtype.ext e⟩)

theorem core_visit (noniso : P.NoIsolated) {i : Fin P.order} (exposed : 0 < (P.pins i).card) :
    ∃ a : P.core.Dart, P.coreIndex (P.core.map.tail a) = i ∧
      P.core.map.face a ∈ P.core.outer := by
  obtain ⟨j,hj⟩ := card_pos.mp exposed
  obtain ⟨d,hd,he⟩ := P.graph_adj ((P.mem_pins _ _).mp hj)
  obtain ⟨w,hw⟩ := noniso i
  obtain ⟨a,ha,_⟩ := P.core_dart hw
  have ht := P.coreIndex_tail a
  rw [ha] at ht
  obtain ⟨b,hb,hf⟩ := P.core.visit_of_missing a
    (d := d) (fun e => e.2 (he.symm ▸ P.boundary_mem j)) (ht.symm.trans hd.symm)
  exact ⟨b,(congrArg P.coreIndex hb).trans ha,hf⟩
end FiveMinus.PlaneMap.RotationSystem.Disc
