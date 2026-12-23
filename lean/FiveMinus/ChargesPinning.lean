module

public import FiveMinus.Pinning
public import FiveMinus.ChargesRestoreMap
public import FiveMinus.Numbering

@[expose] public section

/-! Transport the named identified graph into the vertex orbits of the
host map and restore its central path. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset
open scoped Classical

variable {V W : Type*} (e : V ≃ W) (G : SupportedGraph V)

def mapNames : SupportedGraph W where
  live := G.live.map e.toEmbedding
  graph := G.graph.comap e.symm
  supported := fun {_ _} h =>
    Finset.mem_map.mpr ⟨_, G.supported h, e.apply_symm_apply _⟩

theorem mapNames_mem {x : V} : e x ∈ (G.mapNames e).live ↔ x ∈ G.live := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp h
    exact e.injective he ▸ hy
  · exact fun h => Finset.mem_map.mpr ⟨x, h, rfl⟩

theorem mapNames_adj {x y : V} :
    (G.mapNames e).graph.Adj (e x) (e y) ↔ G.graph.Adj x y := by
  change G.graph.Adj (e.symm (e x)) (e.symm (e y)) ↔ _
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem mapNames_merge_below {H : SupportedGraph V} {v a b : V} (h : H.Below (G.merge v a b)) :
    (H.mapNames e).Below ((G.mapNames e).merge (e v) (e a) (e b)) := by
  have hlive {x : V} (hx : x ∈ (G.merge v a b).live) :
      e x ∈ ((G.mapNames e).merge (e v) (e a) (e b)).live := by
    obtain ⟨ha, hv, hg⟩ := Finset.mem_erase.mp hx |>.imp_right Finset.mem_erase.mp
    exact Finset.mem_erase.mpr ⟨fun he => ha (e.injective he),
      Finset.mem_erase.mpr ⟨fun he => hv (e.injective he), (G.mapNames_mem e).mpr hg⟩⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    exact hlive (h.1 ((H.mapNames_mem e).mp hx))
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨hne, hx, hy, u, hu, w, hw, hux, hwy, huw⟩ := h.2 ((H.mapNames_adj e).mp hxy)
    have replace_eq (z : V) : NamedTest.replace (e a) (e b) (e z) = e (NamedTest.replace a b z) := by
      by_cases hz : z = a
      · simp [NamedTest.replace, hz]
      · have he : e z ≠ e a := fun eq => hz (e.injective eq)
        simp [NamedTest.replace, hz, he]
    exact ⟨fun he => hne (e.injective he), hlive hx, hlive hy, e u,
      Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hu).1 (e.injective he),
        (G.mapNames_mem e).mpr (Finset.mem_erase.mp hu).2⟩,
      e w, Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hw).1 (e.injective he),
        (G.mapNames_mem e).mpr (Finset.mem_erase.mp hw).2⟩,
      (replace_eq u).trans (congrArg e hux), (replace_eq w).trans (congrArg e hwy),
      (G.mapNames_adj e).mpr huw⟩

theorem mapNames_neighbors (x : V) :
    ((G.mapNames e).test.neighbors (e x)).card = (G.test.neighbors x).card := by
  have eq : (G.mapNames e).test.neighbors (e x) = (G.test.neighbors x).map e.toEmbedding := by
    ext z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [NamedTest.mem_neighbors]
    change (e y ∈ (G.mapNames e).live ∧ (G.mapNames e).graph.Adj (e x) (e y)) ↔ _
    rw [G.mapNames_mem e, G.mapNames_adj e]
    change y ∈ G.test.live ∧ G.test.apart x y ↔ _
    rw [← NamedTest.mem_neighbors]
    exact ⟨fun h => Finset.mem_map.mpr ⟨y, h, rfl⟩, fun h => by
      obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h
      exact e.injective he ▸ hw⟩
  rw [eq, Finset.card_map]

end FiveMinus.Discharge.SupportedGraph

namespace FiveMinus.PlaneMap.RotationSystem.Disc
open FiveMinus.Discharge
open scoped Classical
universe u
variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)
variable {G rim : SupportedGraph (Fin P.rimLength ⊕ Fin P.order)}
variable {E : StarEvaluation (Fin P.rimLength ⊕ Fin P.order)} {a v b : Fin P.rimLength ⊕ Fin P.order}

def restorePin (T : SupportedGraph.PinResult.{u} E Sum.inl rim G v a b)
    (hg : G.graph = P.graph) (hne : a ≠ b) (ha : G.graph.Adj v a) (hb : G.graph.Adj v b) :
    M.Restored where
  original := G.mapNames P.number
  originalGraph := by
    ext x y
    change G.graph.Adj (P.number.symm x) (P.number.symm y) ↔ _
    rw [hg]
    change M.underlyingGraph.Adj (P.number (P.number.symm x)) (P.number (P.number.symm y)) ↔ _
    rw [P.number.apply_symm_apply, P.number.apply_symm_apply]
  identified := T.H.mapNames P.number
  a := P.number a
  v := P.number v
  b := P.number b
  endsNe := fun e => hne (P.number.injective e)
  leftEdge := (G.mapNames_adj P.number).mpr ha
  rightEdge := (G.mapNames_adj P.number).mpr hb
  below := G.mapNames_merge_below P.number T.below
  onlyA := by
    obtain ⟨x, hx, hx', hn⟩ := T.removed
    exact ⟨P.number x, (T.H.mapNames_adj P.number).mpr hx, (G.mapNames_adj P.number).mpr hx',
      fun h => hn ((G.mapNames_adj P.number).mp h)⟩
  onlyB := by
    obtain ⟨x, hx, hx', hn⟩ := T.kept
    exact ⟨P.number x, (T.H.mapNames_adj P.number).mpr hx, (G.mapNames_adj P.number).mpr hx',
      fun h => hn ((G.mapNames_adj P.number).mp h)⟩

end FiveMinus.PlaneMap.RotationSystem.Disc
