module

public import FiveMinus.CriticalDisc
public import FiveMinus.StarRebase
public import FiveMinus.PlaneMapChart

@[expose] public section

/-! The retained witness of a bounded region is a critical disc in its own
right, with the same exterior and the same boundary functional. -/

noncomputable section

namespace FiveMinus

open PlaneMap PlaneMap.RotationSystem SimpleGraph
open scoped Classical

universe u

/-- The local critical-disc step gives the critical region realisation
required by the endpoint. -/
theorem criticalRegions_of_step
    (step : ∀ {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc), P.LocalStep) :
    CriticalRegions.{u} := by
  intro V _ G hp T col
  refine ⟨criticalClass, Regions.realise_of_witnessDisc_members T.sphere T.simple T.iso hp
    contractionClosed eulerBound T.triangles criticalClass col ?_⟩
  intro d small hk pos p w
  let C := d.2.1
  let i := d.2.2
  let o := C.outside T.sphere i
  let back := C.backing T.sphere i
  let Q := Regions.witnessDisc T.sphere d T.simple T.iso hp contractionClosed eulerBound
    T.triangles small pos p w col
  let B := Regions.witnessChart T.sphere d T.simple T.iso hp contractionClosed eulerBound
    T.triangles small pos p w col
  change Q.Larger
  intro hlarge
  have horder : Q.order = p.order :=
    Regions.witnessDisc_order T.sphere d T.simple T.iso hp contractionClosed eulerBound
      T.triangles small pos p w col
  have hm : 0 < p.order := by omega
  have fit : 4 * (Regions.k T.sphere d + p.order) ≤ 3 * L :=
    Regions.budget T.sphere d T.triangles small p hk
  have ho : Function.Injective o.b := (C.oppositeBoundary T.sphere i).injective
  let a := B.decomp o ho back hm fit
  have horder_le : p.order ≤ Regions.m T.sphere d := by
    simpa only [Regions.m, Fintype.card_fin] using Fintype.card_le_of_embedding p.inclusion
  have hsize : Fintype.card ((C.rightSide i).Vertex ⊕ Fin p.order) ≤ Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.add_le_add_left horder_le _).trans_eq ((C.union T.sphere i T.simple T.iso).size)
  have hgraph : B.graph = components p.edges :=
    Regions.witnessChart_graph T.sphere d T.simple T.iso hp contractionClosed eulerBound
      T.triangles small pos p w col
  let regraph : B.graph ≃g components p.edges :=
    ⟨Equiv.refl _, by intro x y; rw [hgraph, Equiv.refl_apply, Equiv.refl_apply]⟩
  have rewitness : a.Witness B.graph.edgeFinset rfl (Piece.whole B.graph.edgeFinset) :=
    w.reroot a rfl hsize regraph (fun _ => rfl)
  have hsimple :
      (Regions.witnessMap T.sphere d T.simple T.iso hp contractionClosed eulerBound
        T.triangles small pos p).map.SimpleEdges :=
    (Regions.witnessMap T.sphere d T.simple T.iso hp contractionClosed eulerBound
      T.triangles small pos p).simpleEdges (C.side_simpleEdges T.sphere T.simple _)
  have hc : Q.Critical :=
    ⟨hsimple, _, _, B, _, inferInstance, o, ho, back, hm, fit, ⟨rewitness⟩⟩
  exact all_larger Q step hc hlarge

end FiveMinus
