module

public import FiveMinus.ChargesFillingInduction
public import FiveMinus.ChargesSplitSmaller

@[expose] public section

/-! Base cases for the actual identified map and its face fillings. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Discharge Split Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P)

theorem filling_induction (f : R.retained.map.Face)
    (larger : 2 ≤ (S.facial.filling P.sphere f).order →
      283 / 100 + rho * (S.facial.filling P.sphere f).order ≤ (Filling.ofDisc (S.facial.filling P.sphere f)).score) :
    (Filling.ofDisc (S.facial.filling P.sphere f)).Induction := by
  apply Filling.ofDisc_induction _ ((S.facial.fillingCycle f).side_simpleEdges P.sphere S.simpleEdges _) _ larger
  intro x hx
  have hmin : 5 ≤ (R.original.test.neighbors (S.facial.fillingVertex P.sphere f x)).card := by
    apply S.originalMinimum
    intro h
    have h' := S.facial.fillingInterior_unused P.sphere f x hx
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
    exact h' ((R.retained.vertexEmbedding_range _).mpr ⟨⟨d.val, S.retainedRim _ d.property⟩, hd⟩)
  have hdeg' := hmin.trans ((supported_neighbors_card S.simpleEdges R.originalGraph _).trans
    (S.facial.filling_degree P.sphere f x hx).symm).le
  have hNat := @Nat.card_eq_fintype_card {d // (S.facial.fillingMap f).tail d = x}
    (@Subtype.fintype _ _ (fun d => Quotient.decidableEq ((S.facial.fillingMap f).tail d) x) inferInstance)
  exact hNat.symm ▸ hdeg'

def identified_boundaryDart {d : D} (hd : M.face d = P.outside) : S.path.Kept := by
  have ht : M.tail d ∈ P.rim := Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_univ _, rfl⟩
  have hh : M.head d ∈ P.rim := Finset.mem_image.mpr
    ⟨⟨M.facePerm d, (M.face_facePerm _).trans hd⟩, Finset.mem_univ _, M.tail_facePerm _⟩
  let d' : R.retained.Dart := ⟨d, S.retainedRim _ hd⟩
  refine ⟨d', ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    exact S.centerInterior (((congrArg (fun y : R.retained.Dart => M.head y.val) e).trans R.head_p) ▸ hh)
  · intro e
    exact S.centerInterior (((congrArg (fun y : R.retained.Dart => M.tail y.val) e).trans R.tail_rev_p) ▸ ht)
  · intro e
    exact S.centerInterior (((congrArg (fun y : R.retained.Dart => M.tail y.val) e).trans R.tail_q) ▸ ht)
  · intro e
    exact S.centerInterior (((congrArg (fun y : R.retained.Dart => M.head y.val) e).trans
      (show M.head (R.retained.map.rev R.q).val = R.v from
        (congrArg M.tail (M.rev_invol R.q.val)).trans R.tail_q)) ▸ hh)

theorem identified_boundaryFace {d : D} (hd : M.face d = P.outside) :
    S.path.map.face (S.identified_boundaryDart hd) = S.identifiedDisc.outside := by
  apply S.path.faceEquiv.injective
  change R.retained.map.face (S.identified_boundaryDart hd).val =
    S.path.faceEquiv (S.path.faceEquiv.symm (R.retained.outsideFace P S.retainedRim))
  rw [Equiv.apply_symm_apply, ← S.facial.faceOwner_retained P.sphere]
  change S.facial.faceOwner P.sphere (M.face d) = _
  exact (S.facial.faceOwner_outside_iff P S.retainedRim _).mpr hd

theorem identified_boundaryLabel {d : D} (hd : M.face d = P.outside) :
    R.label S.simpleEdges (S.path.map.tail (S.identified_boundaryDart hd)) = M.tail d := by
  rw [R.label_tail]
  change @NamedTest.replace M.Vertex (fun a b => Classical.propDecidable (a = b))
    R.a R.b (M.tail d) = M.tail d
  have hn : M.tail d ≠ R.a := fun h =>
    S.aInterior (Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_univ _, h⟩)
  exact ite_eq_right hn

theorem identified_label_interior {x : S.path.map.Vertex} (hx : x ∉ S.identifiedDisc.rim) :
    R.label S.simpleEdges x ∉ P.rim := by
  intro h
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
  have he := (R.label S.simpleEdges).injective ((S.identified_boundaryLabel d.property).trans hd)
  exact hx (Finset.mem_image.mpr
    ⟨⟨S.identified_boundaryDart d.property, S.identified_boundaryFace d.property⟩, Finset.mem_univ _, he⟩)

theorem identified_degree (x : S.path.map.Vertex) :
    (R.identified.test.neighbors (R.label S.simpleEdges x)).card =
      Fintype.card {d : S.path.Kept // S.path.map.tail d = x} := by
  let P' : SupportedGraph S.path.map.Vertex :=
    ⟨Finset.univ, S.path.map.underlyingGraph, fun _ => Finset.mem_univ _⟩
  rw [← supported_neighbors_card (R.smoothed_simpleEdges S.simpleEdges) (G := P') rfl]
  let e (y : ↑(P'.test.neighbors x)) : ↑(R.identified.test.neighbors (R.label S.simpleEdges x)) := by
    have h := (R.label_adj S.simpleEdges).mp ((NamedTest.mem_neighbors _ _ _).mp y.property).2
    exact ⟨R.label S.simpleEdges y.val, (NamedTest.mem_neighbors _ _ _).mpr ⟨R.identified.supported h.symm, h⟩⟩
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine (Fintype.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)).symm
  · intro a b h
    exact Subtype.ext ((R.label S.simpleEdges).injective (congrArg Subtype.val h))
  · intro a
    obtain ⟨y, hy⟩ := R.label_surj S.simpleEdges S.nonisolated ((NamedTest.mem_neighbors _ _ _).mp a.property).1
    have he := ((NamedTest.mem_neighbors _ _ _).mp a.property).2
    have h : P'.graph.Adj x y := (R.label_adj S.simpleEdges).mpr (hy.symm ▸ he)
    exact ⟨⟨y, (NamedTest.mem_neighbors _ _ _).mpr ⟨Finset.mem_univ _, h⟩⟩, Subtype.ext hy⟩

theorem identified_induction
    (larger : 2 ≤ S.identifiedDisc.order → 283 / 100 + rho * S.identifiedDisc.order ≤
      (Filling.ofDisc S.identifiedDisc).score) :
    (Filling.ofDisc S.identifiedDisc).Induction := by
  apply Filling.ofDisc_induction _ (R.smoothed_simpleEdges S.simpleEdges) _ larger
  intro x hx
  have hd := S.identified_degree x
  rw [← Nat.card_eq_fintype_card] at hd
  rw [← hd]
  exact S.minimum _ (R.label_live S.simpleEdges x) (S.identified_label_interior hx)

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
