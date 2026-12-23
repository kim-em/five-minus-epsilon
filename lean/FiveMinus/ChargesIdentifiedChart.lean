module

public import FiveMinus.ChargesSplitInduction
public import FiveMinus.ChargesPinning
public import FiveMinus.ChartExterior

@[expose] public section

/-! The smoothed disc chart retains the original ordered rim and reads the
graph on the live names of the pinned critical graph. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Discharge Finset SimpleGraph
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P) {k m : ℕ} (B : Chart P k m)

def inheritedDarts : Fin k ↪ S.path.Kept :=
  ⟨fun i => S.identified_boundaryDart (B.facial i),
    fun _ _ h => B.front.dart.injective (congrArg (fun d : S.path.Kept => d.val.val) h)⟩

theorem inheritedStep (i j : Fin k) (h : M.facePerm (B.front.dart i) = B.front.dart j) :
    S.path.map.facePerm ((S.inheritedDarts B) i) = (S.inheritedDarts B) j := by
  rw [S.path.map_facePerm]
  apply S.path.skip_one
  apply Subtype.ext
  change (R.retained.map.facePerm ((S.inheritedDarts B) i).val).val = B.front.dart j
  have h' : M.facePerm ((S.inheritedDarts B) i).val.val ∈ R.retained.darts := h.symm ▸
    S.retainedRim _ (B.facial j)
  rw [R.retained.facePerm_val_of_retained _ h']
  exact h

def inheritedFront : S.path.map.Front k where
  sphere := S.identifiedDisc.sphere
  length := B.front.length
  dart := S.inheritedDarts B
  next_dart i j h := S.inheritedStep B i j (B.front.next_dart i j h)
  inj := by
    intro i j h
    exact B.front.boundaryVertex.injective ((S.identified_boundaryLabel (B.facial i)).symm.trans
      ((congrArg (R.label S.simpleEdges) h).trans (S.identified_boundaryLabel (B.facial j))))

include B in
theorem inherited_length : k = S.identifiedDisc.rimLength :=
  B.length.trans ((S.facial.old_rim_length P S.retainedRim S.path S.xInside S.yzInside).symm)

theorem inherited_order : (S.inheritedFront B).rest = S.identifiedDisc.order := by
  have h := Fintype.card_congr (S.inheritedFront B).extend
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← S.path.map.vertexCount_eq] at h
  have ho := S.identifiedDisc.order_add_rimLength
  rw [← S.inherited_length B] at ho
  omega

def identifiedChart : Chart S.identifiedDisc k S.identifiedDisc.order where
  front := S.inheritedFront B
  facial i := S.identified_boundaryFace (B.facial i)
  cyclic i := S.inheritedStep B i _ (B.cyclic i)
  num := ((Equiv.refl _).sumCongr (finCongr (S.inherited_order B).symm)).trans (S.inheritedFront B).extend
  rim i := (S.inheritedFront B).extend_left i
  length := S.inherited_length B
  order := rfl

theorem identified_rim_alignment (i : Fin k) :
    R.label S.simpleEdges ((S.identifiedChart B).num (.inl i)) = B.num (.inl i) :=
  (S.identified_boundaryLabel (B.facial i)).trans (B.rim i).symm

def namedGraphIso {H : SupportedGraph (Fin k ⊕ Fin m)}
    (mapEq : R.identified = H.mapNames B.num) :
    (S.identifiedChart B).graph ≃g H.graph.induce (H.live : Set _) := by
  let p (x : Fin k ⊕ Fin S.identifiedDisc.order) :=
    B.num.symm (R.label S.simpleEdges ((S.identifiedChart B).num x))
  let e (x : Fin k ⊕ Fin S.identifiedDisc.order) : ↥H.live := by
    have h := R.label_live S.simpleEdges ((S.identifiedChart B).num x)
    rw [mapEq] at h
    exact ⟨p x, (H.mapNames_mem B.num).mp ((B.num.apply_symm_apply _).symm ▸ h)⟩
  refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact (S.identifiedChart B).num.injective ((R.label S.simpleEdges).injective
      (B.num.symm.injective (congrArg Subtype.val h)))
  · intro x
    have hx := (H.mapNames_mem B.num).mpr x.property
    obtain ⟨y, hy⟩ := R.label_surj S.simpleEdges S.nonisolated (mapEq.symm ▸ hx)
    refine ⟨(S.identifiedChart B).num.symm y, Subtype.ext ?_⟩
    change B.num.symm (R.label S.simpleEdges ((S.identifiedChart B).num ((S.identifiedChart B).num.symm y))) = x.val
    rw [Equiv.apply_symm_apply, hy, Equiv.symm_apply_apply]
  · intro x y
    change (H.mapNames B.num).graph.Adj (R.label S.simpleEdges ((S.identifiedChart B).num x))
      (R.label S.simpleEdges ((S.identifiedChart B).num y)) ↔ _
    rw [← mapEq]
    exact (R.label_adj S.simpleEdges).symm

theorem namedGraphIso_rim {H : SupportedGraph (Fin k ⊕ Fin m)}
    (mapEq : R.identified = H.mapNames B.num) (i : Fin k) :
    (S.namedGraphIso B mapEq (.inl i)).val = .inl i := by
  change B.num.symm (R.label S.simpleEdges ((S.identifiedChart B).num (.inl i))) = _
  rw [S.identified_rim_alignment B, B.num.symm_apply_apply]

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
