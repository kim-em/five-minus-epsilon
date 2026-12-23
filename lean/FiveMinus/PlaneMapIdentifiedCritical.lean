module

public import FiveMinus.CriticalDisc
public import FiveMinus.ChargesIdentifiedChart
public import FiveMinus.StarRebase

@[expose] public section

/-! The identified chart carries the original critical witness on the same exterior. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Chart

open FiveMinus.Discharge Finset SimpleGraph
open scoped Classical

universe u

variable {D D' : Type u} [Fintype D] [Fintype D']
variable {M : RotationSystem D} {M' : RotationSystem D'} {P : M.Disc} {P' : M'.Disc}
variable {k m m' : ℕ} (B : Chart P k m) (C : Chart P' k m')
variable {H : SupportedGraph (Fin k ⊕ Fin m)}

theorem named_order_le (names : C.graph ≃g H.graph.induce (H.live : Set _)) : m' ≤ m := by
  have hc := Fintype.card_le_of_injective (fun x => (names x).val)
    (Subtype.val_injective.comp names.injective)
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

theorem rebased_fit (fit : 4 * (k + m) ≤ 3 * L)
    (names : C.graph ≃g H.graph.induce (H.live : Set _)) :
    4 * (k + m') ≤ 3 * L := by
  have hm := C.named_order_le names
  omega

variable {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)
variable (ho : Function.Injective o.b) (back : Backing o.G o.b) (hm : 0 < m)
variable (fit : 4 * (k + m) ≤ 3 * L)
variable (w : (B.decomp o ho back hm fit).Witness B.graph.edgeFinset rfl (Piece.whole _))

local notation "E₀" => w.starEvaluation (B.decomp o ho back hm fit)
local notation "R₀" => SupportedPatch.rim (cycleGraph k) m

/-- Rebase the separator on the live names, while leaving the outside graph fixed. -/
def rebaseWitness (names : C.graph ≃g H.graph.induce (H.live : Set _))
    (rim : ∀ i, (names (.inl i)).val = .inl i) (hm' : 0 < m')
    (minimal : SupportedGraph.MinimalZero E₀ R₀ H) :
    (C.decomp o ho back hm' (C.rebased_fit fit names)).Witness C.graph.edgeFinset rfl
      (Piece.whole C.graph.edgeFinset) := by
  have size : Fintype.card (W ⊕ Fin m') ≤ Fintype.card (W ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add_left (C.named_order_le names) _
  exact w.rebase (C.decomp o ho back hm' (C.rebased_fit fit names))
    (T := C.graph) rfl size minimal rfl rfl names rim

/-- A rebased chart of a minimal zero graph is critical with the same backed exterior. -/
theorem critical_of_minimalZero (simple : M'.SimpleEdges)
    (names : C.graph ≃g H.graph.induce (H.live : Set _))
    (rim : ∀ i, (names (.inl i)).val = .inl i) (hm' : 0 < m')
    (minimal : SupportedGraph.MinimalZero E₀ R₀ H) :
    P'.Critical :=
  ⟨simple, k, m', C, W, inferInstance, o, ho, back, hm', C.rebased_fit fit names,
    ⟨B.rebaseWitness C o ho back hm fit w names rim hm' minimal⟩⟩

end FiveMinus.PlaneMap.RotationSystem.Chart

namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Discharge Finset SimpleGraph
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P) {k m : ℕ} (B : Chart P k m)
variable {H : SupportedGraph (Fin k ⊕ Fin m)}

variable {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)
variable (ho : Function.Injective o.b) (back : Backing o.G o.b) (hm : 0 < m)
variable (fit : 4 * (k + m) ≤ 3 * L)
variable (w : (B.decomp o ho back hm fit).Witness B.graph.edgeFinset rfl (Piece.whole _))

local notation "E₀" => w.starEvaluation (B.decomp o ho back hm fit)
local notation "R₀" => SupportedPatch.rim (cycleGraph k) m
local notation "G₀" => SupportedPatch.ambient B.graph.edgeFinset

/-- A minimal zero pinning gives a critical disc after smoothing and renumbering. -/
theorem identified_critical_of_minimalZero (mapEq : R.identified = H.mapNames B.num)
    (minimal : SupportedGraph.MinimalZero E₀ R₀ H) :
    S.identifiedDisc.Critical :=
  B.critical_of_minimalZero (S.identifiedChart B) o ho back hm fit w
    (R.smoothed_simpleEdges S.simpleEdges) (S.namedGraphIso B mapEq)
    (S.namedGraphIso_rim B mapEq) S.positive minimal

/-- Apply edge-count induction to a named minimal zero graph on the identified disc. -/
theorem identified_larger_of_minimalZero (mapEq : R.identified = H.mapNames B.num)
    (minimal : SupportedGraph.MinimalZero E₀ R₀ H)
    (smaller : SmallerDiscs.{u} M.edgeCount) :
    S.identifiedDisc.Larger :=
  smaller S.identifiedDisc S.identified_edges_lt
    (S.identified_critical_of_minimalZero B o ho back hm fit w mapEq minimal)

variable {a v b : Fin k ⊕ Fin m}

theorem identified_critical
    (pin : SupportedGraph.PinResult.{u} E₀ Sum.inl R₀ G₀ v a b)
    (mapEq : R.identified = pin.H.mapNames B.num) :
    S.identifiedDisc.Critical :=
  S.identified_critical_of_minimalZero B o ho back hm fit w mapEq pin.minimal

/-- The edge-count induction applies to the identified critical disc. -/
theorem identified_larger
    (pin : SupportedGraph.PinResult.{u} E₀ Sum.inl R₀ G₀ v a b)
    (mapEq : R.identified = pin.H.mapNames B.num)
    (smaller : SmallerDiscs.{u} M.edgeCount) :
    S.identifiedDisc.Larger :=
  S.identified_larger_of_minimalZero B o ho back hm fit w mapEq pin.minimal smaller

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
