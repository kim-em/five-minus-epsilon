module

public import FiveMinus.CutReverse
public import FiveMinus.ChargesSplitSmaller

@[expose] public section

/-! The restored split fillings are proper cuts of the original disc. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry

open FiveMinus.Split Finset
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {R : M.Restored} {P : M.Disc}
variable (S : R.SplitGeometry P)

/-- The left-cut hypothesis gives the numeric induction estimate for each restored inner filling. -/
theorem fillingInduction_of_leftCuts (ind : P.LeftCutInduction) :
    ∀ f ∈ (S.facial.restoredDisc P S.retainedRim).innerFaces,
      (Filling.ofDisc (S.facial.filling P.sphere f)).Induction := by
  intro f hf
  exact ind.filling P S.facial S.retainedRim (mem_erase.mp hf).1 (S.filling_edges_lt hf)

end FiveMinus.PlaneMap.RotationSystem.Restored.SplitGeometry
