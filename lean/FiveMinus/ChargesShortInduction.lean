module

public import FiveMinus.ChargesShortCycles
public import FiveMinus.ChargesSplitAccounting

@[expose] public section

/-! Apply the smaller-disc area bounds on the side away from the original
outside face. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem

open FiveMinus.Split
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)

/-- To prove short-cycle exclusion it suffices to apply induction to the
appropriate side alone, using its own face lengths. -/
theorem emptySideThrough_of_induction (v : M.Vertex)
    (left : ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I), Fintype.card I ≤ 4 →
      M.tail (C.forward i) = v → C.faceComponent P.outside = C.cut.component (C.rightRim i) →
        (Filling.ofDisc (C.leftDisc P.sphere i)).Induction ∧
          ∀ f ∈ (C.leftDisc P.sphere i).innerFaces, 3 ≤ (C.leftSide i).perimeter f)
    (right : ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I), Fintype.card I ≤ 4 →
      M.tail (C.forward i) = v → C.faceComponent P.outside = C.cut.component (C.leftRim i) →
        (Filling.ofDisc (C.rightDisc P.sphere i)).Induction ∧
          ∀ f ∈ (C.rightDisc P.sphere i).innerFaces, 3 ≤ (C.rightSide i).perimeter f) :
    EmptySideThrough M P.sphere v := by
  intro I _ C i len tail
  rcases C.cut_components P.sphere.1 i (C.faceComponent P.outside) with h | h
  · obtain ⟨ih, lengths⟩ := right C i len tail h
    apply Or.inr
    exact Filling.empty_of_short_rim _ (by
      change (C.rightSide i).perimeter (C.rightOutside i) ≤ 4
      rw [C.rightSide_perimeter]
      exact len) lengths ih
  · obtain ⟨ih, lengths⟩ := left C i len tail h
    apply Or.inl
    exact Filling.empty_of_short_rim _ (by
      change (C.leftSide i).perimeter (C.leftOutside i) ≤ 4
      rw [C.leftSide_perimeter]
      exact len) lengths ih

end FiveMinus.PlaneMap.RotationSystem
