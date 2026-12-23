module

public import FiveMinus.FlatConcrete
public import FiveMinus.FlatPatchIdentity

@[expose] public section

/-! Apply the stored coefficients of the flat certificate to a concrete witness. -/

noncomputable section
namespace FiveMinus.FlatHole

open Certificate SimpleGraph
open scoped Classical

universe u
variable {k l : ℕ} {H : SimpleGraph (Fin k)}
variable {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {o : Outside H W} {d : Decomposition G o l}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s} {p : Piece s}

/-- The stored scale, tests and residual exclude a flat hole in a critical piece
once their validation and row identities are supplied. -/
theorem excluded_of_concrete_rows (F : FlatHole o p) (w : d.Witness s hs p)
    (closed : ContractionClosed.{u}) (size : Fintype.card W + p.order ≤ Fintype.card V)
    (P : PatchStageTrace)
    (hres : ∀ c ∈ residualGroups.flatten,
      ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern c) = i.val.val)
    (htests : ∀ t ∈ flatDrawnTests, t.valid = true)
    (hrow : ∀ c : Pattern, (∃ i : RimIndex (cycleGraph 14), Setoid.ker c = i.val.val) →
      400000000000 * evalRows (contactEval c) patchRows = weightedOrbit c rawFlatTests + residualAt c) :
    False := by
  refine F.excluded_of_rows w closed size htests (flatSignedRows hres)
    (scale := 400000000000) (base := residualEmpty) (by decide) ?_ ?_
  · rw [flatSignedRows_balance]
    decide
  · intro c hc
    have proper : Respects (cycleGraph 14) (Setoid.ker c) := by
      obtain ⟨i, hi⟩ := hc
      rw [hi]
      exact i.property
    exact flatDecodedRows hres (P.read_patch proper) (hrow c hc)

end FiveMinus.FlatHole
