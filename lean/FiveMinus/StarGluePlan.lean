module

public import FiveMinus.StarGluePieces

@[expose] public section

/-! The actual edge-set decomposition supplies the inherited witness's target, exterior and
strict-subgraph fields. The remaining inputs concern the geometry of admissible tests. -/

noncomputable section
namespace FiveMinus.RimExterior.RestrictionPlan

open Finset
open scoped Classical

universe u
variable {k j a l l' : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}
variable {V W V' W' : Type u} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {o : Outside H W} {o' : Outside K W'}
variable {E : RimExterior k K (Fin k ⊕ Fin a)} {d : Decomposition G o l} {d' : Decomposition G' o' l'}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {s' : Finset (Sym2 (Fin j ⊕ Fin d'.m))}
variable {hs : d.original = ordinary s} {p : Piece s} {q : Decomposition.OnRim K s'}

theorem target_projected (b : Piece s) : b.fill.projectedVector H = d.target s hs b :=
  b.fill.projectedVector_eq_word H (b.noCrossing (d.cross s hs)) (b.fits (d.size s hs))

/-- Obtain witness restriction from the ordinary edge sets and the closure of admissible
tests under gluing. -/
def ofOrdinaryGluing (C : OrdinaryGluing E H q.val.edges p.edges) (horder : 0 < q.val.order)
    (tests : ∀ R : Replacement o' l' (Fintype.card V'),
      (E.compose R.p).projectedVector H ∈ replacementCone o l (Fintype.card V))
    (indicators : ∀ i : RimIndex K,
      (E.compose i.basisInsertion).projectedVector H ∈ replacementCone o l (Fintype.card V))
    (complements : ∀ i : RimIndex K,
      E.outside.projectedVector H - (E.compose i.basisInsertion).projectedVector H ∈
        replacementCone o l (Fintype.card V)) : E.RestrictionPlan d hs p d' q where
  emptyPiece := ⟨C.eraseInterior, C.eraseInterior_rim⟩
  emptyProper := Or.inl (C.eraseInterior_strict horder)
  emptyVector := C.eraseInterior_vector.trans (target_projected (hs := hs) (p.restrict C.eraseInterior))
  targetVector := C.target_vector.trans (target_projected (hs := hs) p)
  tests := tests
  indicators := indicators
  complements := complements
  proper b hb := by
    let c : Decomposition.OnRim H p.edges := ⟨C.liftPiece b.val, C.liftPiece_rim b.val⟩
    refine ⟨c, C.liftPiece_strict b hb, ?_⟩
    exact (C.liftPiece_vector b.val).trans (target_projected (hs := hs) (p.restrict c.val))

end FiveMinus.RimExterior.RestrictionPlan
