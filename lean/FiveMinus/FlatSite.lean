module

public import FiveMinus.Chart
public import FiveMinus.FlatPatchMap

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Certificate
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

structure FlatSite (P : M.Disc) where
  core : Fin 10 ↪ M.Vertex
  off : ∀ i, core i ∉ P.rim

namespace FlatSite
variable (S : FlatSite P)

def retained : M.Retained where
  darts := {d | M.tail d ∉ Set.range S.core ∧ M.head d ∉ Set.range S.core}
  rev_mem d := by
    change (_ ∧ M.tail (M.rev (M.rev d)) ∉ _) ↔ _
    rw [M.rev_invol]
    exact and_comm

structure Exposure (S : FlatSite P) where
  f : S.retained.map.Face
  r : Fin 14 ≃ {d // S.retained.map.face d = f}
  next : ∀ i : Fin 14, S.retained.map.facePerm (r i).val = (r (i+1)).val
  dis : ∀ d : S.retained.Dart, M.face d.val = P.outside → S.retained.map.face d ≠ f
  internal : ∀ i j, M.underlyingGraph.Adj (S.core i) (S.core j) ↔
    (i,j) ∈ patchEdges ∨ (j,i) ∈ patchEdges
  external : ∀ (i : Fin 10) x, x ∉ Set.range S.core → (M.underlyingGraph.Adj (S.core i) x ↔
    ∃ j ∈ decodeSpokes patchContacts[i.val]!, M.tail (r j.rev).val.val = x)
end FlatSite
end FiveMinus.PlaneMap.RotationSystem
