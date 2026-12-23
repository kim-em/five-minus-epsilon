module

public import FiveMinus.Chart
public import FiveMinus.StarGluePieces

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Equiv
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}

theorem Front.cyclic_adj (F : M.Front k)
    (cyc : ∀ i, M.facePerm (F.dart i) = F.dart (finRotate k i))
    {i j : Fin k} (e : (cycleGraph k).Adj i j) :
    M.underlyingGraph.Adj (F.boundaryVertex i) (F.boundaryVertex j) := by
  have step (i j : Fin k) (ne : i ≠ j) (eq : j = finRotate k i) :
      M.underlyingGraph.Adj (F.boundaryVertex i) (F.boundaryVertex j) := by
    refine ⟨F.boundaryVertex.injective.ne ne, F.dart i,rfl,?_⟩
    change M.head (F.dart i) = M.tail (F.dart j)
    rw [eq, ← cyc, M.tail_facePerm]
  have := i.neZero
  have lt : 1 < k := by have := F.length; omega
  rcases cycleGraph_adj'.mp e with h|h
  · have t : i - j = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt lt).symm)
    exact (step j i e.ne.symm (by rw [finRotate_apply, ← t, add_comm, sub_add_cancel])).symm
  · have t : j - i = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt lt).symm)
    exact step i j e.ne (by rw [finRotate_apply, ← t, add_comm, sub_add_cancel])

namespace Front
variable (F : M.Front k)

def rest := Fintype.card ↥((Set.range F.boundaryVertex)ᶜ)

def extend : Fin k ⊕ Fin F.rest ≃ M.Vertex :=
  ((Equiv.ofInjective _ F.boundaryVertex.injective).sumCongr
    (Fintype.equivFin ↥((Set.range F.boundaryVertex)ᶜ)).symm).trans
      (Equiv.Set.sumCompl (Set.range F.boundaryVertex))

theorem extend_left (i : Fin k) : F.extend (.inl i) = F.boundaryVertex i := rfl

def numbered := M.underlyingGraph.comap F.extend

theorem numberedBranches : Branches M.underlyingGraph (components F.numbered.edgeFinset)
    F.extend.symm := by
  rw [components, coe_edgeFinset, fromEdgeSet_edgeSet]
  exact ⟨F.extend.symm.surjective,fun {x y} e =>
    ⟨_,_,e,F.extend.symm_apply_apply x,F.extend.symm_apply_apply y⟩,
    fun f _ _ _ h => congrArg f (F.extend.symm.injective h)⟩
end Front

namespace Chart
variable (B : Chart P k m) {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.RSide i)

def exterior : RimExterior k (cycleGraph (C.Len P.sphere i))
    (Fin k ⊕ Fin (B.outer C i hout).rest) where
  outside := (ordinary (B.outer C i hout).numbered.edgeFinset).fill
  inner := (B.outer C i hout).extend.symm ∘ C.oppositeBoundary P.sphere i
  innerEdges := by
    intro x y e
    let F := B.outer C i hout
    apply mem_edgeFinset.mpr
    change (C.rightSide i).underlyingGraph.Adj
      (F.extend (F.extend.symm _)) (F.extend (F.extend.symm _))
    rw [F.extend.apply_symm_apply,F.extend.apply_symm_apply]
    exact (C.outside P.sphere i).proper e

def annulus : (B.exterior C i hout).Annulus.{u} where
  D := C.cut.ComponentDarts (C.RSide i)
  M := C.rightSide i
  outer := B.outer C i hout
  inner := C.oppositeFront P.sphere i
  dis _ _ h := Sum.inr_ne_inl (congrArg Subtype.val h)
  label := (B.outer C i hout).extend.symm
  branches := (B.outer C i hout).numberedBranches
  outer_eq t := (B.outer C i hout).extend.symm_apply_apply (.inl t)
  inner_eq := by
    intro t
    change (B.outer C i hout).extend.symm (C.oppositeBoundary P.sphere i t.rev.rev) = _
    rw [Fin.rev_rev]
    rfl
end Chart
end FiveMinus.PlaneMap.RotationSystem
