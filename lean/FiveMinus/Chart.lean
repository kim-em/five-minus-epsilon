module

public import FiveMinus.PlaneMapWitness
public import FiveMinus.JoinedCut
public import FiveMinus.Annulus

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Equiv
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}

structure Chart (P : M.Disc) (k m : ℕ) where
  front : M.Front k
  facial : ∀ i, M.face (front.dart i) = P.outside
  cyclic : ∀ i, M.facePerm (front.dart i) = front.dart (finRotate k i)
  num : Fin k ⊕ Fin m ≃ M.Vertex
  rim : ∀ i, num (.inl i) = front.boundaryVertex i
  length : k = P.rimLength
  order : m = P.order

def Disc.chart (P : M.Disc) : Chart P P.rimLength P.order where
  front := ⟨P.sphere,P.length,P.dart,P.next_dart,P.boundaryVertex.injective⟩
  facial := P.dart_face
  cyclic := P.dart_finRotate
  num := P.number
  rim _ := rfl
  length := rfl
  order := rfl

namespace Chart
variable (B : Chart P k m)
def graph := M.underlyingGraph.comap B.num

variable {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.RSide i)

def outerDart (hout : C.faceComponent P.outside = C.RSide i) :
    Fin k ↪ C.cut.ComponentDarts (C.RSide i) where
  toFun t := ⟨.inl (B.front.dart t), (congrArg C.faceComponent (B.facial t)).trans hout⟩
  inj' _ _ e := B.front.dart.injective (Sum.inl.inj (congrArg Subtype.val e))

theorem outerStep (t s : Fin k) (h : M.facePerm (B.front.dart t) = B.front.dart s) :
    (C.rightSide i).facePerm (B.outerDart C i hout t) = B.outerDart C i hout s := by
  apply Subtype.ext
  change C.cut.facePerm (.inl (B.front.dart t)) = .inl (B.front.dart s)
  rw [C.facePerm_cut,C.cutFace_old,h]

def outer (hout : C.faceComponent P.outside = C.RSide i) : (C.rightSide i).Front k where
  sphere := (C.rightDisc P.sphere i).sphere
  length := B.front.length
  dart := B.outerDart C i hout
  next_dart t s h := B.outerStep C i hout t s (B.front.next_dart t s h)
  inj := fun _ _ e => B.front.inj (congrArg (C.sideVertex (C.RSide i)) e)

end Chart
end FiveMinus.PlaneMap.RotationSystem
