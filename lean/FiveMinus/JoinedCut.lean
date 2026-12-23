module

public import FiveMinus.CutGraph
public import FiveMinus.RimCycle
public import FiveMinus.Extract

@[expose] public section

/-! Every sufficiently small positive-order cycle cut supplies a full patch. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Cycle
open SimpleGraph Finset
open scoped Classical
universe u
variable {D V : Type u} {I : Type} [Fintype D] [Fintype I] [Fintype V]
  {M : RotationSystem D} {G : SimpleGraph V}
  (C : M.Cycle I) (h : M.Sphere) (i : I)

theorem combine_inside (a : Fin (C.Len h i) ⊕ Fin (C.leftDisc h i).order) :
    C.combine h i ((C.outside h i).joinMap a) =
      C.sideVertex (C.LSide i) ((C.leftDisc h i).number a) := by
  cases a with
  | inl j => exact (C.opp_tail h i j).trans (C.left_tail h i j).symm
  | inr j => rfl

def union (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G) :
    GraphUnion G (C.outside h i) (C.leftDisc h i).graph where
  e := (C.combine h i).trans e.toEquiv
  outer a := e.map_rel_iff.mpr (C.side_edge h (C.RSide i) a)
  inner := by
    intro x y a
    apply e.map_rel_iff.mpr
    change M.underlyingGraph.Adj (C.combine h i ((C.outside h i).joinMap x))
      (C.combine h i ((C.outside h i).joinMap y))
    rw [C.combine_inside, C.combine_inside]
    exact C.side_edge h _ a
  cover := by
    intro x y a
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rcases C.cover_edge h i simple (e.map_rel_iff.mp a) with
      ⟨u,v,uv,rfl,rfl⟩ | ⟨u,v,uv,rfl,rfl⟩
    · exact Or.inl ⟨u,v,uv,rfl,rfl⟩
    · obtain ⟨u,rfl⟩ := (C.leftDisc h i).number.surjective u
      obtain ⟨v,rfl⟩ := (C.leftDisc h i).number.surjective v
      exact Or.inr ⟨u,v,uv,congrArg e (C.combine_inside h i u),congrArg e (C.combine_inside h i v)⟩

def decompose (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : (C.leftDisc h i).Triangulated) (small : (C.leftDisc h i).area ≤ N)
    (pos : 0 < (C.leftDisc h i).order) : Decomposition G (C.outside h i) L :=
  (C.union h i simple e).decomposition hp (C.oppositeBoundary h i).injective eu
    (C.leftDisc h i).length pos (by
      have a := (C.leftDisc h i).triangulated_area tri
      rw [L_eq]
      unfold Len
      omega) (C.leftDisc h i).nc ((C.outside h i).augmentation (C.oppositeFrame h i) closed)
end FiveMinus.PlaneMap.RotationSystem.Cycle
