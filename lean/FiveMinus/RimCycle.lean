module

public import FiveMinus.Opposite
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-! The two rims really contain the labelled cycle graph, including its
closing edge. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Finset Equiv.Perm
open scoped Classical
universe u v
variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Disc
variable (P : M.Disc)

theorem successor {a b : Fin P.rimLength} (ab : (b - a).val = 1) :
    M.facePerm (P.dart a) = P.dart b := by
  have : NeZero P.rimLength := ⟨(Nat.lt_of_lt_of_le (by decide : 0 < 3) P.length).ne'⟩
  have e := congrArg Fin.val (sub_add_cancel b a)
  rw [Fin.val_add, ab, Nat.add_comm] at e
  change M.facePerm ((M.facePerm ^ a.val) P.first) = (M.facePerm ^ b.val) P.first
  rw [← mul_apply, ← pow_succ']
  apply (P.boundary_cycle.pow_apply_eq_pow_apply P.first_mem).mpr
  change (a.val + 1) % P.boundaryDarts.card = b.val % P.boundaryDarts.card
  rw [P.card_boundaryDarts, e, Nat.mod_eq_of_lt b.isLt]

theorem graph_rim {a b} (ab : (cycleGraph P.rimLength).Adj a b) :
    P.graph.Adj (.inl a) (.inl b) := by
  have aux {x y : Fin P.rimLength} (ne : x ≠ y) (e : (y-x).val = 1) :
      P.graph.Adj (.inl x) (.inl y) :=
    ⟨P.boundaryVertex.injective.ne ne, P.dart x, rfl,
      (M.tail_facePerm _).symm.trans (congrArg M.tail (P.successor e))⟩
  exact (cycleGraph_adj'.mp ab).elim (fun h => (aux ab.ne.symm h).symm) (aux ab.ne)

end Disc

namespace Cycle
variable {I : Type v} [Fintype I] (C : M.Cycle I) (h : M.Sphere) (i : I)

theorem opposite_next {a b : Fin (C.Len h i)} (ab : (b-a).val = 1) :
    (C.rightSide i).facePerm (C.opp h i b) = C.opp h i a := by
  have step : C.cut.facePerm ((C.leftDisc h i).dart a).val =
      ((C.leftDisc h i).dart b).val := congrArg Subtype.val ((C.leftDisc h i).successor ab)
  rw [← C.index_spec h i a, ← C.index_spec h i b, facePerm_cut, cutFace_left] at step
  have hn : C.next (C.index h i a) = C.index h i b := Sum.inl.inj (Sum.inr.inj step)
  apply Subtype.ext
  change C.cut.facePerm (C.rightRim (C.next.symm (C.index h i b))) =
    C.rightRim (C.next.symm (C.index h i a))
  rw [facePerm_cut, cutFace_right, ← hn, C.next.symm_apply_apply]

def outside : Outside (cycleGraph (C.Len h i)) (C.rightSide i).Vertex where
  G := (C.rightSide i).underlyingGraph
  b := C.oppositeBoundary h i
  proper := by
    intro a b ab
    have aux {x y : Fin (C.Len h i)} (ne : x ≠ y) (e : (y-x).val = 1) :
        (C.rightSide i).underlyingGraph.Adj (C.oppositeBoundary h i y)
          (C.oppositeBoundary h i x) :=
      ⟨(C.oppositeBoundary h i).injective.ne ne.symm, C.opp h i y, rfl,
        ((C.rightSide i).tail_facePerm _).symm.trans (congrArg _ (C.opposite_next h i e))⟩
    exact (cycleGraph_adj'.mp ab).elim (aux ab.ne.symm) (fun e => (aux ab.ne e).symm)
end Cycle
end FiveMinus.PlaneMap.RotationSystem
