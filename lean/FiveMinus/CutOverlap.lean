module

public import FiveMinus.JoinedCut
public import FiveMinus.PlaneMapWitness

@[expose] public section

/-! The two cut graphs share exactly the edges of the cutting cycle. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Cycle

open SimpleGraph
open scoped Classical

universe u
variable {D : Type u} {I : Type} [Fintype D] [Fintype I] {M : RotationSystem D}
  (C : M.Cycle I) (h : M.Sphere) (i : I)

private theorem left_face_of_rim (d : C.cut.ComponentDarts (C.LSide i)) {j : I}
    (hd : d.val = C.leftRim j) :
    (C.leftSide i).face d = (C.leftDisc h i).outside := by
  change (C.leftSide i).face d = (C.leftSide i).face ⟨C.leftRim i,rfl⟩
  apply (C.cut.restrict_face_eq_iff _).mpr
  rw [hd]
  exact C.cut.face_eq_iff.mpr (C.leftRim_sameFace j i)

private theorem left_face_of_duplicate
    (d : C.cut.ComponentDarts (C.LSide i)) (e : C.cut.ComponentDarts (C.RSide i))
    (eq : C.originalDart d.val = C.originalDart e.val) :
    (C.leftSide i).face d = (C.leftDisc h i).outside ∨
      (C.leftSide i).face ((C.leftSide i).rev d) = (C.leftDisc h i).outside := by
  rcases d with ⟨d | (j | j),hd⟩
  · rcases e with ⟨e | (k | k),he⟩
    · change d = e at eq
      subst e
      exact (C.cut_separates h i i (hd.symm.trans he)).elim
    · change C.cut.component (C.leftRim k) = C.cut.component (C.rightRim i) at he
      exact (C.cut_separates h k i he).elim
    · change d = M.rev (C.forward k) at eq
      subst d
      exact Or.inr (C.left_face_of_rim h i _ (C.cutRev_reverse k))
  · exact Or.inl (C.left_face_of_rim h i _ rfl)
  · change C.cut.component (C.rightRim j) = C.cut.component (C.leftRim i) at hd
    exact (C.cut_separates h i j hd.symm).elim

private theorem named_rim_dart (d : C.cut.ComponentDarts (C.LSide i))
    (hf : (C.leftSide i).face d = (C.leftDisc h i).outside) :
    ∃ r : Fin (C.Len h i), (C.leftDisc h i).number (.inl r) = (C.leftSide i).tail d ∧
      (C.leftDisc h i).number (.inl (finRotate (C.Len h i) r)) = (C.leftSide i).head d := by
  obtain ⟨r,rfl⟩ := (C.leftDisc h i).dart_surj_boundary hf
  refine ⟨r,rfl,?_⟩
  change (C.leftSide i).tail ((C.leftDisc h i).dart (finRotate (C.Len h i) r)) = _
  rw [← (C.leftDisc h i).dart_finRotate, (C.leftSide i).tail_facePerm]

/-- An edge represented on both sides of the cut is a rim edge. -/
theorem overlap (simple : M.SimpleEdges)
    {x y : Fin (C.Len h i) ⊕ Fin (C.leftDisc h i).order}
    (e : (C.leftDisc h i).graph.Adj x y)
    {a b : (C.rightSide i).Vertex} (f : (C.rightSide i).underlyingGraph.Adj a b)
    (hx : (C.outside h i).joinMap x = Sum.inl a)
    (hy : (C.outside h i).joinMap y = Sum.inl b) :
    ∃ r s, (cycleGraph (C.Len h i)).Adj r s ∧ s(x,y) = s(Sum.inl r,Sum.inl s) := by
  obtain ⟨_,d,dx,dy⟩ := e
  obtain ⟨_,q,qa,qb⟩ := f
  have tx : C.sideVertex (C.LSide i) ((C.leftDisc h i).number x) =
      C.sideVertex (C.RSide i) a :=
    (C.combine_inside h i x).symm.trans (congrArg (C.combine h i) hx)
  have ty : C.sideVertex (C.LSide i) ((C.leftDisc h i).number y) =
      C.sideVertex (C.RSide i) b :=
    (C.combine_inside h i y).symm.trans (congrArg (C.combine h i) hy)
  have eq : C.originalDart d.val = C.originalDart q.val := by
    apply simple.unique
    · exact ((C.sideVertex_tail _ d).symm.trans (congrArg (C.sideVertex (C.LSide i)) dx)).trans
        (tx.trans ((congrArg (C.sideVertex (C.RSide i)) qa).symm.trans (C.sideVertex_tail _ q)))
    · exact ((C.sideVertex_head _ d).symm.trans (congrArg (C.sideVertex (C.LSide i)) dy)).trans
        (ty.trans ((congrArg (C.sideVertex (C.RSide i)) qb).symm.trans (C.sideVertex_head _ q)))
  rcases C.left_face_of_duplicate h i d q eq with hd | hd
  · obtain ⟨r,hr,hs⟩ := C.named_rim_dart h i d hd
    have xx : x = Sum.inl r := (C.leftDisc h i).number.injective (dx.symm.trans hr.symm)
    have yy : y = Sum.inl (finRotate (C.Len h i) r) :=
      (C.leftDisc h i).number.injective (dy.symm.trans hs.symm)
    exact ⟨r, _, (C.leftDisc h i).cycle_adj_finRotate r, congrArg₂ (fun a b => s(a,b)) xx yy⟩
  · obtain ⟨r,hr,hs⟩ := C.named_rim_dart h i ((C.leftSide i).rev d) hd
    have hr' : (C.leftDisc h i).number (.inl r) = (C.leftSide i).head d := hr
    have hs' : (C.leftDisc h i).number (.inl (finRotate (C.Len h i) r)) = (C.leftSide i).tail d :=
      hs.trans (congrArg (C.leftSide i).tail ((C.leftSide i).rev_invol d))
    have xx : x = Sum.inl (finRotate (C.Len h i) r) :=
      (C.leftDisc h i).number.injective (dx.symm.trans hs'.symm)
    have yy : y = Sum.inl r := (C.leftDisc h i).number.injective (dy.symm.trans hr'.symm)
    exact ⟨_, r, ((C.leftDisc h i).cycle_adj_finRotate r).symm, congrArg₂ (fun a b => s(a,b)) xx yy⟩

end FiveMinus.PlaneMap.RotationSystem.Cycle
