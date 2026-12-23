module

public import FiveMinus.RimCycle
public import FiveMinus.TriangulationMap

@[expose] public section

/-! Starting the descent by cutting along one triangular face. -/
noncomputable section
namespace FiveMinus.PlaneMap
open SimpleGraph Equiv Equiv.Perm Finset
open scoped Classical
universe u
variable {D V : Type u} [Fintype D] [Fintype V] {M : RotationSystem D} {G : SimpleGraph V}

namespace SphericalTriangulation
variable (T : SphericalTriangulation G)

def iso : T.map.underlyingGraph ≃g G where
  toEquiv := T.vertexEquiv T.nonisolated
  map_rel_iff' := by
    intro x y
    change G.Adj (T.vertexVal x) (T.vertexVal y) ↔ _
    constructor
    · intro h
      let a : G.Dart := ⟨(_, _), h⟩
      exact ⟨fun e => h.ne (congrArg _ e), a, T.vertexVal_injective rfl, T.vertexVal_injective rfl⟩
    · rintro ⟨_,a,rfl,rfl⟩
      exact a.adj

theorem simple : T.map.SimpleEdges where
  noLoop d e := d.adj.ne (congrArg T.vertexVal e)
  unique := fun a b e f => Dart.ext _ _
    (Prod.ext (congrArg T.vertexVal e) (congrArg T.vertexVal f))

def disc (f : T.map.Face) : T.map.Disc where
  sphere := T.sphere
  outside := f
  simple := T.simpleFace_of_perimeter_three (T.triangles f)
  length := (T.triangles f).ge

end SphericalTriangulation

namespace RotationSystem
namespace Disc
variable (P : M.Disc) (h : P.rimLength = 3)

def triangleDart : Fin 3 ↪ D := (finCongr h.symm).toEmbedding.trans P.dart

theorem triangle_step (i : Fin 3) :
    M.facePerm (P.triangleDart h i) = P.triangleDart h (finRotate 3 i) := by
  apply P.successor
  have t : ((finRotate 3 i) - i).val = 1 := by revert i; decide
  suffices ∀ n (e : n = 3), ((finCongr e.symm (finRotate 3 i)) - finCongr e.symm i).val = 1 from this _ h
  rintro _ rfl
  exact t

theorem triangle_path (i : Fin 3) :
    M.head (P.triangleDart h i) = M.tail (P.triangleDart h (finRotate 3 i)) :=
  (M.tail_facePerm _).symm.trans (congrArg M.tail (P.triangle_step h i))

theorem triangle_distinct : Function.Injective (M.tail ∘ P.triangleDart h) :=
  P.boundaryVertex.injective.comp (finCongr h.symm).injective

def triangle : M.Cycle (Fin 3) where
  next := finRotate 3
  next_connected := by
    intro i j
    have e : ∀ i j : Fin 3, ∃ n : Fin 3, ((finRotate 3) ^ n.val) i = j := by decide
    obtain ⟨n,hn⟩ := e i j
    exact ⟨n.val, by rw [zpow_natCast]; exact hn⟩
  length := by simp
  forward := P.triangleDart h
  distinct := P.triangle_distinct h
  path := P.triangle_path h
  noReverse := by
    intro i j e
    have a : i = finRotate 3 j := P.triangle_distinct h
      ((congrArg M.tail e).trans (P.triangle_path h j))
    have b : j = finRotate 3 i := P.triangle_distinct h
      ((congrArg M.tail (show P.triangleDart h j = M.rev (P.triangleDart h i) by
        rw [e,M.rev_invol])).trans (P.triangle_path h i))
    exact (show ∀ t : Fin 3, t ≠ finRotate 3 (finRotate 3 t) by decide) i
      (a.trans (congrArg _ b))
end Disc

namespace Cycle
variable {I : Type*} [Fintype I] (C : M.Cycle I)

omit [Fintype D] in
theorem facial_side (step : ∀ i, M.facePerm (C.forward i) = C.forward (C.next i))
    (i : I) (d : D) (hd : C.cut.component (.inl d) = C.cut.component (C.rightRim i)) :
    ∃ j, d = C.forward j := by
  let f (x : C.CutDarts) := (∃ j, x = Sum.inl (C.forward j)) ∨ ∃ j, x = C.rightRim j
  have rev (x) (h : f x) : f (C.cut.rev x) := by
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact .inr ⟨j,C.cutRev_forward j⟩
    · exact .inl ⟨j,C.cutRev_right j⟩
  have hr (x) : f (C.cut.rev x) = f x :=
    propext ⟨fun h => by simpa only [C.cut.rev_invol x] using rev _ h, rev x⟩
  have hf (x) : f (C.cut.facePerm x) = f x := by
    apply propext
    constructor
    · rintro (⟨j,hj⟩ | ⟨j,hj⟩)
      · left
        refine ⟨C.next.symm j,C.cut.facePerm.injective ?_⟩
        rw [hj,facePerm_cut,cutFace_old,step,C.next.apply_symm_apply]
      · right
        refine ⟨C.next j,C.cut.facePerm.injective ?_⟩
        rw [hj,facePerm_cut,cutFace_right,C.next.symm_apply_apply]
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact Or.inl ⟨C.next j,by rw [facePerm_cut, cutFace_old,step]⟩
      · exact Or.inr ⟨C.next.symm j,by rw [facePerm_cut, cutFace_right]⟩
  have rot (x) : f (C.cut.rot x) = f x := by
    have e := hf (C.cut.rev x)
    rw [facePerm,mul_apply,C.cut.rev_invol,hr] at e
    exact e
  have e : f (Sum.inl d) := (C.cut.eq_of_sameComponent rot hr hd).mpr (Or.inr ⟨i,rfl⟩)
  rcases e with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ⟨j,Sum.inl.inj hj⟩
  · cases hj

end Cycle

theorem Disc.triangle_area (P : M.Disc) (h : P.rimLength = 3) :
    ((P.triangle h).rightDisc P.sphere 0).area ≤ 1 := by
  rw [Cycle.right_area_eq_faceCount]
  apply Finset.card_le_one.mpr
  have aux (f : M.Face)
      (hf : (P.triangle h).faceComponent f = (P.triangle h).cut.component ((P.triangle h).rightRim 0)) :
      f = P.outside := by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    obtain ⟨j,rfl⟩ := (P.triangle h).facial_side (P.triangle_step h) 0 d hf
    exact P.dart_face _
  exact fun f hf g hg => (aux f (mem_filter.mp hf).2).trans (aux g (mem_filter.mp hg).2).symm

end RotationSystem
end FiveMinus.PlaneMap
