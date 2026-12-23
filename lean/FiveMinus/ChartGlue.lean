module

public import FiveMinus.ChartLabels
public import FiveMinus.CutOverlap

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Chart
open SimpleGraph Equiv Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
    (B : Chart P k m) {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.RSide i)

def hostToChart : M.underlyingGraph ≃g B.graph :=
  (show B.graph ≃g M.underlyingGraph from ⟨B.num,Iff.rfl⟩).symm

theorem edgeEquation (simple : M.SimpleEdges) :
    pairs (B.allNames C i hout) ((B.exterior C i hout).compose
      (ordinary (C.leftDisc P.sphere i).graph.edgeFinset)).neqs = B.graph.edgeFinset := by
  let F := B.outer C i hout
  let E := B.exterior C i hout
  let g := C.union P.sphere i simple (G := M.underlyingGraph) SimpleGraph.Iso.refl
  let f := B.allNames C i hout
  have out (x : Fin k ⊕ Fin F.rest) : f (.inl x) = B.hostToChart (g.e (.inl (F.extend x))) := rfl
  have inn (x : Fin (C.Len P.sphere i) ⊕ Fin (C.leftDisc P.sphere i).order) :
      f (E.joinMap x) = B.hostToChart (g.e ((C.outside P.sphere i).joinMap x)) := B.insideNames C i hout x
  ext z
  simp only [RimExterior.compose,mem_pairs,mem_union]
  constructor
  · rintro ⟨_,(⟨a,ha,rfl⟩|⟨a,ha,rfl⟩),rfl⟩
    · induction a using Sym2.ind with
      | mk x y =>
        change s(f (.inl x),f (.inl y)) ∈ B.graph.edgeFinset
        rw [out,out]
        apply mem_edgeFinset.mpr
        apply B.hostToChart.map_rel_iff.mpr
        exact (g.outer (mem_edgeFinset.mp
          (show s(x,y) ∈ F.numbered.edgeFinset from ha)))
    · induction a using Sym2.ind with
      | mk x y =>
        change s(f (E.joinMap x),f (E.joinMap y)) ∈ B.graph.edgeFinset
        rw [inn,inn]
        apply mem_edgeFinset.mpr
        apply B.hostToChart.map_rel_iff.mpr
        exact (g.inner (mem_edgeFinset.mp ha))
  · induction z using Sym2.ind with
    | mk x y =>
      intro hz
      obtain ⟨x,rfl⟩ := B.hostToChart.surjective x
      obtain ⟨y,rfl⟩ := B.hostToChart.surjective y
      rcases g.cover (B.hostToChart.map_rel_iff.mp (mem_edgeFinset.mp hz)) with ⟨a,b,h,rfl,rfl⟩|⟨a,b,h,rfl,rfl⟩
      · obtain ⟨a,rfl⟩ := F.extend.surjective a
        obtain ⟨b,rfl⟩ := F.extend.surjective b
        exact ⟨_,Or.inl ⟨s(a,b),mem_edgeFinset.mpr (show F.numbered.Adj a b from h),rfl⟩,rfl⟩
      · exact ⟨_,Or.inr ⟨s(a,b),mem_edgeFinset.mpr h,rfl⟩,
          congrArg₂ (fun u v => s(u,v)) (inn a) (inn b)⟩

theorem annular_overlap (simple : M.SimpleEdges)
    {x y : Fin (C.Len P.sphere i) ⊕ Fin (C.leftDisc P.sphere i).order}
    (e : (C.leftDisc P.sphere i).graph.Adj x y)
    {a b : Fin k ⊕ Fin (B.outer C i hout).rest}
    (f : (B.outer C i hout).numbered.Adj a b)
    (hx : (B.exterior C i hout).joinMap x = Sum.inl a)
    (hy : (B.exterior C i hout).joinMap y = Sum.inl b) :
    ∃ r s, (cycleGraph (C.Len P.sphere i)).Adj r s ∧ s(x,y) = s(Sum.inl r,Sum.inl s) := by
  let F := B.outer C i hout
  have eq (z : Fin (C.Len P.sphere i) ⊕ Fin (C.leftDisc P.sphere i).order)
      (t : Fin k ⊕ Fin F.rest) (h : (B.exterior C i hout).joinMap z = Sum.inl t) :
      (C.outside P.sphere i).joinMap z = Sum.inl (F.extend t) := by
    apply (C.combine P.sphere i).injective
    apply B.num.symm.injective
    exact (B.insideNames C i hout z).symm.trans (congrArg (B.allNames C i hout) h)
  exact C.overlap P.sphere i simple e (a := F.extend a) (b := F.extend b) f
    (eq x a hx) (eq y b hy)

def gluing (simple : M.SimpleEdges) : OrdinaryGluing (B.exterior C i hout) (cycleGraph k)
    (C.leftDisc P.sphere i).graph.edgeFinset B.graph.edgeFinset where
  number := (B.splitNames C i hout).choose
  outsideRim := rfl
  outsideEqs := rfl
  retainsOuterRim := by
    intro x y e
    let F := B.outer C i hout
    exact mem_edgeFinset.mpr (show F.numbered.Adj (.inl x) (.inl y) from
      F.cyclic_adj (fun t => B.outerStep C i hout t _ (B.cyclic t)) e)
  innerInjective := (B.outer C i hout).extend.symm.injective.comp
    (C.oppositeBoundary P.sphere i).injective
  edgeEquation := by
    rw [(B.splitNames C i hout).choose_spec]
    exact B.edgeEquation C i hout simple
  overlap := by
    intro z hz h
    obtain ⟨p,hp,eq⟩ := (mem_pairs _ _ _).mp h
    induction z using Sym2.ind with
    | mk x y =>
      induction p using Sym2.ind with
      | mk a b =>
        have f : (B.outer C i hout).numbered.Adj a b := mem_edgeFinset.mp hp
        rcases Sym2.eq_iff.mp eq with ⟨hx,hy⟩|⟨hy,hx⟩
        · exact B.annular_overlap C i hout simple (mem_edgeFinset.mp hz) f hx.symm hy.symm
        · exact B.annular_overlap C i hout simple (mem_edgeFinset.mp hz) f.symm hx.symm hy.symm
end FiveMinus.PlaneMap.RotationSystem.Chart
