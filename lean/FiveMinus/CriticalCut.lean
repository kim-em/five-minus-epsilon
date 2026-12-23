module

public import FiveMinus.CriticalDisc
public import FiveMinus.ChartGlue
public import FiveMinus.Inheritance

@[expose] public section

/-! A positive-order subdisc of a critical disc is critical, even when
the two rims share vertices or edges. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem Disc.Critical.cut (h : P.Critical) {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.RSide i)
    (pos : 0 < (C.leftDisc P.sphere i).order) : (C.leftDisc P.sphere i).Critical := by
  obtain ⟨simple,k,m,B,W,inst,o,ho,Q,hm,fit,⟨w⟩⟩ := h
  let T := C.leftDisc P.sphere i
  let F := B.outer C i hout
  let E := B.exterior C i hout
  let A := B.annulus C i hout
  let U := B.gluing C i hout simple
  let O := E.annularOutside o ho U.innerInjective
  have inj : Function.Injective O.b :=
    (show Function.Injective (o.joinMap (U := Fin F.rest)) from
      Sum.map_injective.mpr ⟨ho,Function.injective_id⟩).comp U.innerInjective
  have card : F.rest + T.order = m := by
    have a := Fintype.card_congr U.number
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at a
    exact a
  have fit' : 4 * (T.rimLength + T.order) ≤ 3 * L := by
    have a := Fintype.card_le_of_injective E.inner U.innerInjective
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at a
    change T.rimLength ≤ k + F.rest at a
    omega
  let Q' : Backing O.G O.b := A.back o Q ho
  refine ⟨C.side_simpleEdges P.sphere simple _,_,_,T.chart,W ⊕ Fin F.rest,inferInstance,O,inj,Q',pos,fit',⟨?_⟩⟩
  let q : Decomposition.OnRim (cycleGraph T.rimLength) T.graph.edgeFinset :=
    ⟨Piece.whole _,fun {_ _} e => ⟨mem_edgeFinset.mpr (T.rim_adj e),(T.rim_adj e).ne⟩⟩
  have sz : Fintype.card ((W ⊕ Fin F.rest) ⊕ Fin T.order) = Fintype.card W + m := by
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,card]
  exact A.restrict Q ho U.innerInjective (d := B.decomp o ho Q hm fit)
    (d' := T.chart.decomp O inj Q' pos fit') (s' := T.graph.edgeFinset) (hs' := rfl) (q := q)
    w U pos B.front.length (by rw [L_eq]; omega) fit
    (by rw [sz,Fintype.card_sum,Fintype.card_fin]) sz.le
end FiveMinus.PlaneMap.RotationSystem
