module

public import FiveMinus.PlaneMapExclusions
public import FiveMinus.PlaneMapNumberedFillings
public import FiveMinus.ChargesProperShort
public import FiveMinus.ChargesFillingInduction

@[expose] public section

/-! Numeric induction on left cuts supplies the bounds for either orientation. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Finset
open FiveMinus.Split
open scoped Classical BigOperators

universe u v w

variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Cycle

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J]
variable (C : M.Cycle I) (e : J ≃ I) (h : M.Sphere) (i : J)

private def reverseInnerFaces :
    ↥((C.reverseNumbered e).leftDisc h i).innerFaces ≃ ↥(C.rightDisc h (e i)).innerFaces :=
  (((C.reverseNumbered e).leftInnerFaces h i).symm.trans
    (Equiv.subtypeEquivRight fun f => C.reverseNumbered_faceComponent e f i)).trans
    (C.rightInnerFaces h (e i))

private theorem reverseInnerFaces_perimeter
    (x : ↥((C.reverseNumbered e).leftDisc h i).innerFaces) :
    ((C.reverseNumbered e).leftSide i).perimeter x.val =
      (C.rightSide (e i)).perimeter (C.reverseInnerFaces e h i x).val := by
  let B := C.reverseNumbered e
  let f := (B.leftInnerFaces h i).symm x
  have eq : B.originalFaceEmbedding (B.LSide i) f = x.val :=
    congrArg Subtype.val ((B.leftInnerFaces h i).apply_symm_apply x)
  exact (congrArg (B.leftSide i).perimeter eq.symm).trans
    ((B.originalFaceEmbedding_perimeter _ f).trans
      (C.originalFaceEmbedding_perimeter (C.RSide (e i))
        ⟨f.val,(C.reverseNumbered_faceComponent e f.val i).mp f.property⟩).symm)

theorem reverseNumbered_inner_sum (g : ℕ → ℕ) :
    (∑ f ∈ ((C.reverseNumbered e).leftDisc h i).innerFaces, g (((C.reverseNumbered e).leftSide i).perimeter f)) =
      ∑ f ∈ (C.rightDisc h (e i)).innerFaces, g ((C.rightSide (e i)).perimeter f) := by
  have hs := (C.reverseInnerFaces e h i).sum_comp
    (fun f => g ((C.rightSide (e i)).perimeter f.val))
  simp only [← C.reverseInnerFaces_perimeter e h i] at hs
  let L := ((C.reverseNumbered e).leftDisc h i).innerFaces
  let R := (C.rightDisc h (e i)).innerFaces
  exact (Finset.sum_coe_sort L (fun f => g (((C.reverseNumbered e).leftSide i).perimeter f))).symm.trans
    (hs.trans (Finset.sum_coe_sort R (fun f => g ((C.rightSide (e i)).perimeter f))))

include h in
theorem reverseNumbered_edgeCount :
    ((C.reverseNumbered e).leftSide i).edgeCount = (C.rightSide (e i)).edgeCount := by
  have l := ((C.reverseNumbered e).leftDisc h i).perimeter_sum
  have r := (C.rightDisc h (e i)).perimeter_sum
  have sums := C.reverseNumbered_inner_sum e h i id
  have rim := C.reverseNumbered_rimLength e h i
  simp only [id_eq] at sums
  omega

theorem reverseNumbered_order_eq :
    ((C.reverseNumbered e).leftDisc h i).order = (C.rightDisc h (e i)).order := by
  have l := ((C.reverseNumbered e).leftDisc h i).euler
  have r := (C.rightDisc h (e i)).euler
  have edges := C.reverseNumbered_edgeCount e h i
  have rim := C.reverseNumbered_rimLength e h i
  have area := C.reverseNumbered_area e h i
  omega

theorem reverseNumbered_filling :
    Filling.ofDisc ((C.reverseNumbered e).leftDisc h i) = Filling.ofDisc (C.rightDisc h (e i)) := by
  have hlong := C.reverseNumbered_inner_sum e h i (fun n => if 4 ≤ n then 1 else 0)
  have hl : ((C.reverseNumbered e).leftDisc h i).longInnerFaces =
      (C.rightDisc h (e i)).longInnerFaces := by
    simpa only [Disc.longInnerFaces, Finset.card_filter] using hlong
  have hd : ((C.reverseNumbered e).leftDisc h i).deficiency =
      (C.rightDisc h (e i)).deficiency := by
    unfold Disc.deficiency
    rw [C.reverseNumbered_edgeCount e h i, C.reverseNumbered_order_eq e h i,
      C.reverseNumbered_rimLength e h i]
  change FiveMinus.Split.Filling.mk ((C.reverseNumbered e).leftDisc h i).order
      ((C.reverseNumbered e).leftDisc h i).deficiency ((C.reverseNumbered e).leftDisc h i).longInnerFaces =
    FiveMinus.Split.Filling.mk (C.rightDisc h (e i)).order (C.rightDisc h (e i)).deficiency
      (C.rightDisc h (e i)).longInnerFaces
  rw [C.reverseNumbered_order_eq e h i, hd, hl]

include h in
theorem reverseNumbered_outside {f : M.Face} (hf : C.faceComponent f = C.LSide (e i)) :
    (C.reverseNumbered e).faceComponent f = (C.reverseNumbered e).RSide i := by
  rcases (C.reverseNumbered e).cut_components h.1 i ((C.reverseNumbered e).faceComponent f) with hl | hr
  · exact (C.cut_separates h (e i) (e i)
      (hf.symm.trans ((C.reverseNumbered_faceComponent e f i).mp hl))).elim
  · exact hr

end Cycle

namespace Cycle

variable {I : Type v} [Fintype I] (C : M.Cycle I) (h : M.Sphere) (i : I)

private theorem left_offCycle {x : (C.leftSide i).Vertex}
    (hx : x ∉ (C.leftDisc h i).rim) :
    C.sideVertex (C.LSide i) x ∉ Set.range (M.tail ∘ C.forward) := by
  rintro ⟨j,hj⟩
  let a : C.cut.ComponentDarts (C.LSide i) :=
    ⟨C.leftRim j,C.cut.same_component_of_sameFace (C.leftRim_sameFace j i)⟩
  have ht : (C.leftSide i).tail a = x := C.sideVertex_injective h _
    ((C.sideVertex_tail _ a).trans hj)
  have hf : (C.leftSide i).face a = (C.leftDisc h i).outside :=
    (C.cut.restrict_face_eq_iff _).mpr (C.cut.face_eq_iff.mpr (C.leftRim_sameFace j i))
  exact hx (mem_image.mpr ⟨⟨a,hf⟩,mem_univ _,ht⟩)

private theorem left_originalDart_component {x : (C.leftSide i).Vertex}
    (hx : x ∉ (C.leftDisc h i).rim) {d : D} (hd : M.tail d = C.sideVertex (C.LSide i) x) :
    C.cut.component (.inl d) = C.LSide i := by
  have off := C.left_offCycle h i hx
  obtain ⟨a, rfl⟩ := (C.leftSide i).tail_surjective x
  have same : C.originalTail (.inl d) = C.originalTail a.val :=
    hd.trans ((C.sideVertex_tail _ a).trans (C.tail_originalDart a.val))
  have oldOff : C.originalTail (.inl d) ∉ Set.range (M.tail ∘ C.forward) := by
    change M.tail d ∉ _
    rwa [hd]
  exact (C.cut.same_component_of_sameVertex
    (C.cut_sameVertex_offCycle _ _ same oldOff)).trans a.property

/-- An interior vertex of the side away from the old outside retains all its old darts. -/
theorem left_minDegree_away (P : M.Disc) (hout : C.faceComponent P.outside = C.RSide i)
    (minimum : ∀ v ∉ P.rim, 5 ≤ Nat.card {d : D // M.tail d = v})
    (x : (C.leftSide i).Vertex) (hx : x ∉ (C.leftDisc P.sphere i).rim) :
    5 ≤ Nat.card {d : C.cut.ComponentDarts (C.LSide i) // (C.leftSide i).tail d = x} := by
  let v := C.sideVertex (C.LSide i) x
  have off : v ∉ P.rim := by
    intro hv
    obtain ⟨d,_,hd⟩ := mem_image.mp hv
    have hl := C.left_originalDart_component P.sphere i hx hd
    have hr : C.cut.component (.inl d.val) = C.RSide i :=
      (congrArg C.faceComponent d.property).trans hout
    exact C.cut_separates P.sphere i i (hl.symm.trans hr)
  let embed (d : {d : D // M.tail d = v}) :
      {a : C.cut.ComponentDarts (C.LSide i) // (C.leftSide i).tail a = x} :=
    let a : C.cut.ComponentDarts (C.LSide i) :=
      ⟨.inl d.val,C.left_originalDart_component P.sphere i hx d.property⟩
    ⟨a,C.sideVertex_injective P.sphere _ ((C.sideVertex_tail _ a).trans d.property)⟩
  have inj : Function.Injective embed := by
    intro a b e
    have eq : Sum.inl a.val = (Sum.inl b.val : C.CutDarts) :=
      congrArg (fun z => z.val.val) e
    exact Subtype.ext (Sum.inl.inj eq)
  exact (minimum v off).trans (Nat.card_le_card_of_injective embed inj)

end Cycle

namespace Disc

variable (P : M.Disc)

/-- The numerical induction hypothesis is needed only on left cuts with small-universe indices. -/
def LeftCutInduction : Prop :=
  ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I),
    C.faceComponent P.outside = C.RSide i → (C.leftSide i).edgeCount < M.edgeCount →
    (Filling.ofDisc (C.leftDisc P.sphere i)).Induction

theorem LeftCutInduction.right (ind : P.LeftCutInduction)
    {I : Type v} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.LSide i) (he : (C.rightSide i).edgeCount < M.edgeCount) :
    (Filling.ofDisc (C.rightDisc P.sphere i)).Induction := by
  let e := Fintype.equivFin I
  let j := e i
  have hi : e.symm j = i := e.symm_apply_apply i
  have outside := C.reverseNumbered_outside e.symm P.sphere j (by simpa only [hi] using hout)
  have edges : ((C.reverseNumbered e.symm).leftSide j).edgeCount < M.edgeCount := by
    rw [C.reverseNumbered_edgeCount e.symm P.sphere j, hi]
    exact he
  have hleft := ind (C.reverseNumbered e.symm) j outside edges
  rw [C.reverseNumbered_filling e.symm P.sphere j, hi] at hleft
  exact hleft

theorem LeftCutInduction.shortCuts (ind : P.LeftCutInduction) : P.ShortCutInduction where
  left C i _ he hout := ind C i hout he
  right C i _ he hout := ind.right P C i hout he

private theorem score_filling_cast {E : Type v} [Fintype E] {N : RotationSystem E} (Q : N.Disc) :
    (Q.score : ℝ) = (Filling.ofDisc Q).score := by
  unfold Disc.score Area.discountedDefect Area.defect Filling.score Filling.ofDisc Disc.deficiency
    Disc.longInnerFaces
  push_cast
  ring

private theorem fillingBound_iff {E : Type v} [Fintype E] {N : RotationSystem E} (Q : N.Disc) :
    (283 / 100 + FiveMinus.Split.rho * Q.order ≤ (Filling.ofDisc Q).score) ↔
      (283 / 100 + Area.rho * Q.order ≤ Q.score) := by
  have castLeft : ((283 / 100 + Area.rho * Q.order : ℚ) : ℝ) =
      283 / 100 + FiveMinus.Split.rho * Q.order := by
    push_cast
    norm_num [Area.rho, FiveMinus.Split.rho]
  rw [← castLeft, ← score_filling_cast Q, Rat.cast_le]

/-- The larger-order bound suffices when the original interior has minimum degree five. -/
def LeftCutBound : Prop :=
  ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I),
    C.faceComponent P.outside = C.RSide i → (C.leftSide i).edgeCount < M.edgeCount →
    2 ≤ (C.leftDisc P.sphere i).order →
      283 / 100 + Area.rho * (C.leftDisc P.sphere i).order ≤ (C.leftDisc P.sphere i).score

theorem LeftCutBound.induction (bound : P.LeftCutBound) (hs : M.SimpleEdges)
    (minimum : ∀ v ∉ P.rim, 5 ≤ Nat.card {d : D // M.tail d = v}) :
    P.LeftCutInduction := by
  intro I _ C i hout he
  exact Filling.ofDisc_induction (C.leftDisc P.sphere i)
    (C.side_simpleEdges P.sphere hs (C.LSide i)) (C.left_minDegree_away i P hout minimum)
    (fun ho => (fillingBound_iff (C.leftDisc P.sphere i)).mpr (bound C i hout he ho))

/-- A proper inner filling of any retained skeleton inherits the induction hypothesis. -/
theorem LeftCutInduction.filling (ind : P.LeftCutInduction) {S : M.Retained}
    (A : S.Facial) (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)
    {f : S.map.Face} (notOutside : f ≠ S.outsideFace P keeps)
    (he : (A.fillingMap f).edgeCount < M.edgeCount) :
    (Filling.ofDisc (A.filling P.sphere f)).Induction := by
  let C := A.fillingCycle f
  let i := Retained.Facial.fillingIndex f
  have hout : C.faceComponent P.outside = C.LSide i := by
    rcases C.cut_components P.sphere.1 i (C.faceComponent P.outside) with hl | hr
    · exact hl
    · exact (notOutside (((A.faceOwner_eq_iff P.sphere f P.outside).mpr hr).symm.trans
        ((A.faceOwner_outside_iff P keeps P.outside).mpr rfl))).elim
  exact ind.right P C i hout he

theorem LeftCutInduction.retainedVertices (ind : P.LeftCutInduction) (F : Finset M.Vertex) :
    P.RetainedVerticesInduction F := by
  intro A keeps f hf he
  have hind := ind.filling P A keeps (mem_erase.mp hf).1 he
  set Q := A.filling P.sphere f with hQ
  change (Q.order = 1 → 2 ≤ Q.score) ∧
    (2 ≤ Q.order → 283 / 100 + Area.rho * Q.order ≤ Q.score)
  refine ⟨?_,?_⟩
  · intro ho
    have h : 2 ≤ (Filling.ofDisc Q).score := Filling.score_of_single_order hind ho
    rw [← score_filling_cast Q] at h
    exact_mod_cast h
  · exact fun ho => (fillingBound_iff Q).mp (hind.largerOrder ho)

theorem LeftCutBound.shortCuts (bound : P.LeftCutBound) (hs : M.SimpleEdges)
    (minimum : ∀ v ∉ P.rim, 5 ≤ Nat.card {d : D // M.tail d = v}) :
    P.ShortCutInduction :=
  LeftCutInduction.shortCuts P (bound.induction P hs minimum)

theorem LeftCutBound.retainedVertices (bound : P.LeftCutBound) (hs : M.SimpleEdges)
    (minimum : ∀ v ∉ P.rim, 5 ≤ Nat.card {d : D // M.tail d = v})
    (F : Finset M.Vertex) : P.RetainedVerticesInduction F :=
  LeftCutInduction.retainedVertices P (bound.induction P hs minimum) F

end Disc

end FiveMinus.PlaneMap.RotationSystem
