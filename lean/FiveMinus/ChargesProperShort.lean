module

public import FiveMinus.ChargesShortInduction

@[expose] public section

/-! A cycle through an interior vertex bounds a proper cut on the side
away from the original outside face. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Finset Equiv
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D}

namespace Cycle

variable {I : Type*} [Fintype I] (C : M.Cycle I)

omit [Fintype D] in
theorem forward_side_at (i j : I) :
    C.faceComponent (M.face (C.forward j)) = C.cut.component (C.rightRim i) :=
  (C.cut_component_forward j).trans
    (C.cut.same_component_of_sameFace (C.rightRim_sameFace j i))

omit [Fintype D] in
theorem reverse_side_at (i j : I) :
    C.faceComponent (M.face (M.rev (C.forward j))) = C.cut.component (C.leftRim i) :=
  (C.cut_component_reverse j).trans
    (C.cut.same_component_of_sameFace (C.leftRim_sameFace j i))

private theorem members_eq_of_card_one {X : Type*} {s : Finset X} (h : s.card = 1)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

theorem left_edges_lt_of_interior (P : M.Disc) (i j : I) (hj : M.tail (C.forward j) ∉ P.rim)
    (hout : C.faceComponent P.outside = C.cut.component (C.rightRim i)) :
    (C.leftSide i).edgeCount < M.edgeCount := by
  let R := C.rightDisc P.sphere i
  let s : Finset M.Face := univ.filter fun f => C.faceComponent f = C.cut.component (C.rightRim i)
  have hcard : R.area = s.card := C.right_area_eq_faceCount P.sphere i
  have hf : M.face (C.forward j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.forward_side_at i j⟩
  have hg : P.outside ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩
  have hne : M.face (C.forward j) ≠ P.outside := fun h =>
    hj (Finset.mem_image.mpr ⟨⟨C.forward j, h⟩, Finset.mem_univ _, rfl⟩)
  have harea : 2 ≤ R.area := by
    rw [hcard]
    have h := Finset.card_pos.mpr ⟨_, hf⟩
    by_contra! h'
    exact hne (members_eq_of_card_one (by omega) hf hg)
  have he := R.euler
  have hl : R.rimLength = Fintype.card I := C.rightSide_perimeter i
  have hsum := C.cut_edgeCount_of_sides P.sphere i
  change _ = (C.rightSide i).edgeCount + 1 at he
  omega

theorem right_edges_lt_of_interior (P : M.Disc) (i j : I) (hj : M.tail (C.forward j) ∉ P.rim)
    (hout : C.faceComponent P.outside = C.cut.component (C.leftRim i)) :
    (C.rightSide i).edgeCount < M.edgeCount := by
  let L := C.leftDisc P.sphere i
  let d := M.rev (C.forward (C.next.symm j))
  have hd : M.tail d = M.tail (C.forward j) := by
    change M.head (C.forward (C.next.symm j)) = _
    rw [C.path, Equiv.apply_symm_apply]
  let s : Finset M.Face := univ.filter fun f => C.faceComponent f = C.cut.component (C.leftRim i)
  have hcard : L.area = s.card := C.left_area_eq_faceCount P.sphere i
  have hf : M.face d ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.reverse_side_at i (C.next.symm j)⟩
  have hg : P.outside ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩
  have hne : M.face d ≠ P.outside := fun h =>
    hj (Finset.mem_image.mpr ⟨⟨d, h⟩, Finset.mem_univ _, hd⟩)
  have harea : 2 ≤ L.area := by
    rw [hcard]
    have h := Finset.card_pos.mpr ⟨_, hf⟩
    by_contra! h'
    exact hne (members_eq_of_card_one (by omega) hf hg)
  have he := L.euler
  have hl : L.rimLength = Fintype.card I := C.leftSide_perimeter i
  have hsum := C.cut_edgeCount_of_sides P.sphere i
  change _ = (C.leftSide i).edgeCount + 1 at he
  omega

theorem left_minLength (S : M.Sphere) (i : I) (len : ∀ f, 3 ≤ M.perimeter f) :
    ∀ f ∈ (C.leftDisc S i).innerFaces, 3 ≤ (C.leftSide i).perimeter f := by
  intro f hf
  obtain ⟨g, hg⟩ := (C.leftInnerFaces S i).surjective ⟨f, hf⟩
  have h := congrArg Subtype.val hg
  change C.originalFaceEmbedding (C.cut.component (C.leftRim i)) g = f at h
  rw [← h]
  have hp := C.originalFaceEmbedding_perimeter (C.cut.component (C.leftRim i)) g
  exact hp.symm ▸ len g.val

theorem right_minLength (S : M.Sphere) (i : I) (len : ∀ f, 3 ≤ M.perimeter f) :
    ∀ f ∈ (C.rightDisc S i).innerFaces, 3 ≤ (C.rightSide i).perimeter f := by
  intro f hf
  obtain ⟨g, hg⟩ := (C.rightInnerFaces S i).surjective ⟨f, hf⟩
  have h := congrArg Subtype.val hg
  change C.originalFaceEmbedding (C.cut.component (C.rightRim i)) g = f at h
  rw [← h]
  have hp := C.originalFaceEmbedding_perimeter (C.cut.component (C.rightRim i)) g
  exact hp.symm ▸ len g.val

end Cycle

namespace Disc

variable (P : M.Disc)

/-- The inductive bounds on proper cuts, expressed using the edge count
and the side away from the original outside face. -/
structure ShortCutInduction : Prop where
  left : ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I),
    Fintype.card I ≤ 4 → (C.leftSide i).edgeCount < M.edgeCount →
    C.faceComponent P.outside = C.cut.component (C.rightRim i) →
    (FiveMinus.Split.Filling.ofDisc (C.leftDisc P.sphere i)).Induction
  right : ∀ {I : Type} [Fintype I] (C : M.Cycle I) (i : I),
    Fintype.card I ≤ 4 → (C.rightSide i).edgeCount < M.edgeCount →
    C.faceComponent P.outside = C.cut.component (C.leftRim i) →
    (FiveMinus.Split.Filling.ofDisc (C.rightDisc P.sphere i)).Induction

theorem ShortCutInduction.left_empty (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) {I : Type} [Fintype I] (C : M.Cycle I) (i j : I)
    (short : Fintype.card I ≤ 4) (hj : M.tail (C.forward j) ∉ P.rim)
    (away : C.faceComponent P.outside = C.cut.component (C.rightRim i)) :
    (C.leftDisc P.sphere i).order = 0 :=
  FiveMinus.Split.Filling.empty_of_short_rim _
    ((C.leftSide_perimeter i).trans_le short) (C.left_minLength P.sphere i len)
    (ind.left C i short (C.left_edges_lt_of_interior P i j hj away) away)

theorem ShortCutInduction.right_empty (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) {I : Type} [Fintype I] (C : M.Cycle I) (i j : I)
    (short : Fintype.card I ≤ 4) (hj : M.tail (C.forward j) ∉ P.rim)
    (away : C.faceComponent P.outside = C.cut.component (C.leftRim i)) :
    (C.rightDisc P.sphere i).order = 0 :=
  FiveMinus.Split.Filling.empty_of_short_rim _
    ((C.rightSide_perimeter i).trans_le short) (C.right_minLength P.sphere i len)
    (ind.right C i short (C.right_edges_lt_of_interior P i j hj away) away)

theorem ShortCutInduction.emptySideThrough (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) (v : M.Vertex) (hv : v ∉ P.rim) :
    EmptySideThrough M P.sphere v := by
  intro I _ C i hC hi
  have hoff : M.tail (C.forward i) ∉ P.rim := hi.symm ▸ hv
  rcases C.cut_components P.sphere.1 i (C.faceComponent P.outside) with h | h
  · exact .inr (ShortCutInduction.right_empty P ind len C i i hC hoff h)
  · exact .inl (ShortCutInduction.left_empty P ind len C i i hC hoff h)

end Disc

end FiveMinus.PlaneMap.RotationSystem
