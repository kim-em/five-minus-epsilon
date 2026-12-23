module

public import FiveMinus.ChargesProperShort

@[expose] public section

/-! The empty side of a chordless cycle consists of a single facial walk. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D}
variable {I : Type*} [Fintype I]

namespace Cycle

variable (C : M.Cycle I)

/-- A dart joining two vertices of the cycle must run along the cycle. -/
def Chordless : Prop :=
  ∀ d : D, M.tail d ∈ Set.range (M.tail ∘ C.forward) →
    M.head d ∈ Set.range (M.tail ∘ C.forward) →
    (∃ j, C.forward j = d) ∨ ∃ j, M.rev (C.forward j) = d

omit [Fintype D] in
theorem chordless_of_noDiagonal (hs : M.SimpleEdges)
    (h : ∀ i j, M.underlyingGraph.Adj (M.tail (C.forward i)) (M.tail (C.forward j)) →
      j = C.next i ∨ i = C.next j) : C.Chordless := by
  intro d hd he
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := he
  change M.tail (C.forward i) = M.tail d at hi
  change M.tail (C.forward j) = M.head d at hj
  have hd : M.underlyingGraph.Adj (M.tail (C.forward i)) (M.tail (C.forward j)) := by
    rw [hi, hj]
    exact ⟨hs.noLoop d, d, rfl, rfl⟩
  rcases h i j hd with rfl | h'
  · exact .inl ⟨i, hs.unique hi ((C.path i).trans hj)⟩
  · subst i
    exact .inr ⟨j, hs.unique ((C.path j).trans hi)
      ((congrArg M.tail (M.rev_invol _)).trans hj)⟩

/-- The given oriented darts run around one face and exhaust its boundary. -/
structure FaceTrace (f : I → D) (next : Perm I) : Prop where
  step : ∀ i, M.facePerm (f i) = f (next i)
  perimeter : ∀ i, M.perimeter (M.face (f i)) = Fintype.card I
  covers : ∀ i d, M.face d = M.face (f i) → ∃ j, f j = d

private theorem rim_all_of_empty (P : M.Disc) (h : P.order = 0) (v : M.Vertex) : v ∈ P.rim := by
  by_contra hv
  have hp : 0 < P.order := Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
  omega

theorem forward_right_iff (S : M.Sphere) (i : I) (hCh : C.Chordless)
    (h : (C.rightDisc S i).order = 0) (d : D) :
    C.faceComponent (M.face d) = C.cut.component (C.rightRim i) ↔ ∃ j, C.forward j = d := by
  constructor
  · intro hd
    let r : C.cut.ComponentDarts (C.cut.component (C.rightRim i)) := ⟨.inl d, hd⟩
    have ht : M.tail d ∈ Set.range (M.tail ∘ C.forward) :=
      (C.sideVertex_tail _ r) ▸ C.rimRight_image S i
        (rim_all_of_empty (C.rightDisc S i) h ((C.rightSide i).tail r))
    have hh : M.head d ∈ Set.range (M.tail ∘ C.forward) :=
      (C.sideVertex_head _ r) ▸ C.rimRight_image S i
        (rim_all_of_empty (C.rightDisc S i) h ((C.rightSide i).head r))
    rcases hCh d ht hh with h' | ⟨j, rfl⟩
    · exact h'
    · exact (C.cut_separates S i i ((C.reverse_side_at i j).symm.trans hd)).elim
  · rintro ⟨j, rfl⟩
    exact C.forward_side_at i j

theorem incoming_left_iff (S : M.Sphere) (i : I) (hCh : C.Chordless)
    (h : (C.leftDisc S i).order = 0) (d : D) :
    C.faceComponent (M.face d) = C.cut.component (C.leftRim i) ↔ ∃ j, C.incoming j = d := by
  constructor
  · intro hd
    let r : C.cut.ComponentDarts (C.cut.component (C.leftRim i)) := ⟨.inl d, hd⟩
    have ht : M.tail d ∈ Set.range (M.tail ∘ C.forward) :=
      (C.sideVertex_tail _ r) ▸ C.rimLeft_image S i
        (rim_all_of_empty (C.leftDisc S i) h ((C.leftSide i).tail r))
    have hh : M.head d ∈ Set.range (M.tail ∘ C.forward) :=
      (C.sideVertex_head _ r) ▸ C.rimLeft_image S i
        (rim_all_of_empty (C.leftDisc S i) h ((C.leftSide i).head r))
    rcases hCh d ht hh with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (C.cut_separates S i i (hd.symm.trans (C.forward_side_at i j))).elim
    · exact ⟨C.next j, by simp [incoming]⟩
  · rintro ⟨j, rfl⟩
    exact C.reverse_side_at i (C.next.symm j)

private theorem faceTrace_of_side {c : C.cut.Component} (f : I → D) (next : Perm I)
    (cyclic : ∀ i j, next.SameCycle i j) (unique : Function.Injective (M.tail ∘ f))
    (chain : ∀ j, M.head (f j) = M.tail (f (next j)))
    (side : ∀ d, C.faceComponent (M.face d) = c ↔ ∃ j, f j = d) :
    FaceTrace (M := M) f next := by
  have hside (j : I) : C.faceComponent (M.face (f j)) = c := (side _).mpr ⟨j, rfl⟩
  have step (j : I) : M.facePerm (f j) = f (next j) := by
    obtain ⟨k, hk⟩ := (side (M.facePerm (f j))).mp (by rw [M.face_facePerm]; exact hside j)
    have he : k = next j := unique
      ((congrArg M.tail hk).trans ((M.tail_facePerm (f j)).trans (chain j)))
    exact he ▸ hk.symm
  have hface (i j : I) : M.face (f i) = M.face (f j) :=
    (cyclic i j).apply_eq_of_apply_eq (f := M.face ∘ f) fun x => by
      change M.face (f (next x)) = M.face (f x)
      rw [← step x, M.face_facePerm]
  have covers (i : I) (d : D) (hd : M.face d = M.face (f i)) : ∃ j, f j = d :=
    (side d).mp (hd.symm ▸ hside i)
  refine ⟨step, fun i => ?_, covers⟩
  unfold RotationSystem.perimeter
  symm
  refine Fintype.card_congr (Equiv.ofBijective (fun j => ⟨f j, hface j i⟩) ⟨?_, ?_⟩)
  · exact fun j k h => unique (congrArg (M.tail ∘ Subtype.val) h)
  · rintro ⟨d, hd⟩
    obtain ⟨j, h⟩ := covers i d hd
    exact ⟨j, Subtype.ext h⟩

theorem right_facial_of_empty_chordless (S : M.Sphere) (i : I) (hCh : C.Chordless)
    (h : (C.rightDisc S i).order = 0) : FaceTrace (M := M) C.forward C.next :=
  C.faceTrace_of_side C.forward C.next C.next_connected C.distinct C.path
    (C.forward_right_iff S i hCh h)

theorem left_facial_of_empty_chordless (S : M.Sphere) (i : I) (hCh : C.Chordless)
    (h : (C.leftDisc S i).order = 0) : FaceTrace (M := M) C.incoming C.next.symm := by
  refine C.faceTrace_of_side C.incoming C.next.symm (fun j k => (C.next_connected j k).inv) ?_ ?_
    (C.incoming_left_iff S i hCh h)
  · intro j k h
    apply C.distinct
    simpa only [Function.comp_apply, C.tail_incoming] using h
  · intro j
    rw [C.tail_incoming]
    exact congrArg M.tail (M.rev_invol (C.forward (C.next.symm j)))

/-- If a chordless cycle has an empty side, one orientation is a facial walk. -/
theorem facial_of_empty_chordless (S : M.Sphere) (i : I) (hCh : C.Chordless)
    (h : (C.leftDisc S i).order = 0 ∨ (C.rightDisc S i).order = 0) :
    FaceTrace (M := M) C.forward C.next ∨ FaceTrace (M := M) C.incoming C.next.symm :=
  h.elim (fun hl => .inr (C.left_facial_of_empty_chordless S i hCh hl))
    (fun hr => .inl (C.right_facial_of_empty_chordless S i hCh hr))

end Cycle

namespace Disc

/-- A short chordless cycle of the whole map is facial if it contains
an interior vertex of a disc satisfying induction on its proper cuts. -/
theorem ShortCutInduction.facial_of_short_interior (P : M.Disc) (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) {J : Type} [Fintype J] (C : M.Cycle J) (i : J)
    (short : Fintype.card J ≤ 4) (inside : M.tail (C.forward i) ∉ P.rim) (chordless : C.Chordless) :
    Cycle.FaceTrace (M := M) C.forward C.next ∨ Cycle.FaceTrace (M := M) C.incoming C.next.symm :=
  C.facial_of_empty_chordless P.sphere i chordless
    (ShortCutInduction.emptySideThrough P ind len _ inside C i short rfl)

end Disc

end FiveMinus.PlaneMap.RotationSystem
