module

public import FiveMinus.ChargesFlat
public import FiveMinus.ChargesSingle

@[expose] public section

/-! Read the unmarked six-cycles directly from the embedded map. The only
local face inputs are that triangles and chordless quadrilaterals through
interior vertices are facial. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.MapNeighbors

open FiveMinus.PlaneMap
open Equiv Finset
open scoped Classical

variable {D V O F : Type*} [Fintype D] [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F} {M : RotationSystem D} {J : Identification C M}

/-- The faciality consequences of small-separator exclusion, stated via
the actual darts of the face. -/
structure ShortFaces (J : Identification C M) where
  triangle : ∀ v x y, x ∈ C.neighbors v → y ∈ C.neighbors v → y ∈ C.neighbors x →
    ∃ d : D, J.vertex (M.tail d) = v ∧ M.perimeter (M.face d) = 3 ∧
      ((J.vertex (M.head d) = x ∧ J.vertex (M.head (M.facePerm d)) = y) ∨
       (J.vertex (M.head d) = y ∧ J.vertex (M.head (M.facePerm d)) = x))
  quadrilateral : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    b ∈ C.neighbors a → c ∈ C.neighbors b → d ∈ C.neighbors c → a ∈ C.neighbors d →
    c ∉ C.neighbors a → d ∉ C.neighbors b →
    ∃ e : D, J.vertex (M.tail e) = a ∧ M.perimeter (M.face e) = 4

namespace FaceLayout

variable (A : FaceLayout C M J) (G : InteriorGraph C)
variable (corners : ∀ f, C.corners f = Finset.univ.image (A.boundary f))

include corners in
theorem gap_marked (d : D) (h : A.address d ≠ .triangle) : J.vertex (M.tail d) ∈ C.marked := by
  have hr := A.recover_address d h
  cases he : A.address d with
  | triangle => exact (h he).elim
  | outer o =>
    rw [he] at hr
    have hv := (congrArg (fun d => J.vertex (M.tail d)) (Option.some.inj hr)).symm
    have ho : J.vertex (M.tail d) ∈ C.outer := Finset.mem_image.mpr
      ⟨o, Finset.mem_univ _, (A.visitEq o).trans hv.symm⟩
    simp [DiscCounts.marked, ho]
  | bounded f j =>
    rw [he] at hr
    have hv := congrArg (fun d => J.vertex (M.tail d)) (Option.some.inj hr)
    have hf : J.vertex (M.tail d) ∈ C.nontriangular := Finset.mem_biUnion.mpr
      ⟨f, Finset.mem_univ _, by
        rw [corners f]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hv⟩⟩
    simp [DiscCounts.marked, hf]

include A corners in
theorem unmarked_dart_triangle (d : D) (h : J.vertex (M.tail d) ∉ C.marked) :
    M.perimeter (M.face d) = 3 := by
  apply A.triangle_of_address
  by_contra hg
  exact h (A.gap_marked corners d hg)

include A corners in
theorem no_unmarked_quadrilaterals (S : ShortFaces J) : NoUnmarkedQuadrilateral C := by
  intro a b c d hab hac had hbc hbd hcd ab bc cd da ac bd
  obtain ⟨e, he, hp⟩ := S.quadrilateral a b c d hab hac had hbc hbd hcd ab bc cd da ac bd
  by_contra ha
  have htriangle := A.unmarked_dart_triangle corners e (by simpa only [he] using ha)
  omega

include G in
theorem flatNeighborCount (minimum : ∀ v, 5 ≤ C.degree v) {v : V} (hv : v ∉ C.marked) :
    (C.neighbors v).card = 6 := by
  obtain ⟨hd, hc⟩ := flat_counts minimum hv
  have := G.degreeEq v
  omega

def flatDarts (minimum : ∀ v, 5 ≤ C.degree v) (v : V) (hv : v ∉ C.marked) :
    Fin 6 ≃ {d // J.vertex (M.tail d) = v} :=
  (finCongr ((card_vertexDarts (J := J) v).trans (flatNeighborCount G minimum hv)).symm).trans
    (cycleNumber (J.dartRotation v) (J.dartRotation_cyclic v))

theorem flatDarts_next (minimum : ∀ v, 5 ≤ C.degree v) (v : V) (hv : v ∉ C.marked) (i : Fin 6) :
    (flatDarts (J := J) G minimum v hv (i + 1)).val =
      M.rot (flatDarts (J := J) G minimum v hv i).val := by
  let n := Fintype.card {d : D // J.vertex (M.tail d) = v}
  have hn : n = 6 := (card_vertexDarts (J := J) v).trans (flatNeighborCount G minimum hv)
  have he : finCongr hn.symm (i + 1) = advance (finCongr hn.symm i) := by
    apply Fin.ext
    simp [advance, Fin.val_add, hn]
  simp only [flatDarts, Equiv.trans_apply, he]
  exact congrArg Subtype.val (cycleNumber_next _ _ _).symm

omit [Fintype V] [Fintype O] [Fintype F] in
/-- For consecutive outgoing darts `a,b`, the other edge of a triangular
face is `facePerm b`. -/
theorem triangle_side_edge {a b : D} (hab : M.rot a = b)
    (ht : M.perimeter (M.face b) = 3) :
    J.vertex (M.head a) ∈ C.neighbors (J.vertex (M.head b)) := by
  have hba : M.facePerm (M.rev a) = b := by
    change M.rot (M.rev (M.rev a)) = _
    rwa [M.rev_invol]
  have h := M.facePerm.injective ((FaceCycles.triangle_return M b ht).trans hba.symm)
  have hj := J.adjacentOfDart (M.facePerm b)
  rw [M.tail_facePerm, ← M.tail_facePerm (M.facePerm b), h] at hj
  exact hj

omit [Fintype V] [Fintype O] [Fintype F] in
/-- Conversely, at the first vertex of a triangular face, its two spokes
are consecutive in the vertex rotation. -/
theorem triangle_spoke_darts {d : D} (ht : M.perimeter (M.face d) = 3) :
    let e := M.rev (M.facePerm (M.facePerm d))
    M.rot e = d ∧ M.tail e = M.tail d ∧ M.head e = M.head (M.facePerm d) := by
  let e := M.rev (M.facePerm (M.facePerm d))
  have hrot : M.rot e = d := FaceCycles.triangle_return M d ht
  have htail : M.tail e = M.tail d := (M.tail_rot e).symm.trans (congrArg M.tail hrot)
  have hhead : M.head e = M.head (M.facePerm d) := by
    rw [show M.head e = M.tail (M.facePerm (M.facePerm d)) from congrArg M.tail (M.rev_invol _)]
    exact M.tail_facePerm _
  exact ⟨hrot, htail, hhead⟩

/-- An unmarked vertex has an induced six-cycle as its link. Consecutive
neighbours lie on a triangle and any other chord would form a triangle
that is absent from the cyclic face traces. -/
def flatLink (S : ShortFaces J) (minimum : ∀ v, 5 ≤ C.degree v) (v : V) (hv : v ∉ C.marked) :
    SixLink C v := by
  let darts := flatDarts (J := J) G minimum v hv
  let L := darts.trans (J.atVertex v)
  refine ⟨L, ?_⟩
  have hhead (i : Fin 6) : (L i).val = J.vertex (M.head (darts i).val) := J.headEq v (darts i)
  have hstep (i : Fin 6) : (darts (i + 1)).val = M.rot (darts i).val := flatDarts_next G minimum v hv i
  have hconsecutive (i : Fin 6) : (L (i + 1)).val ∈ C.neighbors (L i).val := by
    rw [hhead, hhead]
    have htri := A.unmarked_dart_triangle corners (darts (i + 1)).val (by
      simpa only [(darts (i + 1)).property] using hv)
    exact G.symmetric _ _ (triangle_side_edge (J := J) (hstep i).symm htri)
  have hfromFace (i j : Fin 6) (d : D) (hd : J.vertex (M.tail d) = v)
      (ht : M.perimeter (M.face d) = 3) (hi : J.vertex (M.head d) = (L i).val)
      (hj : J.vertex (M.head (M.facePerm d)) = (L j).val) :
      i = j + 1 := by
    let e := M.rev (M.facePerm (M.facePerm d))
    obtain ⟨hrot, htail, hhead'⟩ := triangle_spoke_darts ht
    have hde : (darts i).val = d := by
      have h : J.atVertex v (darts i) = J.atVertex v ⟨d, hd⟩ := by
        apply Subtype.ext
        rw [J.headEq v ⟨d, hd⟩]
        exact hi.symm
      exact congrArg Subtype.val ((J.atVertex v).injective h)
    have he : J.vertex (M.tail e) = v := (congrArg J.vertex htail).trans hd
    have hje : (darts j).val = e := by
      have h : J.atVertex v (darts j) = J.atVertex v ⟨e, he⟩ := by
        apply Subtype.ext
        rw [J.headEq v ⟨e, he⟩]
        exact hj.symm.trans (congrArg J.vertex hhead').symm
      exact congrArg Subtype.val ((J.atVertex v).injective h)
    apply darts.injective
    apply Subtype.ext
    rw [hde, hstep, hje, hrot]
  intro i j
  constructor
  · intro hij
    obtain ⟨d, hd, ht, hh | hh⟩ := S.triangle v (L i).val (L j).val (L i).property (L j).property hij
    · right
      have h := hfromFace i j d hd ht hh.1 hh.2
      rw [h]
      fin_cases j <;> decide
    · left
      exact hfromFace j i d hd ht hh.1 hh.2
  · rintro (rfl | rfl)
    · exact hconsecutive i
    · have h : i + 5 + 1 = i := by fin_cases i <;> decide
      have hj := hconsecutive (i + 5)
      rw [h] at hj
      exact G.symmetric _ _ hj

include A G corners in
theorem radius_of_flat_exclusion (S : ShortFaces J) (minimum : ∀ v, 5 ≤ C.degree v)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False) :
    (Finset.univ : Finset V) ⊆
      (C.marked ∪ (C.marked.biUnion C.neighbors \ C.marked)) ∪
        (C.marked.biUnion C.neighbors \ C.marked).biUnion C.neighbors :=
  radius_of_no_doubleWheel G minimum (A.flatLink G corners S minimum)
    (A.no_unmarked_quadrilaterals corners S) exclude


include A G corners in
theorem area_of_flat_exclusion (S : ShortFaces J) (minimum : ∀ v, 5 ≤ C.degree v)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False)
    (exposedOuter : C.exposed ⊆ C.outer) :
    (Fintype.card V : ℝ) ≤ 9 * C.marked.card + 4/3 * (C.X - C.deepFives.card) :=
  C.area_of_flat_layers G minimum (A.flatLink G corners S minimum)
    (A.no_unmarked_quadrilaterals corners S) exclude exposedOuter

end FaceLayout

end FiveMinus.Discharge.MapNeighbors
