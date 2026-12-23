module

public import FiveMinus.ChargesRotation

@[expose] public section

/-! Face darts supply gap addresses, and triangular face cycles supply both
of the link incidences at the other ends of a complete spoke. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.MapNeighbors

open Equiv Equiv.Perm Finset
open FiveMinus.PlaneMap
open scoped Classical

variable {D V O F : Type*} [Fintype D] [Fintype V]
variable {C : DiscCounts V O F} {M : RotationSystem D}

namespace Identification

variable (J : Identification C M)

omit [Fintype D] [Fintype V] in
theorem adjacentOfDart (d : D) :
    J.vertex (M.head d) ∈ C.neighbors (J.vertex (M.tail d)) := by
  rw [← J.headEq _ ⟨d, rfl⟩]
  exact (J.atVertex _ ⟨d, rfl⟩).property

theorem deepCard (G : InteriorGraph C) {w : V} (hw : w ∈ C.deepFives) :
    (C.neighbors w).card = 5 := by
  obtain ⟨hdeg, hc⟩ := mem_deepFives_iff.mp hw
  have := G.degreeEq w
  omega

def deepNeighbor (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5) :
    InteriorNeighbor C w := J.rotation w (finCongr (deepCard G hw).symm i)

def deepDart (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5) :
    {d // J.vertex (M.tail d) = w} := (J.atVertex w).symm (J.deepNeighbor G w hw i)

omit [Fintype D] in
theorem deepDart_next (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5) :
    M.rot (J.deepDart G w hw i).val = (J.deepDart G w hw (i + 1)).val := by
  have hcast : advance (finCongr (deepCard G hw).symm i) =
      finCongr (deepCard G hw).symm (i + 1) := by
    apply Fin.ext
    simp [advance, Fin.val_add, deepCard G hw]
  have h := J.interiorRotation.next_number w (finCongr (deepCard G hw).symm i)
  rw [hcast] at h
  change J.neighborRotation w (J.deepNeighbor G w hw i) = J.deepNeighbor G w hw (i + 1) at h
  have he := congrArg (fun x => (J.atVertex w).symm x) h
  exact congrArg Subtype.val (by simpa [neighborRotation, dartRotation, deepDart] using he)

def link (G : InteriorGraph C) (w : V) (i : Fin 5) : V :=
  if hw : w ∈ C.deepFives then (J.deepNeighbor G w hw i).val else w

omit [Fintype D] in
theorem link_head (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5) :
    J.link G w i = J.vertex (M.head (J.deepDart G w hw i).val) := by
  unfold link
  rw [dite_eq_left hw]
  simpa [deepDart] using J.headEq w (J.deepDart G w hw i)

omit [Fintype D] [Fintype V] in
theorem rotation_head (v : V) (d : D) (ht : J.vertex (M.tail d) = v) :
    (J.neighborRotation v (J.atVertex v ⟨d, ht⟩)).val = J.vertex (M.head (M.rot d)) := by
  rw [J.neighborRotation_apply]
  exact J.headEq v _

omit [Fintype D] [Fintype V] in
theorem reverse_rotation_head (v : V) (d : D) (ht : J.vertex (M.tail d) = v) :
    ((J.neighborRotation v).symm (J.atVertex v ⟨d, ht⟩)).val =
      J.vertex (M.head (M.rot.symm d)) := by
  rw [J.neighborRotation_symm_apply]
  exact J.headEq v _

end Identification

namespace FaceCycles

variable (M : RotationSystem D)

abbrev Dart (f : M.Face) := {d : D // M.face d = f}

instance (f : M.Face) : Fintype (Dart M f) := inferInstanceAs (Fintype {d : D // M.face d = f})

omit [Fintype D] in
theorem step_mem (f : M.Face) (d : D) : M.face (M.facePerm d) = f ↔ M.face d = f := by simp

def step (f : M.Face) : Equiv.Perm (Dart M f) := M.facePerm.subtypePerm (step_mem M f)

omit [Fintype D] in
theorem cyclic (f : M.Face) : (step M f).IsCycleOn Set.univ := by
  have h : (M.facePerm).IsCycleOn {d | M.face d = f} := by
    refine ⟨M.facePerm.bijOn (fun d => step_mem M f d), ?_⟩
    intro a ha b hb
    exact M.face_eq_iff.mp (ha.trans hb.symm)
  exact h.subtypePerm

def number (f : M.Face) : Fin (M.perimeter f) ≃ Dart M f :=
  cycleNumber (step M f) (cyclic M f)

theorem number_next (f : M.Face) (i : Fin (M.perimeter f)) :
    (number M f (advance i)).val = M.facePerm (number M f i).val :=
  congrArg Subtype.val (cycleNumber_next (step M f) (cyclic M f) i).symm

theorem triangle_return (d : D) (hlen : M.perimeter (M.face d) = 3) :
    M.facePerm (M.facePerm (M.facePerm d)) = d := by
  let f := M.face d
  let x : Dart M f := ⟨d, rfl⟩
  have hc : (step M f).IsCycleOn (Finset.univ : Finset (Dart M f)) := by simpa using cyclic M f
  have h := hc.pow_card_apply (Finset.mem_univ x)
  rw [Finset.card_univ, show Fintype.card (Dart M f) = 3 from hlen] at h
  have hh := congrArg Subtype.val h
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hh
  exact hh

end FaceCycles

/-- The outer walk darts and the bounded nontriangular faces of the interior
map. Remaining face cycles have length three. -/
structure FaceLayout (C : DiscCounts V O F) (M : RotationSystem D) [Fintype D]
    (J : Identification C M) where
  outer : Finset M.Face
  outerDart : O ≃ {d : D // M.face d ∈ outer}
  longFace : F ↪ M.Face
  lengthEq : ∀ f, M.perimeter (longFace f) = C.length f
  longNotOuter : ∀ f, longFace f ∉ outer
  otherTriangle : ∀ f, f ∉ outer → (∀ i, longFace i ≠ f) → M.perimeter f = 3
  simpleFour : ∀ f, C.length f = 4 → M.SimpleFace (longFace f)
  visitEq : ∀ o, C.visit o = J.vertex (M.tail (outerDart o).val)
  nextEq : ∀ o, (outerDart (C.next o)).val = M.facePerm (outerDart o).val

namespace FaceLayout

variable {J : Identification C M} (A : FaceLayout C M J)

def faceNumber (f : F) : Fin (C.length f) ≃ FaceCycles.Dart M (A.longFace f) :=
  (finCongr (A.lengthEq f).symm).trans (FaceCycles.number M (A.longFace f))

omit [Fintype V] in
theorem faceNumber_next (f : F) (i : Fin (C.length f)) :
    (A.faceNumber f (advance i)).val = M.facePerm (A.faceNumber f i).val := by
  unfold faceNumber
  have h : finCongr (A.lengthEq f).symm (advance i) =
      advance (finCongr (A.lengthEq f).symm i) := by
    apply Fin.ext
    simp [advance, A.lengthEq f]
  simp only [Equiv.trans_apply, h]
  exact FaceCycles.number_next _ _ _

def address (d : D) : SectorAddress C :=
  if h : M.face d ∈ A.outer then .outer (A.outerDart.symm ⟨d, h⟩)
  else if h' : ∃ f, A.longFace f = M.face d then
    .bounded (Classical.choose h')
      ((A.faceNumber (Classical.choose h')).symm ⟨d, (Classical.choose_spec h').symm⟩)
  else .triangle

def recover : SectorAddress C → Option D
  | .outer o => some (A.outerDart o).val
  | .bounded f i => some (A.faceNumber f i).val
  | .triangle => none

omit [Fintype V] in
theorem recover_address (d : D) (hg : A.address d ≠ .triangle) :
    A.recover (A.address d) = some d := by
  by_cases hOuter : M.face d ∈ A.outer
  · simp [address, hOuter, recover]
  by_cases hLong : ∃ f, A.longFace f = M.face d
  · rw [address, dite_eq_right hOuter, dite_eq_left hLong]
    let f := Classical.choose hLong
    let faceDart : FaceCycles.Dart M (A.longFace f) := ⟨d, (Classical.choose_spec hLong).symm⟩
    change some (A.faceNumber f ((A.faceNumber f).symm faceDart)).val = some faceDart.val
    rw [Equiv.apply_symm_apply]
  exact (hg (by simp [address, hOuter, hLong])).elim

omit [Fintype V] in
theorem triangle_of_address (d : D) (h : A.address d = .triangle) :
    M.perimeter (M.face d) = 3 := by
  by_cases hOuter : M.face d ∈ A.outer
  · simp [address, hOuter] at h
  by_cases hLong : ∃ f, A.longFace f = M.face d
  · simp [address, hOuter, hLong] at h
  exact A.otherTriangle _ hOuter (fun f hf => hLong ⟨f, hf⟩)

def sector (G : InteriorGraph C) (w : V) (i : Fin 5) : SectorAddress C :=
  if hw : w ∈ C.deepFives then A.address (J.deepDart G w hw (i + 1)).val else .triangle

def boundary (f : F) (i : Fin (C.length f)) : V :=
  J.vertex (M.tail (A.faceNumber f i).val)

theorem sector_eq_address (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5) :
    A.sector G w i = A.address (J.deepDart G w hw (i + 1)).val := by
  simp [sector, hw]

/-- Build gap incidences from the actual outgoing face dart at a sector. -/
def sectors (G : InteriorGraph C) : SectorIncidence C where
  sector := A.sector G
  boundary := A.boundary
  outerVertex := by
    intro w i o h
    by_cases hw : w ∈ C.deepFives
    · rw [A.sector_eq_address G w hw] at h
      have hr := A.recover_address _ (by rw [h]; intro he; cases he)
      rw [h] at hr
      rw [A.visitEq o]
      have he := Option.some.inj hr
      simpa only [he] using (J.deepDart G w hw (i + 1)).property
    · simp [sector, hw] at h
  boundedVertex := by
    intro w i f j h
    by_cases hw : w ∈ C.deepFives
    · rw [A.sector_eq_address G w hw] at h
      have hr := A.recover_address _ (by rw [h]; intro he; cases he)
      rw [h] at hr
      have he := Option.some.inj hr
      simpa only [boundary, he] using (J.deepDart G w hw (i + 1)).property
    · simp [sector, hw] at h
  uniqueGap := by
    intro w w' i i' hw hw' hg h
    rw [A.sector_eq_address G w hw, A.sector_eq_address G w' hw'] at h
    rw [A.sector_eq_address G w hw] at hg
    have ha := A.recover_address _ hg
    have hb := A.recover_address _ (h ▸ hg)
    have he : (J.deepDart G w hw (i + 1)).val = (J.deepDart G w' hw' (i' + 1)).val :=
      Option.some.inj (ha.symm.trans ((congrArg A.recover h).trans hb))
    have hv : w = w' := ((J.deepDart G w hw _).property.symm.trans
      (congrArg (fun d => J.vertex (M.tail d)) he)).trans (J.deepDart G w' hw' _).property
    subst w'
    have hadd : i + 1 = i' + 1 :=
      (finCongr (Identification.deepCard G hw).symm).injective
        ((J.rotation w).injective ((J.atVertex w).symm.injective (Subtype.ext he)))
    exact ⟨rfl, add_right_cancel hadd⟩
  adjacentCorners := by
    intro f j
    unfold boundary
    rw [A.faceNumber_next, M.tail_facePerm]
    exact J.adjacentOfDart (A.faceNumber f j).val
  simpleFour := by
    intro f h i j hij
    apply (A.faceNumber f).injective
    apply Subtype.ext
    apply A.simpleFour f h (A.faceNumber f i).property (A.faceNumber f j).property
    exact J.vertex.injective hij

omit [Fintype D] [Fintype V] in
theorem head_reverse (d : D) : M.head (M.rev d) = M.tail d := congrArg M.tail (M.rev_invol d)

theorem triangular_links (G : InteriorGraph C) (w : V) (hw : w ∈ C.deepFives) (i : Fin 5)
    (h : A.sector G w i = .triangle) :
    let x := J.link G w i
    let y := J.link G w (i + 1)
    ∀ (hx : w ∈ C.neighbors x) (hy : w ∈ C.neighbors y),
      ((J.neighborRotation x).symm ⟨w, hx⟩).val = y ∧
      (J.neighborRotation y ⟨w, hy⟩).val = x := by
  let a := (J.deepDart G w hw i).val
  let b := (J.deepDart G w hw (i + 1)).val
  let q := M.facePerm b
  let x := J.link G w i
  let y := J.link G w (i + 1)
  have hxa : x = J.vertex (M.head a) := J.link_head G w hw i
  have hyb : y = J.vertex (M.head b) := J.link_head G w hw (i + 1)
  have hrot : M.rot a = b := J.deepDart_next G w hw i
  have hab : M.facePerm (M.rev a) = b := by
    change M.rot (M.rev (M.rev a)) = b
    rw [M.rev_invol, hrot]
  have hlen : M.perimeter (M.face b) = 3 :=
    A.triangle_of_address b ((A.sector_eq_address G w hw i).symm.trans h)
  have hqa : M.facePerm q = M.rev a :=
    M.facePerm.injective ((FaceCycles.triangle_return M b hlen).trans hab.symm)
  have hrevq : M.rot.symm (M.rev a) = M.rev q := by
    apply M.rot.injective
    rw [Equiv.apply_symm_apply]
    exact hqa.symm
  have ht_a : J.vertex (M.tail (M.rev a)) = x := hxa.symm
  have ht_b : J.vertex (M.tail (M.rev b)) = y := hyb.symm
  have hwdarta : (J.atVertex x ⟨M.rev a, ht_a⟩).val = w := by
    rw [J.headEq, head_reverse]
    exact (J.deepDart G w hw i).property
  have hwdartb : (J.atVertex y ⟨M.rev b, ht_b⟩).val = w := by
    rw [J.headEq, head_reverse]
    exact (J.deepDart G w hw (i + 1)).property
  change ∀ (hx : w ∈ C.neighbors x) (hy : w ∈ C.neighbors y),
    ((J.neighborRotation x).symm ⟨w, hx⟩).val = y ∧ (J.neighborRotation y ⟨w, hy⟩).val = x
  intro hx hy
  constructor
  · rw [show (⟨w, hx⟩ : InteriorNeighbor C x) = J.atVertex x ⟨M.rev a, ht_a⟩ from
        Subtype.ext hwdarta.symm, J.reverse_rotation_head, hrevq, head_reverse]
    exact (congrArg J.vertex (M.tail_facePerm b)).trans hyb.symm
  · rw [show (⟨w, hy⟩ : InteriorNeighbor C y) = J.atVertex y ⟨M.rev b, ht_b⟩ from
        Subtype.ext hwdartb.symm, J.rotation_head]
    change J.vertex (M.head q) = x
    rw [← M.tail_facePerm, hqa]
    exact ht_a

/-- The cyclic links and their triangular incidences are recovered from a
rotation system with specified outer and bounded face cycles. -/
def links (G : InteriorGraph C) : LinkEmbedding C (A.sectors G) G where
  rotation := J.interiorRotation
  link := J.link G
  injective := by
    intro w hw i j h
    have h' : J.deepNeighbor G w hw i = J.deepNeighbor G w hw j := by
      apply Subtype.ext
      simpa only [Identification.link, dite_eq_left hw] using h
    exact (finCongr (Identification.deepCard G hw).symm).injective ((J.rotation w).injective h')
  adjacent := by
    intro w hw i
    simpa only [Identification.link, dite_eq_left hw] using (J.deepNeighbor G w hw i).property
  triangular := by
    intro w hw i h
    exact A.triangular_links G w hw i h _ _

end FaceLayout

end FiveMinus.Discharge.MapNeighbors
