module

public import FiveMinus.PlaneMapCut
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Connected components and discs obtained from the cut of a finite sphere. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti MulAction
open scoped Classical BigOperators

universe u v

variable {D : Type u} (M : RotationSystem D)

abbrev ComponentDarts (c : M.Component) := {d : D // M.component d = c}

/-- Restrict the rotations and reversals to one connected component. -/
def restrict (c : M.Component) : RotationSystem (M.ComponentDarts c) where
  rot := M.rot.subtypePerm (fun d => by rw [M.component_eq_rot])
  rev := M.rev.subtypePerm (fun d => by rw [M.component_eq_rev])
  rev_invol := fun d => Subtype.ext (M.rev_invol d.val)
  rev_ne := fun d he => M.rev_ne d.val (congrArg Subtype.val he)

theorem restrict_facePerm (c : M.Component) :
    (M.restrict c).facePerm = M.facePerm.subtypePerm (by simp) := by
  ext d
  rfl

theorem restrict_connected (c : M.Component) : (M.restrict c).Connected := by
  intro a b
  let f (d : D) : Option (M.restrict c).Component :=
    if h : M.component d = c then some ((M.restrict c).component ⟨d, h⟩) else none
  have hrot (d : D) : f (M.rot d) = f d := by
    unfold f
    split
    · rename_i h
      have hd : M.component d = c := (M.component_eq_rot d).symm.trans h
      rw [dite_eq_left hd]
      exact congrArg some ((M.restrict c).component_eq_rot ⟨d, hd⟩)
    · rename_i h
      rw [dite_eq_right (fun hd => h ((M.component_eq_rot d).trans hd))]
  have hrev (d : D) : f (M.rev d) = f d := by
    unfold f
    split
    · rename_i h
      have hd : M.component d = c := (M.component_eq_rev d).symm.trans h
      rw [dite_eq_left hd]
      exact congrArg some ((M.restrict c).component_eq_rev ⟨d, hd⟩)
    · rename_i h
      rw [dite_eq_right (fun hd => h ((M.component_eq_rev d).trans hd))]
  have h := M.eq_of_sameComponent hrot hrev (a.property.trans b.property.symm)
  exact Option.some.inj (by simpa only [f, dite_eq_left a.property, dite_eq_left b.property] using h)

section Finite

variable [Fintype D]

private theorem orbitCount_eq_sum_component (p : Perm D)
    (hf : ∀ d, M.component (p d) = M.component d) :
    orbitCount p = ∑ c, orbitCount (p.subtypePerm (fun d => by rw [hf d]) :
      Perm (M.ComponentDarts c)) := orbitCount_eq_sum_fibers p M.component hf

theorem vertexCount_eq_sum : M.vertexCount = ∑ c, (M.restrict c).vertexCount :=
  M.orbitCount_eq_sum_component M.rot M.component_eq_rot

theorem edgeCount_eq_sum : M.edgeCount = ∑ c, (M.restrict c).edgeCount :=
  M.orbitCount_eq_sum_component M.rev M.component_eq_rev

theorem faceCount_eq_sum : M.faceCount = ∑ c, (M.restrict c).faceCount := by
  simp only [faceCount, M.restrict_facePerm]
  exact M.orbitCount_eq_sum_component M.facePerm M.component_eq_facePerm

theorem euler_eq_sum : M.Euler = ∑ c, (M.restrict c).Euler := by
  simp only [Euler, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [M.vertexCount_eq_sum, M.edgeCount_eq_sum, M.faceCount_eq_sum]
  simp only [Nat.cast_sum]

theorem restrict_sphere (hM : M.Euler = 2 * Fintype.card M.Component) (c : M.Component) :
    (M.restrict c).Sphere := by
  refine ⟨M.restrict_connected c, ?_⟩
  have hle (j : M.Component) : (M.restrict j).Euler ≤ 2 :=
    (M.restrict j).euler_le_two (M.restrict_connected j)
  have hs : (∑ j : M.Component, ((2 : ℤ) - (M.restrict j).Euler)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← M.euler_eq_sum, hM, mul_comm]
    exact sub_self _
  have hc : (2 : ℤ) - (M.restrict c).Euler ≤ 0 :=
    hs ▸ Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hle j)) (Finset.mem_univ c)
  linarith [hle c]

end Finite

/-- Forgetting the component restriction preserves and reflects vertex equality. -/
theorem restrict_tail_eq_iff (c : M.Component) {a b : M.ComponentDarts c} :
    (M.restrict c).tail a = (M.restrict c).tail b ↔ M.tail a.val = M.tail b.val := by
  rw [tail_eq_iff, tail_eq_iff]
  change (M.rot.subtypePerm (fun x => by rw [M.component_eq_rot])).SameCycle a b ↔ _
  exact sameCycle_subtypePerm

/-- Forgetting the component restriction preserves and reflects the face relation. -/
theorem restrict_face_eq_iff (c : M.Component) {a b : M.ComponentDarts c} :
    (M.restrict c).face a = (M.restrict c).face b ↔ M.face a.val = M.face b.val := by
  rw [face_eq_iff, face_eq_iff, M.restrict_facePerm]
  exact sameCycle_subtypePerm

theorem restrict_simpleFace (c : M.Component) (d : M.ComponentDarts c)
    (h : M.SimpleFace (M.face d.val)) : (M.restrict c).SimpleFace ((M.restrict c).face d) := by
  intro a b ha hb ht
  apply Subtype.ext
  exact h ((M.restrict_face_eq_iff c).mp ha) ((M.restrict_face_eq_iff c).mp hb)
    ((M.restrict_tail_eq_iff c).mp ht)

/-- The restriction to a component does not change the perimeter of a face in it. -/
theorem restrict_perimeter [Fintype D] (c : M.Component) (d : M.ComponentDarts c) :
    (M.restrict c).perimeter ((M.restrict c).face d) = M.perimeter (M.face d.val) := by
  apply Fintype.card_congr
  refine
    { toFun := fun a => ⟨a.val.val, (M.restrict_face_eq_iff c).mp a.property⟩
      invFun := fun a => ⟨⟨a.val, ?_⟩, (M.restrict_face_eq_iff c).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (M.same_component_of_sameFace (M.face_eq_iff.mp a.property)).trans d.property

namespace Disc

variable {M} [Fintype D] (P : M.Disc)

def rimLength : ℕ := M.perimeter P.outside
def innerFaces : Finset M.Face := Finset.univ.erase P.outside
def area : ℕ := P.innerFaces.card
def rim : Finset M.Vertex :=
  Finset.univ.image (fun d : {d : D // M.face d = P.outside} => M.tail d.val)
def order : ℕ := (Finset.univ \ P.rim).card

def Triangulated : Prop := ∀ f ∈ P.innerFaces, M.perimeter f = 3

theorem area_add_one : P.area + 1 = M.faceCount := by
  rw [area, innerFaces, Finset.card_erase_add_one (Finset.mem_univ _), M.faceCount_eq,
    Finset.card_univ]

theorem rim_card : P.rim.card = P.rimLength := by
  rw [rim, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · exact fun a b h => Subtype.ext (P.simple a.property b.property h)

theorem order_add_rimLength : P.order + P.rimLength = M.vertexCount := by
  rw [order, ← P.rim_card, Finset.card_sdiff_of_subset (Finset.subset_univ _), M.vertexCount_eq]
  simpa using (Nat.sub_add_cancel (Finset.card_le_card (Finset.subset_univ P.rim)))

theorem euler : P.order + P.rimLength + P.area = M.edgeCount + 1 := by
  have hs := P.sphere.2
  have ha := P.area_add_one
  have hv := P.order_add_rimLength
  unfold Euler at hs
  omega

theorem perimeter_sum : (∑ f ∈ P.innerFaces, M.perimeter f) + P.rimLength =
    2 * M.edgeCount := by
  unfold innerFaces rimLength
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), M.sum_perimeter]

theorem triangulated_area (hP : P.Triangulated) : P.area + 2 = 2 * P.order + P.rimLength := by
  have hp := P.perimeter_sum
  have he := P.euler
  have ht : (∑ f ∈ P.innerFaces, M.perimeter f) = 3 * P.area := by
    rw [Finset.sum_congr rfl hP, Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [ht] at hp
  omega

def deficiency : ℤ := (M.edgeCount : ℤ) - P.rimLength - 3 * P.order

theorem deficiency_eq : P.deficiency =
    (P.rimLength : ℤ) - 3 - ∑ f ∈ P.innerFaces, ((M.perimeter f : ℤ) - 3) := by
  have he : (P.order : ℤ) + P.rimLength + P.area = (M.edgeCount : ℤ) + 1 := by
    exact_mod_cast P.euler
  have hp : (∑ f ∈ P.innerFaces, (M.perimeter f : ℤ)) + P.rimLength =
      2 * (M.edgeCount : ℤ) := by
    exact_mod_cast P.perimeter_sum
  simp only [deficiency, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change (M.edgeCount : ℤ) - P.rimLength - 3 * P.order =
    (P.rimLength : ℤ) - 3 - ((∑ f ∈ P.innerFaces, (M.perimeter f : ℤ)) - P.area * 3)
  linarith

end Disc

namespace Cycle

variable {I : Type v} [Fintype I] {M} [Fintype D] (C : M.Cycle I)

def leftSide (i : I) := C.cut.restrict (C.cut.component (C.leftRim i))
def rightSide (i : I) := C.cut.restrict (C.cut.component (C.rightRim i))

def leftOutside (i : I) : (C.leftSide i).Face := (C.leftSide i).face ⟨C.leftRim i, rfl⟩
def rightOutside (i : I) : (C.rightSide i).Face := (C.rightSide i).face ⟨C.rightRim i, rfl⟩

theorem leftSide_perimeter (i : I) : (C.leftSide i).perimeter (C.leftOutside i) = Fintype.card I :=
  (C.cut.restrict_perimeter _ _).trans (C.leftRim_perimeter i)

theorem rightSide_perimeter (i : I) : (C.rightSide i).perimeter (C.rightOutside i) = Fintype.card I :=
  (C.cut.restrict_perimeter _ _).trans (C.rightRim_perimeter i)

theorem cut_euler_eq_twice (hM : M.Sphere) (i : I) :
    C.cut.Euler = 2 * Fintype.card C.cut.Component := by
  rw [C.cut_euler, hM.2, C.cut_componentCount hM i]
  norm_num

/-- The component on the left of the cut is a disc with the cycle as its rim. -/
def leftDisc (hM : M.Sphere) (i : I) : (C.leftSide i).Disc where
  sphere := C.cut.restrict_sphere (C.cut_euler_eq_twice hM i) _
  outside := C.leftOutside i
  simple := C.cut.restrict_simpleFace _ _ (C.leftRim_simple i)
  length := (C.leftSide_perimeter i).symm ▸ C.length

/-- The component on the right of the cut is a disc with the cycle as its rim. -/
def rightDisc (hM : M.Sphere) (i : I) : (C.rightSide i).Disc where
  sphere := C.cut.restrict_sphere (C.cut_euler_eq_twice hM i) _
  outside := C.rightOutside i
  simple := C.cut.restrict_simpleFace _ _ (C.rightRim_simple i)
  length := (C.rightSide_perimeter i).symm ▸ C.length

theorem sum_component_values (hM : M.Sphere) (i : I) (f : C.cut.Component → ℕ) :
    (∑ c, f c) = f (C.cut.component (C.leftRim i)) + f (C.cut.component (C.rightRim i)) := by
  let l := C.cut.component (C.leftRim i)
  let r := C.cut.component (C.rightRim i)
  have ne : l ≠ r := C.cut_separates hM i i
  have hu : Finset.univ = ({l, r} : Finset C.cut.Component) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact C.cut_components hM.1 i c
  rw [hu, Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne)]
  rw [Finset.sum_singleton]

theorem cut_area (hM : M.Sphere) (i : I) :
    (C.leftDisc hM i).area + (C.rightDisc hM i).area = M.faceCount := by
  have hf := C.cut.faceCount_eq_sum
  rw [C.sum_component_values hM i, C.cut_faceCount] at hf
  have hl := (C.leftDisc hM i).area_add_one
  have hr := (C.rightDisc hM i).area_add_one
  change M.faceCount + 2 = (C.leftSide i).faceCount + (C.rightSide i).faceCount at hf
  omega

theorem cut_order (hM : M.Sphere) (i : I) :
    (C.leftDisc hM i).order + (C.rightDisc hM i).order + Fintype.card I = M.vertexCount := by
  have hv := C.cut.vertexCount_eq_sum
  rw [C.sum_component_values hM i, C.cut_vertexCount] at hv
  change M.vertexCount + Fintype.card I = (C.leftSide i).vertexCount + (C.rightSide i).vertexCount
    at hv
  have hl := (C.leftDisc hM i).order_add_rimLength
  have hr := (C.rightDisc hM i).order_add_rimLength
  change (C.leftDisc hM i).order + (C.leftSide i).perimeter (C.leftOutside i) = _ at hl
  change (C.rightDisc hM i).order + (C.rightSide i).perimeter (C.rightOutside i) = _ at hr
  rw [C.leftSide_perimeter] at hl
  rw [C.rightSide_perimeter] at hr
  omega

theorem cut_edgeCount_of_sides (hM : M.Sphere) (i : I) :
    (C.leftSide i).edgeCount + (C.rightSide i).edgeCount = M.edgeCount + Fintype.card I := by
  have he := C.cut.edgeCount_eq_sum
  rw [C.sum_component_values hM i, C.cut_edgeCount] at he
  exact he.symm

/-- The component containing an original face after the cut. -/
def faceComponent : M.Face → C.cut.Component :=
  Quotient.lift (fun d : D => C.cut.component (.inl d)) (fun _ _ h =>
    C.cut.same_component_of_sameFace
      (C.cut.face_eq_iff.mp (C.original_sameFace_iff.mpr (M.face_eq_iff.mpr h))))

omit [Fintype D] in
theorem faceComponent_face (d : D) :
    C.faceComponent (M.face d) = C.cut.component (.inl d) := rfl

/-- The original faces in a component retain their face boundaries. -/
def originalFaceEmbedding (c : C.cut.Component) :
    {f : M.Face // C.faceComponent f = c} ↪ (C.cut.restrict c).Face where
  toFun f :=
    let d := (M.face_surjective f.val).choose
    have hd : C.cut.component (.inl d) = c :=
      ((congrArg C.faceComponent (M.face_surjective f.val).choose_spec).trans f.property)
    (C.cut.restrict c).face ⟨.inl d, hd⟩
  inj' := by
    intro f g h
    apply Subtype.ext
    have e := C.original_sameFace_iff.mp ((C.cut.restrict_face_eq_iff c).mp h)
    exact (M.face_surjective f.val).choose_spec.symm.trans
      (e.trans (M.face_surjective g.val).choose_spec)

omit [Fintype D] in
theorem originalFaceEmbedding_face (c : C.cut.Component) (d : D)
    (h : C.cut.component (.inl d) = c) :
    C.originalFaceEmbedding c ⟨M.face d, h⟩ = (C.cut.restrict c).face ⟨.inl d, h⟩ := by
  apply (C.cut.restrict_face_eq_iff c).mpr
  exact C.original_sameFace_iff.mpr (M.face_surjective (M.face d)).choose_spec

theorem originalFaceEmbedding_perimeter (c : C.cut.Component)
    (f : {f : M.Face // C.faceComponent f = c}) :
    (C.cut.restrict c).perimeter (C.originalFaceEmbedding c f) = M.perimeter f.val := by
  let d := (M.face_surjective f.val).choose
  have hd : M.face d = f.val := (M.face_surjective f.val).choose_spec
  have hc : C.cut.component (.inl d) = c := (congrArg C.faceComponent hd).trans f.property
  change (C.cut.restrict c).perimeter ((C.cut.restrict c).face ⟨.inl d, hc⟩) = _
  rw [C.cut.restrict_perimeter, Subtype.coe_mk, C.original_perimeter, hd]

omit [Fintype D] in
theorem originalFaceEmbedding_not_rim (c : C.cut.Component)
    (f : {f : M.Face // C.faceComponent f = c}) {r : C.cut.ComponentDarts c}
    (hr : Sum.isRight r.val = true) :
    C.originalFaceEmbedding c f ≠ (C.cut.restrict c).face r := by
  intro h
  have h' := C.cut.face_eq_iff.mp ((C.cut.restrict_face_eq_iff c).mp h)
  rw [facePerm_cut, cutFace] at h'
  obtain ⟨r | r, _⟩ := r
  · cases hr
  · exact (not_sameCycle_sumCongr_inl_inr _ _ _ _ h').elim

/-- Inner faces of the left disc are precisely the original faces on that side. -/
def leftInnerFaces (hM : M.Sphere) (i : I) :
    {f : M.Face // C.faceComponent f = C.cut.component (C.leftRim i)} ≃
      {f : (C.leftSide i).Face // f ∈ (C.leftDisc hM i).innerFaces} := by
  let c := C.cut.component (C.leftRim i)
  let toInner (f : {f : M.Face // C.faceComponent f = c}) :
      {f : (C.leftSide i).Face // f ∈ (C.leftDisc hM i).innerFaces} :=
    ⟨C.originalFaceEmbedding c f, Finset.mem_erase.mpr
      ⟨C.originalFaceEmbedding_not_rim c f (r := ⟨C.leftRim i, rfl⟩) rfl, Finset.mem_univ _⟩⟩
  refine Equiv.ofBijective toInner ⟨?_, ?_⟩
  · intro x y h
    exact (C.originalFaceEmbedding c).injective (congrArg Subtype.val h)
  · rintro ⟨f, hf⟩
    obtain ⟨⟨d | (j | j), hd⟩, rfl⟩ := (C.leftSide i).face_surjective f
    · exact ⟨⟨M.face d, hd⟩, Subtype.ext (C.originalFaceEmbedding_face c d hd)⟩
    · apply ((Finset.mem_erase.mp hf).1 _).elim
      exact (C.cut.restrict_face_eq_iff _).mpr
        (C.cut.face_eq_iff.mpr (C.leftRim_sameFace j i))
    · exact (C.cut_separates hM i j hd.symm).elim

/-- Inner faces of the right disc are precisely the original faces on that side. -/
def rightInnerFaces (hM : M.Sphere) (i : I) :
    {f : M.Face // C.faceComponent f = C.cut.component (C.rightRim i)} ≃
      {f : (C.rightSide i).Face // f ∈ (C.rightDisc hM i).innerFaces} := by
  let c := C.cut.component (C.rightRim i)
  let toInner (f : {f : M.Face // C.faceComponent f = c}) :
      {f : (C.rightSide i).Face // f ∈ (C.rightDisc hM i).innerFaces} :=
    ⟨C.originalFaceEmbedding c f, Finset.mem_erase.mpr
      ⟨C.originalFaceEmbedding_not_rim c f (r := ⟨C.rightRim i, rfl⟩) rfl, Finset.mem_univ _⟩⟩
  refine Equiv.ofBijective toInner ⟨?_, ?_⟩
  · intro x y h
    exact (C.originalFaceEmbedding c).injective (congrArg Subtype.val h)
  · rintro ⟨f, hf⟩
    obtain ⟨⟨d | (j | j), hd⟩, rfl⟩ := (C.rightSide i).face_surjective f
    · exact ⟨⟨M.face d, hd⟩, Subtype.ext (C.originalFaceEmbedding_face c d hd)⟩
    · exact (C.cut_separates hM j i hd).elim
    · apply ((Finset.mem_erase.mp hf).1 _).elim
      exact (C.cut.restrict_face_eq_iff _).mpr
        (C.cut.face_eq_iff.mpr (C.rightRim_sameFace j i))

theorem left_area_eq_faceCount (hM : M.Sphere) (i : I) :
    (C.leftDisc hM i).area =
      (Finset.univ.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i))).card := by
  rw [Disc.area, ← Fintype.card_coe, ← Fintype.card_subtype]
  exact (Fintype.card_congr (C.leftInnerFaces hM i)).symm

theorem right_area_eq_faceCount (hM : M.Sphere) (i : I) :
    (C.rightDisc hM i).area =
      (Finset.univ.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim i))).card := by
  rw [Disc.area, ← Fintype.card_coe, ← Fintype.card_subtype]
  exact (Fintype.card_congr (C.rightInnerFaces hM i)).symm

theorem leftDisc_triangulated_of (hM : M.Sphere) (i : I)
    (htri : ∀ f, C.faceComponent f = C.cut.component (C.leftRim i) → M.perimeter f = 3) :
    (C.leftDisc hM i).Triangulated := by
  intro f hf
  obtain ⟨d, rfl⟩ := (C.leftSide i).face_surjective f
  have hne : (C.leftSide i).face d ≠ C.leftOutside i :=
    (Finset.mem_erase.mp hf).1
  rw [show (C.leftSide i).perimeter ((C.leftSide i).face d) = C.cut.perimeter (C.cut.face d.val)
    from C.cut.restrict_perimeter _ d]
  obtain ⟨d | (j | j), hd⟩ := d
  · simpa only [C.original_perimeter] using htri (M.face d) hd
  · apply (hne _).elim
    exact (C.cut.restrict_face_eq_iff _).mpr
      (C.cut.face_eq_iff.mpr (C.leftRim_sameFace j i))
  · exact (C.cut_separates hM i j hd.symm).elim

theorem rightDisc_triangulated_of (hM : M.Sphere) (i : I)
    (htri : ∀ f, C.faceComponent f = C.cut.component (C.rightRim i) → M.perimeter f = 3) :
    (C.rightDisc hM i).Triangulated := by
  intro f hf
  obtain ⟨d, rfl⟩ := (C.rightSide i).face_surjective f
  have hne : (C.rightSide i).face d ≠ C.rightOutside i :=
    (Finset.mem_erase.mp hf).1
  rw [show (C.rightSide i).perimeter ((C.rightSide i).face d) = C.cut.perimeter (C.cut.face d.val)
    from C.cut.restrict_perimeter _ d]
  obtain ⟨d | (j | j), hd⟩ := d
  · simpa only [C.original_perimeter] using htri (M.face d) hd
  · exact (C.cut_separates hM j i hd).elim
  · apply (hne _).elim
    exact (C.cut.restrict_face_eq_iff _).mpr
      (C.cut.face_eq_iff.mpr (C.rightRim_sameFace j i))

theorem leftDisc_triangulated (hM : M.Sphere) (i : I)
    (htri : ∀ f, M.perimeter f = 3) : (C.leftDisc hM i).Triangulated :=
  C.leftDisc_triangulated_of hM i (fun f _ => htri f)

theorem rightDisc_triangulated (hM : M.Sphere) (i : I)
    (htri : ∀ f, M.perimeter f = 3) : (C.rightDisc hM i).Triangulated :=
  C.rightDisc_triangulated_of hM i (fun f _ => htri f)

theorem leftDisc_triangulated_of_disc (P : M.Disc) (hP : P.Triangulated) (i : I)
    (hout : C.faceComponent P.outside = C.cut.component (C.rightRim i)) :
    (C.leftDisc P.sphere i).Triangulated := by
  apply C.leftDisc_triangulated_of
  intro f hf
  apply hP f (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
  intro h
  rw [h, hout] at hf
  exact C.cut_separates P.sphere i i hf.symm

theorem rightDisc_triangulated_of_disc (P : M.Disc) (hP : P.Triangulated) (i : I)
    (hout : C.faceComponent P.outside = C.cut.component (C.leftRim i)) :
    (C.rightDisc P.sphere i).Triangulated := by
  apply C.rightDisc_triangulated_of
  intro f hf
  apply hP f (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
  intro h
  rw [h, hout] at hf
  exact C.cut_separates P.sphere i i hf

end Cycle

end FiveMinus.PlaneMap.RotationSystem
