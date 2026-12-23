module

public import FiveMinus.PlaneMapFillings

@[expose] public section

/-! Counts of the edges and interior vertices of the simultaneous fillings. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open scoped Classical BigOperators
open Equiv Equiv.Perm TauCeti

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (hS : S.Facial) (hM : M.Sphere)

/-- The darts of a filling are its original darts and a reversed copy of its rim. -/
def fillingDarts (f : S.map.Face) :
    ({d : D // hS.faceOwner hM (M.face d) = f} ⊕ S.FaceDarts f) ≃
      (hS.fillingCycle f).cut.ComponentDarts
        ((hS.fillingCycle f).cut.component ((hS.fillingCycle f).rightRim (fillingIndex f))) := by
  let C := hS.fillingCycle f
  let i := fillingIndex f
  let c := C.cut.component (C.rightRim i)
  let toDart : ({d : D // hS.faceOwner hM (M.face d) = f} ⊕ S.FaceDarts f) →
      C.cut.ComponentDarts c
    | .inl d => ⟨.inl d.val, (hS.faceOwner_eq_iff hM f (M.face d.val)).mp d.property⟩
    | .inr j => ⟨C.rightRim j, C.cut.same_component_of_sameFace (C.rightRim_sameFace j i)⟩
  refine Equiv.ofBijective toDart ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))
  · rintro ⟨d | (j | j), hd⟩
    · exact ⟨.inl ⟨d, (hS.faceOwner_eq_iff hM f (M.face d)).mpr hd⟩, rfl⟩
    · exact (C.cut_separates hM j i hd).elim
    · exact ⟨.inr j, rfl⟩

include hM in
theorem filling_edgeCount_sum :
    (∑ f, (hS.fillingMap f).edgeCount) = M.edgeCount + S.map.edgeCount := by
  have each (f : S.map.Face) : Fintype.card {d : D // hS.faceOwner hM (M.face d) = f} +
      S.map.perimeter f = 2 * (hS.fillingMap f).edgeCount := by
    have he := Fintype.card_congr (hS.fillingDarts hM f)
    rw [Fintype.card_sum] at he
    exact he.trans ((hS.fillingMap f).card_darts)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset S.map.Face)) rfl (fun f _ => each f)
  rw [Finset.sum_add_distrib, S.map.sum_perimeter, ← Finset.mul_sum] at h
  have total : (∑ f, Fintype.card {d : D // hS.faceOwner hM (M.face d) = f}) = Fintype.card D := by
    simpa only [Fintype.card_sigma, Function.comp_def] using Fintype.card_congr
      (Equiv.sigmaFiberEquiv ((hS.faceOwner hM) ∘ M.face))
  rw [total, M.card_darts] at h
  omega

/-- An original vertex with no retained dart has all its incident faces in the same filling. -/
theorem faceOwner_eq_at_unused_vertex {a b : D} (ht : M.tail a = M.tail b)
    (hv : M.tail a ∉ Set.range S.vertexEmbedding) :
    hS.faceOwner hM (M.face a) = hS.faceOwner hM (M.face b) := by
  let v := M.tail a
  let rot : Perm {d // M.tail d = v} := M.rot.subtypePerm (by simp)
  let label (x : {d // M.tail d = v}) := hS.faceOwner hM (M.face x.val)
  have fixed (x : {d // M.tail d = v}) : label (rot x) = label x := by
    have hx : x.val ∉ S.darts := fun h => hv ((S.vertexEmbedding_range v).mpr ⟨⟨x.val, h⟩, x.property⟩)
    change hS.faceOwner hM (M.face (M.rot x.val)) = _
    rw [show M.rot x.val = M.facePerm (M.rev x.val) by
      simp only [facePerm, Perm.mul_apply, M.rev_invol _], M.face_facePerm]
    exact (hS.faceOwner_eq_of_reach hM (Relation.EqvGen.rel _ _ (.discarded x.val hx))).symm
  have h : rot.SameCycle ⟨a, rfl⟩ ⟨b, ht.symm⟩ :=
    sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp ht)
  exact h.apply_eq_of_apply_eq fixed

def fillingVertex (f : S.map.Face) : (hS.fillingMap f).Vertex ↪ M.Vertex :=
  let C := hS.fillingCycle f
  C.sideVertexEmbedding hM (C.cut.component (C.rightRim (fillingIndex f)))

theorem fillingVertex_mem_rim (f : S.map.Face) (v : (hS.fillingMap f).Vertex) :
    v ∈ (hS.filling hM f).rim ↔
      hS.fillingVertex hM f v ∈ Set.range (M.tail ∘ (hS.fillingCycle f).forward) := by
  let C := hS.fillingCycle f
  let i := fillingIndex f
  let c := C.cut.component (C.rightRim i)
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have eqFace : C.cut.face a.val.val = C.cut.face (C.rightRim i) :=
      (C.cut.restrict_face_eq_iff c).mp a.property
    obtain ⟨j, hj⟩ := (C.rightRim_face_iff i).mp eqFace
    refine ⟨C.next j, ?_⟩
    change (C.rightSide i).tail a.val = v at ha
    rw [← ha]
    change M.tail (C.forward (C.next j)) = C.originalTail a.val.val
    rw [← hj]
    rfl
  · rintro ⟨j, hj⟩
    let d : C.cut.ComponentDarts c := ⟨C.rightRim (C.next.symm j),
      C.cut.same_component_of_sameFace (C.rightRim_sameFace (C.next.symm j) i)⟩
    have hd : (C.rightSide i).face d = C.rightOutside i :=
      (C.cut.restrict_face_eq_iff c).mpr (C.cut.face_eq_iff.mpr (C.rightRim_sameFace (C.next.symm j) i))
    apply Finset.mem_image.mpr
    refine ⟨⟨d, hd⟩, Finset.mem_univ _, ?_⟩
    apply (hS.fillingVertex hM f).injective
    change M.tail (C.forward (C.next (C.next.symm j))) = hS.fillingVertex hM f v
    change M.tail (C.forward j) = hS.fillingVertex hM f v at hj
    simpa only [Equiv.apply_symm_apply] using hj

theorem fillingInterior_unused (f : S.map.Face) (v : (hS.fillingMap f).Vertex)
    (hv : v ∉ (hS.filling hM f).rim) :
    hS.fillingVertex hM f v ∉ Set.range S.vertexEmbedding := by
  let C := hS.fillingCycle f
  let i := fillingIndex f
  let c := C.cut.component (C.rightRim i)
  intro h
  obtain ⟨a, rfl⟩ := (C.rightSide i).tail_surjective v
  obtain ⟨d, hd⟩ := (S.vertexEmbedding_range _).mp h
  have outside := mt (hS.fillingVertex_mem_rim hM f ((C.rightSide i).tail a)).mpr hv
  have htail := C.cut_sameVertex_offCycle a.val (.inl d.val) hd.symm outside
  have hcomponent : C.cut.component (.inl d.val) = c :=
    (C.cut.same_component_of_sameVertex htail).symm.trans a.property
  have hface := (hS.faceOwner_retained hM d).symm.trans
    ((hS.faceOwner_eq_iff hM f (M.face d.val)).mpr hcomponent)
  exact outside ⟨⟨d, hface⟩, hd⟩

theorem fillingInterior_original_dart (f : S.map.Face) (v : (hS.fillingMap f).Vertex)
    (hv : v ∉ (hS.filling hM f).rim) :
    ∃ d : D, M.tail d = hS.fillingVertex hM f v ∧ hS.faceOwner hM (M.face d) = f := by
  let C := hS.fillingCycle f
  let i := fillingIndex f
  let c := C.cut.component (C.rightRim i)
  obtain ⟨⟨d | (j | j), hd⟩, rfl⟩ := (C.rightSide i).tail_surjective v
  · exact ⟨d, rfl, (hS.faceOwner_eq_iff hM f (M.face d)).mpr hd⟩
  · exact (C.cut_separates hM j i hd).elim
  · apply (hv _).elim
    apply (hS.fillingVertex_mem_rim hM f _).mpr
    exact ⟨C.next j, rfl⟩

/-- Interior vertices of the fillings partition the vertices omitted by the skeleton. -/
def fillingInteriorEquiv :
    (Σ f : S.map.Face, {v : (hS.fillingMap f).Vertex // v ∉ (hS.filling hM f).rim}) ≃
      {v : M.Vertex // v ∉ Set.range S.vertexEmbedding} := by
  let proj (p : Σ f : S.map.Face, {v : (hS.fillingMap f).Vertex // v ∉ (hS.filling hM f).rim}) :
      {v : M.Vertex // v ∉ Set.range S.vertexEmbedding} :=
    ⟨hS.fillingVertex hM p.1 p.2.val, hS.fillingInterior_unused hM p.1 p.2.val p.2.property⟩
  refine Equiv.ofBijective proj ⟨?_, ?_⟩
  · rintro ⟨f, x⟩ ⟨g, y⟩ h
    obtain ⟨a, ha, hfa⟩ := hS.fillingInterior_original_dart hM f x.val x.property
    obtain ⟨b, hb, hgb⟩ := hS.fillingInterior_original_dart hM g y.val y.property
    have he := congrArg Subtype.val h
    have ht : M.tail a = M.tail b := ha.trans (he.trans hb.symm)
    have hn : M.tail a ∉ Set.range S.vertexEmbedding :=
      ha.symm ▸ hS.fillingInterior_unused hM f x.val x.property
    have eq : f = g := hfa.symm.trans ((hS.faceOwner_eq_at_unused_vertex hM ht hn).trans hgb)
    cases eq
    have hxy : x = y := Subtype.ext ((hS.fillingVertex hM f).injective he)
    cases hxy
    rfl
  · rintro ⟨v, hv⟩
    obtain ⟨d, rfl⟩ := M.tail_surjective v
    let f := hS.faceOwner hM (M.face d)
    let C := hS.fillingCycle f
    let i := fillingIndex f
    have hd : C.cut.component (.inl d) = C.cut.component (C.rightRim i) :=
      (hS.faceOwner_eq_iff hM f (M.face d)).mp rfl
    let x := (C.rightSide i).tail ⟨.inl d, hd⟩
    have hx : x ∉ (hS.filling hM f).rim := by
      intro h
      obtain ⟨j, hj⟩ := (hS.fillingVertex_mem_rim hM f x).mp h
      apply hv
      exact (S.vertexEmbedding_range _).mpr ⟨j.val, hj⟩
    exact ⟨⟨f, ⟨x, hx⟩⟩, rfl⟩

theorem filling_order_sum :
    (∑ f, (hS.filling hM f).order) + S.map.vertexCount = M.vertexCount := by
  have cardEach (f : S.map.Face) :
      Fintype.card {v : (hS.fillingMap f).Vertex // v ∉ (hS.filling hM f).rim} =
        (hS.filling hM f).order := by
    rw [Fintype.card_subtype, Disc.order]
    congr 1
    ext a
    simp
  have eq := Fintype.card_congr (hS.fillingInteriorEquiv hM)
  rw [Fintype.card_sigma] at eq
  simp only [cardEach] at eq
  have hin : Fintype.card {v : M.Vertex // v ∈ Set.range S.vertexEmbedding} = S.map.vertexCount := by
    rw [S.map.vertexCount_eq]
    exact (Fintype.card_congr (Equiv.ofInjective _ S.vertexEmbedding.injective)).symm
  have hc := Fintype.card_subtype_compl (fun v => v ∈ Set.range S.vertexEmbedding)
  rw [hin, ← M.vertexCount_eq, ← eq] at hc
  have hv := Fintype.card_le_of_injective _ S.vertexEmbedding.injective
  rw [← S.map.vertexCount_eq, ← M.vertexCount_eq] at hv
  omega

include hS hM in
/-- The skeleton of a sphere has Euler characteristic two when its face boundaries
are simple. The edge and vertex counts come from the actual fillings. -/
theorem sphere : S.map.Sphere := by
  refine ⟨hS.connected, ?_⟩
  have he : (∑ f, ((hS.filling hM f).order + (hS.filling hM f).rimLength +
      (hS.filling hM f).area)) = ∑ f, ((hS.fillingMap f).edgeCount + 1) :=
    Finset.sum_congr rfl (fun f _ => (hS.filling hM f).euler)
  simp only [Finset.sum_add_distrib, hS.filling_rimLength, S.map.sum_perimeter,
    hS.filling_area_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Nat.cast_id, mul_one, ← S.map.faceCount_eq] at he
  rw [hS.filling_edgeCount_sum hM] at he
  have hvertices := hS.filling_order_sum hM
  have hostEuler := hM.2
  unfold Euler at hostEuler ⊢
  omega

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
