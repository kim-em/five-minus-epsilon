module

public import FiveMinus.PlaneMapDisc
public import FiveMinus.MillerCotree

@[expose] public section

/-! Capping a disc by splicing one new spoke into each outside corner. -/

namespace FiveMinus.PlaneMap.RotationSystem.Disc
open Equiv Equiv.Perm
open scoped Classical

noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)

abbrev OutsideDarts := {d : D // M.face d = P.outside}
abbrev CapDarts := D ⊕ (P.OutsideDarts ⊕ P.OutsideDarts)

/-- The cyclic successor on the outside face. -/
def outsideNext : Perm P.OutsideDarts := Equiv.subtypeEquiv M.facePerm (by simp)

def outSpoke (i : P.OutsideDarts) : P.CapDarts := .inr (.inl i)
def inSpoke (i : P.OutsideDarts) : P.CapDarts := .inr (.inr i)

def cornerPairs : P.OutsideDarts ⊕ P.OutsideDarts ↪ P.CapDarts :=
  (Function.Embedding.subtype (fun d : D => M.face d = P.outside)).sumMap
    (Function.Embedding.refl P.OutsideDarts) |>.trans
      ⟨fun i => i.elim Sum.inl P.outSpoke, by
        rintro (x | x) (y | y) h
        · cases h; rfl
        · cases h
        · cases h
        · cases h; rfl⟩

def exchangeCorners : Perm P.CapDarts :=
  Perm.extendDomain (Equiv.sumComm _ _) (Equiv.ofInjective P.cornerPairs P.cornerPairs.injective)

private theorem exchangeCorners_old (i : P.OutsideDarts) :
    P.exchangeCorners (.inl i.val) = P.outSpoke i :=
  Perm.extendDomain_apply_image (Equiv.sumComm _ _)
    (Equiv.ofInjective P.cornerPairs P.cornerPairs.injective) (.inl i)

private theorem exchangeCorners_spoke (i : P.OutsideDarts) :
    P.exchangeCorners (P.outSpoke i) = .inl i.val :=
  Perm.extendDomain_apply_image (Equiv.sumComm _ _)
    (Equiv.ofInjective P.cornerPairs P.cornerPairs.injective) (.inr i)

private theorem exchangeCorners_inner {d : D} (h : M.face d ≠ P.outside) :
    P.exchangeCorners (.inl d) = .inl d := by
  apply Perm.extendDomain_apply_not_subtype
  rintro ⟨i | i, hi⟩
  · have hi' : i.val = d := Sum.inl.inj hi
    exact h (hi' ▸ i.property)
  · cases hi

private theorem exchangeCorners_in (i : P.OutsideDarts) :
    P.exchangeCorners (P.inSpoke i) = P.inSpoke i := by
  apply Perm.extendDomain_apply_not_subtype
  rintro ⟨j | j, hj⟩ <;> cases hj

def capRotation : Perm P.CapDarts :=
  P.exchangeCorners * M.rot.sumCongr ((1 : Perm P.OutsideDarts).sumCongr P.outsideNext.symm)

def capReverse : Perm P.CapDarts := M.rev.sumCongr (Equiv.sumComm _ _)

def cap : RotationSystem P.CapDarts where
  rot := P.capRotation
  rev := P.capReverse
  rev_invol := by
    rintro (d | (i | i))
    · exact congrArg Sum.inl (M.rev_invol d)
    · rfl
    · rfl
  rev_ne := by
    rintro (d | (i | i)) h
    · exact M.rev_ne d (Sum.inl.inj h)
    · cases h
    · cases h

theorem cap_rot_old_of_inner {d : D} (hd : M.face (M.rot d) ≠ P.outside) :
    P.cap.rot (.inl d) = .inl (M.rot d) := P.exchangeCorners_inner hd

theorem cap_rot_old_of_outside {d : D} (hd : M.face (M.rot d) = P.outside) :
    P.cap.rot (.inl d) = P.outSpoke ⟨M.rot d, hd⟩ := P.exchangeCorners_old ⟨M.rot d, hd⟩

@[simp] theorem cap_rot_out (i : P.OutsideDarts) : P.cap.rot (P.outSpoke i) = .inl i.val :=
  P.exchangeCorners_spoke i

@[simp] theorem cap_rot_in (i : P.OutsideDarts) : P.cap.rot (P.inSpoke i) = P.inSpoke (P.outsideNext.symm i) :=
  P.exchangeCorners_in (P.outsideNext.symm i)

@[simp] theorem cap_rev_old (d : D) : P.cap.rev (.inl d) = .inl (M.rev d) := rfl
@[simp] theorem cap_rev_out (i : P.OutsideDarts) : P.cap.rev (P.outSpoke i) = P.inSpoke i := rfl
@[simp] theorem cap_rev_in (i : P.OutsideDarts) : P.cap.rev (P.inSpoke i) = P.outSpoke i := rfl

/-- Original interior face walks are preserved. -/
theorem cap_facePerm_inner {d : D} (hd : M.face d ≠ P.outside) :
    P.cap.facePerm (.inl d) = .inl (M.facePerm d) := by
  show P.cap.rot (.inl (M.rev d)) = .inl (M.facePerm d)
  apply cap_rot_old_of_inner
  rwa [show M.rot (M.rev d) = M.facePerm d from rfl, M.face_facePerm]

/-- Each old outside dart now lies on one of the new triangular faces. -/
@[simp] theorem cap_facePerm_outside (i : P.OutsideDarts) :
    P.cap.facePerm (.inl i.val) = P.outSpoke (P.outsideNext i) := by
  change P.cap.rot (.inl (M.rev i.val)) = P.outSpoke (P.outsideNext i)
  have hi : M.face (M.rot (M.rev i.val)) = P.outside := (M.face_facePerm i.val).trans i.property
  exact P.cap_rot_old_of_outside hi

@[simp] theorem cap_facePerm_out (i : P.OutsideDarts) :
    P.cap.facePerm (P.outSpoke i) = P.inSpoke (P.outsideNext.symm i) :=
  P.cap_rot_in i

@[simp] theorem cap_facePerm_in (i : P.OutsideDarts) :
    P.cap.facePerm (P.inSpoke i) = .inl i.val :=
  P.cap_rot_out i

private theorem cap_rot_sameCycle (d : D) : P.cap.rot.SameCycle (.inl d) (.inl (M.rot d)) := by
  by_cases h : M.face (M.rot d) = P.outside
  · refine ⟨(2 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ', pow_one, Perm.mul_apply, P.cap_rot_old_of_outside h, P.cap_rot_out]
  · exact ⟨1, by simpa using P.cap_rot_old_of_inner h⟩

private theorem cap_rot_sameCycle_old {a b : D} (h : M.rot.SameCycle a b) :
    P.cap.rot.SameCycle (.inl a) (.inl b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using SameCycle.refl P.cap.rot (.inl a)
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (P.cap_rot_sameCycle _)

theorem outsideNext_sameCycle (i j : P.OutsideDarts) : P.outsideNext.SameCycle i j := by
  exact (sameCycle_subtypePerm (h := fun d => by simp [M.face_facePerm])).mpr
    (M.face_eq_iff.mp (i.property.trans j.property.symm))

private theorem cap_sameCycle_in (i j : P.OutsideDarts) :
    P.cap.rot.SameCycle (P.inSpoke i) (P.inSpoke j) := by
  have h : (P.outsideNext⁻¹).SameCycle i j := by
    rw [sameCycle_inv]
    exact P.outsideNext_sameCycle i j
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  have h (n : ℕ) : (P.cap.rot ^ n) (P.inSpoke i) = P.inSpoke ((P.outsideNext⁻¹ ^ n) i) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Perm.mul_apply, ih, P.cap_rot_in, Perm.inv_def]
  rw [zpow_natCast]
  exact h n

/-- A capped vertex is an old vertex (`some`) or the new cap vertex (`none`). -/
def capVertexAt : P.CapDarts → Option M.Vertex
  | .inl d => some (M.tail d)
  | .inr (.inl i) => some (M.tail i.val)
  | .inr (.inr _) => none

private theorem capVertexAt_rot (d : P.CapDarts) : P.capVertexAt (P.cap.rot d) = P.capVertexAt d := by
  rcases d with d | (i | i)
  · by_cases h : M.face (M.rot d) = P.outside
    · rw [P.cap_rot_old_of_outside h]; simp [outSpoke, capVertexAt]
    · rw [P.cap_rot_old_of_inner h]; simp [capVertexAt]
  · change P.capVertexAt (P.cap.rot (P.outSpoke i)) = _
    rw [P.cap_rot_out]; rfl
  · change P.capVertexAt (P.cap.rot (P.inSpoke i)) = _
    rw [P.cap_rot_in]; rfl

theorem capVertexAt_eq_iff {a b : P.CapDarts} :
    P.capVertexAt a = P.capVertexAt b ↔ P.cap.rot.SameCycle a b := by
  constructor
  · have hold (d e : D) (h : some (M.tail d) = some (M.tail e)) :
        P.cap.rot.SameCycle (.inl d) (.inl e) :=
      P.cap_rot_sameCycle_old (M.tail_eq_iff.mp (Option.some.inj h))
    have ho (i : P.OutsideDarts) : P.cap.rot.SameCycle (P.outSpoke i) (.inl i.val) :=
      ⟨1, by simp⟩
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> intro h
    · exact hold a b h
    · exact (hold a b.val h).trans (ho b).symm
    · cases h
    · exact (ho a).trans (hold a.val b h)
    · exact ((ho a).trans (hold a.val b.val h)).trans (ho b).symm
    · cases h
    · cases h
    · cases h
    · exact P.cap_sameCycle_in a b
  · exact fun h => h.apply_eq_of_apply_eq P.capVertexAt_rot

/-- The cap introduces exactly one new vertex. -/
def capVertexEquiv : P.cap.Vertex ≃ Option M.Vertex := by
  let f : P.cap.Vertex → Option M.Vertex := Quotient.lift P.capVertexAt
    (fun _ _ h => P.capVertexAt_eq_iff.mpr h)
  apply Equiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := P.cap.tail_surjective x
    obtain ⟨b, rfl⟩ := P.cap.tail_surjective y
    exact P.cap.tail_eq_iff.mpr (P.capVertexAt_eq_iff.mp h)
  · rintro (x | x)
    · obtain ⟨d, hd⟩ := M.face_surjective P.outside
      exact ⟨P.cap.tail (P.inSpoke ⟨d, hd⟩), rfl⟩
    · obtain ⟨d, rfl⟩ := M.tail_surjective x
      exact ⟨P.cap.tail (.inl d), rfl⟩

theorem cap_vertexCount : P.cap.vertexCount = M.vertexCount + 1 := by
  rw [P.cap.vertexCount_eq, M.vertexCount_eq, Fintype.card_congr P.capVertexEquiv, Fintype.card_option]

theorem cap_edgeCount : P.cap.edgeCount = M.edgeCount + P.rimLength := by
  have h := P.cap.card_darts
  simp only [CapDarts, Fintype.card_sum, M.card_darts] at h
  change 2 * M.edgeCount + (P.rimLength + P.rimLength) = 2 * P.cap.edgeCount at h
  omega

abbrev InnerFaces := {f : M.Face // f ≠ P.outside}

/-- Each face of the capped map is an old inner face or the new triangle
attached to one directed edge of the rim. -/
def capFaceAt : P.CapDarts → P.InnerFaces ⊕ P.OutsideDarts
  | .inl d => if h : M.face d = P.outside then .inr ⟨d, h⟩ else .inl ⟨M.face d, h⟩
  | .inr (.inl i) => .inr (P.outsideNext.symm i)
  | .inr (.inr i) => .inr i

private theorem capFaceAt_facePerm (d : P.CapDarts) : P.capFaceAt (P.cap.facePerm d) = P.capFaceAt d := by
  rcases d with d | (i | i)
  · by_cases h : M.face d = P.outside
    · rw [P.cap_facePerm_outside ⟨d, h⟩]
      simp [outSpoke, capFaceAt, h]
    · rw [P.cap_facePerm_inner h]
      simp [capFaceAt, h]
  · change P.capFaceAt (P.cap.facePerm (P.outSpoke i)) = _
    rw [P.cap_facePerm_out]; rfl
  · change P.capFaceAt (P.cap.facePerm (P.inSpoke i)) = _
    rw [P.cap_facePerm_in]
    simp [capFaceAt, i.property]

private theorem cap_face_sameCycle_inner {a b : D} (ha : M.face a ≠ P.outside)
    (h : M.facePerm.SameCycle a b) : P.cap.facePerm.SameCycle (.inl a) (.inl b) := by
  obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
  have hf (n : ℕ) : M.face ((M.facePerm ^ n) a) = M.face a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply, M.face_facePerm, ih]
  have hq (n : ℕ) : (P.cap.facePerm ^ n) (.inl a) = .inl ((M.facePerm ^ n) a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ih, P.cap_facePerm_inner ((hf n).trans_ne ha)]
  exact ⟨(j : ℤ), by simpa only [zpow_natCast] using hq j⟩

theorem capFaceAt_eq_iff {a b : P.CapDarts} :
    P.capFaceAt a = P.capFaceAt b ↔ P.cap.facePerm.SameCycle a b := by
  have ho (i : P.OutsideDarts) :
      P.cap.facePerm.SameCycle (P.outSpoke i) (.inl (P.outsideNext.symm i).val) := by
    use 2
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_succ', pow_one,
      mul_apply, P.cap_facePerm_out, P.cap_facePerm_in]
  have hi (i : P.OutsideDarts) : P.cap.facePerm.SameCycle (P.inSpoke i) (.inl i.val) :=
    ⟨1, by simp⟩
  have repr (d : P.CapDarts) : ∃ x : D, P.cap.facePerm.SameCycle d (.inl x) := by
    rcases d with d | (i | i)
    · exact ⟨d, SameCycle.rfl⟩
    · exact ⟨_, ho i⟩
    · exact ⟨_, hi i⟩
  refine ⟨fun h => ?_, fun h => h.apply_eq_of_apply_eq P.capFaceAt_facePerm⟩
  obtain ⟨a', ha⟩ := repr a
  obtain ⟨b', hb⟩ := repr b
  have he := (ha.apply_eq_of_apply_eq P.capFaceAt_facePerm).symm.trans
    (h.trans (hb.apply_eq_of_apply_eq P.capFaceAt_facePerm))
  have he' : P.cap.facePerm.SameCycle (.inl a') (.inl b') := by
    by_cases ha' : M.face a' = P.outside <;> by_cases hb' : M.face b' = P.outside <;>
      simp only [capFaceAt, ha', hb', dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.mk.injEq] at he
    · subst b'; exact SameCycle.rfl
    · exact P.cap_face_sameCycle_inner ha' (M.face_eq_iff.mp he)
  exact ha.trans (he'.trans hb.symm)

def capFaceEquiv : P.cap.Face ≃ P.InnerFaces ⊕ P.OutsideDarts := by
  let f : P.cap.Face → P.InnerFaces ⊕ P.OutsideDarts := Quotient.lift P.capFaceAt
    (fun _ _ h => P.capFaceAt_eq_iff.mpr h)
  apply Equiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := P.cap.face_surjective x
    obtain ⟨b, rfl⟩ := P.cap.face_surjective y
    exact P.cap.face_eq_iff.mpr (P.capFaceAt_eq_iff.mp h)
  · rintro (⟨x, hx⟩ | i)
    · obtain ⟨d, rfl⟩ := M.face_surjective x
      exact ⟨P.cap.face (.inl d), by change P.capFaceAt (.inl d) = _; simp [capFaceAt, hx]⟩
    · exact ⟨P.cap.face (P.inSpoke i), rfl⟩

theorem card_innerFaces : Fintype.card P.InnerFaces = P.area := by
  unfold InnerFaces Disc.area Disc.innerFaces
  rw [Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

theorem cap_faceCount : P.cap.faceCount = P.area + P.rimLength := by
  rw [P.cap.faceCount_eq, Fintype.card_congr P.capFaceEquiv, Fintype.card_sum, P.card_innerFaces]
  rfl

/-- The faces inherited from the disc, excluding the new cap triangles. -/
def capOldFaces : Finset P.cap.Face :=
  Finset.univ.image (fun f : P.InnerFaces => P.capFaceEquiv.symm (.inl f))

theorem capOldFaces_card : P.capOldFaces.card = P.area := by
  have h : Function.Injective (fun f : P.InnerFaces => P.capFaceEquiv.symm (.inl f)) :=
    P.capFaceEquiv.symm.injective.comp Sum.inl_injective
  rw [capOldFaces, Finset.card_image_of_injective _ h, Finset.card_univ, P.card_innerFaces]

private theorem cap_connected : P.cap.Connected := by
  have hold (a b : D) : P.cap.component (.inl a) = P.cap.component (.inl b) :=
    M.eq_of_sameComponent (f := fun d => P.cap.component (.inl d))
      (fun d => P.cap.same_component_of_sameVertex (P.cap.tail_eq_iff.mpr (P.cap_rot_sameCycle d).symm))
      (fun d => P.cap.component_eq_rev (.inl d)) (P.sphere.1 a b)
  have repr (a : P.CapDarts) : ∃ d : D, P.cap.component a = P.cap.component (.inl d) := by
    rcases a with d | (i | i)
    · exact ⟨d, rfl⟩
    · refine ⟨i.val, ?_⟩
      have h := P.cap.component_eq_rot (P.outSpoke i)
      rw [P.cap_rot_out] at h
      exact h.symm
    · refine ⟨i.val, ?_⟩
      have h := P.cap.component_eq_rot (P.outSpoke i)
      have h' := P.cap.component_eq_rev (P.outSpoke i)
      rw [P.cap_rot_out] at h
      rw [P.cap_rev_out] at h'
      exact h'.trans h.symm
  intro a b
  obtain ⟨d, hd⟩ := repr a
  obtain ⟨e, he⟩ := repr b
  exact hd.trans ((hold d e).trans he.symm)

theorem cap_sphere : P.cap.Sphere := by
  refine ⟨P.cap_connected, ?_⟩
  have h := P.sphere.2
  rw [RotationSystem.Euler] at h ⊢
  rw [P.cap_vertexCount, P.cap_edgeCount, P.cap_faceCount]
  have ha := P.area_add_one
  omega

private theorem cap_perimeter_inner (f : P.InnerFaces) :
    P.cap.perimeter (P.capFaceEquiv.symm (.inl f)) = M.perimeter f.val := by
  let F := P.capFaceEquiv.symm (.inl f)
  let e : {d : D // M.face d = f.val} → {d : P.CapDarts // P.cap.face d = F} := fun d =>
    ⟨.inl d.val, P.capFaceEquiv.injective (by
      change P.capFaceAt (.inl d.val) = P.capFaceEquiv F
      rw [Equiv.apply_symm_apply]
      simp [capFaceAt, d.property, f.property])⟩
  apply (Fintype.card_congr (Equiv.ofBijective e ?_)).symm
  refine ⟨fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), ?_⟩
  rintro ⟨d | (i | i), hd⟩
  · have h := congrArg P.capFaceEquiv hd
    change P.capFaceAt (.inl d) = P.capFaceEquiv F at h
    rw [Equiv.apply_symm_apply] at h
    by_cases hd' : M.face d = P.outside
    · simp [capFaceAt, hd'] at h
    · simp [capFaceAt, hd'] at h
      exact ⟨⟨d, congrArg Subtype.val h⟩, rfl⟩
  · have h := congrArg P.capFaceEquiv hd
    change Sum.inr (P.outsideNext.symm i) = P.capFaceEquiv F at h
    simp [F] at h
  · have h := congrArg P.capFaceEquiv hd
    change Sum.inr i = P.capFaceEquiv F at h
    simp [F] at h

private theorem cap_perimeter_triangle (i : P.OutsideDarts) :
    P.cap.perimeter (P.capFaceEquiv.symm (.inr i)) = 3 := by
  let F := P.capFaceEquiv.symm (.inr i)
  let fam : Unit ⊕ Unit ⊕ Unit → P.CapDarts
    | .inl _ => .inl i.val
    | .inr (.inl _) => P.outSpoke (P.outsideNext i)
    | .inr (.inr _) => P.inSpoke i
  have hF (x : Unit ⊕ Unit ⊕ Unit) : P.cap.face (fam x) = F := by
    apply P.capFaceEquiv.injective
    change P.capFaceAt (fam x) = P.capFaceEquiv F
    rw [Equiv.apply_symm_apply]
    rcases x with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [fam, capFaceAt, outSpoke, inSpoke, i.property]
  let e (x : Unit ⊕ Unit ⊕ Unit) : {d : P.CapDarts // P.cap.face d = F} := ⟨fam x, hF x⟩
  have hinj : Function.Injective e := by
    rintro (⟨⟩ | (⟨⟩ | ⟨⟩)) (⟨⟩ | (⟨⟩ | ⟨⟩)) h <;>
      first | rfl | cases congrArg Subtype.val h
  have hsurj : Function.Surjective e := by
    rintro ⟨d | (j | j), hd⟩
    · have h := congrArg P.capFaceEquiv hd
      change P.capFaceAt (.inl d) = P.capFaceEquiv F at h
      rw [Equiv.apply_symm_apply] at h
      by_cases hd' : M.face d = P.outside
      · simp [capFaceAt, hd'] at h
        exact ⟨.inl (), Subtype.ext (congrArg Sum.inl (congrArg Subtype.val h.symm))⟩
      · simp [capFaceAt, hd'] at h
    · have h := congrArg P.capFaceEquiv hd
      change Sum.inr (P.outsideNext.symm j) = P.capFaceEquiv F at h
      rw [Equiv.apply_symm_apply, Sum.inr.injEq] at h
      have he : j = P.outsideNext i := (P.outsideNext.symm_apply_eq.mp h)
      subst j
      exact ⟨.inr (.inl ()), rfl⟩
    · have h := congrArg P.capFaceEquiv hd
      change Sum.inr j = P.capFaceEquiv F at h
      rw [Equiv.apply_symm_apply, Sum.inr.injEq] at h
      subst j
      exact ⟨.inr (.inr ()), rfl⟩
  have h := Fintype.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)
  change Fintype.card {d : P.CapDarts // P.cap.face d = F} = 3
  rw [← h]
  simp

theorem cap_triangulated (hP : P.Triangulated) (f : P.cap.Face) : P.cap.perimeter f = 3 := by
  obtain ⟨f | i, rfl⟩ := P.capFaceEquiv.symm.surjective f
  · rw [P.cap_perimeter_inner]
    exact hP _ (Finset.mem_erase.mpr ⟨f.property, Finset.mem_univ _⟩)
  · exact P.cap_perimeter_triangle i

theorem cap_simple (hm : FiveMinus.Miller.SimplePrimal M) : FiveMinus.Miller.SimplePrimal P.cap := by
  refine ⟨?_, ?_⟩
  · intro d h
    have h' := P.capVertexAt_eq_iff.mpr (P.cap.tail_eq_iff.mp h)
    rcases d with d | (i | i)
    · exact hm.no_loop d (Option.some.inj h')
    · cases h'
    · cases h'
  · intro d e ht hh
    have ht' := P.capVertexAt_eq_iff.mpr (P.cap.tail_eq_iff.mp ht)
    have hh' := P.capVertexAt_eq_iff.mpr (P.cap.tail_eq_iff.mp hh)
    rcases d with d | (d | d) <;> rcases e with e | (e | e)
    · exact congrArg Sum.inl (hm.unique_dart (Option.some.inj ht') (Option.some.inj hh'))
    · cases hh'
    · cases ht'
    · cases hh'
    · exact congrArg P.outSpoke (Subtype.ext (P.simple d.property e.property (Option.some.inj ht')))
    · cases ht'
    · cases ht'
    · cases ht'
    · exact congrArg P.inSpoke (Subtype.ext (P.simple d.property e.property (Option.some.inj hh')))

theorem cap_vertexCount_formula (hP : P.Triangulated) :
    P.cap.vertexCount = (P.area + P.rimLength + 4) / 2 := by
  rw [P.cap_vertexCount, ← P.order_add_rimLength]
  have h := P.triangulated_area hP
  omega

@[simp] theorem capVertexEquiv_tail (d : P.CapDarts) :
    P.capVertexEquiv (P.cap.tail d) = P.capVertexAt d := rfl

@[simp] theorem capFaceEquiv_face (d : P.CapDarts) :
    P.capFaceEquiv (P.cap.face d) = P.capFaceAt d := rfl

theorem cap_old_tail_eq_iff {a b : D} :
    P.cap.tail (.inl a) = P.cap.tail (.inl b) ↔ M.tail a = M.tail b := by
  rw [← P.capVertexEquiv.injective.eq_iff, capVertexEquiv_tail, capVertexEquiv_tail]
  simp [capVertexAt]

theorem cap_old_head_tail_eq_iff {a b : D} :
    P.cap.head (.inl a) = P.cap.tail (.inl b) ↔ M.head a = M.tail b := by
  rw [RotationSystem.head, P.cap_rev_old, P.cap_old_tail_eq_iff]
  rfl

/-- A cycle using only old darts is a cycle in the disc's original rotation system. -/
def uncapCycle {I : Type*} [Fintype I] (C : P.cap.Cycle I)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) : M.Cycle I := by
  choose f hf using h
  refine ⟨C.next, C.next_connected, C.length, ⟨f, ?_⟩, ?_, ?_, ?_⟩
  · intro i j h
    exact C.forward.injective ((hf i).symm.trans ((congrArg Sum.inl h).trans (hf j)))
  · intro i j hij
    apply C.distinct
    change P.cap.tail (C.forward i) = P.cap.tail (C.forward j)
    rw [← hf i, ← hf j, P.cap_old_tail_eq_iff]
    exact hij
  · intro i
    have hi := C.path i
    rw [← hf i, ← hf (C.next i), P.cap_old_head_tail_eq_iff] at hi
    exact hi
  · intro i j hij
    apply C.noReverse i j
    rw [← hf i, ← hf j, P.cap_rev_old]
    exact congrArg Sum.inl hij

theorem uncapCycle_forward {I : Type*} [Fintype I] (C : P.cap.Cycle I)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (i : I) :
    Sum.inl ((P.uncapCycle C h).forward i) = C.forward i := (h i).choose_spec

end

end FiveMinus.PlaneMap.RotationSystem.Disc
