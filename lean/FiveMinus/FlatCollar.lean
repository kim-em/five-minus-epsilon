module

public import FiveMinus.Annulus

@[expose] public section

/-! Put a simple rim along a facial walk whose vertices may repeat. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti
open scoped Classical

namespace Collar

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (f : M.Face)

abbrev Corner := {d : D // M.face d = f}

inductive Dart
  | old : D → Dart
  | outward : Corner f → Dart
  | inward : Corner f → Dart
  | forward : Corner f → Dart
  | backward : Corner f → Dart
  deriving Fintype

def next : Perm (Corner f) := Equiv.subtypeEquiv M.facePerm (by simp)

omit [Fintype D] in
@[simp] theorem next_val (i : Corner f) : (next f i).val = M.facePerm i.val := rfl

private def rotate : Dart f → Dart f
  | .old d => if hd : M.face (M.rot d) = f then .outward ⟨M.rot d, hd⟩ else .old (M.rot d)
  | .outward i => .old i.val
  | .inward i => .backward ((next f).symm i)
  | .forward i => .inward i
  | .backward i => .forward (next f i)

private def unrotate : Dart f → Dart f
  | .old d => if hd : M.face d = f then .outward ⟨d, hd⟩ else .old (M.rot.symm d)
  | .outward i => .old (M.rot.symm i.val)
  | .inward i => .forward i
  | .forward i => .backward ((next f).symm i)
  | .backward i => .inward (next f i)

private def rotation : Perm (Dart f) where
  toFun := rotate f
  invFun := unrotate f
  left_inv := by
    intro d
    cases d with
    | old d =>
      by_cases h : M.face (M.rot d) = f <;> simp [rotate, unrotate, h]
    | outward i => simp [rotate, unrotate, i.property]
    | inward i => simp [rotate, unrotate]
    | forward i => rfl
    | backward i => simp [rotate, unrotate]
  right_inv := by
    intro d
    cases d with
    | old d =>
      by_cases h : M.face d = f <;> simp [rotate, unrotate, h]
    | outward i => simp [rotate, unrotate, i.property]
    | inward i => rfl
    | forward i => simp [rotate, unrotate]
    | backward i => simp [rotate, unrotate]

private def reverse : Dart f → Dart f
  | .old d => .old (M.rev d)
  | .outward i => .inward i
  | .inward i => .outward i
  | .forward i => .backward i
  | .backward i => .forward i

private theorem reverse_invol : Function.Involutive (reverse f) := by
  intro d
  cases d with
  | old d => exact congrArg Dart.old (M.rev_invol d)
  | outward _ | inward _ | forward _ | backward _ => rfl

/-- Keep the old edges, add one radial edge per corner, and join their new endpoints
cyclically. The new cycle borders the same opening as the old facial walk. -/
@[no_expose] def map : RotationSystem (Dart f) where
  rot := rotation f
  rev := ⟨reverse f, reverse f, reverse_invol f, reverse_invol f⟩
  rev_invol := reverse_invol f
  rev_ne := by
    intro d
    change reverse f d ≠ d
    cases d <;> simp [reverse, M.rev_ne]

theorem old_facePerm_of_other (d : D) (h : M.face d ≠ f) :
    (map f).facePerm (.old d) = .old (M.facePerm d) := by
  change rotate f (.old (M.rev d)) = _
  simp [rotate, show M.rot (M.rev d) = M.facePerm d from rfl, h]

theorem old_facePerm (d : Corner f) :
    (map f).facePerm (.old d.val) = .outward (next f d) := by
  change rotate f (.old (M.rev d.val)) = _
  simp only [rotate, show M.rot (M.rev d.val) = M.facePerm d.val from rfl,
    M.face_facePerm, d.property, dite_true]
  rfl

@[simp] theorem outward_facePerm (d : Corner f) :
    (map f).facePerm (.outward d) = .backward ((next f).symm d) := (rfl)

@[simp] theorem inward_facePerm (d : Corner f) :
    (map f).facePerm (.inward d) = .old d.val := (rfl)

@[simp] theorem backward_facePerm (d : Corner f) :
    (map f).facePerm (.backward d) = .inward d := (rfl)

@[simp] theorem forward_facePerm (d : Corner f) :
    (map f).facePerm (.forward d) = .forward (next f d) := (rfl)

private theorem same_vertex (d : D) :
    (map f).rot.SameCycle (.old d) (.old (M.rot d)) := by
  have h : (map f).rot.SameCycle (.old d) ((map f).rot (.old d)) := ⟨1, by simp⟩
  by_cases hd : M.face (M.rot d) = f
  · have he : (map f).rot (.old d) = .outward ⟨M.rot d, hd⟩ := by
      change rotate f (.old d) = _
      simp [rotate, hd]
    exact h.trans ⟨1, by simp only [he, zpow_one]; rfl⟩
  · have he : (map f).rot (.old d) = .old (M.rot d) := by
      change rotate f (.old d) = _
      simp [rotate, hd]
    rwa [he] at h

private theorem preserve_vertex {d e : D} (h : M.rot.SameCycle d e) :
    (map f).rot.SameCycle (.old d) (.old e) := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => simpa only [pow_zero, one_apply] using (SameCycle.refl (map f).rot (.old d))
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (same_vertex f _)

private theorem old_component (hM : M.Connected) (d e : D) :
    (map f).component (.old d) = (map f).component (.old e) :=
  M.eq_of_sameComponent (f := fun d => (map f).component (.old d))
    (fun a => ((map f).same_component_of_sameVertex ((map f).tail_eq_iff.mpr (same_vertex f a))).symm)
    (fun a => (map f).component_eq_rev (.old a)) (hM d e)

theorem connected (hM : M.Connected) : (map f).Connected := by
  obtain ⟨z, hz⟩ := M.face_surjective f
  let d : Corner f := ⟨z,hz⟩
  have hx (x : Dart f) : (map f).component x = (map f).component (.old d.val) := by
    have h₁ (i : Corner f) :
        (map f).component (.outward i) = (map f).component (.old d.val) :=
      ((map f).component_eq_rot (.outward i)).symm.trans (old_component f hM _ _)
    have h₂ (i : Corner f) :
        (map f).component (.inward i) = (map f).component (.old d.val) :=
      ((map f).component_eq_rev (.outward i)).trans (h₁ i)
    cases x with
    | old x => exact old_component f hM _ _
    | outward i => exact h₁ i
    | inward i => exact h₂ i
    | forward i => exact ((map f).component_eq_rot (.forward i)).symm.trans (h₂ i)
    | backward i =>
      exact ((map f).component_eq_rot (.backward i)).symm.trans
        (((map f).component_eq_rot (.forward (next f i))).symm.trans (h₂ (next f i)))
  exact fun x y => (hx x).trans (hx y).symm

private def vertexAt : Dart f → M.Vertex ⊕ Corner f
  | .old d => .inl (M.tail d)
  | .outward i => .inl (M.tail i.val)
  | .inward i => .inr i
  | .forward i => .inr i
  | .backward i => .inr (next f i)

private theorem vertexAt_rotation (d : Dart f) :
    vertexAt f ((map f).rot d) = vertexAt f d := by
  change vertexAt f (rotate f d) = vertexAt f d
  cases d with
  | old d => by_cases h : M.face (M.rot d) = f <;> simp [rotate, vertexAt, h]
  | outward i => rfl
  | inward i => simp [rotate, vertexAt]
  | forward i => rfl
  | backward i => rfl

private def oldVertex : M.Vertex → (map f).Vertex :=
  Quotient.lift (fun d => (map f).tail (.old d))
    (fun a b (h : M.rot.SameCycle a b) => (map f).tail_eq_iff.mpr (preserve_vertex f h))

/-- The vertices of the collar are the old vertices and the new rim positions. -/
@[no_expose] def vertexEquiv : (map f).Vertex ≃ M.Vertex ⊕ Corner f where
  toFun := Quotient.lift (vertexAt f) (fun a b (h : (map f).rot.SameCycle a b) =>
    h.apply_eq_of_apply_eq (vertexAt_rotation f))
  invFun := Sum.elim (oldVertex f) (fun i => (map f).tail (.inward i))
  left_inv := by
    intro x
    obtain ⟨d, rfl⟩ := (map f).tail_surjective x
    cases d with
    | old _ | inward _ => rfl
    | outward i => exact (map f).tail_rot (.outward i)
    | forward i => exact (map f).tail_rot (.forward i)
    | backward i =>
      exact ((map f).tail_rot (.forward (next f i))).trans ((map f).tail_rot (.backward i))
  right_inv := by
    rintro (x | i)
    · obtain ⟨d, rfl⟩ := M.tail_surjective x
      rfl
    · rfl

@[simp] private theorem vertexEquiv_tail (d : Dart f) :
    vertexEquiv f ((map f).tail d) = vertexAt f d := (rfl)

abbrev OtherFace := {g : M.Face // g ≠ f}

private def faceAt : Dart f → OtherFace f ⊕ (Corner f ⊕ Unit)
  | .old d => if h : M.face d = f then .inr (.inl ⟨d,h⟩) else .inl ⟨M.face d,h⟩
  | .outward i => .inr (.inl ((next f).symm i))
  | .inward i => .inr (.inl i)
  | .forward _ => .inr (.inr ())
  | .backward i => .inr (.inl i)

private theorem faceAt_step (d : Dart f) : faceAt f ((map f).facePerm d) = faceAt f d := by
  cases d with
  | old d =>
    by_cases h : M.face d = f
    · rw [old_facePerm f ⟨d,h⟩]
      simp [faceAt, h]
    · rw [old_facePerm_of_other f d h]
      simp [faceAt, h]
  | outward i => rfl
  | inward i => simp [faceAt, i.property]
  | forward i => rfl
  | backward i => rfl

private theorem old_face_relation {a b : D} (ha : M.face a ≠ f) (h : M.face a = M.face b) :
    (map f).face (.old a) = (map f).face (.old b) := by
  obtain ⟨m, rfl⟩ := (M.face_eq_iff.mp h).exists_nat_pow_eq
  clear h
  apply (map f).face_eq_iff.mpr
  refine ⟨(m : ℤ), ?_⟩
  rw [zpow_natCast]
  have hf (n : ℕ) : M.face ((M.facePerm ^ n) a) = M.face a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.face_facePerm, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    exact old_facePerm_of_other f _ ((hf m).trans_ne ha)

omit [Fintype D] in
private theorem next_sameCycle (i j : Corner f) : (next f).SameCycle i j :=
  (sameCycle_subtypePerm (h := fun d => by simp [M.face_facePerm])).mpr
    (M.face_eq_iff.mp (i.property.trans j.property.symm))

private theorem new_face_relation (i j : Corner f) :
    (map f).face (.forward i) = (map f).face (.forward j) :=
  (map f).face_eq_iff.mpr ((next_sameCycle f i j).map (g := Dart.forward) (fun _ => rfl))

private def cornerRoot : Corner f :=
  ⟨(M.face_surjective f).choose, (M.face_surjective f).choose_spec⟩

private def faceRep : OtherFace f ⊕ (Corner f ⊕ Unit) → (map f).Face
  | .inl g => (map f).face (.old (M.face_surjective g.val).choose)
  | .inr (.inl i) => (map f).face (.old i.val)
  | .inr (.inr _) => (map f).face (.forward (cornerRoot f))

/-- Replace the old face by a band of quadrilaterals and the new rim face. -/
@[no_expose] def faceEquiv : (map f).Face ≃ OtherFace f ⊕ (Corner f ⊕ Unit) where
  toFun := Quotient.lift (faceAt f) (fun a b (h : (map f).facePerm.SameCycle a b) =>
    h.apply_eq_of_apply_eq (faceAt_step f))
  invFun := faceRep f
  left_inv := by
    intro x
    obtain ⟨d, rfl⟩ := (map f).face_surjective x
    change faceRep f (faceAt f d) = _
    cases d with
    | old d =>
      by_cases h : M.face d = f
      · simp [faceAt, faceRep, h]
      · simp only [faceAt, h, dite_false, faceRep]
        have hr := (M.face_surjective (M.face d)).choose_spec
        exact old_face_relation f (hr.trans_ne h) hr
    | outward i =>
      change (map f).face (.old ((next f).symm i).val) = _
      have h := (map f).face_facePerm (.old ((next f).symm i).val)
      rw [old_facePerm, Equiv.apply_symm_apply] at h
      exact h.symm
    | inward i => exact (map f).face_facePerm (.inward i)
    | backward i =>
      exact ((map f).face_facePerm (.inward i)).trans ((map f).face_facePerm (.backward i))
    | forward i => exact new_face_relation f _ _
  right_inv := by
    rintro (g | (i | i))
    · have h := (M.face_surjective g.val).choose_spec
      change faceAt f (.old (M.face_surjective g.val).choose) = _
      simp [faceAt, h, g.property]
    · change faceAt f (.old i.val) = _
      simp [faceAt, i.property]
    · cases i
      rfl

private def dartEquiv : Dart f ≃ D ⊕ (Corner f ⊕ (Corner f ⊕ (Corner f ⊕ Corner f))) where
  toFun
    | .old d => .inl d
    | .outward d => .inr (.inl d)
    | .inward d => .inr (.inr (.inl d))
    | .forward d => .inr (.inr (.inr (.inl d)))
    | .backward d => .inr (.inr (.inr (.inr d)))
  invFun
    | .inl d => .old d
    | .inr (.inl d) => .outward d
    | .inr (.inr (.inl d)) => .inward d
    | .inr (.inr (.inr (.inl d))) => .forward d
    | .inr (.inr (.inr (.inr d))) => .backward d
  left_inv := by intro d; cases d <;> rfl
  right_inv := by rintro (d | (d | (d | (d | d)))) <;> rfl

theorem sphere (hM : M.Sphere) : (map f).Sphere := by
  have hv : (map f).vertexCount = M.vertexCount + Fintype.card (Corner f) := by
    rw [(map f).vertexCount_eq, Fintype.card_congr (vertexEquiv f), Fintype.card_sum, M.vertexCount_eq]
  have he : (map f).edgeCount = M.edgeCount + 2 * Fintype.card (Corner f) := by
    have hc := (map f).card_darts
    rw [Fintype.card_congr (dartEquiv f)] at hc
    simp only [Fintype.card_sum, M.card_darts] at hc
    omega
  have hf : (map f).faceCount = M.faceCount + Fintype.card (Corner f) := by
    rw [(map f).faceCount_eq, Fintype.card_congr (faceEquiv f), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_subtype_compl (fun g : M.Face => g = f),
      Fintype.card_subtype_eq, M.faceCount_eq]
    have h : 0 < Fintype.card M.Face := Fintype.card_pos_iff.mpr ⟨f⟩
    omega
  refine ⟨connected f hM.1, ?_⟩
  have old := hM.2
  unfold RotationSystem.Euler at old ⊢
  rw [hv, he, hf]
  push_cast
  linarith

def erase : (map f).Vertex → M.Vertex :=
  Sum.elim id (M.tail ∘ Subtype.val) ∘ vertexEquiv f

@[simp] theorem erase_old (d : D) : erase f ((map f).tail (.old d)) = M.tail d := (rfl)

@[simp] theorem erase_forward (i : Corner f) : erase f ((map f).tail (.forward i)) = M.tail i.val := (rfl)

private theorem radial_adj (i : Corner f) :
    (map f).underlyingGraph.Adj (oldVertex f (M.tail i.val)) ((map f).tail (.inward i)) := by
  have he : oldVertex f (M.tail i.val) = (map f).tail (.outward i) :=
    ((map f).tail_rot (.outward i)).trans rfl
  refine ⟨?_, .outward i, he.symm, rfl⟩
  intro h
  have h' := congrArg (vertexEquiv f) (he.symm.trans h)
  change Sum.inl (M.tail i.val) = Sum.inr i at h'
  contradiction

theorem branches : Branches (map f).underlyingGraph M.underlyingGraph (erase f) where
  onto := by
    intro x
    obtain ⟨d, rfl⟩ := M.tail_surjective x
    exact ⟨(map f).tail (.old d), rfl⟩
  lift := by
    rintro a b ⟨hne,d,rfl,rfl⟩
    have hn : (map f).tail (.old d) ≠ (map f).head (.old d) :=
      fun h => hne (congrArg (erase f) h)
    exact ⟨(map f).tail (.old d), (map f).head (.old d), ⟨hn,.old d,rfl,rfl⟩, rfl, rfl⟩
  connected := by
    intro g hg a b he
    have hp (x : (map f).Vertex) : g x = g (oldVertex f (erase f x)) := by
      obtain ⟨x, rfl⟩ := (vertexEquiv f).symm.surjective x
      cases x with
      | inl x =>
        obtain ⟨d, rfl⟩ := M.tail_surjective x
        rfl
      | inr i =>
        change g ((map f).tail (.inward i)) = g (oldVertex f (M.tail i.val))
        exact (hg _ _ (radial_adj f i) rfl).symm
    exact (hp a).trans ((congrArg (g ∘ oldVertex f) he).trans (hp b).symm)

def oldFront {k : ℕ} (P : M.Front k) (h : ∀ i, M.face (P.dart i) ≠ f) : (map f).Front k where
  sphere := sphere f P.sphere
  length := P.length
  dart := P.dart.trans ⟨Dart.old, fun _ _ he => Dart.old.inj he⟩
  next_dart := by
    intro i j hij
    change (map f).facePerm (.old (P.dart i)) = .old (P.dart j)
    rw [old_facePerm_of_other f _ (h i), P.next_dart i j hij]
  inj := by
    intro i j he
    exact P.inj (congrArg (erase f) he)

def newFront {j : ℕ} (s : M.Sphere) (r : Fin j ≃ Corner f) (h : 3 ≤ j)
    (step : ∀ i t : Fin j, i.val + 1 = t.val → next f (r i) = r t) : (map f).Front j where
  sphere := sphere f s
  length := h
  dart := r.toEmbedding.trans ⟨Dart.forward, fun _ _ e => Dart.forward.inj e⟩
  next_dart := by
    intro a b hab
    change (map f).facePerm (.forward (r a)) = .forward (r b)
    rw [forward_facePerm, step a b hab]
  inj := by
    intro a b h
    have he := congrArg (vertexEquiv f) h
    exact r.injective (Sum.inr.inj he)

end Collar
end FiveMinus.PlaneMap.RotationSystem

namespace FiveMinus.RimExterior
open PlaneMap PlaneMap.RotationSystem
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {k j a : ℕ}
  {K : SimpleGraph (Fin j)} (E : RimExterior k K (Fin k ⊕ Fin a))

/-- Expose a possibly repeated inner facial walk by adding a collar and contracting its
radial edges back to their original names. -/
def Annulus.ofFaceWalk (P : M.Front k) (f : M.Face) (h : ∀ i, M.face (P.dart i) ≠ f)
    (r : Fin j ≃ Collar.Corner f) (hj : 3 ≤ j)
    (step : ∀ i t : Fin j, i.val + 1 = t.val → Collar.next f (r i) = r t)
    (label : M.Vertex → Fin k ⊕ Fin a) (B : Branches M.underlyingGraph (components E.outside.neqs) label)
    (outer_eq : ∀ i, label (P.boundaryVertex i) = .inl i)
    (inner_eq : ∀ i, label (M.tail (r i.rev).val) = E.inner i) : E.Annulus.{u} where
  D := Collar.Dart f
  M := Collar.map f
  outer := Collar.oldFront f P h
  inner := Collar.newFront f P.sphere r hj step
  dis := by intro i t; nofun
  label := label ∘ Collar.erase f
  branches := (Collar.branches f).comp B
  outer_eq i := by
    change label (Collar.erase f ((Collar.map f).tail (.old (P.dart i)))) = .inl i
    rw [Collar.erase_old]
    exact outer_eq i
  inner_eq i := by
    change label (Collar.erase f ((Collar.map f).tail (.forward (r i.rev)))) = E.inner i
    rw [Collar.erase_forward]
    exact inner_eq i

end FiveMinus.RimExterior
