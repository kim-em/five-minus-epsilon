module

public import FiveMinus.PlaneMapSkeleton

@[expose] public section

/-! Face fillings of an embedded skeleton. Their face sets partition the host. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

/-- Walk around a face or cross an edge absent from the skeleton. -/
inductive FillingStep : D → D → Prop
  | face (d : D) : FillingStep d (M.facePerm d)
  | discarded (d : D) (hd : d ∉ S.darts) : FillingStep d (M.rev d)

abbrev FillingReach := Relation.EqvGen S.FillingStep

omit [Fintype D] in
theorem preserves_of_fillingReach {A : Type*} (f : D → A)
    (hf : ∀ a b, S.FillingStep a b → f a = f b) {a b : D} (h : S.FillingReach a b) :
    f a = f b := by
  induction h with
  | rel a b h => exact hf a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype D] in
/-- Each host dart reaches a retained dart without crossing a retained edge. -/
theorem reaches_retained (hM : M.Connected) (a : S.Dart) (d : D) :
    ∃ b : S.Dart, S.FillingReach d b.val := by
  let hits (d : D) : Prop := ∃ b : S.Dart, S.FillingReach d b.val
  have ofReach {x y : D} (h : S.FillingReach x y) : hits y = hits x := by
    apply propext
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Relation.EqvGen.trans _ _ _ h hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Relation.EqvGen.trans _ _ _ h.symm hz⟩
  have face (d : D) : hits (M.facePerm d) = hits d :=
    ofReach (Relation.EqvGen.rel _ _ (.face d))
  have rev (d : D) : hits (M.rev d) = hits d := by
    by_cases h : d ∈ S.darts
    · exact propext (iff_of_true ⟨⟨M.rev d, (S.rev_mem d).mpr h⟩, .refl _⟩
        ⟨⟨d, h⟩, .refl _⟩)
    · exact ofReach (Relation.EqvGen.rel _ _ (.discarded d h))
  have rot (d : D) : hits (M.rot d) = hits d := by
    simpa only [facePerm, Perm.mul_apply, M.rev_invol d] using (face (M.rev d)).trans (rev d)
  change hits d
  exact (M.eq_of_sameComponent (f := hits) rot rev (hM a.val d)) ▸ (⟨a, .refl _⟩ : hits a.val)

section Side

variable (f : S.map.Face) (simple : S.map.SimpleFace f) (length : 3 ≤ S.map.perimeter f)

private abbrev boundary := S.faceCycle f simple length

variable (i : S.FaceDarts f)

private def fillingDart (d : D) : Prop :=
  (S.boundary f simple length).cut.component (.inl d) =
    (S.boundary f simple length).cut.component ((S.boundary f simple length).rightRim i)

private theorem forward_retained (d : D) :
    d ∈ Set.range (S.boundary f simple length).forward → d ∈ S.darts := by
  rintro ⟨j, rfl⟩
  exact j.val.property

private theorem forward_iff (d : S.Dart) :
    d.val ∈ Set.range (S.boundary f simple length).forward ↔ S.map.face d = f := by
  constructor
  · rintro ⟨j, hj⟩
    have h : j.val = d := Subtype.ext hj
    exact h ▸ j.property
  · exact fun h => ⟨⟨d, h⟩, rfl⟩

private theorem fillingDart_face (d : D) :
    S.fillingDart f simple length i (M.facePerm d) = S.fillingDart f simple length i d := by
  unfold fillingDart
  let C := S.boundary f simple length
  have h := C.cut.component_eq_facePerm (.inl d)
  rw [C.facePerm_cut, C.cutFace_old] at h
  rw [h]

private theorem fillingDart_rev_of_offBoundary (d : D)
    (h₁ : d ∉ Set.range (S.boundary f simple length).forward)
    (h₂ : M.rev d ∉ Set.range (S.boundary f simple length).forward) :
    S.fillingDart f simple length i (M.rev d) = S.fillingDart f simple length i d := by
  unfold fillingDart
  let C := S.boundary f simple length
  have h := C.cut.component_eq_rev (.inl d)
  change C.cut.component (C.cutRev (.inl d)) = _ at h
  rw [C.cutRev_other h₁ h₂] at h
  rw [h]

private theorem fillingDart_of_fillingReach {a b : D} (h : S.FillingReach a b) :
    S.fillingDart f simple length i a = S.fillingDart f simple length i b := by
  apply S.preserves_of_fillingReach _ _ h
  intro a b h'
  cases h' with
  | face => exact (S.fillingDart_face f simple length i a).symm
  | discarded hd =>
      exact (S.fillingDart_rev_of_offBoundary f simple length i a
        (mt (S.forward_retained f simple length a) hd)
        (mt (S.forward_retained f simple length (M.rev a)) (mt (S.rev_mem a).mp hd))).symm

private theorem fillingDart_skeletonFace (d : S.Dart) :
    S.fillingDart f simple length i (S.map.facePerm d).val = S.fillingDart f simple length i d.val := by
  unfold fillingDart
  rw [S.cut_component_facePerm _ (fun j => j.val.property)]

private theorem fillingDart_forward (j : S.FaceDarts f) :
    S.fillingDart f simple length i j.val.val := by
  let C := S.boundary f simple length
  exact (C.cut_component_forward j).trans
    (C.cut.same_component_of_sameFace (C.rightRim_sameFace j i))

private theorem not_fillingDart_reverse (hM : M.Sphere) (j : S.FaceDarts f) :
    ¬ S.fillingDart f simple length i (M.rev j.val.val) := by
  let C := S.boundary f simple length
  intro h
  exact C.cut_separates hM j i ((C.cut_component_reverse j).symm.trans h)

private theorem fillingDart_retained (hM : M.Sphere) (hS : S.map.Connected) (d : S.Dart) :
    S.fillingDart f simple length i d.val ↔ S.map.face d = f := by
  let mark (a : S.Dart) : Prop := S.fillingDart f simple length i a.val ∧ S.map.face a ≠ f
  have face (a : S.Dart) : mark (S.map.facePerm a) = mark a := by
    unfold mark
    rw [S.fillingDart_skeletonFace, S.map.face_facePerm]
  have rev (a : S.Dart) : mark (S.map.rev a) = mark a := by
    by_cases h₁ : S.map.face a = f
    · have h₂ := S.not_fillingDart_reverse f simple length i hM ⟨a, h₁⟩
      exact propext (iff_of_false (fun ha => h₂ ha.1) (fun ha => ha.2 h₁))
    · by_cases h₂ : S.map.face (S.map.rev a) = f
      · have h₃ := S.not_fillingDart_reverse f simple length i hM ⟨S.map.rev a, h₂⟩
        have h : ¬ S.fillingDart f simple length i a.val := by
          simpa only [S.rev_val, M.rev_invol a.val] using h₃
        exact propext (iff_of_false (fun ha => ha.2 h₂) (fun ha => h ha.1))
      · unfold mark
        rw [S.rev_val, S.fillingDart_rev_of_offBoundary f simple length i a.val
          (mt (S.forward_iff f simple length a).mp h₁)
          (mt (S.forward_iff f simple length (S.map.rev a)).mp h₂)]
        exact propext (and_congr_right (fun _ => iff_of_true h₂ h₁))
  have rot (a : S.Dart) : mark (S.map.rot a) = mark a := by
    simpa only [facePerm, Perm.mul_apply, (S.map.rev_invol a)] using (face (S.map.rev a)).trans (rev a)
  constructor
  · intro h
    by_contra hne
    have he := S.map.eq_of_sameComponent (f := mark) rot rev (hS d i.val)
    exact ((he ▸ (⟨h, hne⟩ : mark d)) : mark i.val).2 i.property
  · exact fun h => S.fillingDart_forward f simple length i ⟨d, h⟩

end Side

/-- The connected retained graph has simple face boundaries. -/
structure Facial : Prop where
  nonempty : Nonempty S.Dart
  connected : S.map.Connected
  simple : ∀ f, S.map.SimpleFace f
  length : ∀ f, 3 ≤ S.map.perimeter f

namespace Facial

variable {S} (hS : S.Facial)

def fillingCycle (f : S.map.Face) : M.Cycle (S.FaceDarts f) :=
  S.faceCycle f (hS.simple f) (hS.length f)

def fillingIndex (f : S.map.Face) : S.FaceDarts f :=
  ⟨(S.map.face_surjective f).choose, (S.map.face_surjective f).choose_spec⟩

def fillingMap (f : S.map.Face) :=
  (hS.fillingCycle f).rightSide (fillingIndex f)

def filling (hM : M.Sphere) (f : S.map.Face) : (hS.fillingMap f).Disc :=
  (hS.fillingCycle f).rightDisc hM (fillingIndex f)

theorem filling_rimLength (hM : M.Sphere) (f : S.map.Face) :
    (hS.filling hM f).rimLength = S.map.perimeter f :=
  (hS.fillingCycle f).rightSide_perimeter (fillingIndex f)

def representative (hM : M.Sphere) (d : D) : S.Dart :=
  (S.reaches_retained hM.1 (Classical.choice hS.nonempty) d).choose

private theorem reach_representative (hM : M.Sphere) (d : D) :
    S.FillingReach d (hS.representative hM d).val :=
  (S.reaches_retained hM.1 (Classical.choice hS.nonempty) d).choose_spec

include hS in
private theorem face_eq_of_reach_retained (hM : M.Sphere) (a b : S.Dart)
    (h : S.FillingReach a.val b.val) : S.map.face a = S.map.face b := by
  let f := S.map.face b
  let i : S.FaceDarts f := ⟨b, rfl⟩
  have hconst := S.fillingDart_of_fillingReach f (hS.simple f) (hS.length f) i h
  exact (S.fillingDart_retained f (hS.simple f) (hS.length f) i hM hS.connected a).mp
    (hconst.symm ▸ S.fillingDart_forward f (hS.simple f) (hS.length f) i i)

/-- The skeleton face whose filling contains the given host face. -/
def faceOwner (hM : M.Sphere) : M.Face → S.map.Face :=
  Quotient.lift (fun d => S.map.face (hS.representative hM d)) (fun a b h => by
    have reach : S.FillingReach a b := by
      obtain ⟨k, rfl⟩ := h
      let q : Setoid D := Relation.EqvGen.setoid S.FillingStep
      let g : D → Quotient q := Quotient.mk q
      have hg (x : D) : g (M.facePerm x) = g x :=
        (Quotient.sound (Relation.EqvGen.rel _ _ (.face x))).symm
      have hk : M.facePerm.SameCycle a ((M.facePerm ^ k) a) := ⟨k, rfl⟩
      exact Quotient.exact (hk.apply_eq_of_apply_eq hg)
    exact hS.face_eq_of_reach_retained hM _ _ (Relation.EqvGen.trans _ _ _
      (hS.reach_representative hM a).symm
      (Relation.EqvGen.trans _ _ _ reach (hS.reach_representative hM b))))

theorem faceOwner_retained (hM : M.Sphere) (a : S.Dart) :
    hS.faceOwner hM (M.face a.val) = S.map.face a :=
  hS.face_eq_of_reach_retained hM _ _ (hS.reach_representative hM a.val).symm

theorem faceOwner_eq_of_reach (hM : M.Sphere) {a b : D} (h : S.FillingReach a b) :
    hS.faceOwner hM (M.face a) = hS.faceOwner hM (M.face b) :=
  hS.face_eq_of_reach_retained hM _ _ (Relation.EqvGen.trans _ _ _
    (hS.reach_representative hM a).symm
    (Relation.EqvGen.trans _ _ _ h (hS.reach_representative hM b)))

theorem faceOwner_eq_iff (hM : M.Sphere) (f : S.map.Face) (F : M.Face) :
    hS.faceOwner hM F = f ↔
      (hS.fillingCycle f).faceComponent F =
        (hS.fillingCycle f).cut.component ((hS.fillingCycle f).rightRim (fillingIndex f)) := by
  obtain ⟨d, rfl⟩ := M.face_surjective F
  change S.map.face (hS.representative hM d) = f ↔
    S.fillingDart f (hS.simple f) (hS.length f) (fillingIndex f) d
  rw [S.fillingDart_of_fillingReach f (hS.simple f) (hS.length f) (fillingIndex f)
    (hS.reach_representative hM d)]
  exact (S.fillingDart_retained f (hS.simple f) (hS.length f) (fillingIndex f)
    hM hS.connected _).symm

theorem filling_area (hM : M.Sphere) (f : S.map.Face) :
    (hS.filling hM f).area = (Finset.univ.filter (fun F => hS.faceOwner hM F = f)).card := by
  change ((hS.fillingCycle f).rightDisc hM (fillingIndex f)).area = _
  rw [(hS.fillingCycle f).right_area_eq_faceCount hM]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS.faceOwner_eq_iff]

theorem filling_area_sum (hM : M.Sphere) :
    (∑ f, (hS.filling hM f).area) = M.faceCount := by
  rw [M.faceCount_eq, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (hS.faceOwner hM)),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro f _
  rw [hS.filling_area, Fintype.card_subtype]

theorem filling_area_sum_selected (hM : M.Sphere) (faces : Finset S.map.Face) :
    (∑ f ∈ faces, (hS.filling hM f).area) =
      (Finset.univ.filter (fun f => hS.faceOwner hM f ∈ faces)).card := by
  simp only [hS.filling_area, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : hS.faceOwner hM f ∈ faces
  · rw [Finset.sum_eq_single (hS.faceOwner hM f)]
    · simp only [ite_eq_left h, ite_true]
    · intro x _ hx
      simp [hx.symm]
    · exact fun hn => (hn h).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x hx
    rw [ite_eq_right (show hS.faceOwner hM f ≠ x from fun he => h (he.symm ▸ hx))]

end Facial

section Outside

variable (P : M.Disc)
variable (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)

/-- A retained dart on the same outside face as the host. -/
def outsideDart : S.Dart :=
  ⟨(M.face_surjective P.outside).choose, keeps _ (M.face_surjective P.outside).choose_spec⟩

def outsideFace : S.map.Face := S.map.face (S.outsideDart P keeps)

include keeps in
private theorem onOutside_of_reach {a b : D} (h : S.FillingReach a b) :
    (M.face a = P.outside) = (M.face b = P.outside) := by
  apply S.preserves_of_fillingReach _ _ h
  intro x y h
  cases h with
  | face => rw [M.face_facePerm]
  | discarded hx =>
      exact propext (iff_of_false (fun h => hx (keeps x h))
        (fun h => hx ((S.rev_mem x).mp (keeps (M.rev x) h))))

private theorem retained_outside_of_owner (d : S.Dart)
    (h : S.map.face d = S.outsideFace P keeps) : M.face d.val = P.outside := by
  have hh := S.map.face_eq_iff.mp h
  let g (a : S.Dart) : Prop := M.face a.val = P.outside
  have hg (a : S.Dart) : g (S.map.facePerm a) = g a := by
    apply propext
    constructor
    · intro ha
      set b := S.map.facePerm a
      have hb : M.face b.val = P.outside := ha
      have hret : M.facePerm.symm b.val ∈ S.darts := by
        apply keeps
        exact (M.face_facePerm (M.facePerm.symm b.val)).symm.trans
          ((congrArg M.face (Equiv.apply_symm_apply M.facePerm b.val)).trans hb)
      let c : S.Dart := ⟨M.facePerm.symm b.val, hret⟩
      have hc : S.map.facePerm c = b := by
        apply Subtype.ext
        have hm : M.facePerm c.val ∈ S.darts := by
          simpa only [c, Equiv.apply_symm_apply] using b.property
        rw [S.facePerm_val_of_retained c hm]
        exact Equiv.apply_symm_apply _ _
      have he : c = a := S.map.facePerm.injective hc
      change M.face a.val = P.outside
      rw [← he]
      exact (M.face_facePerm c.val).symm.trans (by simpa only [c, Equiv.apply_symm_apply] using hb)
    · intro ha
      have hret : M.facePerm a.val ∈ S.darts := keeps _ ((M.face_facePerm a.val).trans ha)
      change M.face (S.map.facePerm a).val = P.outside
      rw [S.facePerm_val_of_retained a hret, M.face_facePerm]
      exact ha
  have he := hh.apply_eq_of_apply_eq hg
  change g d
  rw [he]
  exact (M.face_surjective P.outside).choose_spec

namespace Facial

variable {S} (hS : S.Facial)

include hS in
private theorem owner_of_retained_outside (d : S.Dart) (h : M.face d.val = P.outside) :
    S.map.face d = S.outsideFace P keeps := by
  rw [← hS.faceOwner_retained P.sphere d, h]
  exact (M.face_surjective P.outside).choose_spec ▸
    hS.faceOwner_retained P.sphere (S.outsideDart P keeps)

theorem faceOwner_outside_iff (F : M.Face) :
    hS.faceOwner P.sphere F = S.outsideFace P keeps ↔ F = P.outside := by
  obtain ⟨d, rfl⟩ := M.face_surjective F
  constructor
  · intro h
    have hh := S.retained_outside_of_owner P keeps _ h
    exact (S.onOutside_of_reach P keeps (hS.reach_representative P.sphere d)).symm ▸ hh
  · intro h
    exact (hS.faceOwner_retained P.sphere ⟨d, keeps d h⟩).trans
      (hS.owner_of_retained_outside P keeps ⟨d, keeps d h⟩ h)

include hS in
theorem outside_perimeter :
    S.map.perimeter (S.outsideFace P keeps) = P.rimLength := by
  apply Fintype.card_congr
  refine
    { toFun := fun a => ⟨a.val.val, S.retained_outside_of_owner P keeps a.val a.property⟩
      invFun := fun a => ⟨⟨a.val, keeps _ a.property⟩,
        hS.owner_of_retained_outside P keeps ⟨a.val, keeps _ a.property⟩ a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem outside_filling_area :
    (hS.filling P.sphere (S.outsideFace P keeps)).area = 1 := by
  rw [hS.filling_area, show Finset.univ.filter (fun F =>
    hS.faceOwner P.sphere F = S.outsideFace P keeps) = {P.outside} by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hS.faceOwner_outside_iff P keeps], Finset.card_singleton]

theorem filling_triangulated (hP : P.Triangulated) {f : S.map.Face}
    (hf : f ≠ S.outsideFace P keeps) : (hS.filling P.sphere f).Triangulated := by
  apply (hS.fillingCycle f).rightDisc_triangulated_of
  intro F hF
  apply hP F (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
  intro he
  subst F
  exact hf (((hS.faceOwner_eq_iff P.sphere f P.outside).mpr hF).symm.trans
    ((hS.faceOwner_outside_iff P keeps P.outside).mpr rfl))

end Facial

end Outside

end FiveMinus.PlaneMap.RotationSystem.Retained
