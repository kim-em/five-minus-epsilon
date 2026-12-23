module

public import FiveMinus.PlaneMapSkeleton
public import FiveMinus.Smoothing

@[expose] public section

/-! Intact faces and outer walks of the graph remaining after a deletion. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained
open Equiv Equiv.Perm Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

def intact : Finset M.Face := univ.filter fun f => ∀ d, M.face d = f → d ∈ S.darts

theorem mem_intact (f : M.Face) : f ∈ S.intact ↔ ∀ d, M.face d = f → d ∈ S.darts := by
  simp [intact]

def outer : Finset S.map.Face := univ.filter fun f =>
  ∃ d : S.Dart, S.map.face d = f ∧ M.facePerm d.val ∉ S.darts

theorem mem_outer (f : S.map.Face) : f ∈ S.outer ↔
    ∃ d : S.Dart, S.map.face d = f ∧ M.facePerm d.val ∉ S.darts := by
  simp [outer]

theorem old_of_intact (a b : S.Dart) (ha : M.face a.val ∈ S.intact) :
    S.map.face a = S.map.face b ↔ M.face a.val = M.face b.val := by
  have step (n : ℕ) : ((S.map.facePerm ^ n) a).val = (M.facePerm ^ n) a.val ∧
      M.face ((S.map.facePerm ^ n) a).val = M.face a.val := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,S.facePerm_val_of_retained _
        ((S.mem_intact _).mp ha _ ((M.face_facePerm _).trans ih.2))]
      exact ⟨congrArg M.facePerm ih.1,(M.face_facePerm _).trans ih.2⟩
  rw [S.map.face_eq_iff,M.face_eq_iff]
  constructor
  · intro h
    obtain ⟨n,_,_,hn⟩ := h.exists_pow_eq S.map.facePerm
    exact ⟨n,by rw [zpow_natCast,← (step n).1,hn]⟩
  · intro h
    obtain ⟨n,_,_,hn⟩ := h.exists_pow_eq M.facePerm
    exact ⟨n,by rw [zpow_natCast]; exact Subtype.ext ((step n).1.trans hn)⟩

theorem not_outer (a : S.Dart) (ha : M.face a.val ∈ S.intact) :
    S.map.face a ∉ S.outer := by
  intro h
  obtain ⟨b,hb,bad⟩ := (S.mem_outer _).mp h
  exact bad ((S.mem_intact _).mp ha _ ((M.face_facePerm _).trans
    ((S.old_of_intact a b ha).mp hb.symm).symm))

def intactDart (f : ↥S.intact) : S.Dart :=
  ⟨(M.face_surjective f.val).choose,(S.mem_intact _).mp f.property _
    (M.face_surjective f.val).choose_spec⟩

@[simp] theorem intactDart_face (f : ↥S.intact) : M.face (S.intactDart f).val = f.val :=
  (M.face_surjective f.val).choose_spec

def intactFace : ↥S.intact ↪ S.map.Face where
  toFun f := S.map.face (S.intactDart f)
  inj' := by
    intro f g e
    have hf : M.face (S.intactDart f).val ∈ S.intact := by rw [S.intactDart_face]; exact f.property
    exact Subtype.ext (by simpa using
      (S.old_of_intact (S.intactDart f) (S.intactDart g) hf).mp e)

theorem intactFace_iff (f : ↥S.intact) (a : S.Dart) :
    S.intactFace f = S.map.face a ↔ f.val = M.face a.val := by
  have hf : M.face (S.intactDart f).val ∈ S.intact := by rw [S.intactDart_face]; exact f.property
  exact (S.old_of_intact _ _ hf).trans (by rw [S.intactDart_face])

theorem intactFace_not_outer (f : ↥S.intact) : S.intactFace f ∉ S.outer :=
  S.not_outer _ (by rw [S.intactDart_face]; exact f.property)

theorem intact_le : S.intact.card + S.outer.card ≤ S.map.faceCount := by
  have hd : Disjoint (univ.map S.intactFace) S.outer := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨f,_,rfl⟩ := mem_map.mp hx
    exact S.intactFace_not_outer f
  have h := card_le_univ (univ.map S.intactFace ∪ S.outer)
  rwa [card_union_of_disjoint hd,card_map,card_univ,Fintype.card_coe,← S.map.faceCount_eq] at h

theorem outer_exists (conn : M.Connected) (lost : ∃ d, d ∉ S.darts) (c : S.map.Component) :
    ∃ d : S.Dart, S.map.component d = c ∧ M.facePerm d.val ∉ S.darts := by
  by_contra! no
  let P (x : D) := ∃ h : x ∈ S.darts, S.map.component ⟨x,h⟩ = c
  have step (x : D) (hx : P x) : P (M.facePerm x) := by
    obtain ⟨h,e⟩ := hx
    let d : S.Dart := ⟨x,h⟩
    have eq := S.facePerm_val_of_retained d (no d e)
    change P (M.facePerm d.val)
    rw [← eq]
    exact ⟨(S.map.facePerm d).property,(S.map.component_eq_facePerm d).trans e⟩
  have face (x : D) : P (M.facePerm x) = P x := by
    apply propext
    refine ⟨?_,step x⟩
    intro h
    obtain ⟨n,lo,hi,hn⟩ := ((SameCycle.refl M.facePerm x).apply_left).exists_pow_eq M.facePerm
    rw [← hn]
    clear hn lo hi
    induction n with
    | zero => exact h
    | succ n ih => rw [pow_succ',mul_apply]; exact step _ ih
  have rev (x : D) : P (M.rev x) = P x := by
    have sub (a : D) : P a → P (M.rev a) := by
      rintro ⟨h,e⟩
      exact ⟨(S.rev_mem a).mpr h,(S.map.component_eq_rev ⟨a,h⟩).trans e⟩
    exact propext ⟨fun h => M.rev_invol x ▸ sub _ h,sub x⟩
  have rot (x : D) : P (M.rot x) = P x := by
    have he := (face (M.rev x)).trans (rev x)
    rwa [facePerm,Perm.mul_apply,M.rev_invol] at he
  obtain ⟨x,hx⟩ := lost
  obtain ⟨d,rfl⟩ := S.map.component_surjective c
  exact hx ((M.eq_of_sameComponent rot rev (conn d.val x)).mp ⟨d.property,rfl⟩).choose

theorem components_le_outer (conn : M.Connected) (lost : ∃ d, d ∉ S.darts) :
    Fintype.card S.map.Component ≤ S.outer.card := by
  choose d hd bad using S.outer_exists conn lost
  let f (c : S.map.Component) : ↥S.outer :=
    ⟨S.map.face (d c),(S.mem_outer _).mpr ⟨d c,rfl,bad c⟩⟩
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro c e h
  have eq : S.map.face (d c) = S.map.face (d e) := congrArg Subtype.val h
  exact (hd c).symm.trans ((S.map.same_component_of_sameFace (S.map.face_eq_iff.mp eq)).trans (hd e))

end FiveMinus.PlaneMap.RotationSystem.Retained
