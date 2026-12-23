module

public import FiveMinus.MillerCapped
public import FiveMinus.MillerRim
public import FiveMinus.MillerUncap
public import FiveMinus.PlaneMapNumberedFillings
public import FiveMinus.PlaneMapRetainedFaces

@[expose] public section

/-! Fillings of the union of a capped separator and the old boundary. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap Equiv
open RotationSystem.Retained
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D}

private theorem same_owner_same_side (hs : M.Sphere) {S : M.Retained} (hS : S.Facial)
    {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) (he : ∀ j, C.forward j ∈ S.darts)
    {F G : M.Face} (hfg : hS.faceOwner hs F = hS.faceOwner hs G) :
    (F ∈ leftFaces M C i) = (G ∈ leftFaces M C i) := by
  obtain ⟨d, rfl⟩ := M.face_surjective F
  obtain ⟨e, rfl⟩ := M.face_surjective G
  obtain ⟨a, ha⟩ := S.reaches_retained hs.1 (Classical.choice hS.nonempty) d
  obtain ⟨b, hb⟩ := S.reaches_retained hs.1 (Classical.choice hS.nonempty) e
  have hlabel {d e : D} (h : S.FillingReach d e) :
      (M.face d ∈ leftFaces M C i) = (M.face e ∈ leftFaces M C i) := by
    apply S.preserves_of_fillingReach (fun d => M.face d ∈ leftFaces M C i) _ h
    intro x y hxy
    cases hxy with
    | face => rw [M.face_facePerm]
    | discarded hx =>
      rename_i x
      by_contra hn
      obtain ⟨j, hj⟩ := (cut_edge_iff M C hs i x).mp hn
      change M.edge (C.forward j) = M.edge x at hj
      rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp hj) with hd | hd
      · exact hx (hd ▸ he j)
      · exact hx ((S.rev_mem x).mp (hd ▸ he j))
  have hab : S.map.face a = S.map.face b := by
    rw [← hS.faceOwner_retained hs, ← hS.faceOwner_retained hs,
      ← hS.faceOwner_eq_of_reach hs ha, ← hS.faceOwner_eq_of_reach hs hb, hfg]
  have hcomp := S.cut_component_of_same_face C he hab
  have hc : (M.face a.val ∈ leftFaces M C i) = (M.face b.val ∈ leftFaces M C i) :=
    congrArg (· = C.cut.component (C.leftRim i)) hcomp
  exact (hlabel ha).trans (hc.trans (hlabel hb).symm)

private theorem same_owner_same_region (hm : SimplePrimal M) (hs : M.Sphere) {S : M.Retained} (hS : S.Facial)
    {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) (he : ∀ j, C.forward j ∈ S.darts)
    (U : Set M.Face) (hu : cycleGraph M C = boundary M U)
    {F G : M.Face} (hfg : hS.faceOwner hs F = hS.faceOwner hs G) :
    (F ∈ U) = (G ∈ U) := by
  have heq : boundary M (leftFaces M C i) = boundary M U :=
    (cycleGraph_boundary hm hs C i).symm.trans hu
  have he := same_owner_same_side hs hS C i he hfg
  rcases (boundary_eq_iff M hs.1 hm).mp heq with h | h
  · rwa [h] at he
  · rw [h] at he
    exact propext (not_iff_not.mp (Iff.of_eq he))

/-- A marked left disc cut out by a cycle of the original map. -/
abbrev NumberedDisc (M : RotationSystem D) :=
  Σ k : ℕ, M.Cycle (Fin k) × Fin k

def numberedArea (hs : M.Sphere) (d : NumberedDisc M) : ℕ := (d.2.1.leftDisc hs d.2.2).area
def numberedRim (hs : M.Sphere) (d : NumberedDisc M) : ℕ := (d.2.1.leftDisc hs d.2.2).rimLength

private theorem numberedRim_eq (hs : M.Sphere) (d : NumberedDisc M) : numberedRim hs d = d.1 :=
  (d.2.1.leftSide_perimeter d.2.2).trans (Fintype.card_fin _)

private def numberedRight {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) : NumberedDisc M :=
  let e := Fintype.equivFin I
  ⟨Fintype.card I, C.reverseNumbered e.symm, e i⟩

private theorem numberedRight_area (hs : M.Sphere) {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) :
    numberedArea hs (numberedRight C i) = (C.rightDisc hs i).area := by
  unfold numberedArea numberedRight
  rw [RotationSystem.Cycle.reverseNumbered_area, Equiv.symm_apply_apply]

private theorem numberedRight_outside (hs : M.Sphere) {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) {f : M.Face}
    (hf : C.faceComponent f = C.cut.component (C.leftRim i)) :
    (numberedRight C i).2.1.faceComponent f =
      (numberedRight C i).2.1.cut.component ((numberedRight C i).2.1.rightRim (numberedRight C i).2.2) := by
  unfold numberedRight
  have hn : ¬ C.faceComponent f = C.cut.component (C.rightRim i) := by
    intro hc
    exact C.cut_separates hs i i (hf.symm.trans hc)
  exact ((C.reverseNumbered (Fintype.equivFin I).symm).cut_components hs.1 _ _).resolve_left (by
    intro h
    apply hn
    simpa only [Equiv.symm_apply_apply] using
      (C.reverseNumbered_faceComponent (Fintype.equivFin I).symm f ((Fintype.equivFin I) i)).mp h)

variable (P : M.Disc) (hm : SimplePrimal M) {I : Type*} [Fintype I] (C : P.cap.Cycle I)

abbrev unionGraph :=
  cycleGraph P.cap C ⊔ cycleGraph P.cap (rimCycle P)

abbrev retained := RotationSystem.Retained.ofGraph (unionGraph P C)

private theorem card_le_any_fintype {X : Type*} (F G : Fintype X) {n : ℕ}
    (hn : n ≤ @Fintype.card X F) : n ≤ @Fintype.card X G :=
  hn.trans_eq (@Fintype.card_congr X X F G (Equiv.refl X))

include hm in
private theorem retained_facial
    (h : ∃ a b : P.cap.Vertex, a ≠ b ∧
      a ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support ∧
      b ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support) :
    (retained P C).Facial := by
  have hm' := P.cap_simple hm
  have hf := cycle_union_connected hm' C (rimCycle P) h
  refine RotationSystem.Retained.facial_of_graph (unionGraph P C)
    (sup_le (cycleGraph_le hm' C) (cycleGraph_le hm' (rimCycle P))) P.cap_sphere
    ⟨hm'.no_loop, hm'.unique_dart⟩ ?_ hf.2.1 hf.2.2
  exact card_le_any_fintype _ _ hf.1

include hm in
private theorem separator_retained (i : I) : C.forward i ∈ (retained P C).darts :=
  Or.inl ⟨⟨i, rfl⟩, (P.cap_simple hm).no_loop _⟩

include hm in
private theorem rim_retained (i : P.OutsideDarts) :
    (rimCycle P).forward i ∈ (retained P C).darts :=
  Or.inr ⟨⟨i, rfl⟩, (P.cap_simple hm).no_loop _⟩

variable (A : (retained P C).Facial)

private def selected (A : (retained P C).Facial) : Finset (retained P C).map.Face :=
  P.capOldFaces.image (A.faceOwner P.cap_sphere)

include hm A in
private theorem mem_old_iff_owner_mem (F : P.cap.Face) :
    F ∈ P.capOldFaces ↔ A.faceOwner P.cap_sphere F ∈ selected P C A := by
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨F, h, rfl⟩
  · rintro h
    obtain ⟨G, hG, he⟩ := Finset.mem_image.mp h
    let i : P.OutsideDarts := ⟨(M.face_surjective P.outside).choose, (M.face_surjective P.outside).choose_spec⟩
    exact (same_owner_same_region (P.cap_simple hm) P.cap_sphere A (rimCycle P) i
      (rim_retained P hm C) (P.capOldFaces : Set P.cap.Face) (capRim_boundary P hm) he) ▸ hG

include hm A in
private theorem filling_only_old {f : (retained P C).map.Face} (h : f ∈ selected P C A)
    (F : P.cap.Face) (hF : A.faceOwner P.cap_sphere F = f) : F ∈ P.capOldFaces :=
  (mem_old_iff_owner_mem P hm C A F).mpr (hF.symm ▸ h)

include hm A in
private theorem filling_uses_old {f : (retained P C).map.Face} (h : f ∈ selected P C A)
    (j : (retained P C).FaceDarts f) :
    (A.fillingCycle f).forward j ∈ Set.range (Sum.inl : D → P.CapDarts) := by
  have hf : P.cap.face j.val.val ∈ P.capOldFaces :=
    filling_only_old P hm C A h _ ((A.faceOwner_retained P.cap_sphere j.val).trans j.property)
  change j.val.val ∈ Set.range (Sum.inl : D → P.CapDarts)
  cases he : j.val.val with
  | inl d => exact ⟨d, rfl⟩
  | inr j =>
    rw [he] at hf
    rcases j with i | i
    · exact (capOldFaces_outSpoke P i hf).elim
    · exact (capOldFaces_inSpoke P i hf).elim

private theorem filling_child_outside {f : (retained P C).map.Face} (h : f ∈ selected P C A) :
    let B := A.fillingCycle f
    let J := P.uncapCycle B (filling_uses_old P hm C A h)
    let i := Facial.fillingIndex f
    J.faceComponent P.outside = J.cut.component (J.leftRim i) := by
  let B := A.fillingCycle f
  let i := Facial.fillingIndex f
  let J := P.uncapCycle B (filling_uses_old P hm C A h)
  obtain ⟨d, hd⟩ := M.face_surjective P.outside
  have hcap : P.cap.face (.inl d) ∈ leftFaces P.cap B i := by
    by_contra hf
    have hB := (B.cut_components P.cap_sphere.1 i (B.faceComponent (P.cap.face (.inl d)))).resolve_left hf
    have h' := (A.faceOwner_eq_iff P.cap_sphere f (P.cap.face (.inl d))).mpr hB
    exact (capOldFaces_old P d).mp (filling_only_old P hm C A h _ h') hd
  have hJ := (uncap_partition P B hm (filling_uses_old P hm C A h) i d).mpr hcap
  rwa [hd] at hJ

include hm A in
private def fillingChild {f : (retained P C).map.Face} (h : f ∈ selected P C A) : NumberedDisc M :=
  numberedRight (P.uncapCycle (A.fillingCycle f) (filling_uses_old P hm C A h)) (Facial.fillingIndex f)

private theorem fillingChild_area {f : (retained P C).map.Face} (h : f ∈ selected P C A) :
    numberedArea P.sphere (fillingChild P hm C A h) = (A.filling P.cap_sphere f).area := by
  unfold fillingChild
  rw [numberedRight_area, uncap_right_area P (A.fillingCycle f) hm _ _ (filling_child_outside P hm C A h),
    A.filling_area]
  exact congrArg Finset.card (Finset.ext fun F => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff := A.faceOwner_eq_iff P.cap_sphere f F
    exact ⟨fun hF => hiff.mpr hF.2, fun hF => ⟨filling_only_old P hm C A h F hF, hiff.mp hF⟩⟩)

private theorem fillingChild_rim {f : (retained P C).map.Face} (h : f ∈ selected P C A) :
    numberedRim P.sphere (fillingChild P hm C A h) = (retained P C).map.perimeter f := by
  rw [numberedRim_eq]
  rfl

private theorem fillingChild_side {f : (retained P C).map.Face} (h : f ∈ selected P C A) :
    let d := fillingChild P hm C A h
    d.2.1.faceComponent P.outside = d.2.1.cut.component (d.2.1.rightRim d.2.2) :=
  numberedRight_outside P.sphere _ _ (filling_child_outside P hm C A h)

private theorem fillingChild_face_iff {f : (retained P C).map.Face} (h : f ∈ selected P C A) (d : D) :
    let J := fillingChild P hm C A h
    J.2.1.faceComponent (M.face d) = J.2.1.cut.component (J.2.1.leftRim J.2.2) ↔
      A.faceOwner P.cap_sphere (P.cap.face (.inl d)) = f := by
  dsimp only [fillingChild, numberedRight]
  rw [RotationSystem.Cycle.reverseNumbered_faceComponent, Equiv.symm_apply_apply]
  rw [A.faceOwner_eq_iff]
  rw [rightFaces_compl_left P.sphere, rightFaces_compl_left P.cap_sphere]
  exact not_congr (uncap_partition P _ hm _ _ d)

private theorem fillingChild_injective :
    Function.Injective (fun f : {f // f ∈ selected P C A} => fillingChild P hm C A f.property) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  obtain ⟨F, hF, hFf⟩ := Finset.mem_image.mp hf
  obtain ⟨x, hx⟩ := (capOldFaces_iff P F).mp hF
  obtain ⟨d, hd⟩ := M.face_surjective x.val
  have hcap : P.cap.face (.inl d) = F := by
    apply P.capFaceEquiv.injective
    rw [hx, P.capFaceEquiv_face]
    simp [RotationSystem.Disc.capFaceAt, hd, x.property]
  have he := (fillingChild_face_iff P hm C A hf d).mpr (hcap.symm ▸ hFf)
  change fillingChild P hm C A hf = fillingChild P hm C A hg at h
  rw [h] at he
  have he' : A.faceOwner P.cap_sphere (P.cap.face (.inl d)) = g :=
    (fillingChild_face_iff P hm C A hg d).mp he
  exact Subtype.ext (hFf.symm.trans ((congrArg (A.faceOwner P.cap_sphere) hcap.symm).trans he'))

private theorem fillingChild_area_bound {f : (retained P C).map.Face} (h : f ∈ selected P C A)
    (i : I)
    (hl : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i))).card ≤
      2 * P.area + 1)
    (hr : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim i))).card ≤
      2 * P.area + 1) :
    3 * numberedArea P.sphere (fillingChild P hm C A h) ≤ 2 * P.area + 1 := by
  obtain ⟨F, _, hF⟩ := Finset.mem_image.mp h
  rw [fillingChild_area, A.filling_area]
  have hf (G : P.cap.Face) (hG : A.faceOwner P.cap_sphere G = f) :=
    same_owner_same_side P.cap_sphere A C i (separator_retained P hm C) (hG.trans hF.symm)
  rcases C.cut_components P.cap_sphere.1 i (C.faceComponent F) with hlF | hrF
  · apply le_trans ?_ hl
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro G hG
    have hGe := (Finset.mem_filter.mp hG).2
    refine Finset.mem_filter.mpr ⟨filling_only_old P hm C A h G hGe, ?_⟩
    change G ∈ leftFaces P.cap C i
    exact (hf G hGe).symm ▸ (show F ∈ leftFaces P.cap C i from hlF)
  · apply le_trans ?_ hr
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro G hG
    have hGe := (Finset.mem_filter.mp hG).2
    apply Finset.mem_filter.mpr
    refine ⟨filling_only_old P hm C A h G hGe, (rightFaces_compl_left P.cap_sphere C i G).mpr ?_⟩
    exact (not_congr (Iff.of_eq (hf G hGe))).mpr ((rightFaces_compl_left P.cap_sphere C i F).mp hrF)

include hm A in
private theorem filling_area_sum_old :
    (∑ f ∈ selected P C A, (A.filling P.cap_sphere f).area) = P.area := by
  rw [A.filling_area_sum_selected, ← P.capOldFaces_card]
  exact congrArg Finset.card (Finset.ext fun F => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (mem_old_iff_owner_mem P hm C A F).symm)

include hm A in
private theorem filling_perimeter_sum_old :
    (∑ f ∈ selected P C A, (retained P C).map.perimeter f) ≤ P.rimLength + 2 * Fintype.card I := by
  let S := retained P C
  let faces := selected P C A
  let darts := (Finset.univ : Finset S.Dart).filter (fun d => S.map.face d ∈ faces)
  let rim := Finset.univ.image (P.cap.rev ∘ (rimCycle P).forward)
  let F := Finset.univ.image C.forward
  let B := Finset.univ.image (P.cap.rev ∘ C.forward)
  have hper (f : S.map.Face) : S.map.perimeter f = (Finset.univ.filter fun d => S.map.face d = f).card := by
    rw [RotationSystem.perimeter, Fintype.card_subtype]
  have hc : (∑ f ∈ faces, S.map.perimeter f) = darts.card := by
    simp only [hper]
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
  have hm' := P.cap_simple hm
  have hsub : darts.image Subtype.val ⊆ rim ∪ (F ∪ B) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    have hface : P.cap.face e.val ∈ P.capOldFaces :=
      (mem_old_iff_owner_mem P hm C A _).mpr ((A.faceOwner_retained P.cap_sphere e).symm ▸ (Finset.mem_filter.mp he).2)
    have h' : (cycleGraph P.cap C).Adj (P.cap.tail e.val) (P.cap.head e.val) ∨
        (cycleGraph P.cap (rimCycle P)).Adj (P.cap.tail e.val) (P.cap.head e.val) := e.property
    rcases h' with h' | h'
    · apply Finset.mem_union.mpr
      apply Or.inr
      rcases (cycleGraph_dart_iff hm' C _).mp h' with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, (congrArg P.cap.rev hi).trans (P.cap.rev_invol _)⟩))
    · apply Finset.mem_union.mpr
      apply Or.inl
      rcases (cycleGraph_dart_iff hm' (rimCycle P) _).mp h' with ⟨i, hi⟩ | ⟨i, hi⟩
      · change Sum.inl i.val = e.val at hi
        rw [← hi] at hface
        exact (((capOldFaces_old P i.val).mp hface) i.property).elim
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (congrArg P.cap.rev hi).trans (P.cap.rev_invol _)⟩
  change (∑ f ∈ faces, S.map.perimeter f) ≤ _
  rw [hc, ← Finset.card_image_of_injective darts Subtype.val_injective]
  apply (Finset.card_le_card hsub).trans
  have hr := Finset.card_image_le (s := (Finset.univ : Finset P.OutsideDarts))
    (f := P.cap.rev ∘ (rimCycle P).forward)
  have hf := Finset.card_image_le (s := (Finset.univ : Finset I)) (f := C.forward)
  have hb := Finset.card_image_le (s := (Finset.univ : Finset I)) (f := P.cap.rev ∘ C.forward)
  rw [Finset.card_univ] at hr hf hb
  have hord : Fintype.card P.OutsideDarts = P.rimLength := rfl
  calc
    (rim ∪ (F ∪ B)).card ≤ rim.card + (F ∪ B).card := Finset.card_union_le _ _
    _ ≤ rim.card + (F.card + B.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ P.rimLength + 2 * Fintype.card I :=
      Nat.add_le_add (hr.trans_eq hord) ((Nat.add_le_add hf hb).trans_eq (by omega))

include hm in
/-- The old faces split into triangulated subdiscs when the cap separator
meets the original rim at two distinct vertices. -/
theorem crossing_partition (h : ∃ a b : P.cap.Vertex, a ≠ b ∧
    a ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support ∧
    b ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support)
    (i : I)
    (hl : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i))).card ≤
      2 * P.area + 1)
    (hr : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim i))).card ≤
      2 * P.area + 1) :
    ∃ children : Finset (NumberedDisc M),
      (∀ e ∈ children, e.2.1.faceComponent P.outside = e.2.1.cut.component (e.2.1.rightRim e.2.2)) ∧
      (∀ e ∈ children, 3 * numberedArea P.sphere e ≤ 2 * P.area + 1) ∧
      (∑ e ∈ children, numberedArea P.sphere e) = P.area ∧
      (∑ e ∈ children, numberedRim P.sphere e) ≤ P.rimLength + 2 * Fintype.card I := by
  let A := retained_facial P hm C h
  let children := selected P C A
  let child (f : {f // f ∈ children}) := fillingChild P hm C A f.property
  have hchild : Function.Injective child := fillingChild_injective P hm C A
  refine ⟨children.attach.image child, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact fillingChild_side P hm C A f.property
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact fillingChild_area_bound P hm C A f.property i hl hr
  · rw [Finset.sum_image (fun _ _ _ _ h => hchild h)]
    simp only [child, fillingChild_area]
    exact (Finset.sum_attach children (fun f => (A.filling P.cap_sphere f).area)).trans
      (filling_area_sum_old P hm C A)
  · rw [Finset.sum_image (fun _ _ _ _ h => hchild h)]
    simp only [child, fillingChild_rim, Finset.sum_attach]
    exact filling_perimeter_sum_old P hm C A

set_option maxHeartbeats 600000 in
/-- A short capped separator gives either one balanced child or a subdivision
whose total rim counts each internal separator edge twice. -/
theorem disc_separator (P : M.Disc) (hm : SimplePrimal M) (hP : P.Triangulated) (hp : 1 < P.area) :
    ∃ s : ℕ, s ≤ 4 * (Nat.sqrt ((P.area + P.rimLength + 4) / 4) + 1) ∧
      ((∃ e : NumberedDisc M,
        e.2.1.faceComponent P.outside = e.2.1.cut.component (e.2.1.rightRim e.2.2) ∧
        P.area ≤ 3 * numberedArea P.sphere e + 1 ∧ 3 * numberedArea P.sphere e ≤ 2 * P.area + 1 ∧
        numberedRim P.sphere e ≤ s) ∨
      ∃ children : Finset (NumberedDisc M),
        (∀ e ∈ children, e.2.1.faceComponent P.outside = e.2.1.cut.component (e.2.1.rightRim e.2.2)) ∧
        (∀ e ∈ children, 3 * numberedArea P.sphere e ≤ 2 * P.area + 1) ∧
        (∑ e ∈ children, numberedArea P.sphere e) = P.area ∧
        (∑ e ∈ children, numberedRim P.sphere e) ≤ P.rimLength + 2 * s) := by
  obtain ⟨s, i, C, hs, hl, hr⟩ := capped_separator hm P hP hp
  refine ⟨s, hs, ?_⟩
  by_cases h : ∀ j, C.forward j ∈ Set.range (Sum.inl : D → P.CapDarts)
  · apply Or.inl
    rcases balanced_uncap P C hm h i hl hr with hbal | hbal
    · exact ⟨⟨s, P.uncapCycle C h, i⟩, hbal.1, hbal.2.1, hbal.2.2, (numberedRim_eq P.sphere _).le⟩
    · let J := P.uncapCycle C h
      refine ⟨numberedRight J i, numberedRight_outside P.sphere J i hbal.1, ?_, ?_, ?_⟩
      · rw [numberedRight_area]
        exact hbal.2.1
      · rw [numberedRight_area]
        exact hbal.2.2
      · rw [numberedRim_eq, show (numberedRight J i).1 = Fintype.card (Fin s) from rfl, Fintype.card_fin]
  · apply Or.inr
    simpa only [Fintype.card_fin] using crossing_partition P hm C
      (cap_spoke_intersection P hm C (not_forall.mp h)) i hl hr

end

end FiveMinus.Miller
