module

public import FiveMinus.MillerCap
public import FiveMinus.MillerCycle

@[expose] public section

/-! A separating cycle that avoids the cap has the same partition on the old
faces when the cap is removed. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap Equiv
open scoped Classical

noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)
  {I : Type*} [Fintype I] (C : P.cap.Cycle I)

private theorem no_cap_edge (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts))
    (i : P.OutsideDarts) : P.cap.edge (P.outSpoke i) ∉ Set.range (P.cap.edge ∘ C.forward) := by
  rintro ⟨j, hj⟩
  obtain ⟨d, hd⟩ := h j
  change P.cap.edge (C.forward j) = P.cap.edge (P.outSpoke i) at hj
  rw [← hd] at hj
  rcases (P.cap.rev_invol.sameCycle_iff _ _).mp (P.cap.edge_eq_iff.mp hj) with h | h
  · cases h
  · rw [P.cap_rev_out] at h
    cases h

/-- If a cycle uses only old darts, all cap triangles are on one side. -/
theorem cap_triangles_same_side (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts))
    (j : I) (a b : P.OutsideDarts) :
    (P.capFaceEquiv.symm (.inr a) ∈ leftFaces P.cap C j) =
      (P.capFaceEquiv.symm (.inr b) ∈ leftFaces P.cap C j) := by
  let F (a : P.OutsideDarts) := P.capFaceEquiv.symm (.inr a) ∈ leftFaces P.cap C j
  have hNext (i : P.OutsideDarts) : F (P.outsideNext⁻¹ i) = F i := by
    have h₁ : P.cap.face (P.outSpoke i) = P.capFaceEquiv.symm (.inr (P.outsideNext⁻¹ i)) := by
      apply P.capFaceEquiv.injective
      exact (P.capFaceEquiv.apply_symm_apply _).symm
    have h₂ : P.cap.face (P.inSpoke i) = P.capFaceEquiv.symm (.inr i) := by
      apply P.capFaceEquiv.injective
      exact (P.capFaceEquiv.apply_symm_apply _).symm
    by_contra hn
    have hk := cut_edge_iff P.cap C P.cap_sphere j (P.outSpoke i)
    rw [P.cap_rev_out, h₁, h₂] at hk
    exact no_cap_edge P C h i (hk.mp hn)
  have hSame : (P.outsideNext⁻¹).SameCycle a b := (P.outsideNext_sameCycle a b).inv
  exact hSame.apply_eq_of_apply_eq hNext

/-- The face set of the uncapped cut is the set read off the original darts
of the capped cut, with the cap's triangles treated as the one outside face. -/
theorem uncap_partition (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I) :
    ∀ d : D, M.face d ∈ leftFaces M (P.uncapCycle C h) j ↔
      P.cap.face (.inl d) ∈ leftFaces P.cap C j := by
  let U := leftFaces P.cap C j
  let S : Set M.Face := {f | ∃ d, M.face d = f ∧ P.cap.face (.inl d) ∈ U}
  have hconst {a b : D} (he : M.face a = M.face b) :
      (P.cap.face (.inl a) ∈ U) = (P.cap.face (.inl b) ∈ U) := by
    by_cases hf : M.face a = P.outside
    · have hf' : M.face b = P.outside := he.symm.trans hf
      have hcap (d : D) (h : M.face d = P.outside) :
          P.cap.face (.inl d) = P.capFaceEquiv.symm (.inr ⟨d, h⟩) := by
        apply P.capFaceEquiv.injective
        rw [P.capFaceEquiv_face, Equiv.apply_symm_apply]
        simp [RotationSystem.Disc.capFaceAt, h]
      rw [hcap a hf, hcap b hf']
      exact cap_triangles_same_side P C h j ⟨a, hf⟩ ⟨b, hf'⟩
    · have hf' : M.face b ≠ P.outside := fun h => hf (he.trans h)
      congr 1
      apply P.capFaceEquiv.injective
      rw [P.capFaceEquiv_face, P.capFaceEquiv_face]
      simp [RotationSystem.Disc.capFaceAt, hf', he]
  have hmem (d : D) : (M.face d ∈ S) ↔ P.cap.face (.inl d) ∈ U :=
    ⟨fun ⟨e, he, hw⟩ => (hconst he) ▸ hw, fun hd => ⟨d, rfl, hd⟩⟩
  let J := P.uncapCycle C h
  have hproj (d : D) :
      M.edge d ∈ Set.range (M.edge ∘ J.forward) ↔
        P.cap.edge (.inl d) ∈ Set.range (P.cap.edge ∘ C.forward) := by
    have hedge (a b : D) : M.edge a = M.edge b ↔ P.cap.edge (.inl a) = P.cap.edge (.inl b) := by
      rw [M.edge_eq_iff, P.cap.edge_eq_iff, M.rev_invol.sameCycle_iff, P.cap.rev_invol.sameCycle_iff,
        P.cap_rev_old, Sum.inl.injEq, Sum.inl.injEq]
    simp only [Set.mem_range, Function.comp_apply, ← P.uncapCycle_forward C h]
    exact exists_congr fun i => hedge _ _
  have hdiff (d : D) :
      (M.face d ∈ leftFaces M J j) ≠ (M.face (M.rev d) ∈ leftFaces M J j) ↔
        (M.face d ∈ S) ≠ (M.face (M.rev d) ∈ S) := by
    rw [cut_edge_iff M J P.sphere j d, hproj, ← cut_edge_iff P.cap C P.cap_sphere j (.inl d),
      P.cap_rev_old, ← hmem, ← hmem]
  have hb : boundary M (leftFaces M J j) = boundary M S := by
    have hle (T : Set M.Face) := boundary_le_primal M T
    ext u v
    constructor
    · intro h'
      obtain ⟨_, d, rfl, rfl⟩ := hle _ h'
      exact (boundary_dart_iff M hm S d).mpr ((hdiff d).mp ((boundary_dart_iff M hm _ d).mp h'))
    · intro h'
      obtain ⟨_, d, rfl, rfl⟩ := hle S h'
      exact (boundary_dart_iff M hm _ d).mpr ((hdiff d).mpr ((boundary_dart_iff M hm S d).mp h'))
  rcases (boundary_eq_iff M P.sphere.1 hm).mp hb with hU | hU
  · simpa only [J, hU] using hmem
  · let d := J.forward j
    have hd : Sum.inl d = C.forward j := P.uncapCycle_forward C h j
    have hj : M.face d ∉ leftFaces M J j := fun he =>
      J.cut_separates P.sphere j j (he.symm.trans (J.cut_component_forward j))
    have hc : P.cap.face (Sum.inl d) ∉ U := fun he =>
      C.cut_separates P.cap_sphere j j (he.symm.trans (hd.symm ▸ C.cut_component_forward j))
    have hs : M.face d ∉ S := fun he => hc ((hmem d).mp he)
    exact (hj (hU.symm ▸ (show M.face d ∈ Sᶜ from hs))).elim

private theorem count_old_faces_on_side (S : Set M.Face) (U : Set P.cap.Face)
    (hmem : ∀ d : D, M.face d ∈ S ↔ P.cap.face (.inl d) ∈ U) :
    (P.capOldFaces.filter (fun f => f ∈ U)).card =
      (P.innerFaces.filter (fun f => f ∈ S)).card := by
  let F (f : P.InnerFaces) := P.capFaceEquiv.symm (.inl f)
  have hinj : Function.Injective F := P.capFaceEquiv.symm.injective.comp Sum.inl_injective
  have hf (f : P.InnerFaces) : F f ∈ U ↔ f.val ∈ S := by
    obtain ⟨d, hd⟩ := M.face_surjective f.val
    have he : P.cap.face (.inl d) = F f := by
      apply P.capFaceEquiv.injective
      simp [F, RotationSystem.Disc.capFaceAt, hd, f.property]
    rw [← he, ← hmem d, hd]
  change ((Finset.univ.image F).filter (fun f => f ∈ U)).card = _
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  let T := Finset.univ.filter (fun f : P.InnerFaces => f.val ∈ S)
  have he : (Finset.univ.filter (fun f : P.InnerFaces => F f ∈ U)) = T :=
    Finset.filter_congr fun f _ => hf f
  rw [he, ← Finset.card_image_of_injective T Subtype.val_injective]
  congr 1
  ext f
  constructor
  · intro hf
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hx).2⟩
  · intro hf
    obtain ⟨hfP, hfS⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_image.mpr ⟨⟨f, (Finset.mem_erase.mp hfP).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfS⟩, rfl⟩

theorem rightFaces_compl_left {D : Type*} [Fintype D] {M : RotationSystem D} (hs : M.Sphere)
    {I : Type*} [Fintype I] (C : M.Cycle I) (i : I) (f : M.Face) :
    C.faceComponent f = C.cut.component (C.rightRim i) ↔ f ∉ leftFaces M C i := by
  constructor
  · exact fun h₁ h₂ => C.cut_separates hs i i (h₂.symm.trans h₁)
  · intro h
    exact (C.cut_components hs.1 i (C.faceComponent f)).resolve_left h

theorem uncap_left_faces (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I) :
    (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim j))).card =
      (P.innerFaces.filter (fun f => (P.uncapCycle C h).faceComponent f =
        (P.uncapCycle C h).cut.component ((P.uncapCycle C h).leftRim j))).card := by
  let J := P.uncapCycle C h
  have heq₁ : P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim j)) =
      P.capOldFaces.filter (fun f => f ∈ leftFaces P.cap C j) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  have heq₂ : P.innerFaces.filter (fun f => f ∈ leftFaces M J j) =
      P.innerFaces.filter (fun f => J.faceComponent f = J.cut.component (J.leftRim j)) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  exact (congrArg Finset.card heq₁).trans
    ((count_old_faces_on_side P (leftFaces M J j) (leftFaces P.cap C j)
      (uncap_partition P C hm h j)).trans (congrArg Finset.card heq₂))

theorem uncap_right_faces (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I) :
    (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j))).card =
      (P.innerFaces.filter (fun f => (P.uncapCycle C h).faceComponent f =
        (P.uncapCycle C h).cut.component ((P.uncapCycle C h).rightRim j))).card := by
  let J := P.uncapCycle C h
  let U := (leftFaces P.cap C j)ᶜ
  let S := (leftFaces M J j)ᶜ
  have heq₁ : P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j)) =
      P.capOldFaces.filter (fun f => f ∈ U) :=
    Finset.filter_congr fun f _ => rightFaces_compl_left P.cap_sphere C j f
  have heq₂ : P.innerFaces.filter (fun f => f ∈ S) =
      P.innerFaces.filter (fun f => J.faceComponent f = J.cut.component (J.rightRim j)) :=
    Finset.filter_congr fun f _ => (rightFaces_compl_left P.sphere J j f).symm
  have heq := count_old_faces_on_side P S U (fun d => not_congr (uncap_partition P C hm h j d))
  refine (congrArg Finset.card heq₁).trans (Eq.trans ?_ (congrArg Finset.card heq₂))
  convert heq using 1
  all_goals
    congr 1
    ext f
    simp only [Finset.mem_filter]

private theorem filter_inner_eq (p : M.Face → Prop) [DecidablePred p] (hp : ¬ p P.outside) :
    P.innerFaces.filter p = Finset.univ.filter p := by
  ext f
  rw [RotationSystem.Disc.innerFaces, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true, true_and]
  exact ⟨And.right, fun hf => ⟨fun he => hp (he ▸ hf), hf⟩⟩

theorem uncap_left_area (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I)
    (hout : (P.uncapCycle C h).faceComponent P.outside =
      (P.uncapCycle C h).cut.component ((P.uncapCycle C h).rightRim j)) :
    ((P.uncapCycle C h).leftDisc P.sphere j).area =
      (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim j))).card := by
  let J := P.uncapCycle C h
  have hn : ¬ J.faceComponent P.outside = J.cut.component (J.leftRim j) :=
    (rightFaces_compl_left P.sphere J j _).mp hout
  rw [uncap_left_faces P C hm h j, J.left_area_eq_faceCount, filter_inner_eq P _ hn]

theorem uncap_right_area (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I)
    (hout : (P.uncapCycle C h).faceComponent P.outside =
      (P.uncapCycle C h).cut.component ((P.uncapCycle C h).leftRim j)) :
    ((P.uncapCycle C h).rightDisc P.sphere j).area =
      (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j))).card := by
  let J := P.uncapCycle C h
  have hn : ¬ J.faceComponent P.outside = J.cut.component (J.rightRim j) :=
    fun he => J.cut_separates P.sphere j j (hout.symm.trans he)
  rw [uncap_right_faces P C hm h j, J.right_area_eq_faceCount, filter_inner_eq P _ hn]

/-- When the separator uses only old edges, the piece away from the outside
face of the disc has the required balanced area. -/
theorem balanced_uncap (hm : SimplePrimal M)
    (h : ∀ i, C.forward i ∈ Set.range (Sum.inl : D → P.CapDarts)) (j : I)
    (hl : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim j))).card ≤
      2 * P.area + 1)
    (hr : 3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j))).card ≤
      2 * P.area + 1) :
    let J := P.uncapCycle C h
    (J.faceComponent P.outside = J.cut.component (J.rightRim j) ∧
      P.area ≤ 3 * (J.leftDisc P.sphere j).area + 1 ∧ 3 * (J.leftDisc P.sphere j).area ≤ 2 * P.area + 1) ∨
    (J.faceComponent P.outside = J.cut.component (J.leftRim j) ∧
      P.area ≤ 3 * (J.rightDisc P.sphere j).area + 1 ∧ 3 * (J.rightDisc P.sphere j).area ≤ 2 * P.area + 1) := by
  let J := P.uncapCycle C h
  have ht : (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim j))).card +
      (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j))).card = P.area := by
    rw [← P.capOldFaces_card]
    have hR : P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim j)) =
        P.capOldFaces.filter (fun f => ¬ C.faceComponent f = C.cut.component (C.leftRim j)) :=
      Finset.filter_congr fun f _ => rightFaces_compl_left P.cap_sphere C j f
    exact (congrArg Finset.card hR).symm ▸ Finset.card_filter_add_card_filter_not _
  rcases J.cut_components P.sphere.1 j (J.faceComponent P.outside) with hout | hout
  · refine .inr ⟨hout, ?_, ?_⟩ <;> rw [uncap_right_area P C hm h j hout] <;> omega
  · refine .inl ⟨hout, ?_, ?_⟩ <;> rw [uncap_left_area P C hm h j hout] <;> omega

end

end FiveMinus.Miller
