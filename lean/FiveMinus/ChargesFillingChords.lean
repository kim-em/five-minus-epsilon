module

public import FiveMinus.ChargesFillSides
public import FiveMinus.ChargesFaceEdges

@[expose] public section

/-! Discarded edges in a skeleton face are off its rim. In an empty
filling they therefore contribute directly to the chord count. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open Equiv Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (F : S.Facial) (sphere : M.Sphere)

def hostDart (f : S.map.Face) (d : D) (h : F.faceOwner sphere (M.face d) = f) :
    (F.fillingCycle f).cut.ComponentDarts
      ((F.fillingCycle f).cut.component ((F.fillingCycle f).rightRim (fillingIndex f))) :=
  ⟨.inl d, (F.faceOwner_eq_iff sphere f (M.face d)).mp h⟩

theorem hostDart_not_outside (f : S.map.Face) (d : D) (h : F.faceOwner sphere (M.face d) = f) :
    (F.fillingMap f).face (F.hostDart sphere f d h) ≠ (F.filling sphere f).outside := by
  intro he
  let C := F.fillingCycle f
  let i := fillingIndex f
  have he' := (C.cut.restrict_face_eq_iff (C.cut.component (C.rightRim i))).mp he
  obtain ⟨j, hj⟩ := (C.rightRim_face_iff i).mp he'
  change C.rightRim j = .inl d at hj
  cases hj

theorem discarded_reverse_not_outside (f : S.map.Face) (d : D)
    (h : F.faceOwner sphere (M.face d) = f) (hd : d ∉ S.darts) :
    (F.fillingMap f).face ((F.fillingMap f).rev (F.hostDart sphere f d h)) ≠
      (F.filling sphere f).outside := by
  intro he
  let C := F.fillingCycle f
  let i := fillingIndex f
  have h₁ : d ∉ Set.range C.forward := by
    rintro ⟨j, rfl⟩
    exact hd j.val.property
  have h₂ : M.rev d ∉ Set.range C.forward := by
    rintro ⟨j, hj⟩
    apply hd
    apply (S.rev_mem d).mp
    exact hj ▸ j.val.property
  have he' := (C.cut.restrict_face_eq_iff (C.cut.component (C.rightRim i))).mp he
  obtain ⟨j, hj⟩ := (C.rightRim_face_iff i).mp he'
  change C.rightRim j = C.cut.rev (.inl d) at hj
  have hrev : C.cut.rev (.inl d) = .inl (M.rev d) := C.cutRev_other h₁ h₂
  rw [hrev] at hj
  cases hj

theorem discarded_chord (f : S.map.Face) (d : D)
    (h : F.faceOwner sphere (M.face d) = f) (hd : d ∉ S.darts) :
    (F.fillingMap f).edge (F.hostDart sphere f d h) ∈ (F.filling sphere f).emptyChords := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hmem
  exact ((F.filling sphere f).mem_rimEdges.mp hmem).elim
    (F.hostDart_not_outside sphere f d h) (F.discarded_reverse_not_outside sphere f d h hd)

theorem hostDart_edge_eq {f : S.map.Face} {a b : D}
    (ha : F.faceOwner sphere (M.face a) = f) (hb : F.faceOwner sphere (M.face b) = f)
    (he : (F.fillingMap f).edge (F.hostDart sphere f a ha) =
      (F.fillingMap f).edge (F.hostDart sphere f b hb)) :
    M.edge a = M.edge b := by
  let C := F.fillingCycle f
  let i := fillingIndex f
  have h := ((F.fillingMap f).rev_invol.sameCycle_iff _ _).mp ((F.fillingMap f).edge_eq_iff.mp he)
  rcases h with h | h
  · have h' := congrArg (C.originalDart ∘ Subtype.val) h
    exact congrArg M.edge h'
  · have h' := congrArg (C.originalDart ∘ Subtype.val) h
    change a = C.originalDart (C.cut.rev (.inl b)) at h'
    rw [C.originalDart_rev] at h'
    exact (congrArg M.edge h').trans (M.edge_rev b)

theorem empty_filling_deficiency_ge_two {f : S.map.Face} {a b : D}
    (ha : F.faceOwner sphere (M.face a) = f) (hb : F.faceOwner sphere (M.face b) = f)
    (hna : a ∉ S.darts) (hnb : b ∉ S.darts) (distinct : M.edge a ≠ M.edge b)
    (empty : (F.filling sphere f).order = 0) : 2 ≤ (F.filling sphere f).deficiency := by
  let e := (F.fillingMap f).edge (F.hostDart sphere f a ha)
  let g := (F.fillingMap f).edge (F.hostDart sphere f b hb)
  have hne : e ≠ g := fun h => distinct (F.hostDart_edge_eq sphere ha hb h)
  have hsub : {e, g} ⊆ (F.filling sphere f).emptyChords := by
    apply Finset.insert_subset (F.discarded_chord sphere f a ha hna)
    exact Finset.singleton_subset_iff.mpr (F.discarded_chord sphere f b hb hnb)
  have h := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h
  rw [(F.filling sphere f).empty_deficiency empty]
  exact_mod_cast h

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
