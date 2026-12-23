module

public import FiveMinus.PlaneMapFillingCounts

@[expose] public section

/-! Lifting a retained cycle preserves the division of the retained faces. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm
open scoped Classical BigOperators

universe u v

variable {D : Type u} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable {I : Type v} [Fintype I] (C : S.map.Cycle I)

/-- Lift a cycle by forgetting that its darts were retained. -/
def liftCycle : M.Cycle I where
  next := C.next
  next_connected := C.next_connected
  length := C.length
  forward := ⟨fun i => (C.forward i).val, fun _ _ h => C.forward.injective (Subtype.ext h)⟩
  distinct := fun a b h => C.distinct ((S.tail_eq_iff (C.forward a) (C.forward b)).mpr h)
  path i := (S.tail_eq_iff (S.map.rev (C.forward i)) (C.forward (C.next i))).mp (C.path i)
  noReverse i j h := C.noReverse i j (Subtype.ext h)

/-- Retain the two orientations of each cycle edge. -/
def cycleEdges : S.map.Retained where
  darts := {d | d ∈ Set.range C.forward ∨ S.map.rev d ∈ Set.range C.forward}
  rev_mem d := by
    change S.map.rev d ∈ Set.range C.forward ∨ S.map.rev (S.map.rev d) ∈ Set.range C.forward ↔ _
    rw [S.map.rev_invol]
    exact or_comm

private theorem host_forward_iff (d : S.Dart) :
    d.val ∈ Set.range (liftCycle C).forward ↔ d ∈ Set.range C.forward := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  · rintro (⟨i, rfl⟩)
    exact ⟨i, rfl⟩

private theorem cutLabel_rev {X : Type*} {U : RotationSystem X} (B : U.Cycle I)
    {a : X} (h₁ : a ∉ Set.range B.forward) (h₂ : U.rev a ∉ Set.range B.forward) :
    B.cut.component (.inl (U.rev a)) = B.cut.component (.inl a) := by
  have he := B.cut.component_eq_rev (.inl a)
  change B.cut.component (B.cutRev (.inl a)) = _ at he
  rwa [B.cutRev_other h₁ h₂] at he

private theorem dart_sides_agree (hM : M.Sphere) (hS : S.map.Sphere) (i : I) (d : S.Dart) :
    (liftCycle C).cut.component (.inl d.val) =
        (liftCycle C).cut.component ((liftCycle C).leftRim i) ↔
      C.cut.component (.inl d) = C.cut.component (C.leftRim i) := by
  let A := liftCycle C
  let R := cycleEdges C
  let host (a : S.Dart) := A.cut.component (.inl a.val)
  let child (a : S.Dart) := C.cut.component (.inl a)
  let b : R.Dart := ⟨C.forward i, Or.inl ⟨i, rfl⟩⟩
  obtain ⟨a, ha⟩ := R.reaches_retained hS.1 b d
  have hostEq : host d = host a.val := by
    apply R.preserves_of_fillingReach host _ ha
    intro x y h
    cases h with
    | face =>
        exact (S.cut_component_facePerm A (fun j => (C.forward j).property) x).symm
    | discarded hx =>
        exact (cutLabel_rev A
          (fun h => hx (Or.inl ((host_forward_iff C x).mp h)))
          (fun h => hx (Or.inr ((host_forward_iff C (S.map.rev x)).mp h)))).symm
  have childEq : child d = child a.val := by
    apply R.preserves_of_fillingReach child _ ha
    intro x y h
    cases h with
    | face =>
        have he := C.cut.component_eq_facePerm (.inl x)
        simpa only [C.facePerm_cut, C.cutFace_old] using he.symm
    | discarded hx => exact (cutLabel_rev C (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))).symm
  change host d = _ ↔ child d = _
  rw [hostEq, childEq]
  rcases a.property with ⟨j, hj⟩ | ⟨j, hj⟩
  · have ea : host a.val = A.cut.component (A.rightRim j) :=
      (congrArg host hj).symm.trans (A.cut_component_forward j)
    have eb : child a.val = C.cut.component (C.rightRim j) :=
      (congrArg child hj).symm.trans (C.cut_component_forward j)
    exact iff_of_false (fun h => A.cut_separates hM i j (h.symm.trans ea))
      (fun h => C.cut_separates hS i j (h.symm.trans eb))
  · have hj' : a.val = S.map.rev (C.forward j) := by rw [hj, S.map.rev_invol]
    have ea : host a.val = A.cut.component (A.leftRim j) :=
      (congrArg host hj').trans (A.cut_component_reverse j)
    have eb : child a.val = C.cut.component (C.leftRim j) :=
      (congrArg child hj').trans (C.cut_component_reverse j)
    exact iff_of_true (ea.trans (A.cut.same_component_of_sameFace (A.leftRim_sameFace j i)))
      (eb.trans (C.cut.same_component_of_sameFace (C.leftRim_sameFace j i)))

/-- A host face is on the left of the lifted cycle exactly when the skeleton face
owning it is on the left of the original cycle. -/
theorem liftCycle_faceComponent (hM : M.Sphere) (hS : S.Facial) (i : I) (f : M.Face) :
    (liftCycle C).faceComponent f =
        (liftCycle C).cut.component ((liftCycle C).leftRim i) ↔
      C.faceComponent (hS.faceOwner hM f) = C.cut.component (C.leftRim i) := by
  let A := liftCycle C
  obtain ⟨d, rfl⟩ := M.face_surjective f
  let first : S.Dart := C.forward i
  obtain ⟨a, ha⟩ := S.reaches_retained hM.1 first d
  have preserves : A.cut.component (.inl d) = A.cut.component (.inl a.val) := by
    apply S.preserves_of_fillingReach (fun x => A.cut.component (.inl x)) _ ha
    intro x y h
    cases h with
    | face =>
      have he := A.cut.component_eq_facePerm (.inl x)
      simpa only [A.facePerm_cut, A.cutFace_old] using he.symm
    | discarded hx =>
      have h₁ : x ∉ Set.range A.forward := fun ⟨j, hj⟩ => hx (hj ▸ (C.forward j).property)
      have h₂ : M.rev x ∉ Set.range A.forward := fun ⟨j, hj⟩ =>
        hx ((S.rev_mem x).mp (hj ▸ (C.forward j).property))
      exact (cutLabel_rev A h₁ h₂).symm
  rw [A.faceComponent_face, preserves, hS.faceOwner_eq_of_reach hM ha,
    hS.faceOwner_retained hM a, C.faceComponent_face]
  exact dart_sides_agree C hM (hS.sphere hM) i a

/-- The lifted side has the combined area of the fillings of the original side. -/
theorem liftCycle_area (hM : M.Sphere) (hS : S.Facial) (i : I) :
    ((liftCycle C).leftDisc hM i).area =
      ∑ f ∈ Finset.univ.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i)),
        (hS.filling hM f).area := by
  rw [(liftCycle C).left_area_eq_faceCount hM i, hS.filling_area_sum_selected]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftCycle_faceComponent C hM hS]

theorem liftCycle_rimLength (hM : M.Sphere) (hS : S.Facial) (i : I) :
    ((liftCycle C).leftDisc hM i).rimLength = (C.leftDisc (hS.sphere hM) i).rimLength :=
  ((liftCycle C).leftSide_perimeter i).trans (C.leftSide_perimeter i).symm

theorem liftCycle_area_eq_of_unit_fillings (hM : M.Sphere) (hS : S.Facial) (i : I)
    (one : ∀ f, C.faceComponent f = C.cut.component (C.leftRim i) → (hS.filling hM f).area = 1) :
    ((liftCycle C).leftDisc hM i).area = (C.leftDisc (hS.sphere hM) i).area := by
  rw [liftCycle_area C hM hS i, C.left_area_eq_faceCount]
  rw [Finset.sum_congr rfl (fun f hf => one f (Finset.mem_filter.mp hf).2)]
  simp

end FiveMinus.PlaneMap.RotationSystem.Retained
