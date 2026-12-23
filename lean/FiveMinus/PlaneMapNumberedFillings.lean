module

public import FiveMinus.PlaneMapArea
public import FiveMinus.PlaneMapCycleNumber

@[expose] public section

/-! Index face fillings by directed cycles in the original sphere. -/

noncomputable section

namespace FiveMinus

open SimpleGraph Finset
open scoped Classical

universe u

namespace PlaneMap.RotationSystem.Retained.Facial

variable {D : Type u} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (A : S.Facial)

/-- The same filling, indexed by a left-oriented cycle in the host. -/
def numberedFilling (f : S.map.Face) : Σ k : ℕ, M.Cycle (Fin k) × Fin k :=
  let e := Fintype.equivFin (S.FaceDarts f)
  ⟨Fintype.card (S.FaceDarts f), (A.fillingCycle f).reverseNumbered e.symm, e (fillingIndex f)⟩

theorem numberedFilling_area (hM : M.Sphere) (f : S.map.Face) :
    ((A.numberedFilling f).2.1.leftDisc hM (A.numberedFilling f).2.2).area =
      (A.filling hM f).area := by
  unfold numberedFilling filling
  rw [Cycle.reverseNumbered_area, Equiv.symm_apply_apply]
  rfl

theorem numberedFilling_rimLength (hM : M.Sphere) (f : S.map.Face) :
    ((A.numberedFilling f).2.1.leftDisc hM (A.numberedFilling f).2.2).rimLength =
      (A.filling hM f).rimLength := by
  unfold numberedFilling filling
  rw [Cycle.reverseNumbered_rimLength, Equiv.symm_apply_apply]
  rfl

theorem numberedFilling_triangulated (P : M.Disc) (hP : P.Triangulated)
    (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts) {f : S.map.Face}
    (hf : f ≠ S.outsideFace P keeps) :
    ((A.numberedFilling f).2.1.leftDisc P.sphere (A.numberedFilling f).2.2).Triangulated := by
  apply Cycle.leftDisc_triangulated_of
  intro F hF
  apply hP F (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
  intro he
  subst F
  let e := Fintype.equivFin (S.FaceDarts f)
  have hF' := ((A.fillingCycle f).reverseNumbered_faceComponent e.symm P.outside
    (e (fillingIndex f))).mp hF
  rw [Equiv.symm_apply_apply] at hF'
  exact hf (((A.faceOwner_eq_iff P.sphere f P.outside).mpr hF').symm.trans
    ((A.faceOwner_outside_iff P keeps P.outside).mpr rfl))

theorem numberedFilling_order (P : M.Disc) (hP : P.Triangulated)
    (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts) {f : S.map.Face}
    (hf : f ≠ S.outsideFace P keeps) :
    ((A.numberedFilling f).2.1.leftDisc P.sphere (A.numberedFilling f).2.2).order =
      (A.filling P.sphere f).order := by
  have hl := Disc.triangulated_area _ (A.numberedFilling_triangulated P hP keeps hf)
  have hr := Disc.triangulated_area _ (A.filling_triangulated P keeps hP hf)
  rw [A.numberedFilling_area, A.numberedFilling_rimLength] at hl
  omega

end PlaneMap.RotationSystem.Retained.Facial

end FiveMinus
