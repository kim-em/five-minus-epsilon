module

public import FiveMinus.ChargesCritical
public import FiveMinus.PlaneMapDisc

@[expose] public section

/-! Convert the restored skeleton's face partition into the quantitative
splitting configuration. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Split
open PlaneMap
open Finset
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D}

/-- The splitting count of a disc is intrinsic to its rotation system. -/
def Filling.ofDisc (P : M.Disc) : Filling where
  order := P.order
  deficiency := P.deficiency
  longFaces := (P.innerFaces.filter fun f => 4 ≤ M.perimeter f).card

theorem Filling.ofDisc_nonBoundaryEdges (P : M.Disc) :
    (ofDisc P).nonBoundaryEdges = (M.edgeCount : ℤ) - P.rimLength := by
  simp only [Filling.ofDisc, Filling.nonBoundaryEdges, RotationSystem.Disc.deficiency]
  omega

theorem Filling.ofDisc_triangleEq (P : M.Disc) (minLength : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f) :
    (ofDisc P).TriangulatedDeficiency P.rimLength :=
  (ofDisc P).triangulatedDeficiency_of_euler P.innerFaces M.perimeter minLength rfl P.deficiency_eq

/-- The Euler identity gives a universal upper bound on the discounted
deficiency in terms of the rim. -/
theorem Filling.ofDisc_score_le (P : M.Disc) (minLength : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f) :
    (ofDisc P).score ≤ (P.rimLength : ℝ) - 3 := by
  have h : ((ofDisc P).longFaces : ℝ) ≤ ∑ f ∈ P.innerFaces, ((M.perimeter f : ℝ) - 3) := by
    unfold Filling.ofDisc
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro f hf
    have h₀ : (3 : ℝ) ≤ M.perimeter f := by exact_mod_cast minLength f hf
    by_cases hlong : 4 ≤ M.perimeter f
    · have h₁ : (4 : ℝ) ≤ M.perimeter f := by exact_mod_cast hlong
      simp [hlong]
      linarith
    · simpa [hlong] using minLength f hf
  have hd : ((ofDisc P).deficiency : ℝ) = (P.rimLength : ℝ) - 3 -
      ∑ f ∈ P.innerFaces, ((M.perimeter f : ℝ) - 3) := by
    change (P.deficiency : ℝ) = _
    exact_mod_cast P.deficiency_eq
  unfold Filling.score
  linarith [show (0 : ℝ) ≤ (ofDisc P).longFaces by positivity]

/-- At perimeter at most four, the inductive lower bounds exclude any
positive interior order. -/
theorem Filling.empty_of_short_rim (P : M.Disc) (short : P.rimLength ≤ 4)
    (minLength : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f)
    (induction : (ofDisc P).Induction) : P.order = 0 := by
  have hu := ofDisc_score_le P minLength
  have hs : (P.rimLength : ℝ) ≤ 4 := by exact_mod_cast short
  have hx : (ofDisc P).order = P.order := rfl
  by_cases h₀ : P.order = 0
  · exact h₀
  by_cases h₁ : P.order = 1
  · have h := (ofDisc P).score_of_single_order induction (hx.trans h₁)
    linarith
  · have h := induction.largerOrder (by omega : 2 ≤ (ofDisc P).order)
    have hn : 0 ≤ rho * ((ofDisc P).order : ℝ) := mul_nonneg rho_nonneg (Nat.cast_nonneg _)
    linarith

/-- Each filling restores part of the host from the retained skeleton. The
three partition identities are for the unchanged and enlarged faces
together; the path restoration adds two edges and two vertices separately. -/
structure RestorationCounts (ι : Type*) where
  result : Filling
  restored : Filling
  identified : Filling
  faces : Finset ι
  x : ι
  yz : ι
  face : ι → Face
  xMem : x ∈ faces
  yzMem : yz ∈ faces
  distinct : x ≠ yz
  orderRestore : restored.order = identified.order + 2
  edgesRestore : restored.nonBoundaryEdges = identified.nonBoundaryEdges + 2
  orderFill : result.order = restored.order + ∑ f ∈ faces, (face f).filling.order
  edgesFill : result.nonBoundaryEdges = restored.nonBoundaryEdges +
    ∑ f ∈ faces, (face f).filling.nonBoundaryEdges
  longFill : result.longFaces = ∑ f ∈ faces, (face f).filling.longFaces
  longIdentified : identified.longFaces = ∑ f ∈ faces, (face f).long

namespace RestorationCounts

variable {ι : Type*} (R : RestorationCounts ι)

def config : Configuration ι where
  result := R.result
  identified := R.identified
  xSide := R.face R.x
  yzSide := R.face R.yz
  unchanged := (R.faces.erase R.x).erase R.yz
  face := R.face

theorem mem_unchanged_iff {i : ι} :
    i ∈ R.config.unchanged ↔ i ∈ R.faces ∧ i ≠ R.x ∧ i ≠ R.yz := by
  simp [config, and_assoc, and_comm, and_left_comm]

theorem sum_faces {A : Type*} [AddCommMonoid A] (f : ι → A) :
    ∑ i ∈ R.faces, f i = f R.x + f R.yz + ∑ i ∈ R.config.unchanged, f i := by
  have h := Finset.add_sum_erase _ f R.xMem
  have h' := Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨R.distinct.symm, R.yzMem⟩)
  rw [← h, ← h']
  simp only [config, add_assoc]

theorem valid (positive : 1 ≤ R.identified.order) (identifiedInduction : R.identified.Induction)
    (x : (R.face R.x).Enlarged) (yz : (R.face R.yz).Enlarged)
    (unchangedInduction : ∀ i ∈ R.config.unchanged, (R.face i).filling.Induction)
    (unchangedEuler : ∀ i ∈ R.config.unchanged,
      (R.face i).filling.TriangulatedDeficiency (R.face i).oldLength) : R.config.Valid where
  identifiedPositive := positive
  identifiedInduction := identifiedInduction
  xEnlarged := x
  yzEnlarged := yz
  unchangedInduction := unchangedInduction
  unchangedEuler := unchangedEuler
  orderEq := by
    change R.result.order = _
    rw [R.orderFill, R.orderRestore, R.sum_faces]
    simp only [config, add_assoc]
  nonBoundaryEdgesEq := by
    change R.result.nonBoundaryEdges = _
    rw [R.edgesFill, R.edgesRestore, R.sum_faces]
    simp only [config, add_assoc]
  resultLongFacesEq := by
    change R.result.longFaces = _
    rw [R.longFill, R.sum_faces]
    rfl
  identifiedLongFacesEq := by
    change R.identified.longFaces = _
    rw [R.longIdentified, R.sum_faces]
    rfl

end RestorationCounts
end FiveMinus.Split
