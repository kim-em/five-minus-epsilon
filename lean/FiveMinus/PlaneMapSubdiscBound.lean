module

public import FiveMinus.PlaneMapRealise

@[expose] public section

/-! The discounted defect of a disc after filling the faces of a retained map. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Finset
open scoped Classical BigOperators

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D}

/-- The defect measured on the ordinary edges and the actual inner faces of a disc. -/
def Disc.score (P : M.Disc) : ℚ :=
  Area.discountedDefect P.rimLength P.order M.edgeCount P.longInnerFaces

theorem Disc.area_pos (P : M.Disc) : 0 < P.area := by
  by_contra! h
  have eq : P.area = 0 := by omega
  have inner : P.innerFaces = ∅ := card_eq_zero.mp eq
  have perimeter := P.perimeter_sum
  rw [inner, sum_empty, zero_add] at perimeter
  change P.rimLength = 2 * M.edgeCount at perimeter
  have euler := P.euler
  rw [eq, add_zero, perimeter] at euler
  have edges : M.edgeCount ≤ 1 := by omega
  have length : 3 ≤ P.rimLength := P.length
  rw [perimeter] at length
  omega

theorem Disc.rimLength_le_edges (P : M.Disc) : P.rimLength ≤ M.edgeCount := by
  have := P.euler
  have := P.area_pos
  omega

theorem Disc.defect_nonneg_of_zero (P : M.Disc) (h : P.order = 0) :
    0 ≤ Area.defect P.rimLength P.order M.edgeCount := by
  have hE : (P.rimLength : ℚ) ≤ M.edgeCount := by exact_mod_cast P.rimLength_le_edges
  simp only [Area.defect, h, Nat.cast_zero, mul_zero, sub_zero]
  linarith

theorem Disc.score_ge_defect (P : M.Disc) :
    Area.defect P.rimLength P.order M.edgeCount ≤ P.score := by
  unfold Disc.score Area.discountedDefect
  have : (0 : ℚ) ≤ 4 / 5 * P.longInnerFaces := by positivity
  linarith

namespace Retained.Facial

variable {S : M.Retained} (A : S.Facial) (P : M.Disc)
variable (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)

private theorem outside_filling_order :
    (A.filling P.sphere (S.outsideFace P keeps)).order = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have outside := (mem_sdiff.mp hv).2
  obtain ⟨d, hd, own⟩ := A.fillingInterior_original_dart P.sphere _ v outside
  have hosted := keeps d ((A.faceOwner_outside_iff P keeps _).mp own)
  exact A.fillingInterior_unused P.sphere _ v outside
    ((S.vertexEmbedding_range _).mpr ⟨⟨d, hosted⟩, hd⟩)

/-- Vertex additivity for arbitrary disc fillings, without a triangulation hypothesis. -/
theorem filling_order_sum_general :
    (A.skeletonDisc P keeps).order +
      ∑ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.filling P.sphere f).order = P.order := by
  let Q := A.skeletonDisc P keeps
  have h := A.filling_order_sum P.sphere
  rw [← sum_erase_add _ _ (mem_univ (S.outsideFace P keeps)),
    A.outside_filling_order P keeps, add_zero] at h
  have hp := P.order_add_rimLength
  have hq := Q.order_add_rimLength
  change Q.order + Q.rimLength = S.map.vertexCount at hq
  have length : Q.rimLength = P.rimLength := A.outside_perimeter P keeps
  change Q.order + (∑ f ∈ univ.erase (S.outsideFace P keeps), (A.filling P.sphere f).order) = _
  omega

private theorem filling_long_eq (f : S.map.Face) :
    (A.filling P.sphere f).longInnerFaces =
      (univ.filter (fun F => A.faceOwner P.sphere F = f ∧ 4 ≤ M.perimeter F)).card := by
  let C := A.fillingCycle f
  let i := Retained.Facial.fillingIndex f
  let e := (Equiv.subtypeEquivRight (A.faceOwner_eq_iff P.sphere f)).trans (C.rightInnerFaces P.sphere i)
  have per (F : {F // A.faceOwner P.sphere F = f}) :
      (A.fillingMap f).perimeter (e F).val = M.perimeter F.val :=
    C.originalFaceEmbedding_perimeter _ _
  have ee := e.subtypeEquiv (p := fun F => 4 ≤ M.perimeter F.val)
    (q := fun F => 4 ≤ (A.fillingMap f).perimeter F.val)
    (fun f => by rw [per])
  have es := (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun F => A.faceOwner P.sphere F = f) (fun F => 4 ≤ M.perimeter F)).symm
  let left := (A.filling P.sphere f).innerFaces.filter (fun F => 4 ≤ (A.fillingMap f).perimeter F)
  let right := univ.filter (fun F => A.faceOwner P.sphere F = f ∧ 4 ≤ M.perimeter F)
  change left.card = right.card
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine (Equiv.subtypeEquivRight (fun _ => mem_filter)).trans ?_
  refine ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans (es.trans ee).symm).trans ?_
  exact Equiv.subtypeEquivRight (fun _ => by simp [right])

/-- The long faces of the original disc belong to exactly one inner filling. -/
theorem filling_long_sum :
    (∑ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.filling P.sphere f).longInnerFaces) =
      P.longInnerFaces := by
  let inner := (A.skeletonDisc P keeps).innerFaces
  have par : P.longInnerFaces =
      (univ.filter (fun F => F ∈ P.innerFaces ∧ 4 ≤ M.perimeter F)).card := by
    unfold Disc.longInnerFaces
    congr 1
    ext F
    simp only [mem_filter, mem_univ, true_and]
  rw [par, sum_congr rfl (fun f _ => A.filling_long_eq P f)]
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hF : F = P.outside
  · subst F
    simp only [show P.outside ∉ P.innerFaces from notMem_erase _ _, false_and, ite_false]
    apply sum_eq_zero
    intro f hf
    have ne : A.faceOwner P.sphere P.outside ≠ f := by
      rw [(A.faceOwner_outside_iff P keeps _).mpr rfl]
      exact (mem_erase.mp hf).1.symm
    simp [ne]
  · have hOwn : A.faceOwner P.sphere F ∈ inner :=
      mem_erase.mpr ⟨fun h => hF ((A.faceOwner_outside_iff P keeps _).mp h), mem_univ _⟩
    rw [sum_eq_single (A.faceOwner P.sphere F)]
    · simp only [true_and, eq_self, show F ∈ P.innerFaces from mem_erase.mpr ⟨hF, mem_univ _⟩]
    · intro f _ hf
      simp [hf.symm]
    · exact fun hm => (hm hOwn).elim

/-- Every filling contributes its edges beyond its own rim. -/
theorem filling_edges_sum :
    M.edgeCount + (∑ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.filling P.sphere f).rimLength) =
      S.map.edgeCount +
        (∑ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.fillingMap f).edgeCount) := by
  let Q := A.skeletonDisc P keeps
  have area := A.filling_area_sum_inside P keeps
  have order := A.filling_order_sum_general P keeps
  have hP := P.euler
  have hQ := Q.euler
  have length : Q.rimLength = P.rimLength := A.outside_perimeter P keeps
  have heuler := sum_congr (s₁ := Q.innerFaces) rfl (fun f _ => (A.filling P.sphere f).euler)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at heuler
  change Q.order + (∑ f ∈ Q.innerFaces, (A.filling P.sphere f).order) = P.order at order
  change (∑ f ∈ Q.innerFaces, (A.filling P.sphere f).area) = P.area at area
  change Q.order + Q.rimLength + Q.area = S.map.edgeCount + 1 at hQ
  change _ = _ + Q.area at heuler
  change M.edgeCount + (∑ f ∈ Q.innerFaces, (A.filling P.sphere f).rimLength) =
    S.map.edgeCount + (∑ f ∈ Q.innerFaces, (A.fillingMap f).edgeCount)
  omega

/-- Each inner filling has fewer edges than the whole disc when the skeleton has
at least two inner faces. -/
theorem filling_edges_lt (multi : 2 ≤ (A.skeletonDisc P keeps).area)
    {f : S.map.Face} (hf : f ∈ (A.skeletonDisc P keeps).innerFaces) :
    (A.fillingMap f).edgeCount < M.edgeCount := by
  let Q := A.skeletonDisc P keeps
  let extra (g : S.map.Face) : ℚ :=
    ((A.fillingMap g).edgeCount : ℚ) - (A.filling P.sphere g).rimLength
  have eq : (M.edgeCount : ℚ) =
      S.map.edgeCount + ∑ g ∈ Q.innerFaces, extra g := by
    have he : (M.edgeCount : ℚ) + (∑ g ∈ Q.innerFaces, ((A.filling P.sphere g).rimLength : ℚ)) =
        (S.map.edgeCount : ℚ) + (∑ g ∈ Q.innerFaces, ((A.fillingMap g).edgeCount : ℚ)) := by
      exact_mod_cast A.filling_edges_sum P keeps
    simp only [extra, sum_sub_distrib]
    linarith
  have nonneg (g : S.map.Face) : 0 ≤ extra g := by
    have hg : ((A.filling P.sphere g).rimLength : ℚ) ≤ (A.fillingMap g).edgeCount := by
      exact_mod_cast (A.filling P.sphere g).rimLength_le_edges
    dsimp only [extra]
    linarith
  have bound := single_le_sum (f := extra) (fun g _ => nonneg g) hf
  have hper : S.map.perimeter f ≤ S.map.vertexCount := by
    rw [perimeter, S.map.vertexCount_eq]
    apply Fintype.card_le_of_injective (fun a : S.FaceDarts f => S.map.tail a.val)
    intro a b h
    exact Subtype.ext (A.simple f a.property b.property h)
  have hmulti : 2 ≤ Q.area := multi
  have euler := Q.euler
  have verts := Q.order_add_rimLength
  change _ = S.map.edgeCount + 1 at euler
  change _ = S.map.vertexCount at verts
  have hlt : ((A.filling P.sphere f).rimLength : ℚ) < S.map.edgeCount := by
    rw [A.filling_rimLength]
    exact_mod_cast (show S.map.perimeter f < S.map.edgeCount by omega)
  dsimp only [extra] at bound
  exact_mod_cast (show ((A.fillingMap f).edgeCount : ℚ) < M.edgeCount by linarith)

/-- The skeleton contributes its ordinary defect. Each inner filling contributes its
discounted defect, with every long face counted once. -/
theorem filling_score :
    P.score = Area.defect P.rimLength (A.skeletonDisc P keeps).order S.map.edgeCount +
      ∑ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.filling P.sphere f).score := by
  let Q := A.skeletonDisc P keeps
  have order := A.filling_order_sum_general P keeps
  have long := A.filling_long_sum P keeps
  have he := A.filling_edges_sum P keeps
  have he' : (M.edgeCount : ℚ) + (∑ f ∈ Q.innerFaces, ((A.filling P.sphere f).rimLength : ℚ)) =
      (S.map.edgeCount : ℚ) + (∑ f ∈ Q.innerFaces, ((A.fillingMap f).edgeCount : ℚ)) := by
    exact_mod_cast he
  have ho : (Q.order : ℚ) + (∑ f ∈ Q.innerFaces, ((A.filling P.sphere f).order : ℚ)) =
      P.order := by exact_mod_cast order
  have hl : (∑ f ∈ Q.innerFaces, ((A.filling P.sphere f).longInnerFaces : ℚ)) =
      P.longInnerFaces := by exact_mod_cast long
  unfold Disc.score Area.discountedDefect Area.defect
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

/-- The induction hypothesis applied to the actual inner fillings of the skeleton. -/
def FillingInduction : Prop :=
  ∀ f ∈ (A.skeletonDisc P keeps).innerFaces, (A.fillingMap f).edgeCount < M.edgeCount →
    ((A.filling P.sphere f).order = 1 → 2 ≤ (A.filling P.sphere f).score) ∧
    (2 ≤ (A.filling P.sphere f).order →
      283 / 100 + Area.rho * (A.filling P.sphere f).order ≤ (A.filling P.sphere f).score)

private theorem filling_score_lower
    (ih : A.FillingInduction P keeps) (multi : 2 ≤ (A.skeletonDisc P keeps).area)
    {f : S.map.Face} (hf : f ∈ (A.skeletonDisc P keeps).innerFaces) :
    Area.rho * (A.filling P.sphere f).order +
      (if 0 < (A.filling P.sphere f).order then 19 / 10 else 0) ≤ (A.filling P.sphere f).score := by
  let F := A.filling P.sphere f
  obtain ⟨one, many⟩ := ih f hf (A.filling_edges_lt P keeps multi hf)
  change (Area.rho * (F.order : ℚ) + (if 0 < F.order then 19 / 10 else 0)) ≤ F.score
  by_cases empty : F.order = 0
  · simp only [empty, lt_self_iff_false, ite_false, Nat.cast_zero, mul_zero, add_zero]
    exact (F.defect_nonneg_of_zero empty).trans F.score_ge_defect
  · rw [ite_eq_left (Nat.pos_of_ne_zero empty)]
    by_cases singleton : F.order = 1
    · have h := one singleton
      rw [singleton, Nat.cast_one, mul_one]
      norm_num [Area.rho] at *
      linarith
    · have hm : 2 ≤ F.order := by omega
      have h : 283 / 100 + Area.rho * F.order ≤ F.score := many hm
      linarith

private theorem filling_score_with_bonus
    (ih : A.FillingInduction P keeps) (multi : 2 ≤ (A.skeletonDisc P keeps).area)
    {f : S.map.Face} (hf : f ∈ (A.skeletonDisc P keeps).innerFaces) {bonus : ℚ}
    (hbonus : Area.rho * (A.filling P.sphere f).order + bonus ≤ (A.filling P.sphere f).score) :
    Area.defect P.rimLength (A.skeletonDisc P keeps).order S.map.edgeCount +
      Area.rho * ((P.order : ℚ) - (A.skeletonDisc P keeps).order) + bonus ≤ P.score := by
  let Q := A.skeletonDisc P keeps
  have all : ∀ g ∈ Q.innerFaces,
      Area.rho * (A.filling P.sphere g).order + (if g = f then bonus else 0) ≤
      (A.filling P.sphere g).score := by
    intro g hg
    rcases eq_or_ne g f with rfl | h
    · rw [ite_eq_left rfl]
      exact hbonus
    · rw [ite_eq_right h, add_zero]
      have h₁ := A.filling_score_lower P keeps ih multi hg
      have h₂ : 0 ≤ (if 0 < (A.filling P.sphere g).order then (19 / 10 : ℚ) else 0) := by
        split <;> norm_num
      linarith
  have total := sum_le_sum all
  simp only [sum_add_distrib, ← mul_sum] at total
  have hF : f ∈ Q.innerFaces := hf
  have hb : (∑ g ∈ Q.innerFaces, if g = f then bonus else 0) = bonus := by simp [hF]
  rw [hb] at total
  have order : (Q.order : ℚ) + (∑ g ∈ Q.innerFaces, ((A.filling P.sphere g).order : ℚ)) =
      P.order := by exact_mod_cast A.filling_order_sum_general P keeps
  have ord' : (∑ g ∈ Q.innerFaces, ((A.filling P.sphere g).order : ℚ)) =
      (P.order : ℚ) - Q.order := by linarith
  rw [ord'] at total
  rw [A.filling_score P keeps]
  change Area.defect P.rimLength Q.order S.map.edgeCount +
      Area.rho * ((P.order : ℚ) - Q.order) + bonus ≤
    Area.defect P.rimLength Q.order S.map.edgeCount +
      ∑ g ∈ Q.innerFaces, (A.filling P.sphere g).score
  linarith

/-- A retained rim with at least one chord rules out a minimal counterexample. -/
theorem bound_of_chord_skeleton (hP : 2 ≤ P.order)
    (hzero : (A.skeletonDisc P keeps).order = 0)
    (hchord : P.rimLength < S.map.edgeCount)
    (ih : A.FillingInduction P keeps) :
    283 / 100 + Area.rho * P.order ≤ P.score := by
  let Q := A.skeletonDisc P keeps
  have qzero : Q.order = 0 := hzero
  have lens : Q.rimLength = P.rimLength := A.outside_perimeter P keeps
  have euler := Q.euler
  change Q.order + Q.rimLength + Q.area = S.map.edgeCount + 1 at euler
  have multi : 2 ≤ Q.area := by omega
  have hs : 1 ≤ Area.defect P.rimLength Q.order S.map.edgeCount := by
    have he : (P.rimLength : ℚ) + 1 ≤ S.map.edgeCount := by exact_mod_cast hchord
    simp only [Area.defect, show Q.order = 0 from hzero, Nat.cast_zero, mul_zero, sub_zero]
    linarith
  by_cases large : ∃ f ∈ Q.innerFaces, 2 ≤ (A.filling P.sphere f).order
  · obtain ⟨f, hf, hl⟩ := large
    have sub := (ih f hf (A.filling_edges_lt P keeps multi hf)).2 hl
    have b := A.filling_score_with_bonus P keeps ih multi hf (bonus := 283 / 100) (by linarith)
    rw [hzero, Nat.cast_zero, sub_zero] at b
    rw [qzero] at hs
    linarith
  · have all : ∀ f ∈ Q.innerFaces,
        (19 / 10 + Area.rho) * (A.filling P.sphere f).order ≤ (A.filling P.sphere f).score := by
      intro f hf
      have lower := A.filling_score_lower P keeps ih multi hf
      have small : (A.filling P.sphere f).order < 2 :=
        Nat.lt_of_not_ge (fun h => large ⟨f, hf, h⟩)
      have poss : (A.filling P.sphere f).order = 0 ∨ (A.filling P.sphere f).order = 1 := by omega
      rcases poss with hz | ho
      · simpa [hz] using lower
      · simpa [ho, add_comm] using lower
    have total := sum_le_sum all
    rw [← mul_sum] at total
    have order := A.filling_order_sum_general P keeps
    rw [hzero, zero_add] at order
    have ord' : (∑ g ∈ Q.innerFaces, ((A.filling P.sphere g).order : ℚ)) = P.order := by
      exact_mod_cast order
    rw [ord'] at total
    have hm : (2 : ℚ) ≤ P.order := by exact_mod_cast hP
    rw [A.filling_score P keeps]
    change 283 / 100 + Area.rho * P.order ≤ Area.defect P.rimLength Q.order S.map.edgeCount +
      ∑ f ∈ Q.innerFaces, (A.filling P.sphere f).score
    nlinarith

/-- A skeleton retaining one interior vertex and five spokes rules out a minimal counterexample. -/
theorem bound_of_spoke_skeleton (hP : 2 ≤ P.order)
    (hone : (A.skeletonDisc P keeps).order = 1)
    (hspokes : P.rimLength + 5 ≤ S.map.edgeCount)
    (ih : A.FillingInduction P keeps) :
    283 / 100 + Area.rho * P.order ≤ P.score := by
  let Q := A.skeletonDisc P keeps
  have qone : Q.order = 1 := hone
  have lens : Q.rimLength = P.rimLength := A.outside_perimeter P keeps
  have euler := Q.euler
  change Q.order + Q.rimLength + Q.area = S.map.edgeCount + 1 at euler
  have multi : 2 ≤ Q.area := by omega
  have hs : 2 ≤ Area.defect P.rimLength Q.order S.map.edgeCount := by
    have he : (P.rimLength : ℚ) + 5 ≤ S.map.edgeCount := by exact_mod_cast hspokes
    simp only [Area.defect, show Q.order = 1 from hone, Nat.cast_one, mul_one]
    linarith
  have positive : ∃ f ∈ Q.innerFaces, 0 < (A.filling P.sphere f).order := by
    by_contra! allZero
    have all : (∑ f ∈ Q.innerFaces, (A.filling P.sphere f).order) = 0 :=
      sum_eq_zero (fun f hf => Nat.eq_zero_of_le_zero (allZero f hf))
    have eq := A.filling_order_sum_general P keeps
    change Q.order + (∑ f ∈ Q.innerFaces, (A.filling P.sphere f).order) = P.order at eq
    omega
  obtain ⟨f, hf, hp⟩ := positive
  have lower := A.filling_score_lower P keeps ih multi hf
  rw [ite_eq_left hp] at lower
  have result := A.filling_score_with_bonus P keeps ih multi hf lower
  rw [hone, Nat.cast_one] at result
  rw [qone] at hs
  norm_num [Area.rho] at result ⊢
  linarith

end Retained.Facial
end FiveMinus.PlaneMap.RotationSystem
