module

public import FiveMinus.ChargesSplitAccounting
public import FiveMinus.ChargesPathVertices
public import FiveMinus.PlaneMapFillingCounts

@[expose] public section

/-! The exact splitting counts for the two transition faces of a retained
disc skeleton. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open Split Equiv Finset
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (F : S.Facial) (P : M.Disc) (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)

def restoredDisc : S.map.Disc where
  sphere := F.sphere P.sphere
  outside := S.outsideFace P keeps
  simple := F.simple _
  length := F.length _

theorem restored_rimLength : (F.restoredDisc P keeps).rimLength = P.rimLength :=
  F.outside_perimeter P keeps

theorem outerFilling_edgeCount : (F.fillingMap (S.outsideFace P keeps)).edgeCount = P.rimLength := by
  let f := S.outsideFace P keeps
  have h := Fintype.card_congr (F.fillingDarts P.sphere f)
  rw [Fintype.card_sum] at h
  change Fintype.card {d : D // F.faceOwner P.sphere (M.face d) = f} +
    S.map.perimeter f = Fintype.card _ at h
  have he : Fintype.card {d : D // F.faceOwner P.sphere (M.face d) = f} = P.rimLength :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => F.faceOwner_outside_iff P keeps _))
  have hs : S.map.perimeter f = P.rimLength := F.outside_perimeter P keeps
  have hc := (F.fillingMap f).card_darts
  have heq : P.rimLength + P.rimLength = 2 * (F.fillingMap f).edgeCount := by
    calc
      _ = Fintype.card {d : D // F.faceOwner P.sphere (M.face d) = f} + S.map.perimeter f :=
        congrArg₂ (· + ·) he.symm hs.symm
      _ = _ := h.trans hc
  change (F.fillingMap f).edgeCount = _
  omega

theorem outerFilling_order : (F.filling P.sphere (S.outsideFace P keeps)).order = 0 := by
  have h := (F.filling P.sphere (S.outsideFace P keeps)).euler
  rw [F.filling_rimLength, F.outside_perimeter P keeps, F.outside_filling_area P keeps,
    F.outerFilling_edgeCount P keeps] at h
  omega

theorem order_partition : P.order = (F.restoredDisc P keeps).order +
    ∑ f ∈ (F.restoredDisc P keeps).innerFaces, (F.filling P.sphere f).order := by
  have h := F.filling_order_sum P.sphere
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (S.outsideFace P keeps)),
    F.outerFilling_order P keeps] at h
  have h₁ := P.order_add_rimLength
  have h₂ := (F.restoredDisc P keeps).order_add_rimLength
  rw [F.restored_rimLength P keeps] at h₂
  change P.order = (F.restoredDisc P keeps).order +
    ∑ f ∈ Finset.univ.erase (S.outsideFace P keeps), (F.filling P.sphere f).order
  omega

theorem edge_partition :
    (Filling.ofDisc P).nonBoundaryEdges =
      (Filling.ofDisc (F.restoredDisc P keeps)).nonBoundaryEdges +
        ∑ f ∈ (F.restoredDisc P keeps).innerFaces, (Filling.ofDisc (F.filling P.sphere f)).nonBoundaryEdges := by
  have hedge := F.filling_edgeCount_sum P.sphere
  have hlen := S.map.sum_perimeter
  let outside := S.outsideFace P keeps
  change (∑ f, (F.fillingMap f).edgeCount) = _ at hedge
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ outside), F.outerFilling_edgeCount P keeps] at hedge
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ outside), F.outside_perimeter P keeps] at hlen
  have h₁ : (∑ f ∈ Finset.univ.erase outside, ((F.fillingMap f).edgeCount : ℤ)) + P.rimLength =
        (M.edgeCount : ℤ) + S.map.edgeCount := by exact_mod_cast hedge
  have h₂ : (∑ f ∈ Finset.univ.erase outside, (S.map.perimeter f : ℤ)) + P.rimLength =
        2 * (S.map.edgeCount : ℤ) := by exact_mod_cast hlen
  simp only [Filling.ofDisc_nonBoundaryEdges, F.filling_rimLength, F.restored_rimLength P keeps,
    Finset.sum_sub_distrib]
  change (M.edgeCount : ℤ) - P.rimLength = (S.map.edgeCount : ℤ) - P.rimLength +
    ((∑ f ∈ Finset.univ.erase outside, ((F.fillingMap f).edgeCount : ℤ)) -
      (∑ f ∈ Finset.univ.erase outside, (S.map.perimeter f : ℤ)))
  linarith

variable (sphere : M.Sphere)

def insideFaces (f : S.map.Face) :
    {g : M.Face // F.faceOwner sphere g = f} ≃
      {g : (F.fillingMap f).Face // g ∈ (F.filling sphere f).innerFaces} :=
  (Equiv.subtypeEquivRight (F.faceOwner_eq_iff sphere f)).trans
    ((F.fillingCycle f).rightInnerFaces sphere (fillingIndex f))

theorem insideFaces_perimeter (f : S.map.Face) (g : {g : M.Face // F.faceOwner sphere g = f}) :
    (F.fillingMap f).perimeter (F.insideFaces sphere f g).val = M.perimeter g.val :=
  (F.fillingCycle f).originalFaceEmbedding_perimeter _
    ⟨g.val, (F.faceOwner_eq_iff sphere f g.val).mp g.property⟩

theorem filling_long_eq (f : S.map.Face) :
    (Filling.ofDisc (F.filling sphere f)).longFaces =
      (Finset.univ.filter fun g => F.faceOwner sphere g = f ∧ 4 ≤ M.perimeter g).card := by
  let lhs := ((F.filling sphere f).innerFaces).filter fun g => 4 ≤ (F.fillingMap f).perimeter g
  let rhs := Finset.univ.filter fun g => F.faceOwner sphere g = f ∧ 4 ≤ M.perimeter g
  change lhs.card = rhs.card
  rw [← Fintype.card_coe lhs, ← Fintype.card_coe rhs]
  let e := F.insideFaces sphere f
  let toFun (g : lhs) : rhs :=
    let z := e.symm ⟨g.val, (Finset.mem_filter.mp g.property).1⟩
    ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property, by
      rw [← F.insideFaces_perimeter sphere f z]
      have h := congrArg Subtype.val (e.apply_symm_apply
        (⟨g.val, (Finset.mem_filter.mp g.property).1⟩ :
          {q : (F.fillingMap f).Face // q ∈ (F.filling sphere f).innerFaces}))
      rw [h]
      exact (Finset.mem_filter.mp g.property).2⟩⟩
  let invFun (g : rhs) : lhs :=
    let z : {g : M.Face // F.faceOwner sphere g = f} := ⟨g.val, (Finset.mem_filter.mp g.property).2.1⟩
    ⟨(e z).val, Finset.mem_filter.mpr ⟨(e z).property, by
      rw [F.insideFaces_perimeter]
      exact (Finset.mem_filter.mp g.property).2.2⟩⟩
  refine Fintype.card_congr ⟨toFun, invFun, ?_, ?_⟩
  · intro g
    apply Subtype.ext
    exact congrArg (fun q : {g : (F.fillingMap f).Face // g ∈ (F.filling sphere f).innerFaces} => q.val)
      (e.apply_symm_apply ⟨g.val, (Finset.mem_filter.mp g.property).1⟩)
  · intro g
    apply Subtype.ext
    exact congrArg (fun q : {g : M.Face // F.faceOwner sphere g = f} => q.val)
      (e.symm_apply_apply ⟨g.val, (Finset.mem_filter.mp g.property).2.1⟩)

theorem long_partition :
    (Filling.ofDisc P).longFaces = ∑ f ∈ (F.restoredDisc P keeps).innerFaces,
      (Filling.ofDisc (F.filling P.sphere f)).longFaces := by
  simp only [F.filling_long_eq]
  let large := (Finset.univ : Finset M.Face).filter fun f => 4 ≤ M.perimeter f
  let outside := S.outsideFace P keeps
  have he (f : S.map.Face) : (Finset.univ.filter fun g =>
      F.faceOwner P.sphere g = f ∧ 4 ≤ M.perimeter g) =
      large.filter (fun g => F.faceOwner P.sphere g = f) := by
    ext g
    simp [large, and_comm]
  simp only [he, RotationSystem.Disc.innerFaces, restoredDisc]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have heq : (large.filter fun g => F.faceOwner P.sphere g ∈ Finset.univ.erase outside) =
      P.innerFaces.filter (fun g => 4 ≤ M.perimeter g) := by
    ext g
    simp [large, outside, RotationSystem.Disc.innerFaces, F.faceOwner_outside_iff P keeps, and_comm]
  change _ = (large.filter fun g => F.faceOwner P.sphere g ∈ Finset.univ.erase outside).card
  rw [heq]
  rfl

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
