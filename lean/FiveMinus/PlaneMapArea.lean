module

public import FiveMinus.PlaneMapFillingCounts
public import FiveMinus.Area

@[expose] public section

/-! The area and perimeter data for a retained skeleton in a triangulated disc. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Retained.Facial

open scoped Classical BigOperators
open Equiv

universe u v

variable {D : Type u} [Fintype D] {M : RotationSystem D} {S : M.Retained}
variable (hS : S.Facial) (P : M.Disc) (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)

/-- The retained disc with the common outside face. -/
def skeletonDisc : S.map.Disc where
  sphere := hS.sphere P.sphere
  outside := S.outsideFace P keeps
  simple := hS.simple _
  length := hS.length _

theorem filling_area_sum_inside :
    ∑ f ∈ Finset.univ.erase (S.outsideFace P keeps), (hS.filling P.sphere f).area = P.area := by
  have h := hS.filling_area_sum P.sphere
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (S.outsideFace P keeps)),
    hS.outside_filling_area P keeps, ← P.area_add_one] at h
  omega

theorem filling_order_sum_inside (hP : P.Triangulated) :
    (hS.skeletonDisc P keeps).order +
      ∑ f ∈ (hS.skeletonDisc P keeps).innerFaces, (hS.filling P.sphere f).order =
      P.order := by
  let Q := hS.skeletonDisc P keeps
  have qa := Q.euler
  have hp := Q.perimeter_sum
  have hlen : Q.rimLength = P.rimLength := hS.outside_perimeter P keeps
  have hsum : (∑ f ∈ Q.innerFaces, (hS.filling P.sphere f).area) = P.area :=
    hS.filling_area_sum_inside P keeps
  have ht := P.triangulated_area hP
  have hf := Finset.sum_congr (s₁ := Q.innerFaces) rfl (fun f hf =>
    (hS.filling P.sphere f).triangulated_area
      (hS.filling_triangulated P keeps hP (Finset.mem_erase.mp hf).1))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    hS.filling_rimLength, hsum] at hf
  change P.area + Q.area * 2 =
    2 * (∑ f ∈ Q.innerFaces, (hS.filling P.sphere f).order) +
      (∑ f ∈ Q.innerFaces, S.map.perimeter f) at hf
  change Q.order + (∑ f ∈ Q.innerFaces, (hS.filling P.sphere f).order) = P.order
  omega

theorem discounted_eq :
    let Q := hS.skeletonDisc P keeps
    Area.discountedDefect P.rimLength Q.order S.map.edgeCount
      (Q.innerFaces.filter (fun f => 4 ≤ S.map.perimeter f)).card =
    (P.rimLength : ℚ) - 3 - ∑ f ∈ Q.innerFaces, Area.rimWeight (S.map.perimeter f) := by
  let Q := hS.skeletonDisc P keeps
  change Area.discountedDefect P.rimLength Q.order S.map.edgeCount
      (Q.innerFaces.filter (fun f => 4 ≤ S.map.perimeter f)).card = _
  have edgeCount : (Q.deficiency : ℚ) = Area.defect P.rimLength Q.order S.map.edgeCount := by
    simp only [Disc.deficiency, Area.defect, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
      Int.cast_ofNat, show Q.rimLength = P.rimLength from hS.outside_perimeter P keeps]
  have hd : (Q.deficiency : ℚ) =
      (P.rimLength : ℚ) - 3 - ∑ f ∈ Q.innerFaces, ((S.map.perimeter f : ℚ) - 3) := by
    rw [← show Q.rimLength = P.rimLength from hS.outside_perimeter P keeps]
    exact_mod_cast Q.deficiency_eq
  have he (n : ℕ) (hn : 3 ≤ n) :
      Area.rimWeight n = (n : ℚ) - 3 - 4 / 5 * (if 4 ≤ n then 1 else 0) := by
    by_cases h : n = 3
    · norm_num [h, Area.rimWeight]
    · have hl : 4 ≤ n := by omega
      rw [Area.rimWeight, ite_eq_right h, ite_eq_left hl]
      ring
  rw [Finset.sum_congr rfl (fun f _ => he _ (hS.length f)), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hc : ∑ f ∈ Q.innerFaces, (if 4 ≤ S.map.perimeter f then (1 : ℚ) else 0) =
      ((Q.innerFaces.filter fun f => 4 ≤ S.map.perimeter f).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro f _
    split <;> norm_num
  rw [hc, Area.discountedDefect, ← edgeCount, hd]
  ring

def innerFaceNumber : Fin (hS.skeletonDisc P keeps).area ≃
    {f : S.map.Face // f ∈ (hS.skeletonDisc P keeps).innerFaces} :=
  (finCongr (by rw [Fintype.card_coe]; rfl)).trans (Fintype.equivFin _).symm

/-- Construct the numerical skeleton from the actual face fillings of a retained map.
The indexing data locate those fillings in the caller's disc family. -/
def areaSkeleton {Region : Type v} (n k m : Region → ℕ) (d : Region)
    (hP : P.Triangulated)
    (hn : n d = P.area) (hk : k d = P.rimLength) (hm : m d = P.order)
    (index : ∀ f ∈ (hS.skeletonDisc P keeps).innerFaces, Region)
    (an : ∀ f hf, n (index f hf) = (hS.filling P.sphere f).area)
    (ak : ∀ f hf, k (index f hf) = (hS.filling P.sphere f).rimLength)
    (am : ∀ f hf, m (index f hf) = (hS.filling P.sphere f).order)
    (chord : (hS.skeletonDisc P keeps).order = 0 →
      1 ≤ Area.defect P.rimLength (hS.skeletonDisc P keeps).order S.map.edgeCount)
    (singleton : (hS.skeletonDisc P keeps).order = 1 →
      2 ≤ Area.defect P.rimLength (hS.skeletonDisc P keeps).order S.map.edgeCount) :
    Area.Skeleton n k m d := by
  let Q := hS.skeletonDisc P keeps
  let e := hS.innerFaceNumber P keeps
  let loc (i : Fin Q.area) : Region := index (e i).val (e i).property
  have reindex (g : S.map.Face → ℕ) : (∑ i, g (e i).val) = ∑ f ∈ Q.innerFaces, g f := by
    rw [e.sum_comp (fun f => g f.val), Finset.sum_coe_sort]
  have reindexRat (g : S.map.Face → ℚ) : (∑ i, g (e i).val) = ∑ f ∈ Q.innerFaces, g f := by
    rw [e.sum_comp (fun f => g f.val), Finset.sum_coe_sort]
  have locateK (i : Fin Q.area) : k (loc i) = S.map.perimeter (e i).val :=
    (ak _ _).trans (hS.filling_rimLength P.sphere _)
  refine
    { order := Q.order
      edges := S.map.edgeCount
      faceCount := Q.area
      face := loc
      faceCount_eq := ?_
      area_eq := ?_
      interior_eq := ?_
      discounted_eq := ?_
      chord_bound := fun h => hk.symm ▸ chord h
      singleton_bound := fun h => hk.symm ▸ singleton h }
  · have h := Q.euler
    have hlen : Q.rimLength = P.rimLength := hS.outside_perimeter P keeps
    rw [hk]
    omega
  · rw [hn, Finset.sum_congr rfl (fun i _ => an (e i).val (e i).property),
      reindex (fun f => (hS.filling P.sphere f).area)]
    exact hS.filling_area_sum_inside P keeps
  · rw [hm, Finset.sum_congr rfl (fun i _ => am (e i).val (e i).property),
      reindex (fun f => (hS.filling P.sphere f).order)]
    exact hS.filling_order_sum_inside P keeps hP
  · have count : Area.longFaceCount k loc =
        (Q.innerFaces.filter (fun f => 4 ≤ S.map.perimeter f)).card := by
      simp only [Area.longFaceCount, Finset.card_filter, locateK]
      exact reindex (fun f => if 4 ≤ S.map.perimeter f then 1 else 0)
    simp only [hk, count, locateK]
    rw [reindexRat (fun f => Area.rimWeight (S.map.perimeter f))]
    exact hS.discounted_eq P keeps

theorem areaSkeleton_longFaceCount {Region : Type v} (n k m : Region → ℕ) (d : Region)
    (hP : P.Triangulated)
    (hn : n d = P.area) (hk : k d = P.rimLength) (hm : m d = P.order)
    (index : ∀ f ∈ (hS.skeletonDisc P keeps).innerFaces, Region)
    (an : ∀ f hf, n (index f hf) = (hS.filling P.sphere f).area)
    (ak : ∀ f hf, k (index f hf) = (hS.filling P.sphere f).rimLength)
    (am : ∀ f hf, m (index f hf) = (hS.filling P.sphere f).order)
    (chord : (hS.skeletonDisc P keeps).order = 0 →
      1 ≤ Area.defect P.rimLength (hS.skeletonDisc P keeps).order S.map.edgeCount)
    (singleton : (hS.skeletonDisc P keeps).order = 1 →
      2 ≤ Area.defect P.rimLength (hS.skeletonDisc P keeps).order S.map.edgeCount) :
    Area.longFaceCount k (hS.areaSkeleton P keeps n k m d hP hn hk hm index an ak am chord
      singleton).face =
    ((hS.skeletonDisc P keeps).innerFaces.filter fun f => 4 ≤ S.map.perimeter f).card := by
  let e := hS.innerFaceNumber P keeps
  let loc (i : Fin (hS.skeletonDisc P keeps).area) : Region := index (e i).val (e i).property
  change Area.longFaceCount k loc = _
  have perimeter (i : Fin (hS.skeletonDisc P keeps).area) :
      k (loc i) = S.map.perimeter (e i).val :=
    (ak _ _).trans (hS.filling_rimLength P.sphere _)
  simp only [Area.longFaceCount, Finset.card_filter, perimeter]
  let weight (f : S.map.Face) : ℕ := if 4 ≤ S.map.perimeter f then 1 else 0
  change (∑ i, weight (e i).val) = ∑ f ∈ (hS.skeletonDisc P keeps).innerFaces, weight f
  rw [e.sum_comp (fun f => weight f.val), Finset.sum_coe_sort]

end FiveMinus.PlaneMap.RotationSystem.Retained.Facial
