module

public import FiveMinus.MillerBand
public import FiveMinus.MillerShell

@[expose] public section

/-! The candidate shortcut regions in the heavy band of a separator. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} (M : RotationSystem D)

/-- The part of a band on one side of the initial separator. -/
def bandPart (inner outer side : Set M.Face) : Set M.Face :=
  (outer \ inner) ∩ side

/-- When needed, the inner region fills the hole on one side of the band. -/
def shortcutRegion (inner outer side : Set M.Face) (mergeInner : Bool) : Set M.Face :=
  bandPart M inner outer side ∪ (if mergeInner then inner else ∅)

/-- A shortcut uses edges of the level boundaries or edges of the initial
separator with both incident faces in the band. -/
theorem shortcut_dart_support (hm : SimplePrimal M) {inner outer side : Set M.Face}
    (mergeInner : Bool) (d : D)
    (h : (boundary M (shortcutRegion M inner outer side mergeInner)).Adj (M.tail d) (M.head d)) :
    (boundary M inner).Adj (M.tail d) (M.head d) ∨
      (boundary M outer).Adj (M.tail d) (M.head d) ∨
      ((boundary M side).Adj (M.tail d) (M.head d) ∧
        M.face d ∈ outer \ inner ∧ M.face (M.rev d) ∈ outer \ inner) := by
  have ht := (boundary_dart_iff M hm _ d).mp h
  by_cases hi : (M.face d ∈ inner) = (M.face (M.rev d) ∈ inner)
  · by_cases ho : (M.face d ∈ outer) = (M.face (M.rev d) ∈ outer)
    · have hinner : M.face d ∉ inner := by
        intro hd
        have hd' : M.face (M.rev d) ∈ inner := hi ▸ hd
        cases mergeInner <;> simp [shortcutRegion, bandPart, hd, hd'] at ht
      have houter : M.face d ∈ outer := by
        by_contra hd
        have hd' : M.face (M.rev d) ∉ outer := ho ▸ hd
        have hi' : M.face (M.rev d) ∉ inner := hi ▸ hinner
        cases mergeInner <;> simp [shortcutRegion, bandPart, hinner, hi', hd, hd'] at ht
      have houter' : M.face (M.rev d) ∈ outer := ho ▸ houter
      have hinner' : M.face (M.rev d) ∉ inner := hi ▸ hinner
      have hd : M.face d ∈ outer \ inner := ⟨houter, hinner⟩
      have hd' : M.face (M.rev d) ∈ outer \ inner := ⟨houter', hinner'⟩
      have hside : (M.face d ∈ side) ≠ (M.face (M.rev d) ∈ side) := by
        cases mergeInner <;> simpa [shortcutRegion, bandPart, hd, hd', hinner, hinner'] using ht
      exact .inr (.inr ⟨(boundary_dart_iff M hm _ d).mpr hside, hd, hd'⟩)
    · exact .inr (.inl ((boundary_dart_iff M hm _ d).mpr ho))
  · exact .inl ((boundary_dart_iff M hm _ d).mpr hi)

/-- Within the band the shortcut boundary contains every edge crossing the
initial separator. -/
theorem shortcut_dart_of_band (hm : SimplePrimal M) {inner outer side : Set M.Face}
    (mergeInner : Bool) (d : D) (hd : M.face d ∈ outer \ inner) (hr : M.face (M.rev d) ∈ outer \ inner)
    (hs : (boundary M side).Adj (M.tail d) (M.head d)) :
    (boundary M (shortcutRegion M inner outer side mergeInner)).Adj (M.tail d) (M.head d) := by
  apply (boundary_dart_iff M hm _ d).mpr
  have h := (boundary_dart_iff M hm _ d).mp hs
  cases mergeInner <;> simpa [shortcutRegion, bandPart, hd, hr, hd.2, hr.2] using h

variable [Fintype D]

/-- The total weight of the faces in a region. -/
def regionWeight (w : M.Face → ℕ) (U : Set M.Face) : ℕ :=
  ∑ f ∈ univ.filter (fun f => f ∈ U), w f

private theorem mass_band_le (w : M.Face → ℕ) (inner outer side : Set M.Face) :
    regionWeight M w (bandPart M inner outer side) ≤ regionWeight M w side := by
  have h : univ.filter (fun f => f ∈ bandPart M inner outer side) ⊆ univ.filter (fun f => f ∈ side) := by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2⟩
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

/-- Under the heavy-band conditions, one of the two band parts or the first
part with its hole filled has balanced weight. -/
theorem exists_balanced_shortcut (w : M.Face → ℕ) {inner outer side : Set M.Face}
    (hsub : inner ⊆ outer)
    (hi : 3 * regionWeight M w inner + 1 < (∑ f, w f))
    (ho : 2 * (∑ f, w f) + 1 < 3 * regionWeight M w outer)
    (hs : 3 * regionWeight M w side ≤ 2 * (∑ f, w f) + 1)
    (hsc : 3 * regionWeight M w sideᶜ ≤ 2 * (∑ f, w f) + 1) :
    ∃ (S : Set M.Face) (b : Bool), (S = side ∨ S = sideᶜ) ∧
      Balanced (∑ f, w f) (regionWeight M w (shortcutRegion M inner outer S b)) := by
  let A := bandPart M inner outer side
  let B := bandPart M inner outer sideᶜ
  have hadd : regionWeight M w inner + regionWeight M w outerᶜ +
      regionWeight M w A + regionWeight M w B = ∑ f, w f := by
    simp only [regionWeight, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    by_cases h₁ : f ∈ inner
    · have h₂ := hsub h₁
      simp [A, B, bandPart, h₁, h₂]
    · by_cases h₂ : f ∈ outer
      · by_cases h₃ : f ∈ side <;> simp [A, B, bandPart, h₁, h₂, h₃]
      · simp [A, B, bandPart, h₁, h₂]
  have hfill : regionWeight M w (shortcutRegion M inner outer side true) =
      regionWeight M w inner + regionWeight M w A := by
    simp only [regionWeight, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    by_cases h₁ : f ∈ inner <;> simp [A, shortcutRegion, bandPart, h₁]
  have houter : regionWeight M w outer + regionWeight M w outerᶜ = ∑ f, w f := by
    simp only [regionWeight, Set.mem_compl_iff]
    exact sum_filter_add_sum_filter_not _ _ _
  rcases heavy_ring_balance hadd hi (by omega)
    ((Nat.mul_le_mul_left _ (mass_band_le M w inner outer side)).trans hs)
    ((Nat.mul_le_mul_left _ (mass_band_le M w inner outer sideᶜ)).trans hsc) with h | h | h
  · exact ⟨side, false, .inl rfl, by simpa [shortcutRegion, A] using h⟩
  · exact ⟨sideᶜ, false, .inr rfl, by simpa [shortcutRegion, B] using h⟩
  · exact ⟨side, true, .inl rfl, by simpa [hfill] using h⟩

/-- An edge on a geodesic arm is inside precisely those levels past its
nearer endpoint. The short connection from the arm's far end to the outside
face stays at least as far from the root as the far end. -/
theorem geodesic_arm_edge_faces (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
    (r : M.Vertex) (outside : D) {v : M.Vertex} (p : (primal M).Walk r v)
    (hp : p.length = (primal M).dist r v) (t : (primal M).Walk v (M.tail outside))
    (ht : ∀ x ∈ t.support, p.length ≤ (primal M).dist x r)
    {i : ℕ} (hi : i < p.length) {d : D} (hd : M.tail d = p.getVert i)
    (hd' : M.head d = p.getVert (i + 1)) (k : ℕ) :
    (M.face d ∈ levelFaces M hm htri r outside k ↔ i < k) ∧
      (M.face (M.rev d) ∈ levelFaces M hm htri r outside k ↔ i < k) := by
  by_cases hk : i < k
  · have hlow : (primal M).dist (M.tail d) r < k := by simpa only [hd, geodesic_level hp hi.le] using hk
    obtain ⟨ha, hb⟩ := edge_faces_in_level M hm htri r outside hlow
    exact ⟨iff_of_true ha hk, iff_of_true hb hk⟩
  · let q := ((p.drop (i + 1)).append t).copy hd'.symm rfl
    have hq (x : M.Vertex) (hx : x ∈ q.support) : k < (primal M).dist x r := by
      simp only [q, Walk.support_copy, Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · exact (show k < i + 1 by omega).trans_le (geodesic_drop_level hp hi hx)
      · exact (show k < p.length by omega).trans_le (ht _ hx)
    obtain ⟨ha, hb⟩ := edge_faces_outside_level M hm htri r outside q hq
    exact ⟨iff_of_false ha hk, iff_of_false hb hk⟩

end

end FiveMinus.Miller
