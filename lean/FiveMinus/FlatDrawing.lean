module

public import FiveMinus.FlatDrawingChords

@[expose] public section

/-! A book frame admits noncrossing chords and one star when no chord separates its spokes. -/

noncomputable section
namespace FiveMinus
open SimpleGraph Finset Function
open scoped Classical

namespace Book.SplitPoint

variable {D : Type*} [Fintype D] {G : SimpleGraph D} {k : ℕ}
  (L : Layout G) (r : Fin k → D) (p last : Fin k)
  (F : SimpleGraph (Fin k)) (S : Finset (Fin k))

def augmentedGraph : SimpleGraph (SplitPoint D) :=
  splitGraph L (r p) ⊔ addedGraph r p last F S

private def augmentedPage (a b : SplitPoint D) :=
  if (addedGraph r p last F S).Adj a b then true else (splitLayout L (r p)).page a b

@[no_expose] def augmentedLayout (hr : Exposed L r) (hF : Chords F) (hS : StarCompatible F S)
    (hp : p ∈ S) (hlast : last ∈ S) (hmin : ∀ s ∈ S, p ≤ s) (hmax : ∀ s ∈ S, s ≤ last) :
    Layout (augmentedGraph L r p last F S) where
  coord := coord L (r p)
  page := augmentedPage L r p last F S
  symm a b := by
    simp only [augmentedPage, (addedGraph r p last F S).adj_comm b a, (splitLayout L (r p)).symm b a]
  uncrossed := by
    intro a b c d hab hcd he h₁ h₂ h₃
    change (splitGraph L (r p)).Adj a b ∨ (addedGraph r p last F S).Adj a b at hab
    change (splitGraph L (r p)).Adj c d ∨ (addedGraph r p last F S).Adj c d at hcd
    by_cases hA : (addedGraph r p last F S).Adj a b <;>
      by_cases hB : (addedGraph r p last F S).Adj c d
    · exact addedGraph_uncrossed L r p last F S hr hF hS hp hlast hmin hmax hA hB h₁ h₂ h₃
    · obtain ⟨i, j, hia, hjb⟩ := addedGraph_slots r p last F S hA
      have he' : (splitLayout L (r p)).page c d = true := by
        simpa [augmentedPage, hA, hB] using he.symm
      exact splitLayout_exposed L (r p) hr (hcd.resolve_right hB) he' hjb h₂ h₃
    · obtain ⟨i, j, hic, hjd⟩ := addedGraph_slots r p last F S hB
      have he' : (splitLayout L (r p)).page a b = true := by
        simpa [augmentedPage, hA, hB] using he
      exact splitLayout_exposed L (r p) hr (hab.resolve_right hA) he' hic h₁ h₂
    · have he' : (splitLayout L (r p)).page a b = (splitLayout L (r p)).page c d := by
        simpa [augmentedPage, hA, hB] using he
      exact (splitLayout L (r p)).uncrossed (hab.resolve_right hA) (hcd.resolve_right hB) he'
        (by simpa only [splitLayout_coord] using h₁)
        (by simpa only [splitLayout_coord] using h₂)
        (by simpa only [splitLayout_coord] using h₃)

end Book.SplitPoint

namespace Book.Frame
open SplitPoint
universe u v

variable {W : Type v} {k : ℕ} {J : SimpleGraph W} {b : Fin k → W}
  (B : Frame.{u} J b) (p last : Fin k) (F : SimpleGraph (Fin k)) (S : Finset (Fin k))

private def extendedLabel (z : SplitPoint B.points) : Option W :=
  if z = centre then none else some (B.label (base (B.slots p) z))

@[simp] private theorem extendedLabel_centre : B.extendedLabel p centre = none := by
  simp [extendedLabel]

@[simp] private theorem extendedLabel_old (a : B.points) :
    B.extendedLabel p (old a) = some (B.label a) := by
  simp [extendedLabel]

@[simp] private theorem extendedLabel_duplicate :
    B.extendedLabel p duplicate = some (B.label (B.slots p)) := by
  simp [extendedLabel]

@[simp] private theorem extendedLabel_endpoint (a b' : B.points) :
    B.extendedLabel p (endpoint B.layout (B.slots p) a b') = some (B.label a) := by
  simp [extendedLabel, endpoint_ne_centre]

@[simp] private theorem extendedLabel_chordEnd (i j : Fin k) :
    B.extendedLabel p (chordEnd B.slots p last i j) = some (b i) := by
  have hn : chordEnd B.slots p last i j ≠ centre := by unfold chordEnd; split_ifs <;> simp
  simpa [extendedLabel, hn] using (congrFun B.agree i : B.label (B.slots i) = b i)

private theorem extendedLabel_slot (i : Fin k) :
    B.extendedLabel p (old (B.slots i)) = some (b i) := by
  simpa using (congrFun B.agree i : B.label (B.slots i) = b i)

private theorem extendedLabel_eq_none (z : SplitPoint B.points) :
    B.extendedLabel p z = none ↔ z = centre := by
  unfold extendedLabel
  split_ifs <;> simp_all

private theorem augmentedBranches :
    Branches (augmentedGraph B.layout B.slots p last F S)
      (withSpokes (J ⊔ F.map b) (b '' (S : Set (Fin k)))) (B.extendedLabel p) where
  onto := by
    rintro (_ | w)
    · exact ⟨centre, B.extendedLabel_centre p⟩
    · obtain ⟨z, rfl⟩ := B.branches.onto w
      exact ⟨old z, B.extendedLabel_old p z⟩
  lift := by
    rintro (_ | a) (_ | c) h
    · exact h.elim
    · obtain ⟨i, hi, rfl⟩ : c ∈ b '' (S : Set (Fin k)) := h
      refine ⟨centre, old (B.slots i), Or.inr (Or.inr ⟨i, hi, .inl ⟨rfl, rfl⟩⟩), ?_, ?_⟩
      · exact B.extendedLabel_centre p
      · exact B.extendedLabel_slot p i
    · obtain ⟨i, hi, rfl⟩ : a ∈ b '' (S : Set (Fin k)) := h
      refine ⟨old (B.slots i), centre, Or.inr (Or.inr ⟨i, hi, .inr ⟨rfl, rfl⟩⟩), ?_, ?_⟩
      · exact B.extendedLabel_slot p i
      · exact B.extendedLabel_centre p
    · change J.Adj a c ∨ (F.map b).Adj a c at h
      rcases h with h | ⟨_, i, j, hij, rfl, rfl⟩
      · obtain ⟨x, y, hxy, rfl, rfl⟩ := B.branches.lift h
        exact ⟨endpoint B.layout (B.slots p) x y, endpoint B.layout (B.slots p) y x,
          .inl (splitGraph_old_adj _ _ hxy), B.extendedLabel_endpoint p x y, B.extendedLabel_endpoint p y x⟩
      · have hne : chordEnd B.slots p last i j ≠ chordEnd B.slots p last j i := by
          intro h
          have he := congrArg (base (B.slots p)) h
          rw [base_chordEnd, base_chordEnd] at he
          exact hij.ne (B.exposed.increasing.injective (congrArg B.layout.coord he))
        exact ⟨chordEnd B.slots p last i j, chordEnd B.slots p last j i,
          .inr (.inl ⟨hne, i, j, hij, rfl, rfl⟩), B.extendedLabel_chordEnd p last i j,
          B.extendedLabel_chordEnd p last j i⟩
  connected := by
    intro f hf x y hxy
    have hdup : f (old (B.slots p)) = f duplicate :=
      hf _ _ (.inl (splitGraph_pivot_adj B.layout (B.slots p))) (by simp)
    have hproj (z : SplitPoint B.points) (hz : z ≠ centre) :
        f z = f (old (base (B.slots p) z)) := by
      cases z with
      | inl => rfl
      | inr i =>
        cases i
        · exact (hz rfl).elim
        · exact hdup.symm
    have hold (a c : B.points) (hac : B.graph.Adj a c) (he : B.label a = B.label c) :
        f (old a) = f (old c) := by
      have h₁ := hproj (endpoint B.layout (B.slots p) a c) (endpoint_ne_centre _ _ _ _)
      have h₂ := hproj (endpoint B.layout (B.slots p) c a) (endpoint_ne_centre _ _ _ _)
      simp only [base_endpoint] at h₁ h₂
      exact h₁.symm.trans ((hf _ _ (.inl (splitGraph_old_adj _ _ hac)) (by simpa)).trans h₂)
    by_cases hx : x = centre
    · subst x
      have hy := (B.extendedLabel_eq_none p y).mp (hxy.symm.trans (B.extendedLabel_centre p))
      rw [hy]
    · have hy : y ≠ centre := by
        rintro rfl
        exact hx ((B.extendedLabel_eq_none p x).mp (hxy.trans (B.extendedLabel_centre p)))
      have he : B.label (base (B.slots p) x) = B.label (base (B.slots p) y) := by
        simpa [extendedLabel, hx, hy] using hxy
      exact (hproj x hx).trans ((B.branches.connected (fun z => f (old z)) hold _ _ he).trans (hproj y hy).symm)

include B in
/-- Add the chords and a nonempty star to a framed graph. Chord labels may
later be used as inequalities or contracted for equalities. -/
theorem augment_withSpokes (closed : ContractionClosed.{u}) (hF : Chords F)
    (hS : StarCompatible F S) (hNonempty : S.Nonempty) :
    (withSpokes (J ⊔ F.map b) (b '' (S : Set (Fin k)))).IsPlanar := by
  let p := S.min' hNonempty
  let last := S.max' hNonempty
  have hp : p ∈ S := S.min'_mem hNonempty
  have hlast : last ∈ S := S.max'_mem hNonempty
  have hmin : ∀ s ∈ S, p ≤ s := fun s hs => S.min'_le s hs
  have hmax : ∀ s ∈ S, s ≤ last := fun s hs => S.le_max' s hs
  exact (B.augmentedBranches p last F S).planar closed
    ⟨(augmentedLayout B.layout B.slots p last F S B.exposed hF hS hp hlast hmin hmax).drawing⟩

end Book.Frame
end FiveMinus
