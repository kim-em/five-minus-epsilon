module

public import FiveMinus.CertificateData
public import FiveMinus.FlatDrawing
public import FiveMinus.FlatDrawingPaths

@[expose] public section

/-! Reading the certificate's geometric checks as hypotheses for the attachment. -/

namespace FiveMinus.Certificate
open SimpleGraph

/-- The graph of the rim comparisons, with both kinds of comparison treated as chords. -/
def Test.chordGraph (t : Test) : SimpleGraph Rim where
  Adj i j := i ≠ j ∧ ∃ c ∈ t.chords, (c.left = i ∧ c.right = j) ∨ (c.right = i ∧ c.left = j)
  symm := ⟨fun _ _ ⟨hne, c, hc, h⟩ =>
    ⟨hne.symm, c, hc, h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem bounds_of_compare {t : Test} {i j : Rim}
    (h : t.chordGraph.Adj i j) (hlt : i < j) :
    ∃ c ∈ t.chords, min c.left c.right = i ∧ max c.left c.right = j := by
  obtain ⟨_, c, hc, h | h⟩ := h
  · exact ⟨c, hc, by rw [h.1, h.2, min_eq_left hlt.le], by rw [h.1, h.2, max_eq_right hlt.le]⟩
  · exact ⟨c, hc, by rw [h.1, h.2, min_eq_right hlt.le], by rw [h.1, h.2, max_eq_left hlt.le]⟩

private theorem checks_of_valid {t : Test} (h : t.valid = true) {c : Chord} (hc : c ∈ t.chords) :
    (∀ d ∈ t.chords, c.crosses d = false) ∧
      (∀ u ∈ t.spokes, ∀ v ∈ t.spokes, c.separates u v = false) := by
  simp only [Test.valid, Bool.and_eq_true] at h
  have hcheck := List.all_eq_true.mp h.2 c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcheck
  exact ⟨hcheck.1.2, hcheck.2⟩

theorem Test.chords_noncrossing {t : Test} (h : t.valid = true) : Chords t.chordGraph := by
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨x, hx, hxmin, hxmax⟩ := bounds_of_compare hac (hab.trans hbc)
  obtain ⟨y, hy, hymin, hymax⟩ := bounds_of_compare hbd (hbc.trans hcd)
  have hcross := (checks_of_valid h hx).1 y hy
  unfold Chord.crosses at hcross
  rw [hxmin, hxmax, hymin, hymax, decide_eq_false_iff_not] at hcross
  exact hcross (.inl ⟨hab, hbc, hcd⟩)

theorem Test.spokes_compatible {t : Test} (h : t.valid = true) :
    StarCompatible t.chordGraph t.spokes.toFinset := by
  intro i j u v hij hu hv hiu huj hov
  obtain ⟨c, hc, hmin, hmax⟩ := bounds_of_compare hij (hiu.trans huj)
  have hsep := (checks_of_valid h hc).2 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
  unfold Chord.separates at hsep
  rw [hmin, hmax, decide_eq_false_iff_not] at hsep
  exact hsep ⟨hiu, huj, hov⟩

/-- The test attachment on its own, with the star centre represented by `none`. -/
def Test.attachment (t : Test) : SimpleGraph (Option Rim) :=
  withSpokes t.chordGraph (t.spokes.toFinset : Set Rim)

theorem Test.not_disjoint_alternating {t : Test} (h : t.valid = true)
    {a b c d : Rim} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (p : t.attachment.Walk (some a) (some c)) (q : t.attachment.Walk (some b) (some d)) :
    ¬ p.support.Disjoint q.support :=
  (Test.chords_noncrossing h).not_disjoint_alternating (Test.spokes_compatible h) hab hbc hcd p q

/-- The equality components for any subset of test edges induce a noncrossing partition. -/
def Test.reachable_partition {t : Test} (h : t.valid = true)
    {H : SimpleGraph (Option Rim)} (hH : H ≤ t.attachment) : NoncrossingPartition 14 :=
  (Test.chords_noncrossing h).reachable_partition (Test.spokes_compatible h) hH

universe u v
variable {W : Type v} {J : SimpleGraph W} {b : Rim → W}

/-- All comparisons of a valid test can be added to a book frame. -/
theorem Test.augment {t : Test} (h : t.valid = true) (B : Book.Frame.{u} J b)
    (closed : ContractionClosed.{u}) : (J ⊔ t.chordGraph.map b).IsPlanar :=
  B.augment closed _ (Test.chords_noncrossing h)

/-- The comparisons and the nonempty star of a valid test can be added to a book frame. -/
theorem Test.augment_withSpokes {t : Test} (h : t.valid = true) (B : Book.Frame.{u} J b)
    (closed : ContractionClosed.{u}) (hspokes : t.spokes.toFinset.Nonempty) :
    (withSpokes (J ⊔ t.chordGraph.map b) (b '' (t.spokes.toFinset : Set Rim))).IsPlanar :=
  B.augment_withSpokes _ _ closed (Test.chords_noncrossing h) (Test.spokes_compatible h) hspokes

end FiveMinus.Certificate
