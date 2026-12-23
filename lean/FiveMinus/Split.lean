module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Numerical induction for the two faces enlarged by splitting an identified interior vertex.
The planar construction supplies the additive counts and which vertices lie in the two fillings. -/

noncomputable section
namespace FiveMinus.Split

open scoped BigOperators

def rho : ℝ := 1 / 320

theorem rho_nonneg : 0 ≤ rho := by norm_num [rho]

structure Filling where
  order : ℕ
  deficiency : ℤ
  longFaces : ℕ

def Filling.score (f : Filling) : ℝ :=
  (f.deficiency : ℝ) + (4 / 5 : ℝ) * f.longFaces

/-- The number of edges other than the rim edges, obtained from `d = |E| - k - 3m`. -/
def Filling.nonBoundaryEdges (f : Filling) : ℤ :=
  f.deficiency + 3 * f.order

/-- Induction for smaller fillings, including the empty filling when the order is zero. -/
structure Filling.Induction (f : Filling) : Prop where
  emptyOrder : f.order = 0 → 0 ≤ f.deficiency
  singleOrder : f.order = 1 → 2 ≤ f.deficiency
  largerOrder : 2 ≤ f.order → 283 / 100 + rho * f.order ≤ f.score

theorem Filling.deficiency_le_score (f : Filling) : (f.deficiency : ℝ) ≤ f.score := by
  unfold Filling.score
  exact le_add_of_nonneg_right (by positivity)

theorem Filling.score_of_large_deficiency {f : Filling} (h : 3 ≤ f.deficiency) :
    3 ≤ f.score := by
  exact (show (3 : ℝ) ≤ (f.deficiency : ℝ) by exact_mod_cast h).trans f.deficiency_le_score

theorem Filling.score_of_single_order {f : Filling} (ih : f.Induction)
    (h : f.order = 1) : 2 ≤ f.score :=
  (show (2 : ℝ) ≤ (f.deficiency : ℝ) by exact_mod_cast ih.singleOrder h).trans
    f.deficiency_le_score

/-- A filling to which the larger of the two enlarged-face bounds applies. -/
def Filling.Strong (f : Filling) : Prop :=
  2 ≤ f.order ∨ (f.order = 1 ∧ 3 ≤ f.deficiency)

theorem Filling.score_of_strong_filling {f : Filling} (ih : f.Induction) (h : f.Strong) :
    283 / 100 + rho * f.order ≤ f.score := by
  rcases h with h | ⟨ht, hd⟩
  · exact ih.largerOrder h
  · have hs := f.score_of_large_deficiency hd
    rw [ht, Nat.cast_one]
    norm_num [rho] at *
    linarith

structure Face where
  oldLength : ℕ
  filling : Filling

def Face.long (f : Face) : ℕ :=
  if 4 ≤ f.oldLength then 1 else 0

def Face.discount (f : Face) : ℝ :=
  (4 / 5 : ℝ) * f.long

def Face.contribution (f : Face) : ℝ :=
  f.filling.score - f.discount

theorem Face.discount_le (f : Face) : f.discount ≤ 4 / 5 := by
  unfold Face.discount Face.long
  split <;> norm_num

/-- The part of Euler's face accounting needed when the filling is triangulated. -/
def Filling.TriangulatedDeficiency (f : Filling) (length : ℕ) : Prop :=
  f.longFaces = 0 → f.deficiency = (length : ℤ) - 3

/-- The deficiency is the rim length minus three, less the total excess of
the inner face lengths above three. -/
theorem Filling.deficiency_eq_of_euler {ι : Type*} {f : Filling} {length : ℕ}
    (faces : Finset ι) (faceLength : ι → ℕ)
    (euler : f.nonBoundaryEdges + 1 = (f.order : ℤ) + faces.card)
    (incidences : (∑ i ∈ faces, (faceLength i : ℤ)) = 2 * f.nonBoundaryEdges + length) :
    f.deficiency = (length : ℤ) - 3 - ∑ i ∈ faces, ((faceLength i : ℤ) - 3) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, incidences]
  unfold Filling.nonBoundaryEdges at euler ⊢
  linarith

theorem Filling.triangulatedDeficiency_of_euler {ι : Type*} {f : Filling} {length : ℕ}
    (faces : Finset ι) (faceLength : ι → ℕ)
    (simple : ∀ i ∈ faces, 3 ≤ faceLength i)
    (count : f.longFaces = (faces.filter fun i => 4 ≤ faceLength i).card)
    (euler : f.deficiency = (length : ℤ) - 3 - ∑ i ∈ faces, ((faceLength i : ℤ) - 3)) :
    f.TriangulatedDeficiency length := by
  intro hz
  have noLongFaces : faces.filter (fun i => 4 ≤ faceLength i) = ∅ :=
    Finset.card_eq_zero.mp (count.symm.trans hz)
  have allTriangles : ∀ i ∈ faces, faceLength i = 3 := by
    intro i hi
    have small : ¬ 4 ≤ faceLength i := by
      intro h
      have hm : i ∈ faces.filter (fun i => 4 ≤ faceLength i) := Finset.mem_filter.mpr ⟨hi, h⟩
      simp [noLongFaces] at hm
    have large := simple i hi
    omega
  rw [euler, Finset.sum_eq_zero (fun i hi => by simp [allTriangles i hi]), sub_zero]

theorem Face.discount_le_face_count {f : Face} {length : ℕ}
    (euler : f.filling.TriangulatedDeficiency length)
    (hd : 4 ≤ f.oldLength → f.filling.deficiency < (length : ℤ) - 3) :
    f.discount ≤ (4 / 5 : ℝ) * f.filling.longFaces := by
  by_cases h : 4 ≤ f.oldLength
  · have hn : 1 ≤ f.filling.longFaces := by
      by_contra! hz
      exact (ne_of_lt (hd h)) (euler (by omega))
    exact f.discount_le.trans (by
      have hn' : (1 : ℝ) ≤ f.filling.longFaces := by exact_mod_cast hn
      linarith)
  · unfold Face.discount Face.long
    simp only [ite_eq_right h, Nat.cast_zero, mul_zero]
    positivity

theorem Face.unchanged_bound {f : Face} (ih : f.filling.Induction)
    (euler : f.filling.TriangulatedDeficiency f.oldLength) :
    rho * f.filling.order ≤ f.contribution := by
  unfold Face.contribution
  by_cases h0 : f.filling.order = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    by_cases hd : f.filling.deficiency = 0
    · have hc : f.discount ≤ (4 / 5 : ℝ) * f.filling.longFaces := by
        exact f.discount_le_face_count euler (by intro h; omega)
      unfold Filling.score
      rw [hd, Int.cast_zero, zero_add]
      exact sub_nonneg.mpr hc
    · have h : 1 ≤ f.filling.deficiency := by have := ih.emptyOrder h0; omega
      have hs : (1 : ℝ) ≤ f.filling.score :=
        (show (1 : ℝ) ≤ (f.filling.deficiency : ℝ) by exact_mod_cast h).trans
          f.filling.deficiency_le_score
      linarith [f.discount_le]
  · by_cases h1 : f.filling.order = 1
    · rw [h1, Nat.cast_one, mul_one]
      linarith [f.filling.score_of_single_order ih h1, f.discount_le,
        show rho ≤ 1 by norm_num [rho]]
    · have hs := ih.largerOrder (show 2 ≤ f.filling.order by omega)
      linarith [f.discount_le]

/-- An enlarged face has two additional boundary edges and at least two chords if empty. -/
structure Face.Enlarged (f : Face) : Prop where
  induction : f.filling.Induction
  euler : f.filling.TriangulatedDeficiency (f.oldLength + 2)
  emptyChords : f.filling.order = 0 → 2 ≤ f.filling.deficiency

theorem Face.enlarged_strong {f : Face} (ih : f.filling.Induction) (h : f.filling.Strong) :
    2 + 3 / 100 + rho * f.filling.order ≤ f.contribution := by
  unfold Face.contribution
  have hs := f.filling.score_of_strong_filling ih h
  linarith [f.discount_le]

theorem Face.enlarged_bound {f : Face} (h : f.Enlarged) :
    2 + rho * f.filling.order - rho ≤ f.contribution := by
  by_cases hs : f.filling.Strong
  · linarith [f.enlarged_strong h.induction hs, rho_nonneg]
  · unfold Filling.Strong at hs
    push Not at hs
    have ht : f.filling.order ≤ 1 := by omega
    have hd : 2 ≤ f.filling.deficiency := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with ht | ht
      · exact h.emptyChords ht
      · exact h.induction.singleOrder ht
    have hb : (2 : ℝ) ≤ f.contribution := by
      by_cases hdef : 3 ≤ f.filling.deficiency
      · unfold Face.contribution
        linarith [f.filling.score_of_large_deficiency hdef, f.discount_le]
      · have hc : f.discount ≤ (4 / 5 : ℝ) * f.filling.longFaces := by
          exact f.discount_le_face_count h.euler (by intro hl; omega)
        have hd' : (2 : ℝ) ≤ f.filling.deficiency := by exact_mod_cast hd
        unfold Face.contribution Filling.score
        linarith
    have ht' : (f.filling.order : ℝ) ≤ 1 := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_left ht' rho_nonneg]

/-- The two transition faces are listed separately from the faces whose rims are preserved. -/
structure Configuration (ι : Type*) where
  result : Filling
  identified : Filling
  xSide : Face
  yzSide : Face
  unchanged : Finset ι
  face : ι → Face

variable {ι : Type*}

/-- Additive splitting identities and induction hypotheses for the proper fillings. -/
structure Configuration.Valid (p : Configuration ι) : Prop where
  identifiedPositive : 1 ≤ p.identified.order
  identifiedInduction : p.identified.Induction
  xEnlarged : p.xSide.Enlarged
  yzEnlarged : p.yzSide.Enlarged
  unchangedInduction : ∀ i ∈ p.unchanged, (p.face i).filling.Induction
  unchangedEuler : ∀ i ∈ p.unchanged,
    (p.face i).filling.TriangulatedDeficiency (p.face i).oldLength
  orderEq : p.result.order =
    p.identified.order + 2 + p.xSide.filling.order + p.yzSide.filling.order +
      ∑ i ∈ p.unchanged, (p.face i).filling.order
  nonBoundaryEdgesEq : p.result.nonBoundaryEdges =
    p.identified.nonBoundaryEdges + 2 + p.xSide.filling.nonBoundaryEdges +
      p.yzSide.filling.nonBoundaryEdges + ∑ i ∈ p.unchanged, (p.face i).filling.nonBoundaryEdges
  resultLongFacesEq : p.result.longFaces =
    p.xSide.filling.longFaces + p.yzSide.filling.longFaces +
      ∑ i ∈ p.unchanged, (p.face i).filling.longFaces
  identifiedLongFacesEq : p.identified.longFaces =
    p.xSide.long + p.yzSide.long + ∑ i ∈ p.unchanged, (p.face i).long

theorem Configuration.deficiency_eq {p : Configuration ι} (h : p.Valid) :
    p.result.deficiency =
      p.identified.deficiency - 4 + p.xSide.filling.deficiency + p.yzSide.filling.deficiency +
        ∑ i ∈ p.unchanged, (p.face i).filling.deficiency := by
  have he := h.nonBoundaryEdgesEq
  simp only [Filling.nonBoundaryEdges, h.orderEq, Nat.cast_add, Nat.cast_sum,
    Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  linarith

theorem Configuration.raw_score_eq {p : Configuration ι} (h : p.Valid) :
    p.result.score =
      (p.identified.deficiency : ℝ) - 4 + p.xSide.filling.score + p.yzSide.filling.score +
        ∑ i ∈ p.unchanged, (p.face i).filling.score := by
  simp only [Filling.score, p.deficiency_eq h, h.resultLongFacesEq, Int.cast_add, Int.cast_sub,
    Int.cast_ofNat, Int.cast_sum, Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem Configuration.score_eq {p : Configuration ι} (h : p.Valid) :
    p.result.score =
      p.identified.score - 4 + p.xSide.contribution + p.yzSide.contribution +
        ∑ i ∈ p.unchanged, (p.face i).contribution := by
  rw [p.raw_score_eq h]
  simp only [Filling.score, Face.contribution, Face.discount, h.identifiedLongFacesEq,
    Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem Configuration.unchanged_sum_bound {p : Configuration ι} (h : p.Valid) :
    rho * (∑ i ∈ p.unchanged, (p.face i).filling.order : ℕ) ≤
      ∑ i ∈ p.unchanged, (p.face i).contribution := by
  simp only [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    (p.face i).unchanged_bound (h.unchangedInduction i hi) (h.unchangedEuler i hi)

theorem Configuration.large_identification_bound {p : Configuration ι} (h : p.Valid)
    (hh : 2 ≤ p.identified.order)
    (strong : p.xSide.filling.Strong ∨ p.yzSide.filling.Strong) :
    283 / 100 + rho * p.result.order ≤ p.result.score := by
  have hi := h.identifiedInduction.largerOrder hh
  have hu := p.unchanged_sum_bound h
  have hmargin : 0 < 3 / 100 - 3 * rho := by norm_num [rho]
  rw [p.score_eq h, h.orderEq]
  push_cast
  simp only [Nat.cast_sum] at hu
  rcases strong with hx | hy
  · have sx := p.xSide.enlarged_strong h.xEnlarged.induction hx
    have sy := p.yzSide.enlarged_bound h.yzEnlarged
    linarith
  · have sx := p.xSide.enlarged_bound h.xEnlarged
    have sy := p.yzSide.enlarged_strong h.yzEnlarged.induction hy
    linarith

theorem Configuration.small_identification_bound {p : Configuration ι} (h : p.Valid)
    (hh : p.identified.order = 1)
    (hx : p.xSide.filling.Strong) (hy : p.yzSide.filling.Strong) :
    283 / 100 + rho * p.result.order ≤ p.result.score := by
  have hi : (2 : ℝ) ≤ p.identified.deficiency := by
    exact_mod_cast h.identifiedInduction.singleOrder hh
  have hu := p.unchanged_sum_bound h
  have hraw :
      ∑ i ∈ p.unchanged, (p.face i).contribution ≤
        ∑ i ∈ p.unchanged, (p.face i).filling.score :=
    Finset.sum_le_sum fun i _ => sub_le_self _ (by unfold Face.discount; positivity)
  have sx := p.xSide.filling.score_of_strong_filling h.xEnlarged.induction hx
  have sy := p.yzSide.filling.score_of_strong_filling h.yzEnlarged.induction hy
  have hmargin : 0 < 83 / 100 - 3 * rho := by norm_num [rho]
  rw [p.raw_score_eq h, h.orderEq, hh]
  push_cast
  simp only [Nat.cast_sum] at hu
  linarith

theorem Filling.strong_of_positive_order {f : Filling} (ho : 1 ≤ f.order)
    (single : f.order = 1 → 3 ≤ f.deficiency) : f.Strong := by
  by_cases h : 2 ≤ f.order
  · exact Or.inl h
  · have h1 : f.order = 1 := by omega
    exact Or.inr ⟨h1, single h1⟩

/-- Degree and chord data for a filling whose sole interior vertex has minimum degree five. -/
structure Filling.SingletonCounts (f : Filling) (degree chords : ℕ) : Prop where
  minimumDegree : 5 ≤ degree
  deficiencyEq : f.deficiency = (degree : ℤ) + chords - 3

theorem Filling.SingletonCounts.deficiency_ge_three {f : Filling} {degree chords : ℕ}
    (h : f.SingletonCounts degree chords) (hc : 1 ≤ chords) : 3 ≤ f.deficiency := by
  have hm := h.minimumDegree
  have he := h.deficiencyEq
  omega

/-- Incidence information supplied by the identification and its restoration.
In the order-one case, each end of the restored path supplies at least one of the
identified vertex's edges, all of which lead to the rim. -/
structure Configuration.Neighborhood (p : Configuration ι) where
  xInside : Prop
  yzInteriorFive : Prop
  xDegree : ℕ
  xChords : ℕ
  xRimContacts : ℕ
  aRimContacts : ℕ
  bRimContacts : ℕ
  xInsideOfSix : xDegree = 6 → xInside
  xInsideOfOne : p.identified.order = 1 → xInside
  xNonempty : xInside → 1 ≤ p.xSide.filling.order
  xSingleton : xInside → p.xSide.filling.order = 1 →
    p.xSide.filling.SingletonCounts xDegree xChords
  yzNonempty : p.identified.order = 1 ∨ yzInteriorFive → 1 ≤ p.yzSide.filling.order
  yzSingleton : p.identified.order = 1 ∨ yzInteriorFive → p.yzSide.filling.order = 1 →
    ∃ degree chords, 1 ≤ chords ∧ p.yzSide.filling.SingletonCounts degree chords
  xDegreeOfOne : p.identified.order = 1 → p.xSide.filling.order = 1 →
    xDegree = 3 + xRimContacts
  rimRepresentatives : p.identified.order = 1 →
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 5 ≤ a + b ∧ a ≤ aRimContacts ∧ b ≤ bRimContacts

theorem Configuration.Neighborhood.x_strong_of_six {p : Configuration ι}
    (g : p.Neighborhood) (hx : g.xDegree = 6) : p.xSide.filling.Strong := by
  have hi := g.xInsideOfSix hx
  apply p.xSide.filling.strong_of_positive_order (g.xNonempty hi)
  intro h
  have hs := (g.xSingleton hi h).deficiencyEq
  omega

theorem Configuration.Neighborhood.yz_strong {p : Configuration ι}
    (g : p.Neighborhood) (hy : p.identified.order = 1 ∨ g.yzInteriorFive) :
    p.yzSide.filling.Strong := by
  apply p.yzSide.filling.strong_of_positive_order (g.yzNonempty hy)
  intro h
  obtain ⟨degree, chords, hc, hs⟩ := g.yzSingleton hy h
  exact hs.deficiency_ge_three hc

/-- The information forced when the identified graph has order one. -/
structure Configuration.SingletonOutcome {p : Configuration ι} (g : p.Neighborhood) : Prop where
  identifiedOrder : p.identified.order = 1
  xOrder : p.xSide.filling.order = 1
  xChordless : g.xChords = 0
  xFive : g.xDegree = 5
  xRim : g.xRimContacts = 2
  aRim : 1 ≤ g.aRimContacts
  bRim : 1 ≤ g.bRimContacts
  combinedRim : 5 ≤ g.aRimContacts + g.bRimContacts

theorem Configuration.singleton_outcome {p : Configuration ι} (h : p.Valid)
    (g : p.Neighborhood) (bad : p.result.score < 283 / 100 + rho * p.result.order)
    (hh : p.identified.order = 1) : p.SingletonOutcome g := by
  have hy := g.yz_strong (Or.inl hh)
  have hx : ¬ p.xSide.filling.Strong :=
    fun strong => (not_le_of_gt bad) (p.small_identification_bound h hh strong hy)
  unfold Filling.Strong at hx
  push Not at hx
  have hi := g.xInsideOfOne hh
  have hpos := g.xNonempty hi
  have ho : p.xSide.filling.order = 1 := by omega
  have hmin := h.xEnlarged.induction.singleOrder ho
  have hd : p.xSide.filling.deficiency = 2 := by omega
  have hs := g.xSingleton hi ho
  have hdeg := hs.minimumDegree
  have hdef := hs.deficiencyEq
  have hcontacts := g.xDegreeOfOne hh ho
  obtain ⟨a, b, ha, hb, hab, ha', hb'⟩ := g.rimRepresentatives hh
  exact ⟨hh, ho, by omega, by omega, by omega, ha.trans ha', hb.trans hb', by omega⟩

/-- A configuration violating the area bound cannot have degree six at `x`.
An interior five at either of `y` and `z` forces the order-one configuration. -/
theorem Configuration.restrictions {p : Configuration ι} (h : p.Valid)
    (g : p.Neighborhood) (bad : p.result.score < 283 / 100 + rho * p.result.order) :
    g.xDegree ≠ 6 ∧ (g.yzInteriorFive → p.SingletonOutcome g) := by
  by_cases hh : 2 ≤ p.identified.order
  · constructor
    · intro hx
      exact (not_le_of_gt bad) (p.large_identification_bound h hh (Or.inl (g.x_strong_of_six hx)))
    · intro hy
      exact ((not_le_of_gt bad)
        (p.large_identification_bound h hh (Or.inr (g.yz_strong (Or.inr hy))))).elim
  · have hpos := h.identifiedPositive
    have h1 : p.identified.order = 1 := by omega
    have out := p.singleton_outcome h g bad h1
    exact ⟨by rw [out.xFive]; decide, fun _ => out⟩

/-- The three specified neighbors exhaust the neighbors of `x` off the rim. -/
theorem Configuration.SingletonOutcome.off_rim_neighbors {p : Configuration ι}
    {g : p.Neighborhood} (h : p.SingletonOutcome g) {V : Type*} [DecidableEq V]
    (neighbors : Finset V) {a v b : V} (av : a ≠ v) (ab : a ≠ b) (vb : v ≠ b)
    (ha : a ∈ neighbors) (hv : v ∈ neighbors) (hb : b ∈ neighbors)
    (count : g.xDegree = neighbors.card + g.xRimContacts) : neighbors = {a, v, b} := by
  have hc : neighbors.card = 3 := by
    have hdegree := h.xFive
    have hcontacts := h.xRim
    omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha
    · exact hv
    · exact hb
  · simp [hc, av, ab, vb]

end FiveMinus.Split
