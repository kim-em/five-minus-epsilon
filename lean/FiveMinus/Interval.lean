module

public import FiveMinus.FlatFinish
public import FiveMinus.FlatConcreteChecked
public import FiveMinus.SharpTransfer

@[expose] public section

/-! A common zero-free interval for the chromatic polynomials of finite planar graphs. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u

/-- The finite patch identity excludes a flat hole in any critical disc. -/
theorem excludeHole : ExcludeHole.{u} := by
  intro k l H V W _ _ G o d s hs p F w size
  exact F.excluded w contractionClosed size


/-- Unavoidability is shared by the two proofs of positivity. -/
theorem bounded_replacements : Unavoidable.{u} :=
  unavoidable_of_regions sphereSeparators
    (criticalRegions_of_step (localStep_of_flat (flatExclusion_of_wheel excludeHole)))

/-- The qualitative argument only uses continuity and finitely many templates. -/
theorem exists_uniform_interval : ∃ δ : ℝ, IntervalAt.{u} δ :=
  qualitative_of_unavoidable bounded_replacements

/-- The quantitative corollary before rounding. -/
theorem exact_interval : IntervalAt.{u} exactWidth :=
  effective_of_unavoidable bounded_replacements

/-- The rounded width stated on the first page. -/
theorem uniformInterval : IntervalAt.{u} headlineWidth :=
  by
    refine IntervalAt.mono (d := exactWidth) (e := headlineWidth) exact_interval ?_ ?_
    · unfold headlineWidth
      generalize (10 ^ (10 ^ 5 : ℕ) : ℕ) = n
      positivity
    · exact headline_le_exact

theorem IntervalAt.polynomial {δ : ℝ} (h : IntervalAt.{u} δ) {V : Type u} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (planar : G.IsPlanar)
    {x : ℝ} (hx : 5 - δ ≤ x) :
    0 < G.chromaticPolynomial.eval₂ (Int.castRingHom ℝ) x := by
  let _ := Fintype.ofFinite V
  have pos := h.2 G planar x hx
  unfold chrom at pos
  convert pos using 1
  congr 3
  exact Subsingleton.elim _ _

theorem chromaticPolynomial_pos {V : Type u} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (planar : G.IsPlanar)
    {x : ℝ} (hx : 5 - headlineWidth ≤ x) :
    0 < G.chromaticPolynomial.eval₂ (Int.castRingHom ℝ) x :=
  uniformInterval.polynomial G planar hx

theorem five_minus_epsilon_exact {V : Type u} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (planar : G.IsPlanar)
    {x : ℝ} (hx : 5 - 1 / ((665627240:ℝ) * (↑(3 ^ 121148 : ℕ) : ℝ) *
      40 ^ (66562722 * (3 ^ 121148 : ℕ))) ≤ x) :
    0 < G.chromaticPolynomial.eval₂ (Int.castRingHom ℝ) x := by
  apply exact_interval.polynomial G planar
  rw [exactWidth_formula]
  exact hx

end FiveMinus
