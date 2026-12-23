module

public import FiveMinus.SharpCoverage
public import FiveMinus.Qualitative
public import FiveMinus.IntegerReduction
public import FiveMinus.SharpWidth

@[expose] public section

/-! Two ways to turn a bounded reserve into a common interval. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u

/-- Continuity of the finitely many boundary templates suffices for existence. -/
theorem qualitative_of_unavoidable (family : Unavoidable.{u}) :
    ∃ δ : ℝ, IntervalAt.{u} δ := by
  obtain ⟨δ, hd, h⟩ := Patch.exists_qualitativeWidth.{u} L R
  have hm := mass_ge L
  have hp : 0 < mass L := by linarith
  let t := min δ (1 / (2 * mass L))
  have hsmall : t * mass L < 1 := by
    have ht := mul_le_mul_of_nonneg_right (min_le_right δ (1 / (2 * mass L))) hp.le
    have he : 1 / (2 * mass L) * mass L = 1 / 2 := by field_simp
    unfold t
    linarith
  have ht : 0 < t := lt_min hd (by positivity)
  refine ⟨t, interval_of_unavoidable family ht hsmall (by nlinarith) ?_⟩
  intro V inst G p hr _ x hx h5 ih
  apply h p hr x _ ih
  have := min_le_left δ (1 / (2 * mass L))
  unfold t at hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Large parameters are kept symbolic to avoid expansion by the elaborator. -/
opaque interiorCodeCount : {z : ℕ // z = 3 ^ (K - 3)} := ⟨_,rfl⟩
def middleWords : ℕ := interiorCodeCount.val
theorem middleWords_eq : middleWords = 3 ^ (K - 3) := interiorCodeCount.property
theorem middleWords_ge : 10 ≤ middleWords := by
  rw [middleWords_eq]
  exact (show 10 ≤ 3^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))

theorem ternary_eq : 9 * middleWords = 3 ^ 121148 := by
  rw [middleWords_eq]
  have aux (n : ℕ) : 9 * 3^n = (3:ℕ)^(2+n) := by rw [pow_add]; rfl
  rw [aux, show 2 + (K-3) = 121148 by decide]

def exactWidth : ℝ :=
  1 / (5 * ((N:ℝ) + 4) * (↑(9 * middleWords : ℕ) : ℝ) *
    40 ^ (N / 2 * (9 * middleWords)))

theorem exactWidth_formula :
    exactWidth = 1 / ((665627240:ℝ) * (↑(3 ^ 121148 : ℕ) : ℝ) *
      40 ^ (66562722 * (3 ^ 121148 : ℕ))) := by
  have hn : 5 * ((N:ℝ)+4) = 665627240 := by norm_num [N,A]
  rw [exactWidth, hn, ternary_eq, show N / 2 = 66562722 by decide]

def headlineWidth : ℝ := 1 / (10:ℝ) ^ (10 ^ (10 ^ 5 : ℕ) : ℕ)

theorem headline_le_exact : headlineWidth ≤ exactWidth :=
  rounded_le_exact N (9 * middleWords) (by decide) ternary_eq

theorem headline_pos : 0 < headlineWidth := by
  unfold headlineWidth
  have aux (n : ℕ) : 0 < 1 / (10:ℝ) ^ n := one_div_pos.mpr (pow_pos (by norm_num) _)
  exact aux (10 ^ (10 ^ 5 : ℕ) : ℕ)

theorem effective_of_unavoidable (family : Unavoidable.{u}) :
    IntervalAt.{u} exactWidth := by
  let q := 4 * middleWords
  let M : ℝ := 40 ^ L
  have hq : 0 < q := by unfold q; have := middleWords_ge; omega
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 40)
  have ht := mass_ge L
  have le : exactWidth ≤ integerWidth q M (mass L) :=
    exact_le_integerWidth N L middleWords (by decide) L_eq middleWords_ge
  have small : exactWidth * mass L < 1 := by
    have base : 1 ≤ (q:ℝ) * M ^ (q-1) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (one_le_pow₀ hm)
    have pos := headline_pos.trans_le headline_le_exact
    have t := integerWidth_control (x := 5 - exactWidth) hq hm ht (by linarith)
    rw [sub_sub_cancel] at t
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) base)
      (t.trans_lt (by norm_num))
  refine interval_of_unavoidable family (headline_pos.trans_le headline_le_exact) small
    (le.trans (integerWidth_le_one hq hm ht)) ?_
  intro V inst G p hr bounds x hx h5 ih
  have card : Fintype.card p.D ≤ q := by
    unfold q
    rw [middleWords_eq]
    exact bounds.rank
  have var (w : Word p.D L) : (w.glued p.eval).Variation (mass L) := by
    intro y hy hy5 below
    exact ((w.glued p.eval).expand below).bound
      (below p.exterior p.smaller p.planar).le hy hy5
  obtain ⟨red⟩ := p.integerReduction hr bounds.unit card hm
    p.patch.columnMass_le (fun i => (p.tests i).columnMass_le) (var _) (fun _ => var _)
  exact red.pos ih hm ht ((sub_le_sub_left le 5).trans hx) h5

end FiveMinus
