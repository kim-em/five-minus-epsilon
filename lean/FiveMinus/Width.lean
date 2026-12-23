module

public import FiveMinus.Chromatic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Quantitative passage from a reserve at five to positivity at a real argument.
The exterior is always evaluated at the final parameter x. -/
noncomputable section
namespace FiveMinus
open Finset

def mass (L : ℕ) : ℝ := 2 ^ (6 * L)
def width (L R : ℕ) (B : ℝ) : ℝ := 1 / (2 * B * mass L * (1 + R * B))

theorem mass_ge (L : ℕ) : 1 ≤ mass L := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem width_pos (L R : ℕ) {B : ℝ} (hB : 1 ≤ B) : 0 < width L R B := by
  have : 0 < B := by linarith
  unfold width mass
  positivity

theorem width_control {L R : ℕ} {x B : ℝ} (hB : 1 ≤ B) (hx : 5 - width L R B ≤ x) :
    (5 - x) * mass L * (1 + R * B) ≤ 1 / (2 * B) := by
  have hb : 0 < B := by linarith
  have hm : 0 < mass L := by linarith [mass_ge L]
  calc
    _ ≤ width L R B * mass L * (1 + R * B) := by gcongr; linarith
    _ = _ := by unfold width; field_simp

theorem width_le_one (L R : ℕ) {B : ℝ} (hB : 1 ≤ B) : width L R B ≤ 1 := by
  have hb : 0 < B := by linarith
  have hm : 0 < mass L := by linarith [mass_ge L]
  unfold width
  apply (div_le_iff₀ (by positivity : 0 < 2 * B * mass L * (1 + R * B))).mpr
  have hr : 0 ≤ (R : ℝ) * B := by positivity
  nlinarith [mass_ge L, mul_nonneg (show 0 ≤ 2 * B * mass L by positivity) hr]

theorem mass_bound {n m L : ℕ} (hn : n ≤ L) (he : m ≤ 3 * L) :
    (2 : ℝ) ^ m * 6 ^ n ≤ mass L := by
  calc
    _ ≤ (2 : ℝ) ^ (3 * L) * (2 ^ 3) ^ L := by
      have : (6 : ℝ) ^ n ≤ (2 ^ 3 : ℝ) ^ L :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 2 ^ 3) n).trans
          (pow_le_pow_right₀ (by norm_num) hn)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) he) this (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add, show 3 * L + 3 * L = 6 * L by omega]; rfl

theorem small_graph {V : Type*} [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {L R : ℕ} {B x : ℝ} (hB : 1 ≤ B) (hx : 5 - width L R B ≤ x) (h5 : x ≤ 5)
    (hn : Nat.card V ≤ L) (he : G.edgeFinset.card ≤ 3 * L) (hc : G.Colorable 5) :
    0 < chrom G x := by
  apply chrom_pos_of_small G hc (by linarith [width_le_one L R hB]) h5
  have hb : 0 < B := by linarith
  have hm : 0 < mass L := by linarith [mass_ge L]
  have h := width_control hB hx
  have hh : 1 / (2 * B) < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * B)).mpr (by linarith)
  have hd : 0 ≤ 5 - x := by linarith
  linarith [mul_le_mul_of_nonneg_left (mass_bound hn he) hd,
    show 0 ≤ (5 - x) * mass L * (R * B) by positivity]

/-- A signed expansion after gluing to an exterior of value S.
A summand has an exterior evaluation (including its sign) and a count of
internal equality components. -/
structure Expansion (L : ℕ) (S : ℝ) (f : ℝ → ℝ) where
  n : ℕ
  size : n ≤ 2 ^ (3 * L)
  a : Fin n → ℝ
  d : Fin n → ℕ
  coeff : ∀ i, |a i| ≤ S
  degree : ∀ i, d i ≤ L
  eval : ∀ y, f y = ∑ i, a i * y ^ d i

theorem Expansion.bound {L : ℕ} {S x : ℝ} {f : ℝ → ℝ} (e : Expansion L S f)
    (hs : 0 ≤ S) (hx : 0 ≤ x) (h5 : x ≤ 5) :
    |f 5 - f x| ≤ S * ((5 - x) * mass L) := by
  rw [e.eval, e.eval x]
  refine (expansion_variation univ e.a e.d hx h5 hs (fun i _ => e.coeff i)
    (fun i _ => e.degree i)).trans ?_
  rw [card_univ, Fintype.card_fin]
  have hh : (e.n : ℝ) ≤ 2 ^ (3 * L) := by exact_mod_cast e.size
  have hd := sub_nonneg.mpr h5
  calc
    _ ≤ 2 ^ (3 * L) * (S * ((5 - x) * 6 ^ L)) := by gcongr
    _ = S * ((5 - x) * (2 ^ (3 * L) * 6 ^ L)) := by ring
    _ ≤ _ := by gcongr; exact mass_bound le_rfl le_rfl

/-- The reserve identity is only required at 5. Nonnegativity of the
smaller graphs is required only at x, the induction parameter. -/
theorem transfer {ι : Type*} [Fintype ι] {L R : ℕ} (size : Fintype.card ι ≤ R) {B S x : ℝ} (hB : 1 ≤ B) (hs : 0 < S)
    (hx : 5 - width L R B ≤ x) (h5 : x ≤ 5)
    {f : ℝ → ℝ} (ef : Expansion L S f) (g : ι → ℝ → ℝ)
    (eg : ∀ i, Expansion L S (g i)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ B)
    (reserve : S / B + ∑ i, w i * g i 5 ≤ f 5)
    (smaller : ∀ i, 0 ≤ g i x) :
    S / (2 * B) ≤ f x := by
  have hb : 0 < B := by linarith
  have hx0 : 0 ≤ x := by linarith [width_le_one L R hB]
  let D := S * ((5 - x) * mass L)
  have hd : 0 ≤ D := by
    have := sub_nonneg.mpr h5
    unfold D mass
    positivity
  have hf : f 5 - f x ≤ D := (le_abs_self _).trans (ef.bound hs.le hx0 h5)
  have hg : ∀ i, -(B * D) ≤ w i * g i 5 := by
    intro i
    have hi : -D ≤ g i 5 - g i x := (abs_le.mp ((eg i).bound hs.le hx0 h5)).1
    have hi' : -D ≤ g i 5 := by linarith [smaller i]
    linarith [mul_le_mul_of_nonneg_left hi' (hw i).1, mul_le_mul_of_nonneg_right (hw i).2 hd]
  have hsum := sum_le_sum (s := univ) (fun i _ => hg i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have grow := mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤ R by exact_mod_cast size)
    (show 0 ≤ B * D by positivity)
  have hcontrol : D * (1 + R * B) ≤ S / (2 * B) := by
    unfold D
    rw [mul_assoc, div_eq_mul_one_div S]
    exact mul_le_mul_of_nonneg_left (width_control hB hx) hs.le
  have hsplit : S / B = 2 * (S / (2 * B)) := by field_simp
  linarith

end FiveMinus
