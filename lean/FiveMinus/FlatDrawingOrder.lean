module

public import FiveMinus.Exposed
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Splitting a spine position into three consecutive positions. -/

noncomputable section
namespace FiveMinus.Book
open Function SimpleGraph
open scoped Classical

private def orderedCoordinates {D E : Type*} [Fintype D] [LinearOrder E] (key : D ↪ E) : D ↪ ℝ := by
  let _ : LinearOrder D := LinearOrder.lift' key key.injective
  let rank := (monoEquivOfFin D rfl).symm
  exact ⟨fun a => (rank a).val, fun a b h => rank.injective (Fin.ext (Nat.cast_injective h))⟩

private theorem orderedCoordinates_lt {D E : Type*} [Fintype D] [LinearOrder E] (key : D ↪ E)
    (a b : D) : orderedCoordinates key a < orderedCoordinates key b ↔ key a < key b := by
  let _ : LinearOrder D := LinearOrder.lift' key key.injective
  let rank := (monoEquivOfFin D rfl).symm
  change ((rank a).val : ℝ) < (rank b).val ↔ key a < key b
  rw [Nat.cast_lt]
  exact rank.lt_iff_lt

/-- The original spine positions together with the centre and a second copy of the pivot. -/
abbrev SplitPoint (D : Type*) := D ⊕ Bool

namespace SplitPoint

variable {D : Type*} {G : SimpleGraph D}

abbrev old : D → SplitPoint D := Sum.inl
abbrev centre : SplitPoint D := Sum.inr false
abbrev duplicate : SplitPoint D := Sum.inr true

def base (pivot : D) : SplitPoint D → D
  | .inl v => v
  | .inr _ => pivot

def layer : SplitPoint D → ℕ
  | .inl _ => 0
  | .inr false => 1
  | .inr true => 2

@[simp] theorem base_old (pivot v : D) : base pivot (old v) = v := rfl
@[simp] theorem base_centre (pivot : D) : base pivot centre = pivot := rfl
@[simp] theorem base_duplicate (pivot : D) : base pivot duplicate = pivot := rfl
@[simp] theorem layer_old (v : D) : layer (old v) = 0 := rfl
@[simp] theorem layer_centre : layer (centre : SplitPoint D) = 1 := rfl
@[simp] theorem layer_duplicate : layer (duplicate : SplitPoint D) = 2 := rfl

theorem eq_of_base_eq_of_layer_eq {pivot : D} {a b : SplitPoint D}
    (h : base pivot a = base pivot b) (hl : layer a = layer b) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg old h
    | inr b => cases b <;> simp at hl
  | inr a =>
    cases b with
    | inl b => cases a <;> simp at hl
    | inr b => cases a <;> cases b <;> simp_all

theorem layer_le_two (a : SplitPoint D) : layer a ≤ 2 := by
  cases a with
  | inl => simp
  | inr a => cases a <;> simp [layer]

private def key (L : Layout G) (pivot : D) : SplitPoint D ↪ ℝ ×ₗ ℕ :=
  ⟨fun x => toLex (L.coord (base pivot x), layer x),
    fun _ _ h => eq_of_base_eq_of_layer_eq
      (L.coord.injective (congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).1) h))
      (congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) h)⟩

@[no_expose] def coord [Fintype D] (L : Layout G) (pivot : D) : SplitPoint D ↪ ℝ :=
  orderedCoordinates (key L pivot)

theorem coord_lt_iff [Fintype D] (L : Layout G) (pivot : D) {x y : SplitPoint D} :
    coord L pivot x < coord L pivot y ↔
      L.coord (base pivot x) < L.coord (base pivot y) ∨ base pivot x = base pivot y ∧ layer x < layer y := by
  rw [coord, orderedCoordinates_lt]
  exact Prod.Lex.toLex_lt_toLex.trans (by
    simp only [L.coord.injective.eq_iff])

theorem base_le [Fintype D] (L : Layout G) (pivot : D) {x y : SplitPoint D}
    (h : coord L pivot x < coord L pivot y) :
    L.coord (base pivot x) ≤ L.coord (base pivot y) :=
  ((coord_lt_iff L pivot).mp h).elim le_of_lt (fun h => le_of_eq (congrArg L.coord h.1))

theorem base_lt_of_ne [Fintype D] (L : Layout G) (pivot : D) {x y : SplitPoint D}
    (h : coord L pivot x < coord L pivot y) (hn : base pivot x ≠ base pivot y) :
    L.coord (base pivot x) < L.coord (base pivot y) :=
  ((coord_lt_iff L pivot).mp h).resolve_right fun h => hn h.1

theorem centre_only_between [Fintype D] (L : Layout G) (pivot : D) {x : SplitPoint D}
    (hx : coord L pivot (old pivot) < coord L pivot x)
    (hy : coord L pivot x < coord L pivot duplicate) : x = centre := by
  have hb : base pivot x = pivot :=
    L.coord.injective (le_antisymm (base_le L pivot hy) (base_le L pivot hx))
  apply eq_of_base_eq_of_layer_eq (pivot := pivot) hb
  have h₀ := (coord_lt_iff L pivot).mp hx
  have h₁ := (coord_lt_iff L pivot).mp hy
  rw [hb] at h₀ h₁
  simp only [base_old, base_duplicate, lt_self_iff_false, false_or, true_and] at h₀ h₁
  simp only [layer_old, layer_duplicate] at h₀ h₁
  change layer x = 1
  omega

theorem old_centre [Fintype D] (L : Layout G) (pivot : D) :
    coord L pivot (old pivot) < coord L pivot centre := by
  apply (coord_lt_iff L pivot).mpr
  exact .inr ⟨rfl, by simp⟩

theorem centre_duplicate [Fintype D] (L : Layout G) (pivot : D) :
    coord L pivot centre < coord L pivot duplicate := by
  apply (coord_lt_iff L pivot).mpr
  exact .inr ⟨rfl, by simp⟩

end SplitPoint
end FiveMinus.Book
