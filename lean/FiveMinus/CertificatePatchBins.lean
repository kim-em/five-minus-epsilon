module

public import FiveMinus.CertificateExpansion
public import FiveMinus.CertificateLiterals
public meta import Lean.Elab.Term

@[expose] public section

/-! Check the late patch expansions in independent intervals of monomial names. -/

namespace FiveMinus.Certificate

open Lean Elab Term in
elab "certRows%" s:str : term => do
  let nat := Lean.mkConst ``Nat
  let int := Lean.mkConst ``Int
  let ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat int
  let prod := mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat int
  let cons := mkApp (mkConst ``List.cons [Level.zero]) ty
  let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
  let mut rows : Array Expr := #[]
  unless s.getString.isEmpty do
    for entry in s.getString.splitOn "," do
      let [key, weight] := entry.splitOn ":" | throwErrorAt s "expected key:weight pairs"
      let some key := key.toNat? | throwErrorAt s "expected a natural key"
      let some weight := weight.toInt? | throwErrorAt s "expected a signed coefficient"
      let val := if 0 ≤ weight then mkApp (mkConst ``Int.ofNat) (mkRawNatLit weight.toNat)
        else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (weight.natAbs - 1))
      rows := rows.push (mkApp2 prod (mkRawNatLit key) val)
  return rows.foldr (mkApp2 cons) nil

def bin (cut : ℕ) (rows : List Row) : List Row × List Row := rows.partition (·.1 < cut)

def mergeBins (parts : List (List Row × List Row)) : List Row × List Row :=
  ((parts.map Prod.fst).flatten, (parts.map Prod.snd).flatten)

theorem bin_flatten (cut : ℕ) (parts : List (List Row)) :
    bin cut parts.flatten = mergeBins (parts.map (bin cut)) := by
  simp only [bin, List.partition_eq_filter_filter, mergeBins, List.map_map]
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.filter_append, List.map_cons, Function.comp_apply] at ih ⊢
    rw [show xs.flatten.filter (fun r => decide (r.1 < cut)) = _ from congrArg Prod.fst ih,
      show xs.flatten.filter (Bool.not ∘ (fun r => decide (r.1 < cut))) = _ from congrArg Prod.snd ih]
    simp only [bin, List.partition_eq_filter_filter]

theorem evalRows_append (f : ℕ → ℤ) (xs ys : List Row) :
    evalRows f (xs ++ ys) = evalRows f xs + evalRows f ys := by
  simp only [evalRows, List.map_append, List.sum_append]

private theorem evalRows_filter (f : ℕ → ℤ) (g : Row → Bool) (xs : List Row) :
    evalRows f xs = evalRows f (xs.filter g) + evalRows f (xs.filter (fun r => !g r)) := by
  induction xs with
  | nil => simp [evalRows]
  | cons x xs ih =>
    cases h : g x <;>
      simp only [evalRows, h, Bool.not_true, Bool.not_false, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at * <;> omega

theorem evalRows_bin (f : ℕ → ℤ) {cut : ℕ} {rows left right : List Row}
    (h : bin cut rows = (left, right)) :
    evalRows f rows = evalRows f left + evalRows f right := by
  unfold bin at h
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  exact evalRows_filter _ _ _

end FiveMinus.Certificate
