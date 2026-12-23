module

public import FiveMinus.CertificateCanonicalLabels
public meta import Lean.Elab.Term

@[expose] public section

/-! The restricted-growth enumeration used for the proper noncrossing rim words. -/

namespace FiveMinus.Certificate

/-- A rim word prefix together with the number of names introduced. -/
structure Prefix where
  code : ℕ
  names : ℕ
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Find the most recent occurrence of a name within a prefix. -/
def latestOccurrence (code name : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if getLane 4 code n == name then some n else latestOccurrence code name n

theorem latestOccurrence_some {code name n h : ℕ} (he : latestOccurrence code name n = some h) :
    h < n ∧ getLane 4 code h = name ∧ ∀ j, h < j → j < n → getLane 4 code j ≠ name := by
  induction n with
  | zero => simp [latestOccurrence] at he
  | succ n ih =>
    by_cases hn : getLane 4 code n = name
    · simp [latestOccurrence, hn] at he
      subst h
      exact ⟨Nat.lt_succ_self _, hn, fun j h₁ h₂ => (by omega : False).elim⟩
    · simp [latestOccurrence, hn] at he
      obtain ⟨hh, hname, hlast⟩ := ih he
      refine ⟨hh.trans (Nat.lt_succ_self _), hname, ?_⟩
      intro j hj hjn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | rfl
      · exact hlast _ hj hlt
      · exact hn

/-- An insertion preserves adjacent differences and adds no crossing equality arc. -/
def appendAllowed (code n name : ℕ) : Bool :=
  (if n == 0 then true else getLane 4 code (n - 1) != name) &&
  (if n == 13 then getLane 4 code 0 != name else true) &&
  match latestOccurrence code name n with
  | none => true
  | some h => (List.range h).all (fun a =>
      (List.range' (h + 1) (n - (h + 1))).all (fun b => getLane 4 code a != getLane 4 code b))

/-- Add the next label, using the next unused name when introducing a block. -/
def Prefix.extend (p : Prefix) (n : ℕ) : List Prefix :=
  (List.range (p.names + 1)).filterMap (fun a =>
    if appendAllowed p.code n a then some ⟨p.code + (a <<< (4 * n)), max p.names (a + 1)⟩ else none)

def enumeratedPrefixes : ℕ → List Prefix
  | 0 => [⟨0, 0⟩]
  | n + 1 => (enumeratedPrefixes n).flatMap (fun p => p.extend n)

/-- Adjacent positions of the rim belong to different blocks, including the last and first. -/
def ProperRim (p : NoncrossingPartition 14) : Prop := ∀ i : Rim, ¬p.val.r i (i + 1)

noncomputable def densePrefixCode (p : NoncrossingPartition 14) (n : ℕ) : ℕ :=
  packNat 4 n (fun i => denseName p (Fin.ofNat 14 i))

noncomputable def densePrefix (p : NoncrossingPartition 14) (n : ℕ) : Prefix :=
  ⟨densePrefixCode p n, (namesBefore p n).card⟩

theorem getLane_densePrefixCode (p : NoncrossingPartition 14) {n : ℕ} {i : Rim} (hi : i.val < n) :
    getLane 4 (densePrefixCode p n) i.val = denseName p i := by
  have h (j : ℕ) (_ : j < n) : denseName p (Fin.ofNat 14 j) < 2 ^ 4 :=
    (denseName_lt _ _).trans_le (by decide)
  rw [densePrefixCode, getLane_packNat h hi, show Fin.ofNat 14 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

private theorem packNat_snoc (width n : ℕ) (f : ℕ → ℕ) :
    packNat width (n + 1) f = packNat width n f + (f n <<< (width * n)) := by
  induction n generalizing f with
  | zero => simp [packNat, Nat.shiftLeft_eq]
  | succ n ih =>
    have h₁ : packNat width (n + 1 + 1) f =
        2 ^ width * packNat width (n + 1) (fun j => f (j + 1)) + f 0 := rfl
    have h₂ : packNat width (n + 1) f =
        2 ^ width * packNat width n (fun j => f (j + 1)) + f 0 := rfl
    rw [h₁, h₂, ih]
    simp only [Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
    ring

private theorem namesBefore_next (p : NoncrossingPartition 14) (i : Rim) :
    namesBefore p (i.val + 1) =
      if firstInBlock p i = i then insert i (namesBefore p i.val) else namesBefore p i.val := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    by_cases h : firstInBlock p i = i <;> simp [namesBefore, h]
  · have hval : j.val ≠ i.val := fun e => hj (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    by_cases h : firstInBlock p i = i <;> simp [namesBefore, h, hj, hlt]

private theorem namesBefore_next_card (p : NoncrossingPartition 14) (i : Rim) :
    (namesBefore p (i.val + 1)).card = max (namesBefore p i.val).card (denseName p i + 1) := by
  classical
  rw [namesBefore_next]
  by_cases h : firstInBlock p i = i
  · have hi : i ∉ namesBefore p i.val := by simp [namesBefore]
    simp [h, denseName, Finset.card_insert_of_notMem hi]
  · have hh := lt_of_le_of_ne (firstInBlock_le p (p.val.iseqv.refl i)) h
    have hn := denseName_lt_namesBefore p hh
    rw [ite_eq_right h, max_eq_left (by omega)]

private theorem densePrefix_allowed (p : NoncrossingPartition 14) (proper : ProperRim p) (i : Rim) :
    appendAllowed (densePrefixCode p i.val) i.val (denseName p i) = true := by
  unfold appendAllowed
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h : i.val = 0
    · simp [h]
    · let j : Rim := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.val < i.val := by dsimp [j]; omega
      have he : j + 1 = i := by
        apply Fin.ext
        change (i.val - 1 + 1) % 14 = i.val
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
      have hne : denseName p j ≠ denseName p i := by
        intro hd
        exact proper j (he.symm ▸ (denseName_eq p _ _).mp hd)
      have hget := getLane_densePrefixCode p hj
      change getLane 4 (densePrefixCode p i.val) (i.val - 1) = denseName p j at hget
      simp [h, hget, hne]
  · by_cases h : i.val = 13
    · have he : i + 1 = 0 := by
        apply Fin.ext
        change (i.val + 1) % 14 = 0
        rw [h]
      have hne : denseName p 0 ≠ denseName p i := by
        intro hlabels
        exact proper i (he.symm ▸ (denseName_eq p _ _).mp hlabels.symm)
      have hj : (0 : Rim).val < i.val := by rw [h]; decide
      have hget : getLane 4 (densePrefixCode p i.val) 0 = denseName p 0 := getLane_densePrefixCode p hj
      rw [hget]
      simp [h, hne]
    · simp [h]
  · split
    · rfl
    · rename_i h hh
      obtain ⟨hhlt, hhname, hlast⟩ := latestOccurrence_some hh
      rw [List.all_eq_true]
      intro a ha
      rw [List.all_eq_true]
      intro b hb
      have ha' := List.mem_range.mp ha
      obtain ⟨hb₀, hb₁⟩ := List.mem_range'_1.mp hb
      have hbi : b < i.val := by omega
      let r : Rim := ⟨h, hhlt.trans i.isLt⟩
      let u : Rim := ⟨a, (ha'.trans hhlt).trans i.isLt⟩
      let v : Rim := ⟨b, hbi.trans i.isLt⟩
      have hr : r < i := hhlt
      have hu : u < r := ha'
      have hv : r < v := hb₀
      have hvi : v < i := hbi
      have hq : denseName p r = denseName p i := (getLane_densePrefixCode p hr).symm.trans hhname
      have hl (j : Rim) (hj : r < j) (hji : j < i) : denseName p j ≠ denseName p r := by
        rw [hq, ← getLane_densePrefixCode p hji]
        exact hlast j.val hj hji
      rw [bne_iff_ne, getLane_densePrefixCode p (show u.val < i.val from hu.trans hr),
        getLane_densePrefixCode p hvi]
      exact denseName_append p hq hl hu hv hvi

/-- The enumeration retains every prefix of every properly colored noncrossing partition. -/
theorem densePrefix_mem (p : NoncrossingPartition 14) (proper : ProperRim p) {n : ℕ} (hn : n ≤ 14) :
    densePrefix p n ∈ enumeratedPrefixes n := by
  induction n with
  | zero => simp [enumeratedPrefixes, densePrefix, densePrefixCode, namesBefore, packNat]
  | succ n ih =>
    let i : Rim := ⟨n, by omega⟩
    have hle : denseName p i ≤ (namesBefore p n).card := denseName_le_namesBefore p i
    apply List.mem_flatMap.mpr
    refine ⟨densePrefix p n, ih (by omega), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨denseName p i, List.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
    change (if appendAllowed (densePrefixCode p n) n (denseName p i) then
      some ⟨densePrefixCode p n + (denseName p i <<< (4 * n)), max (namesBefore p n).card (denseName p i + 1)⟩
      else none) = some (densePrefix p (n + 1))
    rw [ite_eq_left (densePrefix_allowed p proper i), Option.some.injEq]
    have hi : Fin.ofNat 14 n = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    congr 1
    · simp only [densePrefixCode, packNat_snoc, hi]
    · exact (namesBefore_next_card p i).symm

open Lean Elab Term in
elab "certPrefixes%" s:str : term => do
  let mut records : Array Expr := #[]
  if !s.getString.isEmpty then
    for entry in s.getString.splitOn "," do
      let [code, count] := entry.splitOn ":" | throwErrorAt s "expected word:name-count entries"
      let some word := code.toNat? | throwErrorAt s "invalid prefix word"
      let some names := count.toNat? | throwErrorAt s "invalid number of prefix names"
      records := records.push (mkApp2 (mkConst ``Prefix.mk) (mkRawNatLit word) (mkRawNatLit names))
  let ty := Lean.mkConst ``Prefix
  return records.foldr (mkApp2 (mkApp (mkConst ``List.cons [Level.zero]) ty))
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

end FiveMinus.Certificate
