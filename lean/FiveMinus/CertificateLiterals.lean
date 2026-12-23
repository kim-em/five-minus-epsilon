module

public meta import Lean.Elab.Term

@[expose] public section

/-! Elaborators for compact input data. Each elaborator emits a natural number literal. -/

namespace FiveMinus.Certificate

open Lean Elab Term

private meta def hexDigit (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private meta def isHexDigit (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')

private meta partial def joinBlocks (width : Nat) (blocks : Array Nat) (start count : Nat) : Nat :=
  if count = 0 then 0 else if count = 1 then blocks[start]! else
    let right := count / 2
    let left := count - right
    (joinBlocks width blocks start left <<< (width * right)) + joinBlocks width blocks (start + left) right

private meta def readHex (s : String) : Nat := Id.run do
  let mut blocks := #[]
  let mut block := 0
  let mut size := 0
  for c in s do
    block := (block <<< 4) + hexDigit c
    size := size + 1
    if size == 15 then
      blocks := blocks.push block
      block := 0
      size := 0
  return (joinBlocks 60 blocks 0 blocks.size <<< (4 * size)) + block

private meta def readPlane (width : Nat) (s : String) : Nat := Id.run do
  let mut blocks := #[]
  for c in s do
    let d := hexDigit c
    let block := d % 2 + ((d / 2 % 2) <<< width) + ((d / 4 % 2) <<< (2 * width)) +
      ((d / 8) <<< (3 * width))
    blocks := blocks.push block
  return joinBlocks (4 * width) blocks 0 blocks.size

elab "certHex%" s:str : term => do
  let raw := s.getString
  unless raw.toList.all isHexDigit do throwErrorAt s "expected lowercase hexadecimal digits"
  return Lean.mkRawNatLit (readHex raw)

elab "certPlane%" w:num s:str : term => do
  let raw := s.getString
  unless raw.toList.all isHexDigit do throwErrorAt s "expected lowercase hexadecimal digits"
  return Lean.mkRawNatLit (readPlane w.getNat raw)

/-- Each hexadecimal digit supplies the value of one lane. -/
elab "certDigits%" w:num s:str : term => do
  let raw := s.getString
  let chars := raw.toList
  unless chars.all isHexDigit do throwErrorAt s "expected lowercase hexadecimal digits"
  let digits := chars.toArray.map hexDigit
  return Lean.mkRawNatLit (joinBlocks w.getNat digits 0 digits.size)

/-- Materialize a sparse integer vector as a single signed integer literal. -/
elab "certVector%" w:num s:str : term => do
  let mut pos : Array Nat := #[]
  let mut neg : Array Nat := #[]
  for entry in s.getString.splitOn "," do
    let [index, value] := entry.splitOn ":" |
      throwErrorAt s "expected index:value entries"
    let some i := index.toNat? | throwErrorAt s "invalid lane index"
    let some v := value.toInt? | throwErrorAt s "invalid signed lane value"
    if i < pos.size then throwErrorAt s "lane indices must increase"
    let gap := i - pos.size
    for _ in [:gap] do
      pos := pos.push 0
      neg := neg.push 0
    pos := pos.push v.toNat
    neg := neg.push (-v).toNat
  let a := joinBlocks w.getNat pos.reverse 0 pos.size
  let b := joinBlocks w.getNat neg.reverse 0 neg.size
  if a ≥ b then
    return mkApp (mkConst ``Int.ofNat) (Lean.mkRawNatLit (a - b))
  else
    return mkApp (mkConst ``Int.negSucc) (Lean.mkRawNatLit (b - a - 1))

end FiveMinus.Certificate
