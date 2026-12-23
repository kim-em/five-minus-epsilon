module

public import FiveMinus.CertificateEnumeration
public import FiveMinus.CertificateRimWords

@[expose] public section

/-! Link the enumerated canonical prefixes to the numerical rim basis. -/

namespace FiveMinus.Certificate

open Finset

theorem flatten_flatMap_eq {α β : Type*} (f : α → List β) (parts : List (List α)) :
    parts.flatten.flatMap f = (parts.map (fun xs => xs.flatMap f)).flatten := by
  induction parts with
  | nil => rfl
  | cons xs parts ih => simp [ih]

noncomputable def lookupChunkOK (xs : List Prefix) (indices : List ℕ) : Bool :=
  decide (xs.length = indices.length) && ((xs.zip indices).all (fun (x, i) =>
    decide (i < rimBatch.length) && rimWord i == x.code))

noncomputable def lookupAllOK (xs : List (List Prefix)) (indices : List (List ℕ)) : Bool :=
  decide (xs.length = indices.length) && (xs.zip indices).all (fun (chunk, is) => lookupChunkOK chunk is)

private theorem exists_pair_of_mem {α β : Type*} {xs : List α} {ys : List β} {p : α × β → Bool}
    (hlen : xs.length = ys.length) (h : (xs.zip ys).all p = true) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, p (x, y) = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : j < ys.length := hlen ▸ hj
  have hz : j < (xs.zip ys).length := by simp [List.length_zip, hlen, hj']
  refine ⟨ys[j], List.getElem_mem hj', ?_⟩
  have hm := List.all_eq_true.mp h _ (List.getElem_mem (l := xs.zip ys) hz)
  simpa only [List.getElem_zip] using hm

/-- Successful lookup checks locate every terminal enumerated prefix in the rim table. -/
theorem lookupAll_sound {xs : List (List Prefix)} {indices : List (List ℕ)}
    (h : lookupAllOK xs indices = true) {x : Prefix} (hx : x ∈ xs.flatten) :
    ∃ i < rimBatch.length, rimWord i = x.code := by
  obtain ⟨chunk, hchunk, hx'⟩ := List.mem_flatten.mp hx
  simp only [lookupAllOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨is, _, his⟩ := exists_pair_of_mem h.1 h.2 hchunk
  simp only [lookupChunkOK, Bool.and_eq_true, decide_eq_true_eq] at his
  obtain ⟨i, _, hi⟩ := exists_pair_of_mem his.1 his.2 hx'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  exact ⟨i, hi⟩

theorem densePrefix_codePattern (p : NoncrossingPartition 14) :
    codePattern (densePrefix p 14).code = densePattern p := by
  funext i bit
  rw [← codeLabel_bit]
  change (getLane 4 (densePrefixCode p 14) i.val).testBit bit.val = _
  rw [getLane_densePrefixCode p i.isLt]
  rfl

/-- A checked enumeration and lookup trace covers every proper noncrossing partition. -/
theorem rimBatch_covers_of_lookup {xs : List (List Prefix)} {indices : List (List ℕ)}
    (enum : enumeratedPrefixes 14 = xs.flatten) (lookup : lookupAllOK xs indices = true)
    (p : NoncrossingPartition 14) (proper : ProperRim p) :
    ∃ i < rimBatch.length, ∀ a b, rimBatch.pattern certificateWidth i a =
      rimBatch.pattern certificateWidth i b ↔ p.val.r a b := by
  have h := densePrefix_mem p proper (n := 14) (by decide)
  rw [enum] at h
  obtain ⟨i, hi, hcode⟩ := lookupAll_sound lookup h
  refine ⟨i, hi, fun a b => ?_⟩
  have he : rimBatch.pattern certificateWidth i = densePattern p := by
    rw [← rimWord_pattern hi, hcode, densePrefix_codePattern]
  rw [he, densePattern_eq]

end FiveMinus.Certificate
