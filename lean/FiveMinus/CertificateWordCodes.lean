module

public import FiveMinus.CertificateResidualEval

@[expose] public section

/-! The compact rim words encode exactly the partition relations in the bit planes. -/

namespace FiveMinus.Certificate

/-- The normalized label of each block is the first position in the block. -/
def canonicalCode (word : ℕ) : ℕ :=
  packNat 4 14 (fun i => (codeRepresentative word (Fin.ofNat 14 i)).val)

theorem canonicalCode_eq (a b : ℕ) :
    canonicalCode a = canonicalCode b ↔ SamePattern (codePattern a) (codePattern b) := by
  rw [samePattern_iff]
  constructor
  · intro h
    funext i
    apply Fin.ext
    rw [← codeRepresentative_eq, ← codeRepresentative_eq]
    have h' := congrArg (fun x => getLane 4 x i.val) h
    have hb (x : ℕ) (j : ℕ) (_ : j < 14) : (codeRepresentative x (Fin.ofNat 14 j)).val < 2 ^ 4 :=
      (codeRepresentative x (Fin.ofNat 14 j)).isLt.trans_le (by decide)
    change getLane 4 (packNat 4 14 (fun j => (codeRepresentative a (Fin.ofNat 14 j)).val)) i.val =
      getLane 4 (packNat 4 14 (fun j => (codeRepresentative b (Fin.ofNat 14 j)).val)) i.val at h'
    rw [getLane_packNat (hb a) i.isLt, getLane_packNat (hb b) i.isLt] at h'
    have hi : Fin.ofNat 14 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rwa [hi] at h'
  · intro h
    apply packNat_congr
    intro i _
    rw [codeRepresentative_eq, codeRepresentative_eq]
    exact congrArg Fin.val (congrFun h (Fin.ofNat 14 i))

/-- Permute the four-bit labels in a rim word. -/
def relabelCode (word : ℕ) (f : Rim → Rim) : ℕ :=
  packNat 4 14 (fun i => codeLabel word (f (Fin.ofNat 14 i)))

theorem codePattern_relabel (word : ℕ) (f : Rim → Rim) :
    codePattern (relabelCode word f) = codePattern word ∘ f := by
  funext i bit
  have hbound (j : ℕ) (_ : j < 14) : codeLabel word (f (Fin.ofNat 14 j)) < 2 ^ 4 := by
    exact Nat.mod_lt _ (by decide)
  unfold codePattern relabelCode
  rw [packNat_testBit hbound _ _ bit.isLt, ite_eq_left i.isLt]
  simp [codeLabel_bit, Fin.ofNat_eq_cast, codePattern]

/-- Each bit plane is recovered by shifting the words and masking the lane starts. -/
def Batch.WordPlanes (b : Batch) (width words : ℕ) : Prop :=
  ∀ (j : Rim) (bit : Fin 4), ((words >>> (4 * j.val + bit.val)) &&& b.units width) = b.plane j bit

theorem Batch.pattern_eq_code (b : Batch) {width words : ℕ} (hw : 56 ≤ width)
    (h : b.WordPlanes width words) {i : ℕ} (hi : i < b.length) :
    codePattern (getLane width words i) = b.pattern width i := by
  funext j bit
  have hb : 4 * j.val + bit.val < width := by
    have := j.isLt
    have := bit.isLt
    omega
  have he := congrArg (Nat.testBit · (width * i)) (h j bit)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, b.units_testBit (by omega : 0 < width) hi,
    Bool.and_true] at he
  simpa only [getLane, codePattern, Batch.pattern, Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, Nat.add_comm (width * i)] using he

end FiveMinus.Certificate
