module

public import FiveMinus.CertificateLaneSwaps
public import FiveMinus.CertificateSymmetryRows

@[expose] public section

/-! Checked lane swaps recover the weights of every relabeled rim pattern. -/

namespace FiveMinus.Certificate

theorem Batch.units_bit (b : Batch) {width i : ℕ} (hw : 0 < width) :
    (b.units width).testBit (width * i) = decide (i < b.length) := by
  unfold Batch.units
  rw [laneMaskFast_eq hw, laneMask, show width * i = width * i + 0 by simp,
    packNat_testBit (fun _ (_ : _ < b.length) => Nat.one_lt_two_pow hw.ne') _ _ hw]
  by_cases hi : i < b.length <;> simp [hi]

theorem Batch.equalMask_comm (b : Batch) (width : ℕ) (i j : Rim) :
    b.equalMask width i j = b.equalMask width j i := by
  simp [Batch.equalMask, Nat.xor_comm (b.plane i _)]

theorem Batch.equalMask_self (b : Batch) (width : ℕ) (i : Rim) :
    b.equalMask width i i = b.units width := by
  simp [Batch.equalMask]

/-- The checked mask identities identify the source partition of each active lane. -/
theorem Batch.laneSource_pattern (b : Batch) {width n : ℕ} (ss : List LaneSwap) (f : Rim → Rim)
    (hw : 0 < width) (valid : ss.all (fun s => s.valid width n) = true)
    (units : applyLaneSwaps width n ss (b.units width) = b.units width)
    (masks : ∀ u v,
      applyLaneSwaps width n ss (b.equalMask width u v) = b.equalMask width (f u) (f v))
    {i : ℕ} (hi : i < b.length) :
    laneSource width n ss i < b.length ∧
      SamePattern (b.pattern width i ∘ f) (b.pattern width (laneSource width n ss i)) := by
  have h (x y : ℕ) (hxy : applyLaneSwaps width n ss x = y) :
      y.testBit (width * i) = x.testBit (width * laneSource width n ss i) := by
    simpa only [add_zero, hxy] using (applyLaneSwaps_bit (i := i) ss valid hw x)
  have hj : laneSource width n ss i < b.length := by
    have he := h _ _ units
    rw [b.units_bit hw, b.units_bit hw, decide_eq_decide] at he
    exact he.mp hi
  refine ⟨hj, fun u v => ?_⟩
  have hm := h _ _ (masks u v)
  rw [b.equalMask_testBit _ _ hw hi, b.equalMask_testBit _ _ hw hj, decide_eq_decide] at hm
  exact hm

/-- Apply a checked swap network to the signed packed values. -/
def permuteSigned (width length n offset : ℕ) (ss : List LaneSwap) (packed : ℤ) : ℤ :=
  let m := offset * laneMaskFast width length
  (applyLaneSwaps width n ss (packed + (m : ℤ)).toNat : ℤ) - m

theorem getSignedLane_permuteSigned (ss : List LaneSwap) {width length n offset i : ℕ}
    (valid : ss.all (fun s => s.valid width n) = true) (x : ℤ) :
    getSignedLane width length offset (permuteSigned width length n offset ss x) i =
      getSignedLane width length offset x (laneSource width n ss i) := by
  simp only [getSignedLane, permuteSigned, sub_add_cancel, Int.toNat_natCast, getLane_applyLaneSwaps ss valid]

theorem permuteSigned_pack (ss : List LaneSwap) {width length n offset : ℕ}
    (hw : 0 < width) (valid : ss.all (fun s => s.valid width n) = true)
    (keep : applyLaneSwaps width n ss (laneMaskFast width length) = laneMaskFast width length)
    {f : ℕ → ℤ} (hlo : ∀ i < length, -(offset : ℤ) ≤ f i)
    (hhi : ∀ i < length, f i + offset < ((2 ^ width : ℕ) : ℤ)) :
    permuteSigned width length n offset ss (pack width length f) =
      pack width length (fun i => f (laneSource width n ss i)) := by
  have hm (i : ℕ) (hi : i < length) : laneSource width n ss i < length := by
    have he := applyLaneSwaps_bit (i := i) ss valid hw (laneMaskFast width length)
    simp only [add_zero, keep, laneMaskFast_testBit hw, decide_eq_decide] at he
    exact he.mp hi
  have hcast (i : ℕ) (hi : i < length) : ((f i + offset).toNat : ℤ) = f i + offset :=
    Int.toNat_of_nonneg (by have := hlo i hi; omega)
  have hb (i : ℕ) (hi : i < length) : (f i + offset).toNat < 2 ^ width := by
    have he := hhi i hi
    rw [← hcast i hi] at he
    exact_mod_cast he
  simp only [permuteSigned, ← packNat_offset_cast hw hlo, Int.toNat_natCast]
  rw [applyLaneSwaps_packNat ss hw valid keep hb, packNat_offset_cast hw (fun i hi => hlo _ (hm i hi)),
    add_sub_cancel_right]

end FiveMinus.Certificate
