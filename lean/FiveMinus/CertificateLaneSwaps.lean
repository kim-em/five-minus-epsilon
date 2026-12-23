module

public import FiveMinus.CertificatePacking

@[expose] public section

/-! Bitwise lane swaps for applying rim relabelings to an already checked vector. -/

namespace FiveMinus.Certificate

/-- A stage simultaneously swaps selected pairs of lanes a fixed distance apart. -/
structure LaneSwap where
  distance : ℕ
  lowerMask : ℕ

private theorem testBit_shiftLeft_lane (x width d i j : ℕ) (hj : j < width) :
    (x <<< (width * d)).testBit (width * i + j) =
      if d ≤ i then x.testBit (width * (i - d) + j) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : d ≤ i
  · have hh := Nat.mul_le_mul_left width h
    have he : width * i + j - width * d = width * (i - d) + j := by
      rw [Nat.mul_sub_left_distrib]
      omega
    simp [h, he, hh.trans (Nat.le_add_right _ _)]
  · have hd : i + 1 ≤ d := by omega
    have hh := Nat.mul_le_mul_left width hd
    rw [Nat.mul_succ] at hh
    have hm : ¬width * d ≤ width * i + j := by omega
    simp [h, hm]

private theorem testBit_shiftRight_lane (x width d i j : ℕ) :
    (x >>> (width * d)).testBit (width * i + j) = x.testBit (width * (i + d) + j) := by
  rw [Nat.testBit_shiftRight, Nat.mul_add]
  congr 1
  omega

/-- The lane starts selected as the lower endpoints of pairs. -/
def LaneSwap.unitMask (s : LaneSwap) (width n : ℕ) : ℕ :=
  s.lowerMask &&& laneMaskFast width n

def LaneSwap.lowerAt (s : LaneSwap) (width n i : ℕ) : Bool :=
  (s.unitMask width n).testBit (width * i)

def LaneSwap.upperAt (s : LaneSwap) (width n i : ℕ) : Bool :=
  if s.distance ≤ i then s.lowerAt width n (i - s.distance) else false

/-- The lower and upper endpoint masks of a stage must be disjoint. -/
def LaneSwap.valid (s : LaneSwap) (width n : ℕ) : Bool :=
  let m := s.unitMask width n
  (m &&& (m <<< (width * s.distance))) == 0

/-- The source lane supplying this output lane. -/
def LaneSwap.source (s : LaneSwap) (width n i : ℕ) : ℕ :=
  if s.lowerAt width n i then i + s.distance else if s.upperAt width n i then i - s.distance else i

/-- Compute the differing bits at the lower endpoints and toggle both endpoints. -/
def LaneSwap.apply (s : LaneSwap) (width n x : ℕ) : ℕ :=
  let shift := width * s.distance
  let full := s.unitMask width n * (2 ^ width - 1)
  let d := (x ^^^ (x >>> shift)) &&& full
  x ^^^ d ^^^ (d <<< shift)

private theorem LaneSwap.full_bit (s : LaneSwap) {width n i j : ℕ} (hj : j < width) :
    (s.unitMask width n * (2 ^ width - 1)).testBit (width * i + j) = s.lowerAt width n i := by
  have hw : 0 < width := by omega
  unfold lowerAt unitMask
  rw [laneMaskFast_eq hw, mask_eq_pack hw, Nat.mul_comm, ← packNat_mul]
  have hb (k : ℕ) (_ : k < n) : (2 ^ width - 1) * (s.lowerMask.testBit (width * k)).toNat < 2 ^ width := by
    cases s.lowerMask.testBit (width * k) <;> simp
  have h₀ (k : ℕ) (_ : k < n) : (s.lowerMask.testBit (width * k)).toNat < 2 ^ width := by
    cases s.lowerMask.testBit (width * k) <;> simp [Nat.one_lt_two_pow hw.ne']
  rw [packNat_testBit hb _ _ hj, show width * i = width * i + 0 by simp,
    packNat_testBit h₀ _ _ hw]
  by_cases hi : i < n
  · simp only [hi, ite_true, Nat.testBit_bool_toNat]
    cases s.lowerMask.testBit (width * i) <;> simp [hj]
  · simp [hi]

private theorem LaneSwap.disjoint_at (s : LaneSwap) {width n i : ℕ} (hw : 0 < width)
    (valid : s.valid width n = true) :
    (s.lowerAt width n i && s.upperAt width n i) = false := by
  have hzero : s.unitMask width n &&& (s.unitMask width n <<< (width * s.distance)) = 0 :=
    beq_iff_eq.mp valid
  have h := congrArg (Nat.testBit · (width * i + 0)) hzero
  change (s.unitMask width n &&& (s.unitMask width n <<< (width * s.distance))).testBit (width * i + 0) = _ at h
  rw [Nat.testBit_and, testBit_shiftLeft_lane _ _ _ _ _ hw] at h
  simpa only [add_zero, Nat.zero_testBit, lowerAt, upperAt] using h

theorem LaneSwap.apply_bit (s : LaneSwap) {width n i j : ℕ} (valid : s.valid width n = true)
    (hj : j < width) (x : ℕ) :
    (s.apply width n x).testBit (width * i + j) = x.testBit (width * s.source width n i + j) := by
  let delta := width * s.distance
  let diff := (x ^^^ (x >>> delta)) &&& (s.unitMask width n * (2 ^ width - 1))
  have hd (k : ℕ) : diff.testBit (width * k + j) =
      ((x.testBit (width * k + j) ^^ x.testBit (width * (k + s.distance) + j)) && s.lowerAt width n k) := by
    unfold diff delta
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_shiftRight_lane, s.full_bit hj]
  have hshift : (diff <<< delta).testBit (width * i + j) =
      ((x.testBit (width * (i - s.distance) + j) ^^ x.testBit (width * i + j)) && s.upperAt width n i) := by
    rw [show delta = width * s.distance from rfl, testBit_shiftLeft_lane _ _ _ _ _ hj]
    by_cases hi : s.distance ≤ i
    · have he : i - s.distance + s.distance = i := Nat.sub_add_cancel hi
      simp only [hi, ite_true, hd, he, upperAt]
    · simp [hi, upperAt]
  change (x ^^^ diff ^^^ (diff <<< delta)).testBit (width * i + j) = _
  simp only [Nat.testBit_xor, hd, hshift]
  have hdis := s.disjoint_at (i := i) (Nat.zero_lt_of_lt hj) valid
  by_cases hlo : s.lowerAt width n i = true
  · have hupper : s.upperAt width n i = false := by simpa [hlo] using hdis
    simp [source, hlo, hupper]
  · by_cases hup : s.upperAt width n i = true
    · simp [source, hlo, hup, Bool.xor_comm]
    · simp [source, hlo, hup]

/-- A sequence of pair-swap stages, applied from the last stage to the first. -/
def applyLaneSwaps (width n : ℕ) : List LaneSwap → ℕ → ℕ
  | [], x => x
  | s :: ss, x => s.apply width n (applyLaneSwaps width n ss x)

def laneSource (width n : ℕ) : List LaneSwap → ℕ → ℕ
  | [], i => i
  | s :: ss, i => laneSource width n ss (s.source width n i)

theorem applyLaneSwaps_bit (ss : List LaneSwap) {width n i j : ℕ}
    (h : ss.all (fun s => s.valid width n) = true) (hj : j < width) (x : ℕ) :
    (applyLaneSwaps width n ss x).testBit (width * i + j) =
      x.testBit (width * laneSource width n ss i + j) := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [applyLaneSwaps, s.apply_bit h.1 hj, ih h.2, laneSource]

theorem getLane_applyLaneSwaps (ss : List LaneSwap) {width n i : ℕ}
    (h : ss.all (fun s => s.valid width n) = true) (x : ℕ) :
    getLane width (applyLaneSwaps width n ss x) i = getLane width x (laneSource width n ss i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [getLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < width
  · simp only [hj, decide_true, Bool.true_and]
    exact applyLaneSwaps_bit ss h hj x
  · simp [hj]

theorem applyLaneSwaps_packNat (ss : List LaneSwap) {width n length : ℕ}
    (hw : 0 < width) (valid : ss.all (fun s => s.valid width n) = true)
    (keep : applyLaneSwaps width n ss (laneMaskFast width length) = laneMaskFast width length)
    {f : ℕ → ℕ} (hb : ∀ i < length, f i < 2 ^ width) :
    applyLaneSwaps width n ss (packNat width length f) =
      packNat width length (fun i => f (laneSource width n ss i)) := by
  have hm (i : ℕ) : laneSource width n ss i < length ↔ i < length := by
    have he := applyLaneSwaps_bit (i := i) ss valid hw (laneMaskFast width length)
    simp only [add_zero, keep, laneMaskFast_testBit hw, decide_eq_decide] at he
    exact he.symm
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hk : width * i + j = k := Nat.div_add_mod k width
  have hj : j < width := Nat.mod_lt k hw
  rw [← hk, applyLaneSwaps_bit ss valid hj, packNat_testBit hb _ _ hj,
    packNat_testBit (fun i hi => hb _ ((hm i).mpr hi)) _ _ hj]
  simp only [hm]

end FiveMinus.Certificate
