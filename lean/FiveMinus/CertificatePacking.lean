module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact integer and Boolean packing for finite batches of certificate rows. -/

namespace FiveMinus.Certificate

theorem sum_map_natAbs_le {α : Type*} (xs : List α) (f : α → ℤ) (g : α → ℕ)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ g x) : ((xs.map f).sum).natAbs ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy))))

/-- Integer entries stored as the coefficients of successive powers of `2^width`. -/
def pack (width : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ width * pack width n (fun i => f (i + 1))

/-- The natural-valued version of `pack`. -/
def packNat (width : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => 2 ^ width * packNat width n (fun i => f (i + 1)) + f 0

variable {width n : ℕ}

theorem pack_congr {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    pack width n f = pack width n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, h 0 (Nat.zero_lt_succ _), ih (fun i hi => h _ (Nat.succ_lt_succ hi))]

@[simp] theorem pack_zero : pack width n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

theorem pack_add (f g : ℕ → ℤ) :
    pack width n (fun i => f i + g i) = pack width n f + pack width n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, pack, ih]; ring

theorem pack_mul (a : ℤ) (f : ℕ → ℤ) :
    pack width n (fun i => a * f i) = a * pack width n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, ih]; ring

theorem pack_sub (f g : ℕ → ℤ) :
    pack width n (fun i => f i - g i) = pack width n f - pack width n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, pack, ih]; ring

/-- A packed equality is pointwise exact when every entry of the difference has
magnitude less than the base. -/
theorem pack_eq_zero {f : ℕ → ℤ} (hb : ∀ i < n, (f i).natAbs < 2 ^ width)
    (hz : pack width n f = 0) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [pack, add_eq_zero_iff_eq_neg, ← mul_neg] at hz
    have hhead : f 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, hz⟩
      simpa using hb 0 (Nat.zero_lt_succ n)
    have htail : pack width n (fun i => f (i + 1)) = 0 := by
      rw [hhead] at hz
      exact neg_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by decide)))
    intro i hi
    cases i with
    | zero => exact hhead
    | succ i => exact ih (fun j hj => hb _ (Nat.succ_lt_succ hj)) htail i (Nat.lt_of_succ_lt_succ hi)

theorem pack_eq {f g : ℕ → ℤ} (hb : ∀ i < n, (f i - g i).natAbs < 2 ^ width)
    (h : pack width n f = pack width n g) : ∀ i < n, f i = g i := by
  intro i hi
  exact sub_eq_zero.mp (pack_eq_zero hb (by rw [pack_sub, h, sub_self]) i hi)

theorem packNat_cast (f : ℕ → ℕ) :
    (packNat width n f : ℤ) = pack width n (fun i => (f i : ℤ)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [packNat, pack, ih, add_comm]

theorem packNat_congr {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packNat width n f = packNat width n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [packNat, packNat, h 0 (Nat.zero_lt_succ _), ih (fun i hi => h _ (Nat.succ_lt_succ hi))]

theorem packNat_add (f g : ℕ → ℕ) :
    packNat width n (fun i => f i + g i) = packNat width n f + packNat width n g := by
  induction n generalizing f g with
  | zero => simp [packNat]
  | succ n ih => rw [packNat, packNat, packNat, ih]; ring

theorem packNat_mul (a : ℕ) (f : ℕ → ℕ) :
    packNat width n (fun i => a * f i) = a * packNat width n f := by
  induction n generalizing f with
  | zero => simp [packNat]
  | succ n ih => rw [packNat, packNat, ih]; ring

/-- Test a bit of a packed natural at a chosen lane and offset. -/
theorem packNat_testBit {f : ℕ → ℕ} (hb : ∀ i < n, f i < 2 ^ width)
    (i j : ℕ) (hj : j < width) :
    (packNat width n f).testBit (width * i + j) = if i < n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [packNat]
  | succ n ih =>
    rw [packNat, Nat.testBit_two_pow_mul_add _ (hb 0 (Nat.zero_lt_succ _))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hbit : width * (i + 1) + j = (width * i + j) + width := by
        rw [Nat.mul_succ]; omega
      simp only [hbit, not_lt_of_ge (Nat.le_add_left _ _), ite_false, Nat.add_sub_cancel,
        Nat.succ_lt_succ_iff]
      exact ih (fun m hm => hb _ (Nat.succ_lt_succ hm)) i

/-- Extract one natural digit of a packed row vector. -/
def getLane (width x i : ℕ) : ℕ := (x >>> (width * i)) % 2 ^ width

theorem getLane_packNat {f : ℕ → ℕ} (hb : ∀ i < n, f i < 2 ^ width) {i : ℕ} (hi : i < n) :
    getLane width (packNat width n f) i = f i := by
  induction n generalizing f i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have hhead := hb 0 (Nat.zero_lt_succ n)
    cases i with
    | zero => simp [getLane, packNat, Nat.mod_eq_of_lt hhead]
    | succ i =>
      have hn : i < n := Nat.lt_of_succ_lt_succ hi
      have h := ih (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) hn
      simp only [getLane, Nat.shiftRight_eq_div_pow] at h ⊢
      rw [packNat, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (width * i)), ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hhead, add_zero, h]

theorem getLane_and (width x y i : ℕ) : getLane width (x &&& y) i = getLane width x i &&& getLane width y i := by
  simp only [getLane, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem packNat_getLane {x : ℕ} (hw : 0 < width) (hx : x < 2 ^ (width * n)) :
    packNat width n (getLane width x) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hk : width * i + j = k := Nat.div_add_mod k width
  have hj : j < width := Nat.mod_lt k hw
  have hd (l : ℕ) (_ : l < n) : getLane width x l < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [← hk, packNat_testBit hd _ _ hj]
  by_cases hi : i < n
  · simp only [hi, ite_true, getLane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
  · have hwi : width * n ≤ width * i + j :=
      (Nat.mul_le_mul_left width (le_of_not_gt hi)).trans (Nat.le_add_right _ _)
    have hx' : x < 2 ^ (width * i + j) := hx.trans_le (Nat.pow_le_pow_right (by decide) hwi)
    simp [hi, Nat.testBit_lt_two_pow hx']

/-- The mask selecting the lowest bit of each lane. -/
def laneMask (width n : ℕ) : ℕ := packNat width n (fun _ => 1)

/-- Compute the mask by summing the geometric progression with one division. -/
def laneMaskFast (width n : ℕ) : ℕ := ((1 <<< (width * n)) - 1) / ((1 <<< width) - 1)

theorem laneMaskFast_eq (hw : 0 < width) : laneMaskFast width n = laneMask width n := by
  have hbase : 1 < 2 ^ width := Nat.one_lt_two_pow hw.ne'
  have hproduct : (2 ^ width - 1) * laneMask width n + 1 = 2 ^ (width * n) := by
    induction n with
    | zero => simp [laneMask, packNat]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.pow_add, ← ih]
      change (2 ^ width - 1) * (2 ^ width * laneMask width n + 1) + 1 = _
      rw [Nat.mul_add, Nat.mul_one, add_assoc, Nat.sub_add_cancel hbase.le]
      ring
  unfold laneMaskFast
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [← hproduct, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem laneMaskFast_testBit (hw : 0 < width) (i : ℕ) :
    (laneMaskFast width n).testBit (width * i) = decide (i < n) := by
  rw [laneMaskFast_eq hw, laneMask, show width * i = width * i + 0 by simp,
    packNat_testBit (fun _ (_ : _ < n) => Nat.one_lt_two_pow hw.ne') _ _ hw]
  by_cases hi : i < n <;> simp [hi]

theorem packNat_offset_cast {offset : ℕ} {f : ℕ → ℤ} (hw : 0 < width)
    (hlo : ∀ i < n, -(offset : ℤ) ≤ f i) :
    (packNat width n (fun j => (f j + offset).toNat) : ℤ) =
      pack width n f + (offset * laneMaskFast width n : ℕ) := by
  rw [packNat_cast, laneMaskFast_eq hw, laneMask, ← packNat_mul, packNat_cast, ← pack_add]
  apply pack_congr
  intro j hj
  have he : 0 ≤ f j + offset := by have := hlo j hj; omega
  simp [Int.toNat_of_nonneg he]

/-- Decode signed lanes after first shifting their values by a common offset. -/
def getSignedLane (width n offset : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  (getLane width (x + (offset * laneMaskFast width n : ℕ)).toNat i : ℤ) - offset

theorem getSignedLane_pack (hw : 0 < width) {offset : ℕ} {f : ℕ → ℤ}
    (hlo : ∀ i < n, -(offset : ℤ) ≤ f i)
    (hhi : ∀ i < n, f i + offset < ((2 ^ width : ℕ) : ℤ)) {i : ℕ} (hi : i < n) :
    getSignedLane width n offset (pack width n f) i = f i := by
  have hnonneg (j : ℕ) (hj : j < n) : 0 ≤ f j + offset := by have := hlo j hj; omega
  have hcast (j : ℕ) (hj : j < n) : ((f j + offset).toNat : ℤ) = f j + offset :=
    Int.toNat_of_nonneg (hnonneg j hj)
  have hb (j : ℕ) (hj : j < n) : (f j + offset).toNat < 2 ^ width := by
    have hz := hhi j hj
    rw [← hcast j hj] at hz
    exact_mod_cast hz
  have h : (packNat width n (fun j => (f j + offset).toNat) : ℤ) =
      pack width n f + (offset * laneMaskFast width n : ℕ) := by
    rw [packNat_cast, laneMaskFast_eq hw, laneMask, ← packNat_mul, packNat_cast, ← pack_add]
    apply pack_congr
    intro j hj
    simpa using hcast j hj
  rw [getSignedLane, ← h, Int.toNat_natCast, getLane_packNat hb hi, hcast i hi, add_sub_cancel_right]

/-- A Boolean bit mask is the packing of the bits it selects. -/
theorem mask_eq_pack (hw : 0 < width) (m : ℕ) :
    m &&& laneMask width n = packNat width n (fun i => (m.testBit (width * i)).toNat) := by
  have hbase : 1 < 2 ^ width := Nat.one_lt_two_pow hw.ne'
  apply Nat.eq_of_testBit_eq
  intro k
  have hk : k = width * (k / width) + k % width := (Nat.div_add_mod k width).symm
  conv => lhs; rhs; rw [hk]
  conv => rhs; rhs; rw [hk]
  have hb (i : ℕ) : (m.testBit (width * i)).toNat < 2 ^ width := by
    cases m.testBit (width * i) <;> simp [hbase]
  rw [Nat.testBit_and, laneMask, packNat_testBit (fun _ _ => hbase) _ _ (Nat.mod_lt _ hw),
    packNat_testBit (fun i _ => hb i) _ _ (Nat.mod_lt _ hw)]
  by_cases hi : k / width < n
  · change (_ && (if k / width < n then (true.toNat).testBit (k % width) else false)) = _
    simp only [hi, ite_true, Nat.testBit_bool_toNat]
    by_cases hj : k % width = 0
    · simp [hj]
    · simp [hj]
  · simp [hi]

/-- Integer interpretation of a packed membership mask. -/
theorem mask_cast (hw : 0 < width) (m : ℕ) :
    ((m &&& laneMask width n : ℕ) : ℤ) =
      pack width n (fun i => if m.testBit (width * i) then 1 else 0) := by
  rw [mask_eq_pack hw, packNat_cast]
  apply pack_congr
  intro i _
  cases m.testBit (width * i) <;> rfl

theorem packNat_and {f g : ℕ → ℕ} (hw : 0 < width)
    (hf : ∀ i < n, f i < 2 ^ width) (hg : ∀ i < n, g i < 2 ^ width) :
    packNat width n f &&& packNat width n g = packNat width n (fun i => f i &&& g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk : k = width * (k / width) + k % width := (Nat.div_add_mod k width).symm
  conv => lhs; rhs; rw [hk]
  conv => rhs; rhs; rw [hk]
  have hr := Nat.mod_lt k hw
  rw [Nat.testBit_and, packNat_testBit hf _ _ hr, packNat_testBit hg _ _ hr,
    packNat_testBit (fun i hi => Nat.and_le_left.trans_lt (hf i hi)) _ _ hr]
  split <;> simp

/-- Use the selected bits as a mask of whole lanes. -/
def select (width n mask value : ℕ) : ℕ :=
  ((mask &&& laneMaskFast width n) * (2 ^ width - 1)) &&& value

theorem select_eq_packNat {f : ℕ → ℕ} (hw : 0 < width) (mask : ℕ)
    (hf : ∀ i < n, f i < 2 ^ width) :
    select width n mask (packNat width n f) =
      packNat width n (fun i => if mask.testBit (width * i) then f i else 0) := by
  rw [select, laneMaskFast_eq hw, mask_eq_pack hw, Nat.mul_comm, ← packNat_mul]
  have hbound (i : ℕ) (hi : i < n) :
      (2 ^ width - 1) * (mask.testBit (width * i)).toNat < 2 ^ width := by
    cases mask.testBit (width * i) <;> simp
  rw [packNat_and hw hbound hf]
  apply packNat_congr
  intro i hi
  cases mask.testBit (width * i) with
  | false => simp
  | true =>
    simp only [Bool.toNat_true, mul_one, ite_true]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)]

end FiveMinus.Certificate
