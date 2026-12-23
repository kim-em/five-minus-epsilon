module

public import FiveMinus.CertificateExpansion
public import FiveMinus.CertificateData
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Packed arithmetic for the component factors of the double-wheel expansion. -/

namespace FiveMinus.Certificate

/-- Count distinct names in the contacts of a component. -/
def contactNames (p : Pattern) (mask : ℕ) : ℕ := distinctNames p (decodeSpokes mask)

theorem distinctNames_le_length (p : Pattern) (vs : List Rim) : distinctNames p vs ≤ vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [distinctNames, List.length_cons]
    split <;> omega

theorem contactNames_le (p : Pattern) (mask : ℕ) : contactNames p mask ≤ 14 := by
  calc
    contactNames p mask ≤ (decodeSpokes mask).length := distinctNames_le_length _ _
    _ ≤ (List.finRange 14).length := List.length_filter_le _ _
    _ = 14 := List.length_finRange

def Batch.nameCounts (b : Batch) (width mask : ℕ) : ℕ :=
  (b.namesValue width (b.units width) (decodeSpokes mask)).toNat

theorem Batch.nameCounts_eq (b : Batch) (mask : ℕ) {width : ℕ} (hw : 0 < width) :
    b.nameCounts width mask = packNat width b.length (fun i => contactNames (b.pattern width i) mask) := by
  unfold nameCounts
  rw [b.namesValue_eq _ _ hw]
  have h : pack width b.length (fun i => if (b.units width).testBit (width * i) then
        (distinctNames (b.pattern width i) (decodeSpokes mask) : ℤ) else 0) =
      pack width b.length (fun i => (contactNames (b.pattern width i) mask : ℤ)) := by
    apply pack_congr
    intro i hi
    simp [b.units_testBit hw hi, contactNames]
  rw [h, ← packNat_cast, Int.toNat_natCast]

/-- Multiply by the four-bit name counts, independently in each lane. -/
def Batch.scaleNames (b : Batch) (width counts a : ℕ) : ℕ :=
  select width b.length counts a +
    2 * select width b.length (counts >>> 1) a +
    4 * select width b.length (counts >>> 2) a +
    8 * select width b.length (counts >>> 3) a

private theorem small_of_bits (x : ℕ) (hx : x < 16) :
    (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 2 else 0) +
      (if x.testBit 2 then 4 else 0) + (if x.testBit 3 then 8 else 0) = x := by
  interval_cases x <;> decide

theorem Batch.scaleNames_eq (b : Batch) (m : ℕ) (f : ℕ → ℕ) {width : ℕ} (hw : 4 ≤ width)
    (hf : ∀ i < b.length, f i < 2 ^ width) :
    b.scaleNames width (b.nameCounts width m) (packNat width b.length f) =
      packNat width b.length (fun i => contactNames (b.pattern width i) m * f i) := by
  have hw' : 0 < width := by omega
  have hn (i : ℕ) (_ : i < b.length) : contactNames (b.pattern width i) m < 2 ^ width :=
    (contactNames_le _ _).trans_lt ((show (14 : ℕ) < 2 ^ 4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hw))
  have hbit (i j : ℕ) (hi : i < b.length) (hj : j < 4) :
      ((b.nameCounts width m) >>> j).testBit (width * i) =
        (contactNames (b.pattern width i) m).testBit j := by
    rw [b.nameCounts_eq _ hw', Nat.testBit_shiftRight, Nat.add_comm, packNat_testBit hn _ _ (hj.trans_le hw),
      ite_eq_left hi]
  simp only [scaleNames, select_eq_packNat hw' _ hf, ← packNat_mul, ← packNat_add]
  apply packNat_congr
  intro i hi
  have hzero : (b.nameCounts width m).testBit (width * i) =
      (contactNames (b.pattern width i) m).testBit 0 := by simpa using hbit i 0 hi (by decide)
  rw [hzero, hbit i 1 hi (by decide), hbit i 2 hi (by decide), hbit i 3 hi (by decide)]
  let c := contactNames (b.pattern width i) m
  have hc := small_of_bits c ((contactNames_le _ _).trans_lt (by decide))
  change (_ = c * f i)
  conv => rhs; rw [← hc]
  generalize h₀ : c.testBit 0 = b₀
  generalize h₁ : c.testBit 1 = b₁
  generalize h₂ : c.testBit 2 = b₂
  generalize h₃ : c.testBit 3 = b₃
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp <;> ring

/-- Positive and negative parts computed without subtracting two packed lanes. -/
def splitProduct (p : Pattern) : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | m :: ms =>
    let (a, b) := splitProduct p ms
    let count := contactNames p m
    (5 * a + count * b, 5 * b + count * a)

theorem splitProduct_bound (p : Pattern) (ms : List ℕ) :
    (splitProduct p ms).1 ≤ 19 ^ ms.length ∧ (splitProduct p ms).2 ≤ 19 ^ ms.length := by
  induction ms with
  | nil => simp [splitProduct]
  | cons m ms ih =>
    simp only [splitProduct, List.length_cons, pow_succ]
    have h := contactNames_le p m
    constructor
    · calc
        5 * (splitProduct p ms).1 + contactNames p m * (splitProduct p ms).2 ≤
            5 * 19 ^ ms.length + 14 * 19 ^ ms.length :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 ih.1) (Nat.mul_le_mul h ih.2)
        _ = _ := by ring
    · calc
        5 * (splitProduct p ms).2 + contactNames p m * (splitProduct p ms).1 ≤
            5 * 19 ^ ms.length + 14 * 19 ^ ms.length :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 ih.2) (Nat.mul_le_mul h ih.1)
        _ = _ := by ring

theorem splitProduct_exact (p : Pattern) (ms : List ℕ) :
    ((splitProduct p ms).1 : ℤ) - (splitProduct p ms).2 = (ms.map (componentFactor p)).prod := by
  induction ms with
  | nil => simp [splitProduct]
  | cons m ms ih =>
    simp only [splitProduct, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, List.map_cons, List.prod_cons]
    rw [← ih]
    change _ = (5 - (contactNames p m : ℤ)) * _
    ring

/-- Positive and negative products in packed form. -/
def Batch.product (b : Batch) (width : ℕ) : List ℕ → ℕ × ℕ
  | [] => (b.units width, 0)
  | m :: ms =>
    let (a, c) := b.product width ms
    let counts := b.nameCounts width m
    (5 * a + b.scaleNames width counts c, 5 * c + b.scaleNames width counts a)

theorem Batch.product_eq (b : Batch) (ms : List ℕ) {width : ℕ} (hw : 4 ≤ width)
    (hb : 19 ^ ms.length < 2 ^ width) :
    b.product width ms =
      (packNat width b.length (fun i => (splitProduct (b.pattern width i) ms).1),
      packNat width b.length (fun i => (splitProduct (b.pattern width i) ms).2)) := by
  induction ms with
  | nil => simp [product, units, laneMaskFast_eq (show 0 < width by omega), laneMask, splitProduct,
      show packNat width b.length (fun _ => 0) = 0 by
        have h := packNat_cast (width := width) (n := b.length) (fun _ => 0)
        simpa using h]
  | cons m ms ih =>
    have hb' : 19 ^ ms.length < 2 ^ width := (Nat.pow_le_pow_right (by decide) (by simp)).trans_lt hb
    have h₀ (i : ℕ) (_ : i < b.length) : (splitProduct (b.pattern width i) ms).1 < 2 ^ width :=
      (splitProduct_bound _ _).1.trans_lt hb'
    have h₁ (i : ℕ) (_ : i < b.length) : (splitProduct (b.pattern width i) ms).2 < 2 ^ width :=
      (splitProduct_bound _ _).2.trans_lt hb'
    simp only [product, ih hb', b.scaleNames_eq m _ hw h₀, b.scaleNames_eq m _ hw h₁, ← packNat_mul,
      ← packNat_add, splitProduct]

/-- Evaluate one expansion monomial in each lane. -/
def Batch.contactValue (b : Batch) (width code : ℕ) : ℤ :=
  let (a, c) := b.product width (contactList code)
  (a : ℤ) - (c : ℤ)

theorem Batch.contactValue_eq (b : Batch) (code : ℕ) {width : ℕ} (hw : 43 ≤ width) :
    b.contactValue width code = pack width b.length (fun i => contactEval (b.pattern width i) code) := by
  have hb : 19 ^ (contactList code).length < 2 ^ width :=
    (Nat.pow_le_pow_right (by decide) (contactList_length _)).trans_lt
      ((show (19 : ℕ) ^ 10 < 2 ^ 43 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw))
  unfold contactValue
  rw [b.product_eq _ (by omega) hb]
  simp only [packNat_cast, ← pack_sub, splitProduct_exact, contactEval]

theorem Batch.patchValue_eq (b : Batch) (rows : List Row) {width : ℕ} (hw : 43 ≤ width) :
    evalRows (b.contactValue width) rows =
      pack width b.length (fun i => evalRows (contactEval (b.pattern width i)) rows) := by
  induction rows with
  | nil => simp [evalRows]
  | cons r rows ih =>
    change r.2 * b.contactValue width r.1 + evalRows (b.contactValue width) rows = _
    rw [b.contactValue_eq _ hw, ih, ← pack_mul, ← pack_add]
    rfl

/-- Use a cached vector of name counts for each contact set. -/
def Batch.cachedProduct (b : Batch) (width : ℕ) (counts : ℕ → ℕ) : List ℕ → ℕ × ℕ
  | [] => (b.units width, 0)
  | m :: ms =>
    let (a, c) := b.cachedProduct width counts ms
    let n := counts m
    if m == 0 then (5 * a, 5 * c) else
      (5 * a + b.scaleNames width n c, 5 * c + b.scaleNames width n a)

theorem Batch.cachedProduct_eq (b : Batch) (width : ℕ) (counts : ℕ → ℕ)
    (h : ∀ m, counts m = b.nameCounts width m) (ms : List ℕ) :
    b.cachedProduct width counts ms = b.product width ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : m = 0
    · subst m
      have hn : b.nameCounts width 0 = 0 := rfl
      simp [cachedProduct, product, ih, hn, scaleNames, select]
    · simp [cachedProduct, product, ih, h, hm]

def Batch.cachedContactValue (b : Batch) (width : ℕ) (counts : ℕ → ℕ) (code : ℕ) : ℤ :=
  let (a, c) := b.cachedProduct width counts (contactList code)
  (a : ℤ) - (c : ℤ)

theorem Batch.cachedContactValue_eq (b : Batch) (width : ℕ) (counts : ℕ → ℕ)
    (h : ∀ m, counts m = b.nameCounts width m) :
    b.cachedContactValue width counts = b.contactValue width := by
  funext code
  rw [cachedContactValue, contactValue, b.cachedProduct_eq _ _ h]

end FiveMinus.Certificate
