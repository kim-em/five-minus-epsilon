module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! Picking sparse levels and balanced regions in the separator shortcut. -/

namespace FiveMinus.Miller
open Finset
open scoped BigOperators

/-- One residue class of the levels contains at most its average share of the
boundary length. Its consecutive levels are one stride apart. -/
theorem exists_light_residue {height stride count : ℕ} (hstride : 0 < stride)
    (length : ℕ → ℕ) (hcount : (∑ i ∈ range height, length i) ≤ count) :
    ∃ r < stride, (∑ i ∈ (range height).filter (fun i => i % stride = r), length i) ≤ count / stride := by
  let cost (r : ℕ) := ∑ i ∈ (range height).filter (fun i => i % stride = r), length i
  obtain ⟨r, hr, hmin⟩ := (range stride).exists_min_image cost
    (nonempty_range_iff.mpr hstride.ne')
  have hsum : (∑ r ∈ range stride, cost r) = ∑ i ∈ range height, length i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hstride)) _
  have hminSum : stride * cost r ≤ ∑ j ∈ range stride, cost j := by
    simpa using sum_le_sum (fun j hj => hmin j hj)
  exact ⟨r, mem_range.mp hr, (Nat.le_div_iff_mul_le hstride).mpr (by
    rw [Nat.mul_comm]
    exact hminSum.trans (hsum.le.trans hcount))⟩

/-- A stride one greater than the square root of half the order bounds the
cost of the levels and the two crossing path segments. -/
theorem light_residue_length (count : ℕ) :
    let stride := Nat.sqrt (count / 2) + 1
    count / stride + 2 * stride + 1 ≤ 4 * stride := by
  let stride := Nat.sqrt (count / 2) + 1
  have hstride : 0 < stride := by dsimp [stride]; omega
  have hsquare : count / 2 < stride * stride := Nat.lt_succ_sqrt _
  have hdiv : count / stride < 2 * stride := by
    apply (Nat.div_lt_iff_lt_mul hstride).mpr
    rw [Nat.mul_assoc]
    omega
  change count / stride + 2 * stride + 1 ≤ 4 * stride
  omega

/-- A region is balanced when both its weight and its complement are within
the rounding allowed by a two-thirds split. -/
def Balanced (total weight : ℕ) : Prop :=
  total ≤ 3 * weight + 1 ∧ 3 * weight ≤ 2 * total + 1

/-- Between two unbalanced nested level cuts, either half of the intervening
ring or the union of the inner region with one half is balanced. -/
theorem heavy_ring_balance {total inner outer first second : ℕ}
    (hsum : inner + outer + first + second = total)
    (hi : 3 * inner + 1 < total) (ho : 3 * outer + 1 < total)
    (hf : 3 * first ≤ 2 * total + 1) (hs : 3 * second ≤ 2 * total + 1) :
    Balanced total first ∨ Balanced total second ∨ Balanced total (inner + first) := by
  by_cases hfirst : total ≤ 3 * first + 1
  · exact .inl ⟨hfirst, hf⟩
  by_cases hsecond : total ≤ 3 * second + 1
  · exact .inr (.inl ⟨hsecond, hs⟩)
  exact .inr (.inr ⟨by omega, by omega⟩)

private theorem residue_between {x y r stride : ℕ} (hr : r < stride) (hxy : x + stride < y) :
    ∃ i, x < i ∧ i < y ∧ i % stride = r := by
  let t := x % stride
  have ht : t < stride := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
  rcases lt_trichotomy t r with h | h | h
  · refine ⟨x + (r - t), by omega, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - t < stride by omega)]
    change (t + (r - t)) % stride = r
    rw [show t + (r - t) = r by omega, Nat.mod_eq_of_lt hr]
  · exact ⟨x + stride, by omega, hxy, (Nat.add_mod_right _ _).trans h⟩
  · refine ⟨x + (stride + r - t), by omega, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show stride + r - t < stride by omega)]
    change (t + (stride + r - t)) % stride = r
    rw [show t + (stride + r - t) = r + stride by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]

/-- Along a sparse ladder there is either a balanced level or a consecutive
pair enclosing a band with unbalanced inner and outer regions. -/
theorem exists_balanced_level_or_band {height stride r total : ℕ} (hr : r < stride)
    (hT : 1 < total) (weight : ℕ → ℕ) (hzero : weight 0 = 0) (hfull : weight height = total) :
    let ladder := insert 0 (insert height ((range height).filter (fun i => i % stride = r)))
    (∃ i ∈ ladder, Balanced total (weight i)) ∨
      ∃ a ∈ ladder, ∃ b ∈ ladder, a < b ∧ b ≤ a + stride ∧
        3 * weight a + 1 < total ∧ 2 * total + 1 < 3 * weight b := by
  let ladder := insert 0 (insert height ((range height).filter (fun i => i % stride = r)))
  by_cases hbal : ∃ i ∈ ladder, Balanced total (weight i)
  · exact .inl hbal
  have hlast : height ∈ ladder.filter (fun i => total ≤ 3 * weight i + 1) := by
    simp [ladder, hfull]
    omega
  obtain ⟨b, hb, hbMin⟩ := (ladder.filter (fun i => total ≤ 3 * weight i + 1)).exists_min_image
    id ⟨height, hlast⟩
  have hbPos : 0 < b := by
    have h := (mem_filter.mp hb).2
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', hzero] at h
    omega
  have hfirst : 0 ∈ ladder.filter (· < b) := by simp [ladder, hbPos]
  obtain ⟨a, ha, haMax⟩ := (ladder.filter (· < b)).exists_max_image id ⟨0, hfirst⟩
  have hab := (mem_filter.mp ha).2
  have hbl := (mem_filter.mp hb).1
  have hal := (mem_filter.mp ha).1
  have hbheight := hbMin _ hlast
  have hgap : b ≤ a + stride := by
    by_contra! hn
    obtain ⟨i, hi₁, hi₂, hm⟩ := residue_between hr hn
    have hil : i ∈ ladder := mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (hi₂.trans_le hbheight), hm⟩))
    exact (not_lt_of_ge (haMax i (mem_filter.mpr ⟨hil, hi₂⟩))) hi₁
  refine .inr ⟨a, hal, b, hbl, hab, hgap, ?_, ?_⟩
  · by_contra! hn
    exact (not_lt_of_ge (hbMin a (mem_filter.mpr ⟨hal, hn⟩))) hab
  · exact Nat.lt_of_not_ge (fun h => hbal ⟨b, hbl, (mem_filter.mp hb).2, h⟩)

end FiveMinus.Miller
