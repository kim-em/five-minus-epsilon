module

public import FiveMinus.FlatCounts

@[expose] public section

/-! Turn the checked row identities into a positive-reserve inequality. -/

noncomputable section
namespace FiveMinus.Certificate
open Finset
open scoped Classical

variable {K : SimpleGraph Rim}

local instance : Fintype (Setoid Rim) := allRimPartitions 14

private theorem realise_pattern (p : Setoid Rim) : ∃ c : Pattern, Setoid.ker c = p := by
  obtain ⟨c, hc⟩ := realise_kernel p (q := 16) (by decide)
  let e : Fin 16 ≃ (Fin 4 → Bool) :=
    (finCongr (show 16 = Fintype.card (Fin 4 → Bool) by simp)).trans
      (Fintype.equivFin _).symm
  refine ⟨e ∘ c, ?_⟩
  rw [← hc]
  exact Setoid.ext fun i j => e.injective.eq_iff

/-- Rows indexed by proper noncrossing patterns detect each equality-indicator coefficient. -/
theorem eq_of_pattern_reads {x y : RimIndex K → ℝ}
    (h : ∀ p : Pattern, (∃ i : RimIndex K, Setoid.ker p = i.val.val) →
      readRim K p x = readRim K p y) : x = y := by
  suffices hr : ∀ p : Setoid Rim, ∀ i : RimIndex K, i.val.val = p → x i = y i from
    funext (fun i => hr _ i rfl)
  intro p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    intro i hi
    obtain ⟨c, hc⟩ := realise_pattern p
    have he := h c ⟨i, hc.trans hi.symm⟩
    rw [← sub_eq_zero, ← map_sub, readRim, LinearMap.sum_apply] at he
    rw [sum_eq_single i] at he
    · have ha : i.agrees c := by
        change i.val.val ≤ Setoid.ker c
        rw [hi, hc]
      simpa [ha, sub_eq_zero] using he
    · intro j _ hji
      by_cases hj : j.agrees c
      · have hle : j.val.val ≤ p := by
          change j.val.val ≤ Setoid.ker c at hj
          rwa [hc] at hj
        have hne : j.val.val ≠ p := fun e => hji (Subtype.ext (Subtype.ext (e.trans hi.symm)))
        simp [hj, ih _ (lt_of_le_of_ne hle hne) j rfl]
      · simp [hj]
    · simp

/-- Read one term of the residual in the certificate's integer units. -/
def signedIndicator (p : Pattern) (r : RimIndex K × ℤ) : ℤ :=
  if r.1.agrees p then r.2 else 0

def testColumn (K : SimpleGraph Rim) (t : Test) : RimIndex K → ℝ :=
  (t.weight : ℝ) • t.insertion.fill.projectedVector K

def signedColumn (r : RimIndex K × ℤ) : RimIndex K → ℝ :=
  (r.2 : ℝ) • Pi.single r.1 1

theorem read_discreteBasis (p : Pattern) :
    readRim K p (Pi.single (discrete K) 1) = 1 := by
  rw [readRim_single]
  exact ite_eq_left (fun _ _ h => congrArg p h)

theorem read_test_sum (ts : List Test) (hs : ∀ t ∈ ts, t.valid = true) (p : Pattern)
    (hp : Respects K (Setoid.ker p)) :
    readRim K p (ts.map (testColumn K)).sum = ((ts.map fun t => t.eval p).sum : ℝ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, testColumn, map_smul, smul_eq_mul]
    rw [t.read_projectedVector (hs _ (.head _)) hp]
    exact congrArg ((t.eval p : ℝ) + ·) (ih (fun a ha => hs a (.tail _ ha)))

private theorem read_signed_sum (rs : List (RimIndex K × ℤ)) (p : Pattern) :
    readRim K p (rs.map signedColumn).sum = ((rs.map (signedIndicator p)).sum : ℝ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, Int.cast_add, ih]
    simp only [signedColumn, map_smul, smul_eq_mul, readRim_single, signedIndicator]
    split <;> simp

/-- The row equalities in integer units imply the exact formal column identity. -/
theorem column_identity (x : RimIndex K → ℝ) {ts : List Test} (hs : ∀ t ∈ ts, t.valid = true)
    (rs : List (RimIndex K × ℤ)) (scale base : ℤ)
    (hrows : ∀ p : Pattern, (∃ i : RimIndex K, Setoid.ker p = i.val.val) →
      (scale : ℝ) * readRim K p x =
        (((ts.map fun t => t.eval p).sum + base + (rs.map (signedIndicator p)).sum : ℤ) : ℝ)) :
    (scale : ℝ) • x =
      (ts.map (testColumn K)).sum + (base : ℝ) • Pi.single (discrete K) 1 + (rs.map signedColumn).sum := by
  apply eq_of_pattern_reads
  intro p hp
  have hk : Respects K (Setoid.ker p) := by
    obtain ⟨i, hi⟩ := hp
    exact hi.symm ▸ i.property
  simp only [map_add, map_smul, smul_eq_mul, read_discreteBasis, mul_one, read_test_sum ts hs p hk,
    read_signed_sum]
  simpa only [Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_def] using hrows p hp

private theorem signed_le (f : StrongDual ℝ (RimIndex K → ℝ)) (r : RimIndex K × ℤ)
    (hn : 0 ≤ f (Pi.single r.1 1)) (hu : f (Pi.single r.1 1) ≤ f (Pi.single (discrete K) 1)) :
    -((max 0 (-r.2) : ℤ) : ℝ) * f (Pi.single (discrete K) 1) ≤ f (signedColumn r) := by
  simp only [signedColumn, map_smul, smul_eq_mul]
  rcases le_total 0 r.2 with hr | hr
  · rw [max_eq_left (neg_nonpos.mpr hr), Int.cast_zero, neg_zero, zero_mul]
    exact mul_nonneg (by exact_mod_cast hr) hn
  · rw [max_eq_right (neg_nonneg.mpr hr), Int.cast_neg, neg_neg]
    exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast hr)

private theorem signed_sum_le (f : StrongDual ℝ (RimIndex K → ℝ))
    (rs : List (RimIndex K × ℤ)) (hn : ∀ i, 0 ≤ f (Pi.single i 1))
    (hu : ∀ i, f (Pi.single i 1) ≤ f (Pi.single (discrete K) 1)) :
    -(((rs.map fun r => max 0 (-r.2)).sum : ℤ) : ℝ) * f (Pi.single (discrete K) 1) ≤
      f (rs.map signedColumn).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simpa only [List.map_cons, List.sum_cons, Int.cast_add, neg_add_rev, add_mul, add_comm, map_add] using
      add_le_add (signed_le f r (hn _) (hu _)) ih

/-- A functional that is positive on the deletion and nonnegative on legal tests is strictly
positive on the double-wheel column. -/
theorem positive_of_column_identity (f : StrongDual ℝ (RimIndex K → ℝ)) {x : RimIndex K → ℝ}
    {ts : List Test} {rs : List (RimIndex K × ℤ)} {scale base : ℤ}
    (he : (scale : ℝ) • x =
      (ts.map (testColumn K)).sum + (base : ℝ) • Pi.single (discrete K) 1 + (rs.map signedColumn).sum)
    (hscale : 0 < scale) (hbase : 0 < base - (rs.map fun r => max 0 (-r.2)).sum)
    (hunit : 0 < f (Pi.single (discrete K) 1)) (ht : ∀ t ∈ ts, 0 ≤ f (testColumn K t))
    (hn : ∀ i, 0 ≤ f (Pi.single i 1)) (hu : ∀ i, f (Pi.single i 1) ≤ f (Pi.single (discrete K) 1)) :
    0 < f x := by
  have hs : 0 ≤ f (ts.map (testColumn K)).sum := by
    clear he
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using
        add_nonneg (ht t (.head _)) (ih (fun a ha => ht a (.tail _ ha)))
  have hb := signed_sum_le f rs hn hu
  have hx := congrArg f he
  simp only [map_add, map_smul, smul_eq_mul] at hx
  have hpos : (0 : ℝ) < ((base : ℝ) - ((rs.map fun r => max 0 (-r.2)).sum : ℤ)) *
      f (Pi.single (discrete K) 1) :=
    mul_pos (by exact_mod_cast hbase) hunit
  apply pos_of_mul_pos_right ?_ (by exact_mod_cast hscale.le : (scale : ℝ) ≥ 0)
  linarith [mul_comm (f x) (scale : ℝ)]

end FiveMinus.Certificate
