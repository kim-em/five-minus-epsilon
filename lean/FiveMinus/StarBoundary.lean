module

public import FiveMinus.StarIdentities
public import FiveMinus.Observations
public import FiveMinus.Cone

@[expose] public section

/-! The value operations for named tests follow by continuing the finite-palette identities
in the full rim partition basis, then restricting to the noncrossing coordinates. -/

noncomputable section
namespace FiveMinus

open Finset Polynomial
open scoped Classical

variable {k : ℕ} {V Q : Type*}

/-- Finiteness of all partitions of the rim, including crossing partitions. -/
@[instance_reducible] noncomputable def allRimPartitions (k : ℕ) : Fintype (Setoid (Fin k)) :=
  Fintype.ofInjective (fun p : Setoid (Fin k) => fun i j => decide (p.r i j)) (by
    intro p q h
    apply Setoid.ext
    intro i j
    exact decide_eq_decide.mp (congrFun (congrFun h i) j))

local instance : Fintype (Setoid (Fin k)) := allRimPartitions k

/-- The untruncated coefficient of a boundary partition in the equality expansion. -/
def Filling.partitionCoeff (t : Filling (Fin k) V) (p : Setoid (Fin k)) : Polynomial ℝ :=
  ∑ S ∈ t.neqs.powerset, if t.part S = p then C ((-1 : ℝ) ^ S.card) * X ^ t.power S else 0

/-- Reading polynomial coefficients on a fixed boundary assignment. -/
def readPartitionPolynomial (P : Setoid (Fin k) → Polynomial ℝ) (c : Fin k → Q) (x : ℝ) : ℝ :=
  ∑ p, if p ≤ Setoid.ker c then (P p).eval x else 0

@[simp] private theorem observe_add (P R : Setoid (Fin k) → Polynomial ℝ) (c : Fin k → Q) (x : ℝ) :
    readPartitionPolynomial (fun p => P p + R p) c x = readPartitionPolynomial P c x + readPartitionPolynomial R c x := by
  unfold readPartitionPolynomial
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by by_cases h : p ≤ Setoid.ker c <;> simp [h]

@[simp] private theorem observe_mul_X (P : Setoid (Fin k) → Polynomial ℝ) (c : Fin k → Q) (x : ℝ) :
    readPartitionPolynomial (fun p => X * P p) c x = x * readPartitionPolynomial P c x := by
  unfold readPartitionPolynomial
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by by_cases h : p ≤ Setoid.ker c <;> simp [h]

theorem Filling.partitionCoeff_count [Finite V] [Finite Q] (t : Filling (Fin k) V) (c : Fin k → Q) :
    readPartitionPolynomial t.partitionCoeff c (Nat.card Q) = (t.count c : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (t.inclusion c)
  push_cast at h
  rw [h]
  unfold readPartitionPolynomial
  have hs (p : Setoid (Fin k)) :
      (if p ≤ Setoid.ker c then (t.partitionCoeff p).eval (Nat.card Q : ℝ) else 0) =
        ∑ S ∈ t.neqs.powerset,
          if t.part S = p ∧ p ≤ Setoid.ker c then (-1 : ℝ) ^ S.card * (Nat.card Q : ℝ) ^ t.power S else 0 := by
    by_cases hp : p ≤ Setoid.ker c
    · simp only [hp, ite_true, and_true, Filling.partitionCoeff, eval_finsetSum]
      apply sum_congr rfl
      intro S _
      by_cases hS : t.part S = p <;> simp [hS]
    · simp [hp]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (t.part S)]
  · change (if _ ∧ Compatible (t.links S) c then _ else _) = _
    by_cases hc : Compatible (t.links S) c <;> simp [hc]
  · intro p _ hne
    simp [Ne.symm hne]
  · simp

theorem partitionCoeff_ext_at_five (H : SimpleGraph (Fin k)) (P R : Setoid (Fin k) → Polynomial ℝ)
    (h : ∀ (q : ℕ), 0 < q → ∀ c : Fin k → Fin q, Respects H (Setoid.ker c) →
      readPartitionPolynomial P c q = readPartitionPolynomial R c q) (i : RimIndex H) :
    (P i.val.val).eval 5 = (R i.val.val).eval 5 := by
  have e := zero_coefficients H (fun p => P p - R p) (by
    intro q hq c hc
    have he := h q hq c hc
    unfold readPartitionPolynomial at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    calc
      _ = ∑ p, ((if p ≤ Setoid.ker c then (P p).eval (q : ℝ) else 0) -
          if p ≤ Setoid.ker c then (R p).eval (q : ℝ) else 0) :=
        sum_congr rfl fun p _ => by by_cases hp : p ≤ Setoid.ker c <;> simp [hp]
      _ = 0 := he) i.val.val i.property
  rw [sub_eq_zero.mp e]

/-- The boundary vector at five, retaining only noncrossing rim coordinates. -/
def Filling.projectedVector (t : Filling (Fin k) V) (H : SimpleGraph (Fin k)) : RimIndex H → ℝ :=
  fun i => (t.partitionCoeff i.val.val).eval 5

/-- On a noncrossing filling the full expansion restricts to the existing word vector. -/
theorem Filling.projectedVector_eq_word [Finite V] (t : Filling (Fin k) V) (H : SimpleGraph (Fin k))
    (hnc : t.NoCrossing) {l : ℕ} (hfit : t.Fits l) :
    t.projectedVector H = (t.word H hnc hfit).vector := by
  ext i
  unfold Filling.projectedVector Filling.partitionCoeff Word.vector Word.column
  rw [Polynomial.eval_finsetSum, Int.cast_sum]
  have hre : ∀ S ∈ t.neqs.powerset, t.part S = i.val.val → S ∈ t.active H := by
    intro S hS hi
    exact mem_filter.mpr ⟨hS, hi.symm ▸ i.property⟩
  rw [← Finset.sum_subset (s₁ := t.active H) (filter_subset _ _) (fun S hS hSn => by
    have hne : t.part S ≠ i.val.val := fun h => hSn (hre S hS h)
    simp [hne])]
  rw [sum_subtype (t.active H) (p := fun s => s ∈ t.active H) (fun _ => Iff.rfl),
    ← Equiv.sum_comp (t.number H)]
  apply sum_congr rfl
  intro j _
  have he : (t.word H hnc hfit).index j = i ↔ t.part (t.number H j).val = i.val.val := by
    change t.label hnc (t.number H j) = i ↔ _
    exact Subtype.ext_iff.trans Subtype.ext_iff
  rw [← he]
  by_cases hj : (t.word H hnc hfit).index j = i
  · simp only [hj, ite_true, eval_mul, eval_C, eval_pow, eval_X, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat]
    exact congrArg (fun x : ℝ => x * 5 ^ t.power (t.number H j)) (t.sign_eq H hnc hfit j).symm
  · simp [hj]

/-- Fixed-rim counts on positive integer palettes determine the projected boundary vector. -/
theorem Filling.projectedVector_eq_of_counts {U : Type*} [Finite V] [Finite U]
    (t : Filling (Fin k) V) (u : Filling (Fin k) U) (H : SimpleGraph (Fin k))
    (h : ∀ q : ℕ, 0 < q → ∀ c : Fin k → Fin q, Respects H (Setoid.ker c) → t.count c = u.count c) :
    t.projectedVector H = u.projectedVector H := by
  ext i
  apply partitionCoeff_ext_at_five H _ _ ?_ i
  intro q hq c hc
  rw [← show (Nat.card (Fin q) : ℝ) = q by rw [Nat.card_fin], Filling.partitionCoeff_count,
    Filling.partitionCoeff_count, h q hq c hc]

/-- A polynomial scalar factor in the extension counts persists in the vector at five. -/
theorem Filling.projectedVector_scale_eq_of_counts {U : Type*} [Finite V] [Finite U]
    (t : Filling (Fin k) V) (u : Filling (Fin k) U) (H : SimpleGraph (Fin k))
    (P R : Polynomial ℝ)
    (h : ∀ q : ℕ, 0 < q → ∀ c : Fin k → Fin q, Respects H (Setoid.ker c) →
      P.eval (q : ℝ) * (t.count c : ℝ) = R.eval (q : ℝ) * (u.count c : ℝ)) :
    P.eval 5 • t.projectedVector H = R.eval 5 • u.projectedVector H := by
  have read_mul {T : Type} (A : Polynomial ℝ) (B : Setoid (Fin k) → Polynomial ℝ)
      (c : Fin k → T) (x : ℝ) :
      readPartitionPolynomial (fun j => A * B j) c x = A.eval x * readPartitionPolynomial B c x := by
    unfold readPartitionPolynomial
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by by_cases hj : j ≤ Setoid.ker c <;> simp [hj]
  ext i
  have hv := partitionCoeff_ext_at_five H (fun j => P * t.partitionCoeff j)
    (fun j => R * u.partitionCoeff j) (by
      intro q hq c hc
      rw [read_mul P t.partitionCoeff c, read_mul R u.partitionCoeff c,
        ← show (Nat.card (Fin q) : ℝ) = q by rw [Nat.card_fin],
        Filling.partitionCoeff_count, Filling.partitionCoeff_count, Nat.card_fin]
      exact h q hq c hc) i
  simpa only [Pi.smul_apply, smul_eq_mul, Filling.projectedVector, eval_mul] using hv

namespace NamedTest

variable [Fintype V] [DecidableEq V]

abbrev boundaryVector (t : NamedTest V) (b : Fin k → V) (H : SimpleGraph (Fin k)) : RimIndex H → ℝ :=
  (t.filling b).projectedVector H

private theorem observed_count {q : ℕ} [NeZero q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Fin q) :
    readPartitionPolynomial (t.filling b).partitionCoeff c q = (Nat.card (t.Solution b c) : ℝ) := by
  simpa only [Nat.card_fin, t.filling_count] using Filling.partitionCoeff_count (t.filling b) c

omit [Fintype V] [DecidableEq V] in
private theorem satisfies_fin_iff {q : ℕ} (t : NamedTest V) (f : V → Fin q) :
    t.Satisfies (Fin.val ∘ f) ↔ t.Satisfies f := by
  unfold Satisfies
  simp only [Function.comp_apply, ne_eq, Fin.val_inj]

theorem vector_congr (b : Fin k → V) (H : SimpleGraph (Fin k)) {t u : NamedTest V}
    (hl : t.live = u.live) (h : ∀ f : V → ℕ, t.Satisfies f ↔ u.Satisfies f) :
    t.boundaryVector b H = u.boundaryVector b H := by
  ext i
  apply partitionCoeff_ext_at_five H _ _ ?_ i
  intro q hq c _
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [observed_count, observed_count, solution_congr b c hl]
  intro f
  simpa only [satisfies_fin_iff] using h (Fin.val ∘ f)

private theorem vector_split (b : Fin k → V) (H : SimpleGraph (Fin k)) (t : NamedTest V)
    {p q : V} (hp : p ∈ t.live) (hq : q ∈ t.live) :
    t.boundaryVector b H = (t.event p {q} ∅).boundaryVector b H +
      (t.event p ∅ {q}).boundaryVector b H := by
  ext i
  let R := fun j => ((t.event p {q} ∅).filling b).partitionCoeff j +
    ((t.event p ∅ {q}).filling b).partitionCoeff j
  have h := partitionCoeff_ext_at_five H (t.filling b).partitionCoeff R (by
    intro n hn c _
    let _ : NeZero n := ⟨hn.ne'⟩
    simp only [R, observe_add, observed_count]
    exact_mod_cast solution_split b c t hp hq) i
  simpa only [R, Filling.projectedVector, eval_add, Pi.add_apply] using h

private theorem vector_empty_star (b : Fin k → V) (H : SimpleGraph (Fin k))
    (t : NamedTest V) {v : V} (hv : v ∉ t.support b) :
    (t.star v ∅).boundaryVector b H = (5 : ℝ) • t.boundaryVector b H := by
  ext i
  let R := fun j => X * (t.filling b).partitionCoeff j
  have h := partitionCoeff_ext_at_five H ((t.star v ∅).filling b).partitionCoeff R (by
    intro n hn c _
    let _ : NeZero n := ⟨hn.ne'⟩
    simp only [R, observe_mul_X, observed_count]
    exact_mod_cast (by simpa only [Nat.card_fin] using solution_empty_star b c t hv)) i
  simpa only [R, Filling.projectedVector, eval_mul, eval_X, Pi.smul_apply, smul_eq_mul] using h

private theorem vector_star_insert (b : Fin k → V) (H : SimpleGraph (Fin k))
    (t : NamedTest V) {v p : V} {B : Finset V}
    (hv : v ∉ t.support b) (hp : p ∈ t.live) (hB : B ⊆ t.live) :
    (t.star v B).boundaryVector b H = (t.star v (insert p B)).boundaryVector b H +
      (t.event p ∅ B).boundaryVector b H := by
  ext i
  let R := fun j => ((t.star v (insert p B)).filling b).partitionCoeff j +
    ((t.event p ∅ B).filling b).partitionCoeff j
  have h := partitionCoeff_ext_at_five H ((t.star v B).filling b).partitionCoeff R (by
    intro n hn c _
    let _ : NeZero n := ⟨hn.ne'⟩
    simp only [R, observe_add, observed_count]
    exact_mod_cast solution_star_insert b c t hv hp hB) i
  simpa only [R, Filling.projectedVector, eval_add, Pi.add_apply] using h

theorem vector_identify (b : Fin k → V) (H : SimpleGraph (Fin k)) (t : NamedTest V)
    {a p : V} (ha : a ∈ t.live) (hp : p ∈ t.live) (hap : a ≠ p) (hrim : a ∉ univ.image b) :
    (t.event p {a} ∅).boundaryVector b H = (t.identify a p).boundaryVector b H := by
  ext i
  apply partitionCoeff_ext_at_five H _ _ ?_ i
  intro n hn c _
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [observed_count, observed_count, solution_identify b c _ ha hp hap hrim]

end NamedTest

/-- A boundary functional nonnegative on admissible test vectors supplies the local star
operations. No planarity hypotheses are needed for the value identities; admissibility is used
for nonnegativity. -/
def StarEvaluation.ofBoundary [Fintype V] [DecidableEq V] (b : Fin k → V)
    (H : SimpleGraph (Fin k)) (L : StrongDual ℝ (RimIndex H → ℝ))
    (admissible : NamedTest V → Prop)
    (hL : ∀ {t}, admissible t → 0 ≤ L (t.boundaryVector b H)) : StarEvaluation V where
  rim := univ.image b
  value t := L (t.boundaryVector b H)
  admissible := admissible
  nonneg := hL
  congr hl h := congrArg L (NamedTest.vector_congr b H hl h)
  split := fun t {_ _} hp hq => by rw [NamedTest.vector_split b H t hp hq, map_add]
  empty_star := fun t {_} hv hr => by
    rw [NamedTest.vector_empty_star b H t (fun h => (mem_union.mp h).elim hv hr), map_smul, smul_eq_mul]
  star_insert := fun t {_ _ _} hv hr hp hB _ => by
    rw [NamedTest.vector_star_insert b H t (fun h => (mem_union.mp h).elim hv hr) hp hB, map_add]
  identify := fun t {_ _} ha hp hap hr => congrArg L (NamedTest.vector_identify b H t ha hp hap hr)

end FiveMinus
