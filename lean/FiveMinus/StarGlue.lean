module

public import FiveMinus.StarGlueCounts
public import FiveMinus.Chords

@[expose] public section

/-! The two-rim gluing map in equality-indicator coordinates. It is obtained by gluing each
pure boundary partition and continuing the resulting extension-count identity polynomially. -/

noncomputable section
namespace FiveMinus

open Finset Polynomial
open scoped Classical

variable {k j l : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)} {W Q : Type*} {U : Type}

local instance : Fintype (Setoid (Fin k)) := allRimPartitions k

namespace RimIndex

/-- The consecutive-member forest realizes the equality constraints of a boundary block. -/
def basisPairs (i : RimIndex K) : Finset (Sym2 (Fin j)) := i.forest.edgeFinset

theorem basisPairs_matches (i : RimIndex K) (c : Fin j → Q) : Matches i.basisPairs c ↔ i.agrees c :=
  i.matches_forest c

/-- Realize an equality-basis column as a filling without any new vertex. -/
def basisInsertion (i : RimIndex K) : Insert j (Fin 0) :=
  ⟨pairs Sum.inl i.basisPairs, ∅⟩

/-- Each pure equality forest contributes one extension exactly when its block equalities
hold on the assigned inner rim colours. -/
theorem basisInsertion_count (i : RimIndex K) (c : Fin j → Q) :
    i.basisInsertion.fill.count c = if i.agrees c then 1 else 0 := by
  have hiff (f : Fin j ⊕ Fin 0 → Q) : i.basisInsertion.fill.Allows c f ↔
      (∀ a, f (.inl a) = c a) ∧ i.agrees c := by
    simp only [Filling.Allows, Insert.fill, basisInsertion, matches_pairs, i.basisPairs_matches,
      Avoids, notMem_empty, false_implies, imp_true_iff, and_true]
    constructor
    · rintro ⟨hf, h⟩
      have he : f ∘ Sum.inl = c := funext hf
      exact ⟨hf, he ▸ h⟩
    · rintro ⟨hf, h⟩
      have he : f ∘ Sum.inl = c := funext hf
      exact ⟨hf, he.symm ▸ h⟩
  by_cases h : i.agrees c
  · let g : Fin j ⊕ Fin 0 → Q := Sum.elim c Fin.elim0
    let _ : Unique {f : Fin j ⊕ Fin 0 → Q // i.basisInsertion.fill.Allows c f} :=
      ⟨⟨g, (hiff _).mpr ⟨fun _ => rfl, h⟩⟩, fun f => by
        apply Subtype.ext
        funext x
        cases x with
        | inl a => exact ((hiff _).mp f.property).1 a
        | inr a => exact a.elim0⟩
    simp only [h, ite_true]
    exact Nat.card_unique
  · let _ : IsEmpty {f : Fin j ⊕ Fin 0 → Q // i.basisInsertion.fill.Allows c f} :=
      ⟨fun f => h ((hiff _).mp f.property).2⟩
    simp [h, Filling.count]

end RimIndex

namespace Word

/-- Polynomial-valued coordinates of a signed word. -/
def polynomialColumn (w : Word (RimIndex K) l) (i : RimIndex K) : Polynomial ℝ :=
  ∑ a, if w.index a = i then C (w.sign a : ℝ) * X ^ w.degree a else 0

theorem polynomialColumn_five (w : Word (RimIndex K) l) (i : RimIndex K) :
    (w.polynomialColumn i).eval 5 = w.vector i := by
  unfold polynomialColumn vector column
  rw [eval_finsetSum, Int.cast_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : w.index a = i <;> simp [h]

private theorem read_polynomialColumn (w : Word (RimIndex K) l) (c : Fin j → Q) (x : ℝ) :
    (∑ i, if i.agrees c then (w.polynomialColumn i).eval x else 0) = w.atRim c x := by
  have he (i : RimIndex K) : (if i.agrees c then (w.polynomialColumn i).eval x else 0) =
      ∑ a, if w.index a = i ∧ i.agrees c then (w.sign a : ℝ) * x ^ w.degree a else 0 := by
    by_cases h : i.agrees c
    · simp only [h, ite_true, and_true, polynomialColumn, eval_finsetSum]
      apply sum_congr rfl
      intro a _
      by_cases ha : w.index a = i <;> simp [ha]
    · simp [h]
  simp_rw [he]
  rw [sum_comm]
  unfold atRim
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (w.index a)]
  · by_cases h : (w.index a).agrees c <;> simp [h]
  · intro i _ h
    simp [Ne.symm h]
  · simp

end Word

namespace RimExterior

variable (E : RimExterior k K W) (H : SimpleGraph (Fin k))

/-- The linear map at five of gluing an exterior around the inner rim. -/
def glueLinear : (RimIndex K → ℝ) →ₗ[ℝ] (RimIndex H → ℝ) :=
  ∑ i : RimIndex K, (LinearMap.proj i).smulRight
    ((E.compose i.basisInsertion).projectedVector H)

/-- The same gluing map packaged as a continuous linear map for restriction of witnesses. -/
def glue : (RimIndex K → ℝ) →L[ℝ] (RimIndex H → ℝ) :=
  (E.glueLinear H).toContinuousLinearMap

theorem glue_apply (v : RimIndex K → ℝ) :
    E.glue H v = ∑ i, v i • (E.compose i.basisInsertion).projectedVector H := by
  change E.glueLinear H v = _
  simp [glueLinear, LinearMap.sum_apply]

/-- A basis vector is glued by adding its own equality forest to the exterior. -/
theorem glue_single (i : RimIndex K) :
    E.glue H (Pi.single i 1) = (E.compose i.basisInsertion).projectedVector H := by
  rw [glue_apply, sum_eq_single i]
  · simp
  · intro a _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- A polynomial combination can be read term by term on an assignment of rim colours. -/
private theorem read_sum_mul {I : Type*} [Fintype I] (A : I → Polynomial ℝ)
    (B : I → Setoid (Fin k) → Polynomial ℝ) (c : Fin k → Q) (x : ℝ) :
    readPartitionPolynomial (fun j => ∑ i, A i * B i j) c x =
      ∑ i, (A i).eval x * readPartitionPolynomial (B i) c x := by
  unfold readPartitionPolynomial
  have h (j : Setoid (Fin k)) :
      (if j ≤ Setoid.ker c then (∑ i, A i * B i j).eval x else 0) =
        ∑ i, (A i).eval x * (if j ≤ Setoid.ker c then (B i j).eval x else 0) := by
    by_cases hj : j ≤ Setoid.ker c <;> simp [hj, eval_finsetSum]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

/-- Gluing a filling's actual boundary vector gives the boundary vector of the composed
constraints. The insertion must have the noncrossing word presentation of its rim. -/
theorem glue_word [Finite W] [Finite U] (p : Insert j U) (hnc : p.fill.NoCrossing)
    (hfit : p.fill.Fits l) :
    E.glue H (p.fill.word K hnc hfit).vector = (E.compose p).projectedVector H := by
  let w := p.fill.word K hnc hfit
  let B := fun (i : RimIndex K) => (E.compose i.basisInsertion).partitionCoeff
  let P := fun (s : Setoid (Fin k)) => ∑ i, w.polynomialColumn i * B i s
  have hcoeff (i : RimIndex H) := partitionCoeff_ext_at_five H P (E.compose p).partitionCoeff (by
    intro q hq c hc
    have hread : readPartitionPolynomial (E.compose p).partitionCoeff c (q : ℝ) =
        ((E.compose p).count c : ℝ) := by
      simpa only [Nat.card_fin] using (E.compose p).partitionCoeff_count c
    have hbasis (i : RimIndex K) : readPartitionPolynomial (B i) c (q : ℝ) =
        ((E.compose i.basisInsertion).count c : ℝ) := by
      simpa only [B, Nat.card_fin] using (E.compose i.basisInsertion).partitionCoeff_count c
    change readPartitionPolynomial (fun s => ∑ i, w.polynomialColumn i * B i s) c q = _
    rw [read_sum_mul, hread]
    simp only [hbasis, count_compose, Nat.cast_sum, RimIndex.basisInsertion_count,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    have hinner := p.fill.word_count hnc hfit (E.respects_inner f.property)
    rw [Nat.card_fin] at hinner
    rw [← hinner, ← w.read_polynomialColumn]
    exact sum_congr rfl fun i _ => by by_cases he : i.agrees (f.val ∘ E.inner) <;> simp [he]) i
  ext i
  rw [glue_apply, Finset.sum_apply]
  simpa only [P, B, eval_finsetSum, eval_mul, Word.polynomialColumn_five, Pi.smul_apply,
    smul_eq_mul, Filling.projectedVector] using hcoeff i

/-- The empty inner vector glues to the exterior with its interior erased. -/
theorem glue_unit [Finite W] :
    E.glue H (Pi.single (discrete K) 1) = E.outside.projectedVector H := by
  rw [glue_single]
  apply Filling.projectedVector_eq_of_counts
  intro q _ c _
  rw [E.count_compose]
  simp only [RimIndex.basisInsertion_count, discrete_agrees, ite_true, sum_const, nsmul_eq_mul,
    mul_one, card_univ]
  rw [Filling.count, Nat.card_eq_fintype_card]
  rfl

/-- When the outer rim already uses the initial labels, reassociation presents the composed
constraints as an insertion attached to that rim. -/
def composeInsertion {A : Type} (E : RimExterior k K (Fin k ⊕ A)) (p : Insert j U) :
    Insert k (A ⊕ U) :=
  ⟨pairs (Equiv.sumAssoc (Fin k) A U) (E.compose p).eqs,
    pairs (Equiv.sumAssoc (Fin k) A U) (E.compose p).neqs⟩

theorem composeInsertion_fill {A : Type} (E : RimExterior k K (Fin k ⊕ A)) (p : Insert j U)
    (h : E.outside.rim = Sum.inl) :
    (E.composeInsertion p).fill = (E.compose p).relabel (Equiv.sumAssoc (Fin k) A U) := by
  have hrim : (Equiv.sumAssoc (Fin k) A U) ∘ (E.compose p).rim = Sum.inl := by
    funext i
    change Equiv.sumAssoc (Fin k) A U (.inl (E.outside.rim i)) = .inl i
    rw [h, Equiv.sumAssoc_apply_inl_inl]
  unfold composeInsertion Insert.fill Filling.relabel
  rw [hrim]

theorem glue_word_insertion {A : Type} [Finite A] [Finite U]
    (E : RimExterior k K (Fin k ⊕ A)) (p : Insert j U) (h : E.outside.rim = Sum.inl)
    (hnc : p.fill.NoCrossing) (hfit : p.fill.Fits l) :
    E.glue H (p.fill.word K hnc hfit).vector = (E.composeInsertion p).fill.projectedVector H := by
  rw [E.glue_word H p hnc hfit, E.composeInsertion_fill p h, Filling.projectedVector_relabel]

end RimExterior
end FiveMinus
