module

public import FiveMinus.ShortArcs
public import FiveMinus.Regions

@[expose] public section

/-! The effective dimension of a disc and the sizes of its columns. -/
noncomputable section
namespace FiveMinus
open Finset SimpleGraph
open scoped Classical
universe u

theorem Word.columnMass_le {D : Type} [Fintype D] {l : ℕ} (w : Word D l) :
    ∑ j, |(w.column j : ℝ)| ≤ 40 ^ l := by
  unfold Word.column
  push_cast
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin w.count, (5 : ℝ) ^ l := by
      apply sum_le_sum
      intro i _
      rw [sum_eq_single (w.index i)]
      · have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (w.bound i)
        cases hn : w.negative i <;> simpa [Word.sign, hn, abs_pow] using h
      · intro b _ h
        simp [Ne.symm h]
      · simp
    _ ≤ (2:ℝ)^(3*l) * 5^l := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.size) (by positivity)
    _ = 40^l := by rw [pow_mul, ← mul_pow]; norm_num

theorem proper_cycle_rank {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (RimIndex (cycleGraph k)) ≤ 4 * 3^(k-3) := by
  let f : RimIndex (cycleGraph k) → {p : NoncrossingPartition k // p.ShortArcProper} :=
    fun p => ⟨p.val, fun i j e => p.property i j (by
      apply cycleGraph_adj'.mpr
      right
      rw [Fin.sub_val_of_le (show i ≤ j from Fin.le_def.mpr (by omega))]
      omega)⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun a : {p : NoncrossingPartition k // p.ShortArcProper} => a.val) h))).trans
    (NoncrossingPartition.card_shortArcProper_le_of_three k hk)

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The extra two endpoint restrictions save a factor 4/9 over the ternary bound. -/
structure Patch.RimBounds {l r : ℕ} (p : Patch G l r) (q : ℕ) : Prop where
  rank : Fintype.card p.D ≤ q
  unit : ∑ j, |((p.tests p.k).column j : ℝ)| ≤ 1

theorem Decomposition.rimBounds {k l r : ℕ} {W : Type u} [Fintype W]
    {o : Outside (cycleGraph k) W} (d : Decomposition G o l)
    (closed : ContractionClosed.{u}) (hl : 0 < l) (hr : 4 ^ k ≤ r) (c : G.Coloring (Fin 5))
    (hk : 3 ≤ k) (hk' : k ≤ K) :
    (d.allPatch closed hl hr c).RimBounds (4 * 3 ^ (K-3)) := by
  constructor
  · exact (proper_cycle_rank hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Nat.sub_le_sub_right hk' _)))
  · change ∑ j, |(Word.basis (l := l) (discrete (cycleGraph k))).vector j| ≤ 1
    rw [Word.basis_vector, sum_eq_single (discrete (cycleGraph k))]
    · simp
    · intro b _ h
      simp [Pi.single_eq_of_ne h]
    · simp

end FiveMinus
