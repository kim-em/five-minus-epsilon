module

public import FiveMinus.Theorem
public import FiveMinus.Recurrence
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! The part above five requires only the strict average degree bound
and closure under contraction. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u

/-- A weak version of the Euler edge bound, including the small orders. -/
def Sparse : Prop :=
  ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W), H.IsPlanar →
    H.edgeFinset.card < 3 * Fintype.card W

theorem low_vertex {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hp : G.IsPlanar) (s : Sparse.{u}) : ∃ v, (nbr G v).card ≤ 5 := by
  by_contra! h
  have h₆ : ∑ _ : V, 6 ≤ ∑ v, G.degree v := by
    apply sum_le_sum
    intro v _
    have hv := h v
    unfold nbr at hv
    rw [G.card_neighborFinset_eq_degree] at hv
    exact hv
  rw [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at h₆
  have := s G hp
  omega

theorem lowDegreeExpansion_of_sparse (closed : ContractionClosed.{u})
    (s : Sparse.{u}) : LowDegreeExpansion.{u} := by
  intro V inst G hm
  cases isEmpty_or_nonempty V with
  | inl h =>
    left
    intro x
    simp [chrom, chromaticPolynomial_of_isEmpty]
  | inr h =>
    right
    obtain ⟨v, hv⟩ := low_vertex G hm.1 s
    refine ⟨{z // z ≠ v}, inferInstance, eraseV G v, (nbr G v).card, _,
      Fintype.card_subtype_lt (x := v) (by simp), eraseV_planar hm.1 v, hv,
      repetition closed G v hm.1, ?_⟩
    intro x
    change P G x = (x - (nbr G v).card) * P (eraseV G v) x +
      (P G x - (x - (nbr G v).card) * P (eraseV G v) x)
    ring

theorem interval_of_coverage_and_sparse (closed : ContractionClosed.{u})
    (s : Sparse.{u}) (cover : Coverage.{u} L R B) : UniformInterval.{u} :=
  uniformInterval_of_reductions closed (lowDegreeExpansion_of_sparse closed s) cover

end FiveMinus
