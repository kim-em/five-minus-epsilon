module

public import FiveMinus.Contraction
public import FiveMinus.EulerProof
public import FiveMinus.Five
public import FiveMinus.Global

@[expose] public section

/-! Assembly of the interval theorem from planar geometry
and construction of disc data for large maximal graphs. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u

def LargeDiscs : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Maximal SimpleGraph.IsPlanar G →
    L < Nat.card V → Nonempty (DiscSystem G)

theorem uniform_of_discs (closed : ContractionClosed.{u}) (euler : EulerBound.{u})
    (discs : LargeDiscs.{u}) : UniformInterval.{u} := by
  have sparse : Sparse.{u} := sparse_of_euler euler
  apply interval_of_coverage_and_sparse closed sparse
  intro V inst G hm
  rcases le_or_gt (Nat.card V) L with small | large
  · left
    refine ⟨small, ?_, five_colour closed euler G hm.1⟩
    rw [Nat.card_eq_fintype_card] at small
    cases isEmpty_or_nonempty V with
    | inl h =>
      have he := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_eq_zero] at he
      change G.edgeFinset.card ≤ 0 at he
      omega
    | inr h =>
      have he := sparse G hm.1
      omega
  · obtain ⟨s⟩ := discs G hm large
    exact Or.inr s.reduction

theorem uniform_of_largeDiscs (discs : LargeDiscs.{u}) : UniformInterval.{u} :=
  uniform_of_discs contractionClosed eulerBound discs

end FiveMinus
