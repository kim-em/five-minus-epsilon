module

public import FiveMinus.Density

@[expose] public section

/-! Consequences of Euler's edge bound for finite simple planar graphs. -/

noncomputable section
namespace FiveMinus
open SimpleGraph
open scoped Classical
universe u

/-- The Euler edge bound for a finite simple planar graph with at least three vertices. -/
def EulerBound : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsPlanar →
    3 ≤ Fintype.card V → G.edgeFinset.card + 6 ≤ 3 * Fintype.card V

/-- Every nonempty finite simple planar graph has average degree strictly below six. -/
theorem sparse_of_euler (e : EulerBound.{u}) : Sparse.{u} := by
  intro V _ _ G hp
  by_cases hn : 3 ≤ Fintype.card V
  · have he := e G hp hn
    omega
  · have hpos := Fintype.card_pos (α := V)
    have hcard : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
    have he := G.card_edgeFinset_le_card_choose_two
    rcases hcard with h | h
    · rw [h] at he ⊢
      change G.edgeFinset.card ≤ 0 at he
      omega
    · rw [h] at he ⊢
      change G.edgeFinset.card ≤ 1 at he
      omega

/-- The five neighbors of a vertex in a planar graph cannot form a complete graph. -/
theorem missing_pair (e : EulerBound.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hp : G.IsPlanar) (v : V) (h : (nbr G v).card = 5) :
    ∃ a b, G.Adj a v ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hmissing
  let N := {a : V // a ∈ nbr G v}
  let f : N ↪ V := Function.Embedding.subtype _
  let H := G.comap f
  have hN : Fintype.card N = 5 := (Fintype.card_coe (nbr G v)).trans h
  have htop : H = ⊤ := by
    apply le_antisymm le_top
    intro a b hab
    change G.Adj a.val b.val
    by_contra hnonadj
    exact hmissing ⟨a.val, b.val, ((mem_nbr G v a.val).mp a.property).symm,
      (mem_nbr G v b.val).mp b.property, fun he => hab (Subtype.ext he), hnonadj⟩
  have he := e H (hp.comap f) (show 3 ≤ Fintype.card N by rw [hN]; decide)
  have hsize : (⊤ : SimpleGraph N).edgeSet.ncard = (Fintype.card N).choose 2 := by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using
      card_edgeFinset_top_eq_card_choose_two (V := N)
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard, htop, hsize, hN] at he
  exact (by decide : ¬ (5 : ℕ).choose 2 + 6 ≤ 3 * 5) he

end FiveMinus
