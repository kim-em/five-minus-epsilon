module

public import FiveMinus.Reduction

@[expose] public section

/-! The low degree expansion via iterated deletion–contraction.
For e incident at v, G/e contains G-v on the same vertex set.
The positive difference P(G-v)-P(G/e) is the sum of graph polynomials
obtained by successively deleting and contracting the extra edges. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Polynomial
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- Fix the classical instances once, even for expressions with computable adjacency. -/
def P (G : SimpleGraph V) : ℝ → ℝ := chrom G

def eraseV (G : SimpleGraph V) (v : V) : SimpleGraph {z // z ≠ v} :=
  G.comap (Function.Embedding.subtype (· ≠ v))

omit [Fintype V] in
theorem eraseV_planar {G : SimpleGraph V} (h : G.IsPlanar) (v : V) :
    (eraseV G v).IsPlanar := h.comap _

theorem isolated {G : SimpleGraph V} {v : V} (hv : ∀ w, ¬ G.Adj v w) (x : ℝ) :
    P G x = x * P (eraseV G v) x := by
  let T : SimpleGraph {z : V // z = v} := ⊥
  let e : T ⊕g (eraseV G v) ≃g G :=
    { toEquiv := Equiv.sumCompl (· = v)
      map_rel_iff' := by
        intro i j
        rcases i with i | i <;> rcases j with j | j
        · simp [T, i.property, j.property]
        · simp [i.property, hv]
        · simp [j.property, G.adj_comm _ v, hv]
        · rfl }
  have hn : Nat.card {z : V // z = v} = 1 := by
    let _ : Unique {z : V // z = v} := ⟨⟨⟨v, rfl⟩⟩, fun z => Subtype.ext z.property⟩
    exact Nat.card_unique
  have ht : T.chromaticPolynomial = X := by unfold T; rw [chromaticPolynomial_bot, hn, pow_one]
  unfold P chrom
  rw [← e.chromaticPolynomial_eq, chromaticPolynomial_sum, ht, eval₂_mul, eval₂_X]

theorem P_delete {G : SimpleGraph V} {a b : V} (e : G.Adj a b) (x : ℝ) :
    P (G.deleteEdges {s(a,b)}) x = P G x + P (G.contract a b) x := by
  unfold P
  let edges {U : Type u} [Fintype U] (H : SimpleGraph U) : Fintype H.edgeSet := inferInstance
  exact @chrom_delete V _ G (edges G) a b e (edges _) (edges _) x

omit [Fintype V] in
theorem edge_drop {G : SimpleGraph V} {a b : V} (e : G.Adj a b) :
    G.deleteEdges {s(a,b)} < G := by
  refine lt_of_le_not_ge (deleteEdges_le _) ?_
  intro h
  exact (deleteEdges_adj.mp (h e)).2 (Set.mem_singleton _)

theorem positive_difference (closed : ContractionClosed.{u}) (G H : SimpleGraph V)
    (hp : G.IsPlanar) (le : H ≤ G) {n : ℕ} (size : Fintype.card V ≤ n) :
    SumBelow.{u} n (fun x => P H x - P G x) := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases eq : G ≤ H
    · rw [le_antisymm eq le]
      simp only [sub_self]
      exact .zero
    have hex : ∃ a b, G.Adj a b ∧ ¬ H.Adj a b := by
      by_contra! h
      exact eq (fun i j e => h i j e)
    obtain ⟨a,b,e,miss⟩ := hex
    let J := G.deleteEdges {s(a,b)}
    have sub : H ≤ J := by
      intro i j h
      refine deleteEdges_adj.mpr ⟨le h, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      have hm := mt Adj.symm miss
      grind
    have hr := ih J (edge_drop e) (hp.mono (deleteEdges_le _)) sub
    have hc : SumBelow.{u} n (P (G.contract a b)) := SumBelow.graph _
      (lt_of_lt_of_le (Fintype.card_subtype_lt (x := b) (by simp)) size) (closed G hp e)
    have heq : (fun x => P H x - P G x) =
        (fun x => P H x - P J x + P (G.contract a b) x) := by
      funext x
      dsimp [J]
      rw [P_delete e]
      ring
    rw [heq]
    exact hr.add hc


def nbr (G : SimpleGraph V) (v : V) := G.neighborFinset v

theorem mem_nbr (G : SimpleGraph V) (v w : V) : w ∈ nbr G v ↔ G.Adj v w :=
  G.mem_neighborFinset v w

theorem nbr_drop {G : SimpleGraph V} {v a : V} (e : G.Adj a v) :
    (nbr (G.deleteEdges {s(a,v)}) v).card + 1 = (nbr G v).card := by
  have h : nbr (G.deleteEdges {s(a,v)}) v = (nbr G v).erase a := by
    ext i
    simp only [mem_nbr, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Finset.mem_erase]
    grind
  rw [h, Finset.card_erase_add_one ((mem_nbr G v a).mpr e.symm)]

omit [Fintype V] in
theorem eraseV_delete (G : SimpleGraph V) (a v : V) :
    eraseV (G.deleteEdges {s(a,v)}) v = eraseV G v := by
  ext i j
  change (G.deleteEdges {s(a,v)}).Adj i.val j.val ↔ G.Adj i.val j.val
  simp [deleteEdges_adj, i.property, j.property]

/-- First repetition, without choosing an order on the neighbours. -/
theorem repetition (closed : ContractionClosed.{u}) (G : SimpleGraph V)
    (v : V) (hp : G.IsPlanar) :
    SumBelow.{u} (Fintype.card V)
      (fun x => P G x - (x - (nbr G v).card) * P (eraseV G v) x) := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases hex : ∃ a, G.Adj a v
    · obtain ⟨a, e⟩ := hex
      let J := G.deleteEdges {s(a,v)}
      have drop := ih J (edge_drop e) (hp.mono (deleteEdges_le _))
      have le : eraseV G v ≤ G.contract a v :=
        fun i j h => contract_adj.mpr ⟨h.ne, Or.inl h⟩
      have lt : Fintype.card {z // z ≠ v} < Fintype.card V :=
        Fintype.card_subtype_lt (x := v) (by simp)
      have diff := positive_difference closed _ _ (closed G hp e) le lt.le
      have eq : (fun x => P G x - (x - (nbr G v).card) * P (eraseV G v) x) =
          fun x => (P J x - (x - (nbr J v).card) * P (eraseV J v) x) +
            (P (eraseV G v) x - P (G.contract a v) x) := by
        funext x
        dsimp [J]
        rw [P_delete e, eraseV_delete, ← nbr_drop e, Nat.cast_add, Nat.cast_one]
        ring
      rw [eq]
      exact drop.add diff
    · have hv : ∀ w, ¬ G.Adj v w := fun w e => hex ⟨w, e.symm⟩
      have nil : nbr G v = ∅ := by ext w; simp [mem_nbr, hv]
      simp only [nil, Finset.card_empty, Nat.cast_zero, sub_zero, isolated hv, sub_self]
      exact .zero

end FiveMinus
