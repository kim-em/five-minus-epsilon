module

public import FiveMinus.Width
public import FiveMinus.Drawing

@[expose] public section

/-! Induction on the number of vertices, then reverse inclusion of graphs. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u
variable {V : Type u}
/-- The topological closure lemma still required for drawings. -/
def ContractionClosed : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) {a b}, G.IsPlanar → G.Adj a b →
    (G.contract a b).IsPlanar

variable [Fintype V]

omit [Fintype V] in
theorem chrom_congr {G H : SimpleGraph V} [i : Fintype G.edgeSet] [j : Fintype H.edgeSet]
    (h : G = H) (x : ℝ) : chrom G x = chrom H x := by
  subst H
  cases Subsingleton.elim i j
  rfl

def Below (n : ℕ) (x : ℝ) : Prop :=
  ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
    Fintype.card W < n → SimpleGraph.IsPlanar H → 0 < chrom H x

theorem add_edge_pos {a b : V} (J H : SimpleGraph V)
    (K : SimpleGraph {v : V // v ≠ b}) (e : J.Adj a b)
    (hd : J.deleteEdges {s(a,b)} = H) (hc : J.contract a b = K)
    {x : ℝ} (hj : 0 < chrom J x) (hk : 0 < chrom K x) : 0 < chrom H x := by
  have hdel := chrom_delete J e x
  have hdval : chrom (J.deleteEdges {s(a,b)}) x = chrom H x := chrom_congr hd x
  have hcval : chrom (J.contract a b) x = chrom K x := chrom_congr hc x
  exact (add_pos hj (hk.trans_eq hcval.symm)).trans_eq (hdel.symm.trans hdval)

/-- If positivity holds on smaller graphs, it suffices to treat maximal
planar graphs on the present vertex set. -/
theorem maximal_step {x : ℝ} (closed : ContractionClosed.{u})
    (ih : Below.{u} (Fintype.card V) x)
    (step : ∀ H : SimpleGraph V, Maximal SimpleGraph.IsPlanar H → 0 < chrom H x)
    (G : SimpleGraph V) (hG : SimpleGraph.IsPlanar G) : 0 < chrom G x := by
  by_contra h
  let bad := {H : SimpleGraph V | SimpleGraph.IsPlanar H ∧ ¬ 0 < chrom H x}
  obtain ⟨H, ⟨hp, hn⟩, hmax⟩ := (Set.toFinite bad).exists_maximal ⟨G, hG, h⟩
  apply hn
  apply step H
  refine ⟨hp, ?_⟩
  intro K hk le a b hab
  by_contra miss
  let J := H ⊔ SimpleGraph.edge a b
  have hle : H ≤ J := le_sup_left
  have hj : J ≤ K := sup_le le (by simp [hab])
  have he : J.Adj a b := by
    change (H ⊔ SimpleGraph.edge a b).Adj a b
    simp [SimpleGraph.edge_adj, hab.ne]
  have hd : J.deleteEdges {s(a,b)} = H := by
    ext i j
    simp only [J, SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have hm := mt SimpleGraph.Adj.symm miss
    grind
  have hjp := hk.mono hj
  have hc := ih (J.contract a b) (Fintype.card_subtype_lt (x := b) (by simp))
    (closed J hjp he)
  have badJ : J ∈ bad :=
    ⟨hjp, fun hpos => hn (add_edge_pos J H (J.contract a b) he hd rfl hpos hc)⟩
  exact miss (hmax badJ hle he)

/-- Induction principle for chromatic positivity on plane drawings. -/
theorem planar_induction {x : ℝ} (closed : ContractionClosed.{u})
    (step : ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
      Maximal SimpleGraph.IsPlanar G → Below.{u} (Fintype.card W) x → 0 < chrom G x)
    (G : SimpleGraph V) (hG : SimpleGraph.IsPlanar G) : 0 < chrom G x := by
  suffices h : ∀ n, Below.{u} n x from h _ G (Nat.lt_succ_self _) hG
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro W inst H lt hp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | h
    · exact ih H h hp
    · subst n
      exact maximal_step closed ih (fun K hk => step K hk ih) H hp

end FiveMinus
