module

public import FiveMinus.Variation
public import TauCeti.Combinatorics.SimpleGraph.Coloring.DeletionContraction

@[expose] public section

/-! Actual graph polynomials, using Tau Ceti's Whitney definition. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Polynomial Finset
variable {V : Type*} [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]

def chrom (x : ℝ) : ℝ := G.chromaticPolynomial.eval₂ (Int.castRingHom ℝ) x

theorem chrom_five (hc : G.Colorable 5) : 1 ≤ chrom G 5 := by
  have hp : (1 : ℤ) ≤ G.chromaticPolynomial.eval 5 :=
    (eval_chromaticPolynomial_pos_iff G (k := 5)).mpr hc
  have h := eval₂_at_apply (p := G.chromaticPolynomial) (Int.castRingHom ℝ) (5 : ℤ)
  change chrom G 5 = (G.chromaticPolynomial.eval 5 : ℤ) at h
  rw [h]
  exact_mod_cast hp

omit [Finite V] in
theorem whitney (x : ℝ) :
    chrom G x = ∑ A ∈ G.edgeFinset.powerset,
      (-1 : ℝ) ^ A.card * x ^ numComponents (A : Set (Sym2 V)) := by
  simp only [chrom, chromaticPolynomial_def, eval₂_finsetSum, eval₂_mul, eval₂_pow,
    eval₂_neg, eval₂_one, eval₂_X]

theorem chrom_variation {x : ℝ} (hx : 0 ≤ x) (h5 : x ≤ 5) :
    |chrom G 5 - chrom G x| ≤ 2 ^ G.edgeFinset.card * ((5 - x) * 6 ^ Nat.card V) := by
  rw [whitney, whitney]
  have h := expansion_variation G.edgeFinset.powerset (fun A => (-1 : ℝ) ^ A.card)
    (fun A => numComponents (A : Set (Sym2 V))) (L := Nat.card V) hx h5
    (show (0 : ℝ) ≤ 1 by norm_num) (by intros; simp [abs_pow]) (by
      intro A _
      rw [numComponents_def]
      apply Nat.card_le_card_of_surjective (fromEdgeSet (A : Set (Sym2 V))).connectedComponentMk
      exact Quot.exists_rep)
  simpa [card_powerset] using h

theorem chrom_pos_of_small {x : ℝ} (hc : G.Colorable 5) (hx : 0 ≤ x) (h5 : x ≤ 5)
    (h : 2 ^ G.edgeFinset.card * ((5 - x) * 6 ^ Nat.card V) < 1) :
    0 < chrom G x := by
  linarith [chrom_five G hc, (le_abs_self _).trans (chrom_variation G hx h5)]

theorem chrom_delete {u v : V} (huv : G.Adj u v)
    [Fintype (G.deleteEdges {s(u,v)}).edgeSet] [Fintype (G.contract u v).edgeSet] (x : ℝ) :
    chrom (G.deleteEdges {s(u,v)}) x = chrom G x + chrom (G.contract u v) x := by
  unfold chrom
  rw [G.chromaticPolynomial_eq_sub huv, eval₂_sub, sub_add_cancel]

end FiveMinus
