module

public import FiveMinus.Density
public import FiveMinus.Euler

@[expose] public section

/-! The five-colour theorem from the Euler bound and planar contraction. -/

noncomputable section

namespace FiveMinus

open SimpleGraph Polynomial
open scoped Classical

universe u

private theorem P_lt_of_missing_edge (closed : ContractionClosed.{u})
    {V : Type u} [Fintype V] {G H : SimpleGraph V} (hp : G.IsPlanar) (sub : H ≤ G)
    {a b : V} (edge : G.Adj a b) (missing : ¬ H.Adj a b)
    {n : ℕ} {x : ℝ} (size : Fintype.card V ≤ n) (ih : Below.{u} n x) : P G x < P H x := by
  let J := G.deleteEdges {s(a,b)}
  have subDelete : H ≤ J := by
    intro i j hij
    apply deleteEdges_adj.mpr
    refine ⟨sub hij, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact missing hij
    · exact missing hij.symm
  have difference : 0 ≤ P H x - P J x :=
    (positive_difference closed J H (hp.mono (deleteEdges_le _)) subDelete size).nonneg ih
  have contracted : 0 < P (G.contract a b) x :=
    ih _ (lt_of_lt_of_le (Fintype.card_subtype_lt (x := b) (by simp)) size) (closed G hp edge)
  have deletion : P J x = P G x + P (G.contract a b) x := P_delete edge x
  linarith

/-- Every finite simple planar graph has a proper five-colouring. -/
theorem five_colour (closed : ContractionClosed.{u}) (e : EulerBound.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) (hp : G.IsPlanar) : G.Colorable 5 := by
  have positive : 0 < chrom G 5 := by
    apply planar_induction closed _ G hp
    intro W _ H hmax ih
    cases isEmpty_or_nonempty W with
    | inl empty => simp [chrom, chromaticPolynomial_of_isEmpty]
    | inr nonempty =>
      obtain ⟨v, degree⟩ := low_vertex H hmax.1 (sparse_of_euler e)
      have smaller : Fintype.card {z // z ≠ v} < Fintype.card W :=
        Fintype.card_subtype_lt (x := v) (by simp)
      rcases lt_or_eq_of_le degree with belowFive | atFive
      · have erased : 0 < P (eraseV H v) 5 := ih _ smaller (eraseV_planar hmax.1 v)
        have factor : 0 < (5 : ℝ) - (nbr H v).card := sub_pos.mpr (by exact_mod_cast belowFive)
        exact (mul_pos factor erased).trans_le (sub_nonneg.mp ((repetition closed H v hmax.1).nonneg ih))
      · obtain ⟨a, b, hav, hvb, hab, missing⟩ := missing_pair e H hmax.1 v atFive
        let a' : {z // z ≠ v} := ⟨a, hav.ne⟩
        let b' : {z // z ≠ v} := ⟨b, hvb.ne.symm⟩
        have extra : (H.contract a v).Adj a' b' :=
          contract_adj.mpr ⟨fun eq => hab (congrArg Subtype.val eq), Or.inr (Or.inl ⟨rfl, hvb⟩)⟩
        have sub : eraseV H v ≤ H.contract a v :=
          fun _ _ edge => contract_adj.mpr ⟨edge.ne, Or.inl edge⟩
        have strict : P (H.contract a v) 5 < P (eraseV H v) 5 :=
          P_lt_of_missing_edge closed (closed H hmax.1 hav) sub extra missing smaller.le ih
        let J := H.deleteEdges {s(a,v)}
        have drop : (nbr J v).card + 1 = (nbr H v).card := nbr_drop hav
        have four : (nbr J v).card = 4 := by omega
        have erased : eraseV J v = eraseV H v := eraseV_delete H a v
        have recurrence : 0 ≤ P J 5 - (5 - (nbr J v).card) * P (eraseV J v) 5 :=
          (repetition closed J v (hmax.1.mono (deleteEdges_le _))).nonneg ih
        rw [four, erased] at recurrence
        norm_num at recurrence
        have deletion : P J 5 = P H 5 + P (H.contract a v) 5 := P_delete hav 5
        change 0 < P H 5
        linarith
  have evaluation := eval₂_at_apply (p := G.chromaticPolynomial) (Int.castRingHom ℝ) (5 : ℤ)
  change chrom G 5 = (G.chromaticPolynomial.eval 5 : ℤ) at evaluation
  rw [evaluation] at positive
  exact (eval_chromaticPolynomial_pos_iff G (k := 5)).mp (by exact_mod_cast positive)

end FiveMinus
