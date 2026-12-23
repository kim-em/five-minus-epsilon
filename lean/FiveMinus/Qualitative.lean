module

public import FiveMinus.Reserve
public import Mathlib.Topology.Order.Real

@[expose] public section

/-! A uniform neighbourhood from the finitely many bounded boundary expansions.
This argument uses continuity and the positive reserve at five. -/

noncomputable section

namespace FiveMinus
open Finset Filter
open scoped Classical Topology
universe u

namespace Qualitative

/-- The finite signed and labelled terms of an expansion. -/
abbrev Code (l r : ℕ) :=
  Σ n : Fin (2 ^ (3 * l) + 1), Fin n.val → Fin r × Bool × Fin (l + 1)

def code {D : Type} {l r : ℕ} (e : D ↪ Fin r) (p : Word D l) : Code l r :=
  ⟨⟨p.count, Nat.lt_succ_of_le p.size⟩,
    fun i => (e (p.index i), p.negative i, ⟨p.degree i, Nat.lt_succ_of_le (p.bound i)⟩)⟩

def Code.value {l r : ℕ} (p : Code l r) (x : ℝ) (j : Fin r) : ℝ :=
  ∑ i, if (p.2 i).1 = j then (if (p.2 i).2.1 then -1 else 1) * x ^ (p.2 i).2.2.val else 0

theorem Code.continuous_value {l r : ℕ} (p : Code l r) (j : Fin r) :
    Continuous fun x => p.value x j := by
  unfold Code.value
  apply continuous_finsetSum
  intro i _
  split_ifs <;> fun_prop

theorem code_value_five {D : Type} {l r : ℕ} (e : D ↪ Fin r) (p : Word D l) (j : D) :
    (code e p).value 5 (e j) = p.vector j := by
  simp only [code, Code.value, Word.vector, Word.column, Int.cast_sum, Int.cast_ite,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, e.injective.eq_iff]
  apply sum_congr rfl
  intro i _
  rcases Bool.eq_false_or_eq_true (p.negative i) with h | h <;> simp [h, Word.sign]

theorem code_value_unused {D : Type} {l r : ℕ} (e : D ↪ Fin r) (p : Word D l)
    (x : ℝ) (j : Fin r) (h : ∀ a, e a ≠ j) : (code e p).value x j = 0 := by
  simp [code, Code.value, h]

theorem code_glued {D : Type} [Fintype D] {l r n : ℕ} {E : ℝ → ℝ}
    (e : D ↪ Fin r) (p : Word D l) (f : Exterior.{u} D n E) (x y : ℝ) :
    f.eval x (fun j => (code e p).value y (e j)) = (p.glued f).value x y := by
  have he : (fun j => (code e p).value y (e j)) =
      ∑ i, ((p.sign i : ℝ) * y ^ p.degree i) • (Pi.single (p.index i) 1 : D → ℝ) := by
    ext j
    simp only [code, Code.value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e.injective.eq_iff]
    apply sum_congr rfl
    intro i _
    by_cases h : p.index i = j
    · rcases Bool.eq_false_or_eq_true (p.negative i) with hneg | hneg <;> simp [h, Word.sign, hneg]
    · simp [h]
  rw [he, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  dsimp [Glued.value, Word.glued]
  ring

/-- Bounded words and the set of smaller tests suffice to choose the weights. -/
abbrev Template (l r : ℕ) := Code l r × Code l r × Finset (Code l r)

def Template.defect {l r : ℕ} (t : Template l r) (b : ℝ) (w : Code l r → ℝ)
    (x : ℝ) (j : Fin r) : ℝ :=
  t.1.value x j - b * t.2.1.value 5 j - ∑ c ∈ t.2.2, w c * c.value x j

def Template.reserve {l r : ℕ} (t : Template l r) : Prop :=
  ∃ (b : ℝ) (w : Code l r → ℝ), 0 < b ∧ (∀ c ∈ t.2.2, 0 ≤ w c) ∧
    ∀ j, t.defect b w 5 j = 0

theorem Template.eventually_small {l r : ℕ} (t : Template l r) :
    ∀ᶠ x : ℝ in 𝓝 5, t.reserve →
      ∃ b w, 0 < b ∧ (∀ c ∈ t.2.2, 0 ≤ w c) ∧
        ∀ j, |t.defect b w x j| < b / (2 * (r + 1)) := by
  by_cases ht : t.reserve
  · obtain ⟨b, w, hb, hw, hz⟩ := ht
    have h (j : Fin r) : Continuous fun x => |t.defect b w x j| := by
      apply Continuous.abs
      unfold Template.defect
      exact ((t.1.continuous_value j).sub continuous_const).sub
        (continuous_finsetSum _ fun c _ => continuous_const.mul (c.continuous_value j))
    have he (j : Fin r) : ∀ᶠ x : ℝ in 𝓝 5,
        |t.defect b w x j| < b / (2 * (r + 1)) := by
      apply (h j).continuousAt.eventually_lt continuousAt_const
      simp only [hz, abs_zero]
      positivity
    exact (Filter.eventually_all.mpr he).mono fun x hx _ => ⟨b, w, hb, hw, hx⟩
  · exact Filter.Eventually.of_forall fun _ h => (ht h).elim

theorem exists_template_width (l r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 5| ≤ δ → ∀ t : Template l r, t.reserve →
      ∃ b w, 0 < b ∧ (∀ c ∈ t.2.2, 0 ≤ w c) ∧
        ∀ j, |t.defect b w x j| < b / (2 * (r + 1)) := by
  have h := Filter.eventually_all.mpr (fun t : Template l r => t.eventually_small)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ε/2, by positivity, fun x hx => hball x ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith

end Qualitative

namespace Patch
open Qualitative

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {l r : ℕ}

private def template (p : Patch G l r) (e : p.D ↪ Fin r) : Template l r :=
  (code e p.patch, code e (p.tests p.k),
    (Finset.univ.erase p.k).image fun i => code e (p.tests i))

private theorem template_reserve (p : Patch G l r) (e : p.D ↪ Fin r) (h : p.reserve) :
    (p.template e).reserve := by
  obtain ⟨w, hw, hk, he⟩ := h
  let s := Finset.univ.erase p.k
  let f := fun i => code e (p.tests i)
  let a := fun c => ∑ i ∈ s.filter (fun i => f i = c), w i
  refine ⟨w p.k, a, hk, fun c _ => Finset.sum_nonneg fun i _ => hw i, ?_⟩
  intro j
  have hg : ∑ c ∈ s.image f, a c * c.value 5 j = ∑ i ∈ s, w i * (f i).value 5 j := by
    calc
      _ = ∑ c ∈ s.image f, ∑ i ∈ s.filter (fun i => f i = c), w i * (f i).value 5 j := by
        apply sum_congr rfl
        intro c _
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _
  change (code e p.patch).value 5 j - w p.k * (f p.k).value 5 j -
    ∑ c ∈ s.image f, a c * c.value 5 j = 0
  rw [hg]
  obtain ⟨j', rfl⟩ | hout := em (∃ j', e j' = j)
  · simp only [f, code_value_five]
    have hj := congrFun he j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.k)] at hj
    change w p.k * (p.tests p.k).vector j' + ∑ i ∈ s, w i * (p.tests i).vector j' =
      p.patch.vector j' at hj
    linarith
  · push Not at hout
    simp [f, code_value_unused e _ _ _ hout]

/-- The same positive radius works for every patch with these size and rank
bounds, provided its smaller graphs have already been shown positive. -/
theorem exists_qualitativeWidth (l r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}
      (p : Patch G l r), p.reserve → ∀ x : ℝ, |x - 5| ≤ δ →
      Below.{u} (Fintype.card V) x → 0 < chrom G x := by
  obtain ⟨δ, hδ, hwidth⟩ := exists_template_width l r
  refine ⟨δ, hδ, ?_⟩
  intro V _ G p hr x hx ih
  let e : p.D ↪ Fin r :=
    (Fintype.equivFin p.D).toEmbedding.trans (Fin.castLEEmb p.rank)
  let t := p.template e
  obtain ⟨b, w, hb, hw, hsmall⟩ := hwidth x hx t (p.template_reserve e hr)
  have hE := ih p.exterior p.smaller p.planar
  have hn (j : p.D) : |p.eval.eval x (Pi.single j 1)| ≤ chrom p.exterior x := by
    have hf := (p.eval.forest j).nonneg ih
    have hc := (p.eval.complement j).nonneg ih
    simpa [abs_of_nonneg hf] using sub_nonneg.mp hc
  have herror : |p.eval.eval x (fun j => t.defect b w x (e j))| ≤
      (b / 2) * chrom p.exterior x := by
    have hf : (fun j => t.defect b w x (e j)) =
        ∑ j : p.D, t.defect b w x (e j) • (Pi.single j 1 : p.D → ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj.symm]
      · simp
    rw [hf, map_sum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : p.D, (b / (2 * (r + 1))) * chrom p.exterior x := by
        apply sum_le_sum
        intro j _
        rw [map_smul, smul_eq_mul, abs_mul]
        exact mul_le_mul (hsmall (e j)).le (hn j) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card p.D : ℝ) ≤ (r : ℝ) + 1 := by
          exact_mod_cast p.rank.trans (Nat.le_succ r)
        have hp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hratio : (r + 1 : ℝ) * (b / (2 * (r + 1))) = b / 2 := by
          field_simp
        rw [← mul_assoc, ← hratio]
        gcongr
  have htest (c : Code l r) (hc : c ∈ t.2.2) :
      0 ≤ p.eval.eval x (fun j => c.value x (e j)) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    rw [← hi, code_glued]
    exact (p.reduce i).nonneg ih
  have hnonneg := sum_nonneg (s := t.2.2) fun c hc =>
    mul_nonneg (hw c hc) (htest c hc)
  have heq : p.eval.eval x (fun j => t.defect b w x (e j)) =
      chrom G x - b * chrom p.exterior x -
        ∑ c ∈ t.2.2, w c * p.eval.eval x (fun j => c.value x (e j)) := by
    have hfun : (fun j => t.defect b w x (e j)) =
        (fun j => (code e p.patch).value x (e j)) -
          b • (fun j => (code e (p.tests p.k)).value 5 (e j)) -
          ∑ c ∈ t.2.2, w c • (fun j => c.value x (e j)) := by
      ext j
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Template.defect]
      rfl
    rw [hfun, map_sub, map_sub, map_smul, map_sum, code_glued, p.glue]
    simp only [map_smul, smul_eq_mul, code_value_five, p.empty]
  have hbound := (abs_le.mp herror).1
  rw [heq] at hbound
  have hpositive : 0 < (b / 2) * chrom p.exterior x := by positivity
  linarith

end Patch

end FiveMinus
