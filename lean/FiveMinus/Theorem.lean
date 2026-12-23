module

public import FiveMinus.Reduction

@[expose] public section

/-! The proposed theorem and the exact outstanding graph-theoretic interfaces. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u

def A : ℕ := 320
def N : ℕ := (18 * (2 * A + 1)) ^ 2
opaque vertexBound : {l : ℕ // l = N + 3} := ⟨N + 3, rfl⟩
def L : ℕ := vertexBound.val
theorem L_eq : L = N + 3 := vertexBound.property
def K : ℕ := 189 * (2 * A + 1)
opaque rankBound : {r : ℕ // r = 4 ^ K} := ⟨4 ^ K, rfl⟩
def R : ℕ := rankBound.val
theorem R_eq : R = 4 ^ K := rankBound.property
def detBound (l r : ℕ) : ℝ := (r.factorial : ℝ) * mass l ^ r
def B : ℝ := detBound L R
def epsilon : ℝ := width L R B

theorem detBound_ge_one (l r : ℕ) : 1 ≤ detBound l r := by
  have h : 1 ≤ r.factorial := Nat.factorial_pos _
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h) (one_le_pow₀ (mass_ge l))

theorem epsilon_pos : 0 < epsilon := width_pos L R (detBound_ge_one L R)

/-- The small sphere case or a bounded reduction with an identity at five.
No positivity at a nonintegral argument occurs in this hypothesis. -/
def Coverage (l r : ℕ) (b : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Maximal SimpleGraph.IsPlanar G →
    (Nat.card V ≤ l ∧ G.edgeFinset.card ≤ 3 * l ∧ G.Colorable 5) ∨
    Nonempty (Reduction G l r b)

/-- The desired recurrence from removing a vertex of degree at most five.
The residual term is a sum of smaller graph polynomials. -/
def LowDegreeExpansion : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Maximal SimpleGraph.IsPlanar G →
    (∀ x, chrom G x = 1) ∨
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (d : ℕ) (r : ℝ → ℝ),
        Fintype.card W < Fintype.card V ∧ SimpleGraph.IsPlanar H ∧ d ≤ 5 ∧
        SumBelow.{u} (Fintype.card V) r ∧
        ∀ x, chrom G x = (x - d) * chrom H x + r x

variable {V : Type u} [Fintype V]

theorem interval_of_coverage {l r : ℕ} {b x : ℝ}
    (closed : ContractionClosed.{u}) (cover : Coverage.{u} l r b) (hb : 1 ≤ b)
    (G : SimpleGraph V) (hp : SimpleGraph.IsPlanar G) (hx : 5 - width l r b ≤ x) (h5 : x ≤ 5) :
    0 < chrom G x := by
  apply planar_induction closed _ G hp
  intro W inst H hm ih
  rcases cover H hm with ⟨hn, he, hc⟩ | ⟨p⟩
  · exact small_graph H hb hx h5 hn he hc
  · obtain ⟨q⟩ := p
    exact q.pos ih hb hx h5

theorem above_five {x : ℝ}
    (closed : ContractionClosed.{u}) (low : LowDegreeExpansion.{u}) (G : SimpleGraph V) (hp : SimpleGraph.IsPlanar G) (hx : 5 < x) :
    0 < chrom G x := by
  apply planar_induction closed _ G hp
  intro W inst H hm ih
  rcases low H hm with h | ⟨U, fin, J, d, r, lt, hj, hd, hr, eq⟩
  · rw [h]; norm_num
  · rw [eq]
    have hd' : (d : ℝ) ≤ 5 := by exact_mod_cast hd
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (hd'.trans_lt hx)) (ih J lt hj))
      (hr.nonneg ih)

/-- Target for the completed formalization. -/
def UniformInterval : Prop :=
  0 < epsilon ∧ ∀ {W : Type u} [Fintype W] (G : SimpleGraph W), SimpleGraph.IsPlanar G →
    ∀ x : ℝ, 5 - epsilon ≤ x → 0 < chrom G x

theorem uniformInterval_of_reductions
    (closed : ContractionClosed.{u}) (low : LowDegreeExpansion.{u}) (cover : Coverage.{u} L R B) : UniformInterval.{u} := by
  refine ⟨epsilon_pos, ?_⟩
  intro W inst G hp x hx
  rcases le_or_gt x 5 with h | h
  · exact interval_of_coverage closed cover (detBound_ge_one L R) G hp hx h
  · exact above_five closed low G hp h

end FiveMinus
