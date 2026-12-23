module

public import FiveMinus.SharpPatch
public import FiveMinus.Endpoint

@[expose] public section

/-! A single unavoidability theorem used by the qualitative and numerical proofs. -/
noncomputable section
namespace FiveMinus
open PlaneMap PlaneMap.RotationSystem
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem DiscSystem.findReserve (s : DiscSystem G) :
    ∃ i : s.D, ∃ a b c, (s.patch i a b c).reserve := by
  obtain ⟨d, hn, hk, large⟩ :=
    boundedDisc_of_separator s.n s.k s.split s.start s.initial s.rim
  let good (i : s.D) := ∀ a b c, (s.patch i a b c).reserve
  have ext : ∀ i, 0 < s.m i → ¬ good i → Nonempty (Area.CriticalSkeleton s.n s.k s.m i) := by
    intro i _ bad
    unfold good at bad
    push Not at bad
    obtain ⟨a, b, c, h⟩ := bad
    exact (s.extract i a b c).obtainSkeleton ((s.patch i a b c).witness (s.full i a b c) h)
  obtain ⟨i, a, b, c, hi⟩ :=
    Area.exists_bounded_reserve s.simple s.triangles ext d hn hk large
  exact ⟨i, a, b, c, hi a b c⟩

/-- Every sufficiently large maximal graph has a reserve in the bounded family. -/
def Unavoidable : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Maximal SimpleGraph.IsPlanar G →
    L < Nat.card V → ∃ p : Patch G L R, p.reserve ∧ p.RimBounds (4 * 3 ^ (K - 3))

theorem unavoidable_of_regions (sep : SphereSeparators.{u}) (crit : CriticalRegions.{u}) :
    Unavoidable.{u} := by
  intro V inst G hm large
  obtain ⟨T⟩ := sphericalTriangulation_of_maximal hm (by
    rw [Nat.card_eq_fintype_card,L_eq] at large
    omega)
  obtain ⟨col⟩ := five_colour contractionClosed eulerBound G hm.1
  obtain ⟨C,hC⟩ := crit hm.1 T col
  obtain ⟨root,hn,hk⟩ := T.start large
  let s := Regions.system T.sphere T.simple T.iso hm.1 contractionClosed eulerBound
    T.triangles root hn hk (sep T.sphere T.simple T.triangles) C hC col
  obtain ⟨d,a,b,c,h⟩ := s.findReserve
  refine ⟨s.patch d a b c,h,?_⟩
  exact (Regions.decomposition T.sphere d T.simple T.iso hm.1 contractionClosed
    eulerBound T.triangles a c).rimBounds contractionClosed Regions.lengthPositive
      (Regions.dim T.sphere d b) col (Regions.disc T.sphere d).length b

/-- Positivity on the real half-line starting at 5 − δ. -/
def IntervalAt (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsPlanar →
    ∀ x : ℝ, 5 - δ ≤ x → 0 < chrom G x

theorem IntervalAt.mono {d e : ℝ} (h : IntervalAt.{u} d) (he : 0 < e) (le : e ≤ d) :
    IntervalAt.{u} e :=
  ⟨he, fun G hG x hx => h.2 G hG x ((sub_le_sub_left le 5).trans hx)⟩

/-- The same induction works for either method of paying for the perturbation. -/
theorem interval_of_unavoidable {δ : ℝ} (family : Unavoidable.{u}) (pos : 0 < δ)
    (small : δ * mass L < 1) (short : δ ≤ 1)
    (replace : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} (p : Patch G L R),
      p.reserve → p.RimBounds (4 * 3 ^ (K - 3)) → ∀ x : ℝ, 5 - δ ≤ x → x ≤ 5 →
      Below.{u} (Fintype.card V) x → 0 < chrom G x) :
    IntervalAt.{u} δ := by
  have sparse : Sparse.{u} := sparse_of_euler eulerBound
  refine ⟨pos, ?_⟩
  intro V inst G hp x hx
  rcases le_or_gt x 5 with h5 | above
  · apply planar_induction contractionClosed _ G hp
    intro W inst H hm ih
    rcases le_or_gt (Nat.card W) L with few | many
    · have he : H.edgeFinset.card ≤ 3 * L := by
        rw [Nat.card_eq_fintype_card] at few
        cases isEmpty_or_nonempty W with
        | inl h =>
          have he := H.card_edgeFinset_le_card_choose_two
          rw [Fintype.card_eq_zero] at he
          change H.edgeFinset.card ≤ 0 at he
          omega
        | inr h =>
          have he := sparse H hm.1
          omega
      apply chrom_pos_of_small H (five_colour contractionClosed eulerBound H hm.1)
        (by linarith) h5
      rw [mul_left_comm]
      exact lt_of_le_of_lt (mul_le_mul (show 5-x ≤ δ by linarith) (mass_bound few he)
        (by positivity) pos.le) small
    · obtain ⟨p, h, rank⟩ := family H hm many
      exact replace p h rank x hx h5 ih
  · exact above_five contractionClosed (lowDegreeExpansion_of_sparse contractionClosed sparse)
      G hp above

end FiveMinus
