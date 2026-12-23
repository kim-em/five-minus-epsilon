module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Cutting a path at its last exit from a ball and replacing its initial
part by a radial segment. -/

noncomputable section

namespace FiveMinus.Contraction

open Function Metric Set
open scoped unitInterval

theorem trans_injective {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} (hp : Injective p) (hq : Injective q)
    (meet : ∀ a b : I, p a = q b → q b = y) : Injective (p.trans q) := by
  intro s t eq
  simp only [Path.trans_apply] at eq
  split_ifs at eq with hs ht ht
  · have h := congrArg Subtype.val (hp eq)
    exact Subtype.ext (by dsimp at h; linarith)
  · have h' := congrArg Subtype.val (hq ((meet _ _ eq).trans q.source.symm))
    change 2 * (t : ℝ) - 1 = 0 at h'
    linarith
  · have h' := congrArg Subtype.val (hq ((meet _ _ eq.symm).trans q.source.symm))
    change 2 * (s : ℝ) - 1 = 0 at h'
    linarith
  · have h := congrArg Subtype.val (hq eq)
    exact Subtype.ext (by dsimp at h; linarith)

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial segments scale distance from their common center by the path parameter. -/
theorem dist_segment_center (p x : E) (t : I) :
    dist (Path.segment p x t) p = (t : ℝ) * dist x p := by
  rw [Path.segment_apply, AffineMap.lineMap_apply, dist_eq_norm_vsub, vadd_vsub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, dist_eq_norm_vsub]

theorem segment_same_center {p x y : E} {r : ℝ} (hr : 0 < r)
    (hx : dist x p = r) (hy : dist y p = r) {s t : I}
    (eq : Path.segment p x s = Path.segment p y t) : x = y ∨ Path.segment p x s = p := by
  have distance := congrArg (fun z => dist z p) eq
  rw [dist_segment_center, dist_segment_center, hx, hy] at distance
  have st : s = t := Subtype.ext ((mul_left_inj' hr.ne').mp distance)
  subst t
  by_cases zero : s = 0
  · exact Or.inr (zero ▸ (Path.segment p x).source)
  left
  have hne : (s : ℝ) ≠ 0 := fun h => zero (Subtype.ext h)
  have heq : (s : ℝ) • (x - p) = (s : ℝ) • (y - p) := by
    simpa only [Path.segment_apply, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      add_left_inj] using eq
  exact sub_left_inj.mp ((smul_right_inj hne).mp heq)

omit [NormedSpace ℝ E] in
private theorem exists_last_exit {p x y : E} {r : ℝ} (γ : Path x y)
    (inside : x ∈ ball p r) (outside : y ∉ closedBall p r) :
    ∃ c : I, 0 < c ∧ c < 1 ∧ dist (γ c) p = r ∧
      ∀ t : I, c < t → r < dist (γ t) p := by
  let A := γ ⁻¹' closedBall p r
  have hA : IsCompact A := (isClosed_closedBall.preimage γ.continuous).isCompact
  have h0 : (0 : I) ∈ A := by
    simpa [A] using ball_subset_closedBall inside
  have h1 : (1 : I) ∉ A := by simpa [A] using outside
  obtain ⟨c, hc⟩ := hA.exists_isGreatest ⟨0, h0⟩
  have hc1 : c < 1 := lt_of_le_of_ne (unitInterval.le_one c) (fun h => h1 (h ▸ hc.1))
  have continuousDistance : Continuous (fun t : I => dist (γ t) p) :=
    γ.continuous.dist continuous_const
  have hdist : dist (γ c) p = r := by
    apply le_antisymm (Metric.mem_closedBall.mp hc.1)
    by_contra! less
    have endDist : r < dist (γ 1) p := by
      simpa [Metric.mem_closedBall] using not_le.mp (show ¬ dist y p ≤ r from outside)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hc1.le continuousDistance.continuousOn
      ⟨less.le, endDist.le⟩
    have htA : t ∈ A := Metric.mem_closedBall.mpr ht.le
    have htNe : t ≠ c := fun h => less.ne (h ▸ ht)
    exact (not_lt_of_ge (hc.2 htA)) (lt_of_le_of_ne ‹t ∈ Icc c 1›.1 htNe.symm)
  refine ⟨c, ?_, hc1, hdist, fun t ht => ?_⟩
  · apply lt_of_le_of_ne (unitInterval.nonneg c)
    intro hc0
    have hz : γ c = x := (congrArg γ (Subtype.ext hc0.symm : c = 0)).trans γ.source
    exact (Metric.mem_ball.mp inside).ne (by simpa only [hz] using hdist)
  · exact lt_of_not_ge fun h => (not_lt_of_ge (hc.2 (Metric.mem_closedBall.mpr h))) ht

private def tailParameter (c t : I) : I :=
  ⟨(c : ℝ) + (t : ℝ) * (1 - (c : ℝ)), by
    constructor
    · exact add_nonneg c.property.1 (mul_nonneg t.property.1 (sub_nonneg.mpr c.property.2))
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr c.property.2)]⟩

private theorem tailParameter_ge (c t : I) : c ≤ tailParameter c t :=
  le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr c.property.2))

private theorem tailParameter_injective {c : I} (hc : c < 1) : Injective (tailParameter c) := by
  intro s t eq
  have h : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  have eq' := congrArg Subtype.val eq
  apply Subtype.ext
  exact (mul_left_inj' h.ne').mp (add_left_cancel eq')

private def tail {x y : E} (γ : Path x y) (c : I) : Path (γ c) y where
  toFun t := γ (tailParameter c t)
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by
    rw [show tailParameter c 0 = c from Subtype.ext (by change _ + 0 * _ = _; ring)]
  target' := by
    rw [show tailParameter c 1 = 1 from Subtype.ext (by change _ + 1 * _ = (1 : ℝ); ring)]
    exact γ.target

/-- An injective path from inside the ball to outside, with its initial part
replaced by a radial segment after its last exit. -/
structure RadialSplice {p x y : E} (r : ℝ) (γ : Path x y) where
  exit : I
  exit_pos : 0 < exit
  exit_lt_one : exit < 1
  exit_dist : dist (γ exit) p = r
  tail_outside : ∀ t : I, exit ≤ t → γ t ∉ ball p r
  path : Path p y
  simple : Injective path
  range_sub : range path ⊆ range (Path.segment p (γ exit)) ∪ γ '' Ici exit

@[no_expose] def radialSplice {p x y : E} {r : ℝ} {γ : Path x y} (simple : Injective γ)
    (inside : x ∈ ball p r) (outside : y ∉ closedBall p r) :
    RadialSplice (p := p) r γ := by
  classical
  let h := exists_last_exit γ inside outside
  let c := h.choose
  have hc := h.choose_spec
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp inside)
  have ne : p ≠ γ c := fun e => hr.ne' (by rw [← hc.2.2.1, ← e, dist_self])
  let segment := Path.segment p (γ c)
  let exterior := tail γ c
  refine ⟨c, hc.1, hc.2.1, hc.2.2.1, ?_, segment.trans exterior, ?_, ?_⟩
  · intro t ht inBall
    rcases ht.eq_or_lt with h | h
    · exact (Metric.mem_ball.mp inBall).ne (h ▸ hc.2.2.1)
    · exact lt_asymm (Metric.mem_ball.mp inBall) (hc.2.2.2 t h)
  · apply trans_injective (Path.segment_injective_of_ne ne) (simple.comp (tailParameter_injective hc.2.1))
    intro a b eq
    change Path.segment p (γ c) a = γ (tailParameter c b) at eq
    rcases (tailParameter_ge c b).eq_or_lt with equal | less
    · change γ (tailParameter c b) = γ c
      rw [← equal]
    · have lt := hc.2.2.2 _ less
      rw [← eq, dist_segment_center, hc.2.2.1] at lt
      nlinarith [mul_nonneg (sub_nonneg.mpr a.property.2) hr.le]
  · rw [Path.trans_range]
    rintro q (hs | ⟨t, rfl⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨tailParameter c t, tailParameter_ge c t, rfl⟩

end Normed

end FiveMinus.Contraction
