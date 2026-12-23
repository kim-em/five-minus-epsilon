module

public import TauCeti.Topology.Homotopy.Isotopy.Push
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Path

@[expose] public section

/-! Moving a point along a path by homeomorphisms supported in an open set. -/

noncomputable section

namespace FiveMinus.Contraction

open Metric Set
open scoped unitInterval

theorem exists_closed_ball_subset {X : Type*} [MetricSpace X] {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) : ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r / 2, by linarith, (closedBall_subset_ball (by linarith)).trans sub⟩

theorem exists_homeomorph_eq_of_isPreconnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U S : Set E} (hU : IsOpen U) (hS : IsPreconnected S) (sub : S ⊆ U)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ e : E ≃ₜ E, e x = y ∧ ∀ z ∉ U, e z = z := by
  let reachable : Set E := {z | ∃ e : E ≃ₜ E, e x = z ∧ ∀ w ∉ U, e w = w}
  let region := U ∩ reachable
  have localMove (z : E) (hz : z ∈ U) : ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
      ∀ w ∈ ball z r, ∃ e : E ≃ₜ E, e z = w ∧ ∀ a ∉ U, e a = a := by
    obtain ⟨r, hr, contained⟩ := exists_closed_ball_subset hU hz
    refine ⟨r, hr, ball_subset_closedBall.trans contained, fun w hw => ?_⟩
    obtain ⟨φ, move, fix⟩ := TauCeti.AmbientIsotopy.exists_final_eq_of_mem_ball hw
    refine ⟨φ.finalHomeomorph, ?_, ?_⟩
    · simpa only [φ.finalHomeomorph_apply] using move
    · intro a ha
      simpa only [φ.finalHomeomorph_apply, φ.final_apply] using
        fix 1 a (fun h => ha (contained h))
  have regionOpen : IsOpen region := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, subBall, move⟩ := localMove z hz.1
    obtain ⟨e, he, hfix⟩ := hz.2
    refine ⟨r, hr, fun w hw => ⟨subBall hw, ?_⟩⟩
    obtain ⟨f, hf, hfix'⟩ := move w hw
    refine ⟨e.trans f, by simpa only [Homeomorph.trans_apply, he], fun a ha => ?_⟩
    rw [Homeomorph.trans_apply, hfix a ha, hfix' a ha]
  have otherOpen : IsOpen (U \ reachable) := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, subBall, move⟩ := localMove z hz.1
    refine ⟨r, hr, fun w hw => ⟨subBall hw, ?_⟩⟩
    rintro ⟨e, he, hfix⟩
    obtain ⟨f, hf, hfix'⟩ := move w hw
    refine hz.2 ⟨e.trans f.symm, ?_, fun a ha => ?_⟩
    · rw [Homeomorph.trans_apply, he, ← hf, f.symm_apply_apply]
    · exact (congrArg f.symm ((hfix a ha).trans (hfix' a ha).symm)).trans (f.symm_apply_apply a)
  by_contra absent
  have cover : S ⊆ region ∪ (U \ reachable) := by
    intro z hz
    by_cases h : z ∈ reachable
    · exact Or.inl ⟨sub hz, h⟩
    · exact Or.inr ⟨sub hz, h⟩
  have xRegion : x ∈ region := ⟨sub hx, Homeomorph.refl E, rfl, fun _ _ => rfl⟩
  obtain ⟨z, _, hzr, hzo⟩ := hS _ _ regionOpen otherOpen cover ⟨x, hx, xRegion⟩
    ⟨y, hy, sub hy, absent⟩
  exact hzo.2 hzr.2

theorem exists_before_one_mem_ball {X : Type*} [MetricSpace X] {x y : X}
    (γ : Path x y) {r : ℝ} (hr : 0 < r) : ∃ t : I, t < 1 ∧ γ t ∈ ball y r := by
  have h : IsOpen (γ ⁻¹' ball y r) := isOpen_ball.preimage γ.continuous
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp h 1 (by simpa using mem_ball_self (x := y) hr)
  let η := min (δ / 2) (1 / 2)
  have etaPos : 0 < η := lt_min (by linarith) (by norm_num)
  have etaSmall : η ≤ 1 / 2 := min_le_right _ _
  let t : I := ⟨1 - η, ⟨by linarith, by linarith⟩⟩
  refine ⟨t, show (t : ℝ) < 1 from by dsimp [t]; linarith, sub ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |1 - η - 1| < δ
  rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos etaPos]
  exact (min_le_left _ _).trans_lt (by linarith)

end FiveMinus.Contraction
