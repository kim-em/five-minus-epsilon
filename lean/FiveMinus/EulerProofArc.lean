module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Topology.Path.Basic
public import Mathlib.Topology.Subpath
public import TauCeti.Topology.UnitInterval.Basic

@[expose] public section

/-! Removing repetitions from a chain of simple paths in an open planar set. -/

noncomputable section
open Function Set Metric

namespace FiveMinus

private theorem prefix_to_point {X : Type*} [TopologicalSpace X] {a b q : X}
    (α : Path a b) (ha : Injective α) (hq : q ∈ range α) (haq : a ≠ q) :
    ∃ γ : Path a q, Injective γ ∧ range γ ⊆ range α := by
  obtain ⟨t, rfl⟩ := hq
  have ht : t ≠ 0 := fun h => haq (by rw [h, α.source])
  let γ : Path a (α t) := (α.subpath 0 t).cast α.source.symm rfl
  have hγ : (γ : unitInterval → X) = α.subpath 0 t :=
    (α.subpath 0 t).cast_coe α.source.symm rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [hγ]
    exact ha.comp (Icc.convexComb_injective ht.symm)
  · rw [hγ, α.range_subpath_of_le _ _ Icc.nonneg]
    exact image_subset_range _ _

/-- Two simple consecutive paths with different outer endpoints contain a simple path
between those endpoints. -/
theorem exists_simple_path_subset_union {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b c : X} (α : Path a b) (β : Path b c) (ha : Injective α) (hb : Injective β)
    (hac : a ≠ c) : ∃ γ : Path a c, Injective γ ∧ range γ ⊆ range α ∪ range β := by
  by_cases hc : c ∈ range α
  · obtain ⟨γ, hg, hrange⟩ := prefix_to_point α ha hc hac
    exact ⟨γ, hg, hrange.trans subset_union_left⟩
  · have hmeet : (range β.symm ∩ range α).Nonempty :=
      ⟨b, ⟨1, β.symm.target⟩, ⟨1, α.target⟩⟩
    obtain ⟨p, hp, δ, hδ, hδrange, hδmeet⟩ := Path.exists_injective_path_range_subset_inter_eq_singleton
      (Path.injective_symm_iff.mpr hb) (isCompact_range α.continuous).isClosed hc hmeet
    rw [Path.symm_range] at hδrange
    by_cases hap : a = p
    · subst p
      exact ⟨δ.symm, Path.injective_symm_iff.mpr hδ,
        δ.symm_range.trans_subset (hδrange.trans subset_union_right)⟩
    · obtain ⟨γ, hγ, hγrange⟩ := prefix_to_point α ha hp hap
      have hgδ : range γ ∩ range δ.symm = {p} := by
        rw [Path.symm_range]
        refine subset_antisymm ?_ ?_
        · rintro q ⟨hqγ, hqδ⟩
          exact hδmeet ▸ (show q ∈ range δ ∩ range α from ⟨hqδ, hγrange hqγ⟩)
        · rintro q rfl
          exact ⟨⟨1, γ.target⟩, ⟨1, δ.target⟩⟩
      refine ⟨γ.trans δ.symm, Path.injective_trans hγ (Path.injective_symm_iff.mpr hδ) hgδ, ?_⟩
      rw [Path.trans_range, Path.symm_range]
      exact union_subset_union hγrange hδrange

/-- Two different points in an open preconnected planar set can be joined by an injective path
whose range is contained in the set. -/
theorem exists_simple_path_of_isOpen_preconnected {U : Set ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∃ γ : Path a b, Injective γ ∧ range γ ⊆ U := by
  let A := {y ∈ U | a = y ∨ ∃ γ : Path a y, Injective γ ∧ range γ ⊆ U}
  have haA : a ∈ A := ⟨ha, .inl rfl⟩
  have step {x y : ℂ} (hx : x ∈ A) (hy : y ∈ U) (hseg : segment ℝ x y ⊆ U) :
      y ∈ A := by
    by_cases hay : a = y
    · exact ⟨hy, .inl hay⟩
    by_cases hxy : x = y
    · exact hxy ▸ hx
    have hβ : Injective (Path.segment x y) := Path.segment_injective_of_ne hxy
    have hr : range (Path.segment x y) ⊆ U := (Path.range_segment _ _).trans_subset hseg
    rcases hx.2 with rfl | ⟨α, hα, hαr⟩
    · exact ⟨hy, .inr ⟨_, hβ, hr⟩⟩
    · obtain ⟨γ, hγ, hγr⟩ := exists_simple_path_subset_union α _ hα hβ hay
      exact ⟨hy, .inr ⟨γ, hγ, hγr.trans (union_subset hαr hr)⟩⟩
  have hAo : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp ho x hx.1
    refine ⟨r, hr, fun y hy => step hx (hU hy) ?_⟩
    exact ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hU
  have hcl : closure A ∩ U ⊆ A := by
    rintro y ⟨hy, hyU⟩
    obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp ho y hyU
    obtain ⟨x, hx, hxA⟩ := mem_closure_iff.mp hy _ isOpen_ball (mem_ball_self hr)
    exact step hxA hyU (((convex_ball y r).segment_subset hx (mem_ball_self hr)).trans hU)
  have hbA := hc.subset_of_closure_inter_subset hAo ⟨a, ha, haA⟩ hcl hb
  exact hbA.2.resolve_left hab

end FiveMinus
