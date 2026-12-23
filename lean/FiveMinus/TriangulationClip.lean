module

public import FiveMinus.ContractionMotion
public import FiveMinus.ContractionPaths
public import FiveMinus.EulerProofTrace
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Topology.Subpath

@[expose] public section

/-! Disjoint vertex balls and the retained middle portions of the drawn edges. -/

noncomputable section

namespace FiveMinus.PlaneMap

open Function Metric Set SimpleGraph
open scoped Classical unitInterval

variable {V : Type*} {G : SimpleGraph V}

def dartPath (d : G.PlaneDrawing) (e : G.Dart) :
    Path (d.complexPos e.fst) (d.complexPos e.snd) := d.complexArc e.adj

@[simp] theorem dartPath_symm_apply (d : G.PlaneDrawing) (e : G.Dart) (t : I) :
    dartPath d e.symm t = dartPath d e (unitInterval.symm t) := by
  change d.complexArc e.adj.symm t = d.complexArc e.adj (unitInterval.symm t)
  rw [d.complexArc_reverse e.adj]
  rfl

private def obstacles (d : G.PlaneDrawing) (v : V) : Set ℂ :=
  d.complexPos '' {w | w ≠ v} ∪
    (⋃ e : {e : G.Dart // e.fst ≠ v ∧ e.snd ≠ v}, range (dartPath d e.val)) ∪
      ⋃ e : {e : G.Dart // e.fst = v}, dartPath d e.val '' Ici unitInterval.half

private theorem isClosed_obstacles [Finite V] (d : G.PlaneDrawing) (v : V) :
    IsClosed (obstacles d v) := by
  apply IsClosed.union
  · apply IsClosed.union
    · exact ((Set.toFinite _).image _).isClosed
    · exact isClosed_iUnion_of_finite fun e => (isCompact_range (dartPath d e.val).continuous).isClosed
  · exact isClosed_iUnion_of_finite fun e =>
      (isClosed_Ici.isCompact.image (dartPath d e.val).continuous).isClosed

private theorem center_notMem_obstacles (d : G.PlaneDrawing) (v : V) :
    d.complexPos v ∉ obstacles d v := by
  rintro ((⟨w, hw, he⟩ | h) | h)
  · exact hw (d.complexPos_injective he)
  · obtain ⟨e, t, ht⟩ := mem_iUnion.mp h
    have incident := d.complexArc_of_vertex e.val.adj ⟨t, ht⟩
    exact incident.elim (fun h => e.property.1 h.symm) (fun h => e.property.2 h.symm)
  · obtain ⟨e, t, ht, eq⟩ := mem_iUnion.mp h
    have hsource : d.complexPos v = dartPath d e.val 0 :=
      (congrArg d.complexPos e.property.symm).trans (dartPath d e.val).source.symm
    have hzero := d.complexArc_injective e.val.adj (eq.trans hsource)
    have hhalf : (1 / 2 : ℝ) ≤ (t : ℝ) := ht
    rw [hzero] at hhalf
    change (1 / 2 : ℝ) ≤ 0 at hhalf
    norm_num at hhalf

/-- All small vertex balls are disjoint. A ball meets only its own first
half-edges, which are taken with their orientation away from the vertex. -/
structure VertexBalls (d : G.PlaneDrawing) where
  r : V → ℝ
  positive : ∀ v, 0 < r v
  disjoint : ∀ {u v}, u ≠ v →
    Disjoint (closedBall (d.complexPos u) (r u)) (closedBall (d.complexPos v) (r v))
  offEdge : ∀ (e : G.Dart) {v : V}, e.fst ≠ v → e.snd ≠ v → ∀ t : I,
    dartPath d e t ∉ closedBall (d.complexPos v) (r v)
  lastHalf : ∀ (e : G.Dart) (t : I), unitInterval.half ≤ t →
    dartPath d e t ∉ closedBall (d.complexPos e.fst) (r e.fst)

theorem exists_vertexBalls [Finite V] (d : G.PlaneDrawing) : Nonempty (VertexBalls d) := by
  have h (v : V) := Contraction.exists_closed_ball_subset (isClosed_obstacles d v).isOpen_compl
    (center_notMem_obstacles d v)
  choose R positive avoid using h
  have clear (v : V) : closedBall (d.complexPos v) (R v / 2) ⊆ (obstacles d v)ᶜ :=
    (closedBall_subset_closedBall (by linarith [positive v])).trans (avoid v)
  refine ⟨⟨fun v => R v / 2, fun v => by linarith [positive v], ?_, ?_, ?_⟩⟩
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have distance₁ : R u < dist (d.complexPos v) (d.complexPos u) := by
      exact lt_of_not_ge fun h => avoid u h (Or.inl (Or.inl ⟨v, huv.symm, rfl⟩))
    have distance₂ : R v < dist (d.complexPos u) (d.complexPos v) := by
      exact lt_of_not_ge fun h => avoid v h (Or.inl (Or.inl ⟨u, huv, rfl⟩))
    have htri := dist_triangle (d.complexPos u) z (d.complexPos v)
    rw [dist_comm (d.complexPos u) z] at htri
    rw [dist_comm (d.complexPos v) (d.complexPos u)] at distance₁
    linarith [Metric.mem_closedBall.mp hz₁, Metric.mem_closedBall.mp hz₂]
  · intro e v ha hb t hz
    exact clear v hz (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨e, ha, hb⟩, t, rfl⟩)))
  · intro e t ht hz
    exact clear e.fst hz (Or.inr (mem_iUnion.mpr ⟨⟨e, rfl⟩, t, ht, rfl⟩))

namespace VertexBalls

variable {d : G.PlaneDrawing} (B : VertexBalls d)

theorem vertexOutside {u v : V} (h : u ≠ v) : d.complexPos u ∉ closedBall (d.complexPos v) (B.r v) :=
  fun hv => (Set.disjoint_left.mp (B.disjoint h)) (mem_closedBall_self (B.positive u).le) hv

def splice (e : G.Dart) :
    Contraction.RadialSplice (p := d.complexPos e.fst) (B.r e.fst) (dartPath d e) :=
  Contraction.radialSplice (d.complexArc_injective e.adj) (mem_ball_self (B.positive e.fst))
    (B.vertexOutside e.snd_ne_fst)

def exit (e : G.Dart) : I := (B.splice e).exit

theorem exit_pos (e : G.Dart) : 0 < B.exit e := (B.splice e).exit_pos

theorem exit_lt_one (e : G.Dart) : B.exit e < 1 := (B.splice e).exit_lt_one

def port (e : G.Dart) : ℂ := dartPath d e (B.exit e)

theorem port_dist (e : G.Dart) : dist (B.port e) (d.complexPos e.fst) = B.r e.fst := (B.splice e).exit_dist

theorem exit_lt_half (e : G.Dart) : B.exit e < unitInterval.half := by
  by_contra! h
  exact B.lastHalf e (B.exit e) h (Metric.mem_closedBall.mpr (B.port_dist e).le)

theorem port_injective_fst {e f : G.Dart} (h : e.fst = f.fst) (he : B.port e = B.port f) : e = f := by
  have same := d.disjoint e.adj f.adj (B.exit e) (B.exit f) (B.exit_pos e).ne' (B.exit_lt_one e).ne
    (Complex.equivRealProdCLM.symm.injective he)
  rcases same with direct | reverse
  · exact Dart.ext _ _ (Prod.ext direct.1 direct.2)
  · exact (f.fst_ne_snd (h.symm.trans reverse.1)).elim

private theorem exit_lt_reverse_exit (e : G.Dart) : B.exit e < unitInterval.symm (B.exit e.symm) := by
  have h1 : (B.exit e : ℝ) < 1 / 2 := B.exit_lt_half e
  have h2 : (B.exit e.symm : ℝ) < 1 / 2 := B.exit_lt_half e.symm
  change (B.exit e : ℝ) < 1 - (B.exit e.symm : ℝ)
  linarith

/-- The original arc remaining after removing both ends. -/
def middle (e : G.Dart) : Path (B.port e) (B.port e.symm) :=
  ((dartPath d e).subpath (B.exit e) (unitInterval.symm (B.exit e.symm))).cast rfl
    (dartPath_symm_apply d e _)

theorem range_middle (e : G.Dart) : range (B.middle e) =
    dartPath d e '' Icc (B.exit e) (unitInterval.symm (B.exit e.symm)) :=
  (dartPath d e).range_subpath_of_le _ _ (B.exit_lt_reverse_exit e).le

theorem middle_injective (e : G.Dart) : Injective (B.middle e) := by
  apply (d.complexArc_injective e.adj).comp
  intro a b h
  have eq := congrArg Subtype.val h
  change (1 - (a : ℝ)) * (B.exit e : ℝ) + (a : ℝ) * (unitInterval.symm (B.exit e.symm) : ℝ) =
    (1 - (b : ℝ)) * (B.exit e : ℝ) + (b : ℝ) * (unitInterval.symm (B.exit e.symm) : ℝ) at eq
  have hne : (unitInterval.symm (B.exit e.symm) : ℝ) - (B.exit e : ℝ) ≠ 0 :=
    (sub_pos.mpr (show (B.exit e : ℝ) < (unitInterval.symm (B.exit e.symm) : ℝ) from
      B.exit_lt_reverse_exit e)).ne'
  exact Subtype.ext ((mul_left_inj' hne).mp (by linarith))

theorem range_middle_symm (e : G.Dart) : range (B.middle e.symm) = range (B.middle e) := by
  rw [B.range_middle e.symm, B.range_middle e]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, (dartPath_symm_apply d e t).symm⟩
    · simpa using unitInterval.antitone_symm ht.2
    · exact unitInterval.antitone_symm ht.1
  · rintro ⟨t, ht, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
    · simpa using unitInterval.antitone_symm ht.2
    · simpa using unitInterval.antitone_symm ht.1
    · rw [dartPath_symm_apply, unitInterval.symm_symm]

theorem middle_outside (e : G.Dart) (v : V) {z : ℂ} (h : z ∈ range (B.middle e)) :
    z ∉ ball (d.complexPos v) (B.r v) := by
  by_cases hv : e.fst = v
  · obtain ⟨t, ht, rfl⟩ := (B.range_middle e ▸ h)
    exact hv ▸ (B.splice e).tail_outside t ht.1
  by_cases hv' : e.snd = v
  · have hs : z ∈ range (B.middle e.symm) := (B.range_middle_symm e).symm ▸ h
    obtain ⟨t, ht, rfl⟩ := B.range_middle e.symm ▸ hs
    exact hv' ▸ (B.splice e.symm).tail_outside t ht.1
  obtain ⟨t, _, rfl⟩ := B.range_middle e ▸ h
  exact fun hz => B.offEdge e hv hv' t (ball_subset_closedBall hz)

theorem middle_interior (e : G.Dart) {z : ℂ} (h : z ∈ range (B.middle e)) :
    ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ dartPath d e t = z := by
  obtain ⟨t, ht, htZ⟩ := B.range_middle e ▸ h
  refine ⟨t, ((B.exit_pos e).trans_le ht.1).ne', ?_, htZ⟩
  have lt : unitInterval.symm (B.exit e.symm) < 1 := by
    change 1 - (B.exit e.symm : ℝ) < 1
    linarith [show 0 < (B.exit e.symm : ℝ) from B.exit_pos e.symm]
  exact (ht.2.trans_lt lt).ne

end VertexBalls

end FiveMinus.PlaneMap
