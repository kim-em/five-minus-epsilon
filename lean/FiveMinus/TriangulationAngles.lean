module

public import FiveMinus.TriangulationRadial
public import FiveMinus.TriangulationMap
public import FiveMinus.EulerProofFrontier
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finset.Sort
public import TauCeti.GroupTheory.Perm.Fin

@[expose] public section

/-! Angular sectors between consecutive radial edges. -/

noncomputable section

namespace FiveMinus.PlaneMap.RadialDrawing

open Function Metric Set SimpleGraph Equiv
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (A : RadialDrawing G)

abbrev Outgoing (G : SimpleGraph V) (v : V) := {e : G.Dart // e.fst = v}

theorem exists_angle0 (z : Circle) : ∃ t ∈ Ico 0 (2 * Real.pi), Circle.exp t = z := by
  obtain ⟨t, ht, he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (Complex.arg z) 0
  exact ⟨t, by simpa using ht, he.symm.trans (Circle.exp_arg z)⟩

def angle0 (z : Circle) : ℝ := (exists_angle0 z).choose

private theorem angle0_mem (z : Circle) : angle0 z ∈ Ico 0 (2 * Real.pi) := (exists_angle0 z).choose_spec.1

private theorem exp_angle0 (z : Circle) : Circle.exp (angle0 z) = z := (exists_angle0 z).choose_spec.2

private theorem exp_inj : InjOn Circle.exp (Ico 0 (2 * Real.pi)) :=
  Circle.exp_injOn_Ico (by linarith)

@[simp] private theorem angle0_one : angle0 1 = 0 :=
  exp_inj (angle0_mem 1) ⟨le_rfl, Real.two_pi_pos⟩ ((exp_angle0 1).trans Circle.exp_zero.symm)

def direction {v : V} (e : Outgoing G v) : Circle :=
  ⟨(A.port e.val - A.drawing.complexPos v) / (A.radius v : ℂ), by
    have hd := A.port_dist e.val
    rw [e.property, dist_eq_norm] at hd
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, hd, Complex.norm_real, Real.norm_of_nonneg (A.radius_pos v).le,
      div_self (A.radius_pos v).ne']⟩

private theorem direction_injective (v : V) : Injective (A.direction (v := v)) := by
  intro e f h
  have eq := congrArg (fun z : Circle => (z : ℂ)) h
  change (A.port e.val - A.drawing.complexPos v) / (A.radius v : ℂ) =
    (A.port f.val - A.drawing.complexPos v) / (A.radius v : ℂ) at eq
  have hrad : (A.radius v : ℂ) ≠ 0 := by exact_mod_cast (A.radius_pos v).ne'
  have same := sub_left_inj.mp ((div_left_inj₀ hrad).mp eq)
  exact Subtype.ext (A.ports_distinct (e.property.trans f.property.symm) same)

def angle {v : V} (ref e : Outgoing G v) : ℝ :=
  angle0 (A.direction e / A.direction ref)

private theorem angle_mem {v : V} (ref e : Outgoing G v) : A.angle ref e ∈ Ico 0 (2 * Real.pi) :=
  angle0_mem _

theorem angle_injective {v : V} (ref : Outgoing G v) : Injective (A.angle ref) := by
  intro e f h
  apply A.direction_injective v
  exact div_left_inj.mp ((exp_angle0 _).symm.trans
    ((congrArg Circle.exp h).trans (exp_angle0 _)))

@[simp] private theorem angle_ref {v : V} (ref : Outgoing G v) : A.angle ref ref = 0 := by
  simp [angle]

def polar {v : V} (ref : Outgoing G v) (p : ℝ × ℝ) : ℂ :=
  A.drawing.complexPos v + (p.1 : ℂ) * (A.direction ref * Circle.exp p.2 : Circle)

private theorem polar_continuous {v : V} (ref : Outgoing G v) : Continuous (A.polar ref) := by
  unfold polar
  simp only [Circle.coe_mul, Circle.coe_exp]
  fun_prop

private theorem polar_dist {v : V} (ref : Outgoing G v) (ρ θ : ℝ) :
    dist (A.polar ref (ρ, θ)) (A.drawing.complexPos v) = |ρ| := by
  rw [polar, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private theorem polar_angle {v : V} (ref e : Outgoing G v) (ρ : ℝ) :
    A.polar ref (ρ, A.angle ref e) =
      A.drawing.complexPos v + (ρ : ℂ) * (A.direction e : ℂ) := by
  have h : A.direction ref * Circle.exp (A.angle ref e) = A.direction e := by
    rw [angle, exp_angle0]
    exact mul_div_cancel _ _
  exact congrArg (fun z : Circle => A.drawing.complexPos v + (ρ : ℂ) * (z : ℂ)) h

private theorem polar_eq_segment {v : V} (ref e : Outgoing G v) (t : unitInterval) :
    A.polar ref ((t : ℝ) * A.radius v, A.angle ref e) =
      Path.segment (A.drawing.complexPos v) (A.port e.val) t := by
  rw [A.polar_angle, Path.segment_apply, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Complex.real_smul]
  have hv : (A.radius v : ℂ) ≠ 0 := by exact_mod_cast (A.radius_pos v).ne'
  change _ + ((t : ℝ) * A.radius v : ℝ) * ((_ - _) / (A.radius v : ℂ)) = _
  push_cast
  field_simp
  ring

private theorem polar_theta_inj {v : V} (ref : Outgoing G v) {ρ : ℝ} (hr : 0 < ρ)
    {α β : ℝ} (ha : α ∈ Ico 0 (2 * Real.pi)) (hb : β ∈ Ico 0 (2 * Real.pi))
    (h : A.polar ref (ρ, α) = A.polar ref (ρ, β)) : α = β := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' := (mul_right_inj' hρ).mp (add_left_cancel h)
  have h'' : A.direction ref * Circle.exp α = A.direction ref * Circle.exp β :=
    Subtype.ext h'
  exact exp_inj ha hb (mul_left_cancel h'')

private theorem exists_polar {v : V} (ref : Outgoing G v) {z : ℂ} (hz : z ≠ A.drawing.complexPos v) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), A.polar ref (dist z (A.drawing.complexPos v), θ) = z := by
  let ρ := dist z (A.drawing.complexPos v)
  have hρ : 0 < ρ := dist_pos.mpr hz
  let w : Circle := ⟨(z - A.drawing.complexPos v) / (ρ : ℂ), by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      ← dist_eq_norm, div_self hρ.ne']⟩
  refine ⟨angle0 (w / A.direction ref), angle0_mem _, ?_⟩
  have h : A.direction ref * Circle.exp (angle0 (w / A.direction ref)) = w := by
    rw [exp_angle0]
    exact mul_div_cancel _ _
  change A.drawing.complexPos v + (ρ : ℂ) * (A.direction ref * Circle.exp _ : Circle) = z
  rw [h]
  change _ + (ρ : ℂ) * ((z - _) / (ρ : ℂ)) = z
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp
  ring

section Finite

variable [Fintype V]
variable {A}

/-- Circular order at a vertex, numbered from one of its incident rays. -/
structure PortOrder (A : RadialDrawing G) (v : V) where
  ref : Outgoing G v
  enumerate : Fin (Fintype.card (Outgoing G v)) ≃ Outgoing G v
  increasing : StrictMono (A.angle ref ∘ enumerate)

def portOrder {v : V} (ref : Outgoing G v) : PortOrder A v := by
  letI : LinearOrder (Outgoing G v) := LinearOrder.lift' (A.angle ref) (A.angle_injective ref)
  let order := Fintype.orderIsoFinOfCardEq (Outgoing G v) rfl
  exact ⟨ref, order.toEquiv, order.strictMono⟩

namespace PortOrder

variable {v : V} (P : PortOrder A v)

abbrev Indices (G : SimpleGraph V) (v : V) := Fin (Fintype.card (Outgoing G v))

def lower (i : Indices G v) : ℝ := A.angle P.ref (P.enumerate i)

def upper (i : Indices G v) : ℝ :=
  if i.val + 1 < Fintype.card (Outgoing G v) then P.lower (finRotate _ i) else 2 * Real.pi

private theorem lower_mem (i : Indices G v) : P.lower i ∈ Ico 0 (2 * Real.pi) := A.angle_mem _ _

private theorem lower_zero (pos : 0 < Fintype.card (Outgoing G v)) :
    P.lower ⟨0,pos⟩ = 0 := by
  obtain ⟨i, hi⟩ := P.enumerate.surjective P.ref
  have h : P.lower i = 0 := by simp [lower, hi]
  have le : P.lower ⟨0,pos⟩ ≤ P.lower i := P.increasing.monotone (show (0 : ℕ) ≤ i.val from Nat.zero_le _)
  exact le_antisymm (le.trans_eq h) (P.lower_mem ⟨0,pos⟩).1

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · have hi := Fin.val_lt_last h
      simp [h, Nat.succ_lt_succ hi]

private theorem gap_pos (i : Indices G v) : P.lower i < P.upper i := by
  unfold upper
  split_ifs with h
  · apply P.increasing
    change i.val < (finRotate _ i).val
    simpa only [rotate_val i, ite_eq_left h] using Nat.lt_succ_self i.val
  · exact (P.lower_mem i).2

private theorem gap_mem (i : Indices G v) {θ : ℝ}
    (h : θ ∈ Ioo (P.lower i) (P.upper i)) : θ ∈ Ico 0 (2 * Real.pi) := by
  refine ⟨(P.lower_mem i).1.trans h.1.le, ?_⟩
  have hu : P.upper i ≤ 2 * Real.pi := by
    unfold upper
    split_ifs
    · exact (P.lower_mem _).2.le
    · exact le_rfl
  exact h.2.trans_le hu

private theorem gap_avoids_angles (i j : Indices G v) :
    P.lower j ∉ Ioo (P.lower i) (P.upper i) := by
  intro h
  have hi : i < j := (P.increasing.lt_iff_lt).mp h.1
  change i.val < j.val at hi
  have hnext : i.val + 1 < Fintype.card (Outgoing G v) := by
    have hj := j.isLt
    omega
  rw [upper, ite_eq_left hnext] at h
  have hj := P.increasing.lt_iff_lt.mp h.2
  change j.val < (finRotate _ i).val at hj
  rw [rotate_val i, ite_eq_left hnext] at hj
  omega

/-- The open sector after the given ray and before its cyclic successor. -/
def gap (i : Indices G v) : Set ℂ :=
  A.polar P.ref '' (Ioo 0 (A.radius v) ×ˢ Ioo (P.lower i) (P.upper i))

theorem gap_nonempty (i : Indices G v) : (P.gap i).Nonempty :=
  ((nonempty_Ioo.mpr (A.radius_pos v)).prod (nonempty_Ioo.mpr (P.gap_pos i))).image _

theorem gap_preconnected (i : Indices G v) : IsPreconnected (P.gap i) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (A.polar_continuous P.ref).continuousOn

theorem gap_disjoint_trace (i : Indices G v) : P.gap i ⊆ (A.drawing.trace G.edgeSet)ᶜ := by
  rintro z ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
  have distance : dist (A.polar P.ref (ρ, θ)) (A.drawing.complexPos v) = ρ := by
    rw [A.polar_dist, abs_of_pos hρ.1]
  have hb : A.polar P.ref (ρ, θ) ∈ ball (A.drawing.complexPos v) (A.radius v) := by
    rw [Metric.mem_ball, distance]
    exact hρ.2
  intro hit
  rcases (A.trace_ball v hb).mp hit with center | ⟨e, he, ⟨t, ht⟩⟩
  · rw [center, _root_.dist_self] at distance
    exact hρ.1.ne' distance.symm
  · let port : Outgoing G v := ⟨e,he⟩
    obtain ⟨j, hj⟩ := P.enumerate.surjective port
    have eqPoint := (A.polar_eq_segment P.ref port t).trans ht
    have hr : (t : ℝ) * A.radius v = ρ := by
      have hh := congrArg (fun w : ℂ => dist w (A.drawing.complexPos v)) eqPoint
      simpa only [A.polar_dist, abs_of_nonneg (mul_nonneg t.property.1 (A.radius_pos v).le), abs_of_pos hρ.1] using hh
    rw [hr] at eqPoint
    have heq := A.polar_theta_inj P.ref hρ.1 (A.angle_mem P.ref port) (P.gap_mem i hθ) eqPoint
    exact P.gap_avoids_angles i j (by simpa [lower, hj, heq] using hθ)

theorem exists_gap_of_notMem_trace {z : ℂ} (hz : z ∈ ball (A.drawing.complexPos v) (A.radius v))
    (outside : z ∉ A.drawing.trace G.edgeSet) : ∃ i : Indices G v, z ∈ P.gap i := by
  have ne : z ≠ A.drawing.complexPos v := fun h => outside ((A.trace_ball v hz).mpr (Or.inl h))
  let ρ := dist z (A.drawing.complexPos v)
  have hρ : ρ ∈ Ioo 0 (A.radius v) := ⟨dist_pos.mpr ne, hz⟩
  obtain ⟨θ, hθ, eqZ⟩ := A.exists_polar P.ref ne
  change A.polar P.ref (ρ, θ) = z at eqZ
  have avoid (i : Indices G v) : P.lower i ≠ θ := by
    intro he
    let t : unitInterval := ⟨ρ / A.radius v, ⟨div_nonneg hρ.1.le (A.radius_pos v).le,
      (div_le_iff₀ (A.radius_pos v)).mpr (by simpa using hρ.2.le)⟩⟩
    have htr : (t : ℝ) * A.radius v = ρ := div_mul_cancel₀ _ (A.radius_pos v).ne'
    have hray := A.polar_eq_segment P.ref (P.enumerate i) t
    rw [htr, show A.angle P.ref (P.enumerate i) = θ from he, eqZ] at hray
    exact outside ((A.trace_ball v hz).mpr (Or.inr ⟨(P.enumerate i).val, (P.enumerate i).property,
      t, hray.symm⟩))
  have pos : 0 < Fintype.card (Outgoing G v) := Fintype.card_pos_iff.mpr ⟨P.ref⟩
  have hzero : 0 < θ := lt_of_le_of_ne hθ.1 (by simpa [P.lower_zero pos] using avoid ⟨0,pos⟩)
  let T : Finset (Indices G v) := Finset.univ.filter fun i => P.lower i < θ
  have hT : T.Nonempty := ⟨⟨0,pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [P.lower_zero]⟩⟩
  let i := T.max' hT
  have hi : P.lower i < θ := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
  have hu : θ < P.upper i := by
    unfold upper
    split_ifs with h
    · let j := finRotate _ i
      have ij : i < j := show i.val < j.val by
        simpa only [j, rotate_val i, ite_eq_left h] using Nat.lt_succ_self i.val
      have jNo : j ∉ T := fun hj => ij.not_ge (Finset.le_max' T j hj)
      apply lt_of_le_of_ne (le_of_not_gt fun h => jNo (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact (avoid j).symm
    · exact hθ.2
  exact ⟨i, (ρ, θ), ⟨hρ, hi, hu⟩, eqZ⟩

private theorem gap_contains_polar_boundary (i : Indices G v) {ρ θ : ℝ}
    (hρ : ρ ∈ Icc 0 (A.radius v)) (hθ : θ ∈ Icc (P.lower i) (P.upper i)) :
    A.polar P.ref (ρ, θ) ∈ closure (P.gap i) := by
  apply image_closure_subset_closure_image (A.polar_continuous P.ref)
  refine ⟨(ρ, θ), ?_, rfl⟩
  rw [closure_prod_eq, closure_Ioo (A.radius_pos v).ne, closure_Ioo (P.gap_pos i).ne]
  exact ⟨hρ, hθ⟩

theorem left_ray_in_closure (i : Indices G v) (t : unitInterval) :
    Path.segment (A.drawing.complexPos v) (A.port (P.enumerate i).val) t ∈ closure (P.gap i) := by
  rw [← A.polar_eq_segment P.ref (P.enumerate i)]
  exact P.gap_contains_polar_boundary i ⟨mul_nonneg t.property.1 (A.radius_pos v).le,
    mul_le_of_le_one_left (A.radius_pos v).le t.property.2⟩ ⟨le_rfl, (P.gap_pos i).le⟩

theorem right_ray_in_closure (i : Indices G v) (t : unitInterval) :
    Path.segment (A.drawing.complexPos v) (A.port (P.enumerate (finRotate _ i)).val) t ∈ closure (P.gap i) := by
  have h : A.polar P.ref ((t : ℝ) * A.radius v, P.upper i) ∈ closure (P.gap i) :=
    P.gap_contains_polar_boundary i ⟨mul_nonneg t.property.1 (A.radius_pos v).le,
      mul_le_of_le_one_left (A.radius_pos v).le t.property.2⟩ ⟨(P.gap_pos i).le, le_rfl⟩
  have endpoints : Circle.exp (P.upper i) = Circle.exp (P.lower (finRotate _ i)) := by
    unfold upper
    split_ifs with hn
    · rfl
    · rw [show P.lower (finRotate _ i) = 0 by
        have hi : (finRotate _ i).val = 0 := (rotate_val i).trans (ite_eq_right hn)
        exact (congrArg P.lower (Fin.ext hi)).trans (P.lower_zero (Nat.zero_lt_of_lt i.isLt))]
      rw [Circle.exp_two_pi, Circle.exp_zero]
  rw [← A.polar_eq_segment P.ref (P.enumerate (finRotate _ i))]
  change A.polar P.ref ((t : ℝ) * A.radius v, P.lower (finRotate _ i)) ∈ closure (P.gap i)
  simpa only [polar, endpoints] using h

private theorem gap_closure (i : Indices G v) : closure (P.gap i) =
    A.polar P.ref '' (Icc 0 (A.radius v) ×ˢ Icc (P.lower i) (P.upper i)) := by
  refine Subset.antisymm ?_ ?_
  · apply closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    exact ((isCompact_Icc.prod isCompact_Icc).image (A.polar_continuous P.ref)).isClosed
  · rintro _ ⟨⟨ρ,θ⟩, ⟨hρ,hθ⟩, rfl⟩
    exact P.gap_contains_polar_boundary i hρ hθ

/-- The complementary component containing the open sector. -/
def gapFace (i : Indices G v) : TraceFace (A.drawing.trace G.edgeSet) :=
  ConnectedComponents.mk ⟨(P.gap_nonempty i).some, P.gap_disjoint_trace i (P.gap_nonempty i).some_mem⟩

theorem gap_subset_face (i : Indices G v) : P.gap i ⊆ (P.gapFace i).carrierIn := by
  rw [gapFace, ConnectedComponents.carrierIn_mk]
  exact (P.gap_preconnected i).subset_connectedComponentIn (P.gap_nonempty i).some_mem
    (P.gap_disjoint_trace i)

private theorem gapFace_eq {i : Indices G v} {f : TraceFace (A.drawing.trace G.edgeSet)} {z : ℂ}
    (hz : z ∈ P.gap i) (hf : z ∈ f.carrierIn) : P.gapFace i = f := by
  obtain ⟨ha, hfa⟩ := ConnectedComponents.mem_carrierIn_iff.mp (P.gap_subset_face i hz)
  obtain ⟨hb, hfb⟩ := ConnectedComponents.mem_carrierIn_iff.mp hf
  exact hfa.symm.trans hfb

theorem exists_gapFace_of_boundary {f : TraceFace (A.drawing.trace G.edgeSet)}
    (hf : A.drawing.complexPos v ∈ closure f.carrierIn) : ∃ i, P.gapFace i = f := by
  obtain ⟨z, hz, hzf⟩ := mem_closure_iff.mp hf _ isOpen_ball (mem_ball_self (A.radius_pos v))
  obtain ⟨i, hi⟩ := P.exists_gap_of_notMem_trace hz (ConnectedComponents.carrierIn_subset f hzf)
  exact ⟨i, P.gapFace_eq hi hzf⟩

def rayMid (i : Indices G v) : ℂ :=
  Path.segment (A.drawing.complexPos v) (A.port (P.enumerate i).val) unitInterval.half

private theorem rayMid_dist (i : Indices G v) : dist (P.rayMid i) (A.drawing.complexPos v) = A.radius v / 2 := by
  have hm := A.port_dist (P.enumerate i).val
  rw [(P.enumerate i).property] at hm
  rw [rayMid, Contraction.dist_segment_center, hm, unitInterval.coe_half]
  ring

private theorem rayMid_mem_openEdgeTrace (i : Indices G v) :
    P.rayMid i ∈ A.drawing.openEdgeTrace (P.enumerate i).val.edge := by
  let e := (P.enumerate i).val
  have hev : e.fst = v := (P.enumerate i).property
  have hb : P.rayMid i ∈ ball (A.drawing.complexPos v) (A.radius v) := by
    rw [Metric.mem_ball, P.rayMid_dist]
    linarith [A.radius_pos v]
  refine ⟨?_, ?_⟩
  · rw [← Dart.sym2Mk_fst_snd, A.drawing.edgeTrace_mk e.adj]
    apply (A.edge_ball e (by rwa [hev])).mpr
    exact ⟨unitInterval.half, by rw [hev]; rfl⟩
  · rintro ⟨w, hw⟩
    by_cases h : w = v
    · have hd := P.rayMid_dist i
      rw [← hw, h, _root_.dist_self] at hd
      linarith [A.radius_pos v]
    · rw [← hw] at hb
      exact Set.disjoint_left.mp (A.balls_disjoint h) (mem_closedBall_self (A.radius_pos w).le)
        (ball_subset_closedBall hb)

theorem left_incident (i : Indices G v) :
    TraceIncident (A.drawing.openEdgeTrace (P.enumerate i).val.edge) (P.gapFace i) :=
  ⟨P.rayMid i, P.rayMid_mem_openEdgeTrace i,
    closure_mono (P.gap_subset_face i) (P.left_ray_in_closure i unitInterval.half)⟩

theorem right_incident (i : Indices G v) :
    TraceIncident (A.drawing.openEdgeTrace (P.enumerate (finRotate _ i)).val.edge) (P.gapFace i) :=
  ⟨P.rayMid (finRotate _ i), P.rayMid_mem_openEdgeTrace _,
    closure_mono (P.gap_subset_face i) (P.right_ray_in_closure i unitInterval.half)⟩

private theorem rayMid_in_gap_closure {i j : Indices G v} (h : P.rayMid j ∈ closure (P.gap i)) :
    j = i ∨ j = finRotate _ i := by
  rw [P.gap_closure i] at h
  obtain ⟨⟨ρ,θ⟩, ⟨hρ,hθ⟩, he⟩ := h
  have distance := congrArg (fun z : ℂ => dist z (A.drawing.complexPos v)) he
  have hρ' : ρ = A.radius v / 2 := by
    simpa only [A.polar_dist, abs_of_nonneg hρ.1, P.rayMid_dist] using distance
  have eqRay : A.polar P.ref (ρ, θ) = A.polar P.ref ((1 / 2 : ℝ) * A.radius v, P.lower j) := by
    simpa only [rayMid, lower, ← A.polar_eq_segment P.ref (P.enumerate j), unitInterval.coe_half] using he
  have hr : 0 < ρ := hρ'.symm ▸ (half_pos (A.radius_pos v))
  have eqRay : A.polar P.ref (ρ, θ) = A.polar P.ref (ρ, P.lower j) := by
    have hhalf : (1 / 2 : ℝ) * A.radius v = ρ := by rw [hρ']; ring
    simpa only [hhalf] using eqRay
  by_cases hend : θ < 2 * Real.pi
  · have angle : θ = P.lower j := A.polar_theta_inj P.ref hr ⟨(P.lower_mem i).1.trans hθ.1, hend⟩
      (P.lower_mem j) eqRay
    rw [angle] at hθ
    have endpoint : P.lower j = P.lower i ∨ P.lower j = P.upper i := by
      by_contra! h
      exact P.gap_avoids_angles i j ⟨lt_of_le_of_ne hθ.1 h.1.symm, lt_of_le_of_ne hθ.2 h.2⟩
    refine endpoint.imp (fun h => P.increasing.injective h) (fun h => ?_)
    unfold upper at h
    split_ifs at h with hn
    · exact P.increasing.injective h
    · exact ((P.lower_mem j).2.ne h).elim
  · have hlast : ¬ i.val + 1 < Fintype.card (Outgoing G v) := by
      intro hn
      rw [upper, ite_eq_left hn] at hθ
      exact hend (hθ.2.trans_lt (P.lower_mem _).2)
    have htop : θ = 2 * Real.pi := by
      rw [upper, ite_eq_right hlast] at hθ
      exact hθ.2.antisymm (le_of_not_gt hend)
    have eqZero : A.polar P.ref (ρ, 0) = A.polar P.ref (ρ, P.lower j) := by
      simpa only [polar, htop, Circle.exp_two_pi, Circle.exp_zero] using eqRay
    have hz : 0 = P.lower j := A.polar_theta_inj P.ref hr ⟨le_rfl, Real.two_pi_pos⟩ (P.lower_mem j) eqZero
    have hrot : (finRotate _ i).val = 0 := (rotate_val i).trans (ite_eq_right hlast)
    exact Or.inr (P.increasing.injective (hz.symm.trans ((congrArg P.lower (Fin.ext hrot)).trans
      (P.lower_zero (Nat.zero_lt_of_lt i.isLt))).symm))

theorem incident_eq_sector {i : Indices G v} {f : TraceFace (A.drawing.trace G.edgeSet)}
    (hf : TraceIncident (A.drawing.openEdgeTrace (P.enumerate i).val.edge) f) :
    f = P.gapFace i ∨ f = P.gapFace ((finRotate _).symm i) := by
  let e := (P.enumerate i).val
  have he : P.rayMid i ∈ A.drawing.edgeTrace e.edge := (P.rayMid_mem_openEdgeTrace i).1
  have hc := A.drawing.edgeTrace_subset_frontier_of_incident e.adj hf he
  let U := ball (A.drawing.complexPos v) (A.radius v)
  have hu : P.rayMid i ∈ U := by
    rw [Metric.mem_ball, P.rayMid_dist]
    linarith [A.radius_pos v]
  have hclosure : P.rayMid i ∈ closure (f.carrierIn ∩ U) := by
    apply _root_.mem_closure_iff.mpr
    intro W hW hw
    obtain ⟨z, hz, hzf⟩ := mem_closure_iff.mp hc.1 _ (hW.inter isOpen_ball) ⟨hw, hu⟩
    exact ⟨z, hz.1, hzf, hz.2⟩
  let piece (j : Indices G v) := if P.gapFace j = f then P.gap j else ∅
  have sub : f.carrierIn ∩ U ⊆ ⋃ j, piece j := by
    rintro z ⟨hzf, hzu⟩
    obtain ⟨j, hzj⟩ := P.exists_gap_of_notMem_trace hzu (ConnectedComponents.carrierIn_subset f hzf)
    exact mem_iUnion.mpr ⟨j, by simpa [piece, P.gapFace_eq hzj hzf] using hzj⟩
  have hm := closure_mono sub hclosure
  rw [closure_iUnion_of_finite] at hm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  by_cases same : P.gapFace j = f
  · have hclose : P.rayMid i ∈ closure (P.gap j) := by simpa [piece, same] using hj
    rcases P.rayMid_in_gap_closure hclose with eq | eq
    · exact Or.inl (same.symm.trans (congrArg P.gapFace eq.symm))
    · have eq' : j = (finRotate _).symm i := by rw [eq, Equiv.symm_apply_apply]
      exact Or.inr (same.symm.trans (congrArg P.gapFace eq'))
  · simp [piece, same] at hj

include P in
theorem two_incident_edges (h₂ : 2 ≤ Fintype.card (Outgoing G v))
    {f : TraceFace (A.drawing.trace G.edgeSet)}
    (hf : A.drawing.complexPos v ∈ closure f.carrierIn) :
    ∃ a b : Outgoing G v, a.val ≠ b.val ∧
      TraceIncident (A.drawing.openEdgeTrace a.val.edge) f ∧
      TraceIncident (A.drawing.openEdgeTrace b.val.edge) f := by
  obtain ⟨i, hi⟩ := P.exists_gapFace_of_boundary hf
  have different : i ≠ finRotate _ i := by
    intro h
    have h' := congrArg Fin.val h
    rw [rotate_val] at h'
    split_ifs at h' with hh <;> omega
  refine ⟨P.enumerate i, P.enumerate (finRotate _ i), fun h => different (P.enumerate.injective (Subtype.ext h)),
    ?_, ?_⟩
  · simpa only [hi] using P.left_incident i
  · simpa only [hi] using P.right_incident i

end PortOrder

def outgoingEquivNeighbor (v : V) : Outgoing G v ≃ G.neighborSet v where
  toFun e := ⟨e.val.snd, by
    change G.Adj v e.val.snd
    exact (congrArg (fun a => G.Adj a e.val.snd) e.property).mp e.val.adj⟩
  invFun w := ⟨⟨(v, w), w.property⟩, rfl⟩
  left_inv e := Subtype.ext (Dart.ext _ _ (Prod.ext e.property.symm rfl))
  right_inv _ := rfl

theorem card_outgoing (v : V) : Fintype.card (Outgoing G v) = G.degree v := by
  rw [Fintype.card_congr (outgoingEquivNeighbor (G := G) v), G.card_neighborSet_eq_degree]

variable (A)

def allPortOrders (nonisolated : ∀ a, ∃ b, G.Adj a b) (v : V) : PortOrder A v :=
  A.portOrder ⟨⟨(v, (nonisolated v).choose), (nonisolated v).choose_spec⟩, rfl⟩

namespace PortOrders

variable {A}
variable (P : ∀ v, PortOrder A v)

def dartEquiv : (Σ v : V, PortOrder.Indices G v) ≃ G.Dart :=
  (Equiv.sigmaCongrRight fun v => (P v).enumerate).trans (Equiv.sigmaFiberEquiv (fun e : G.Dart => e.fst))

@[simp] theorem dartEquiv_apply (i : Σ v : V, PortOrder.Indices G v) :
    dartEquiv P i = ((P i.1).enumerate i.2).val := rfl

@[simp] theorem dartEquiv_fst (i : Σ v : V, PortOrder.Indices G v) : (dartEquiv P i).fst = i.1 :=
  ((P i.1).enumerate i.2).property

def rotation : DartRotation G := by
  let H := Equiv.Perm.sigmaCongrRightHom (PortOrder.Indices G)
  let spin : ∀ v : V, Equiv.Perm (PortOrder.Indices G v) := fun _ => finRotate _
  refine ⟨(dartEquiv P).permCongr (H spin), fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := (dartEquiv P).surjective a
  obtain ⟨b, rfl⟩ := (dartEquiv P).surjective b
  rw [Equiv.Perm.sameCycle_permCongr, dartEquiv_fst, dartEquiv_fst]
  constructor
  · rintro ⟨n, hn⟩
    rw [← map_zpow] at hn
    have same := congrArg (fun p : Σ v : V, PortOrder.Indices G v => p.1) hn
    exact same
  · rintro h
    obtain ⟨v, i⟩ := a
    obtain ⟨w, j⟩ := b
    dsimp only at h
    subst w
    obtain ⟨n, hn⟩ := TauCeti.isCycleOn_finRotate.2 (Set.mem_univ i) (Set.mem_univ j)
    exact ⟨n, by rw [← map_zpow]; exact congrArg (Sigma.mk v) hn⟩

@[simp] theorem rotation_dartEquiv (v : V) (i : PortOrder.Indices G v) :
    (rotation P).rot (dartEquiv P ⟨v,i⟩) = dartEquiv P ⟨v,finRotate _ i⟩ := by
  unfold rotation
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def sector (a : G.Dart) : TraceFace (A.drawing.trace G.edgeSet) :=
  (P ((dartEquiv P).symm a).1).gapFace ((dartEquiv P).symm a).2

@[simp] theorem sector_dartEquiv (i : Σ v : V, PortOrder.Indices G v) :
    sector P (dartEquiv P i) = (P i.1).gapFace i.2 := by
  unfold sector
  rw [Equiv.symm_apply_apply]

theorem sector_incident (a : G.Dart) :
    TraceIncident (A.drawing.openEdgeTrace a.edge) (sector P a) := by
  obtain ⟨⟨v,i⟩, rfl⟩ := (dartEquiv P).surjective a
  rw [sector_dartEquiv, dartEquiv_apply]
  exact (P v).left_incident i

theorem predecessor_incident (a : G.Dart) :
    TraceIncident (A.drawing.openEdgeTrace a.edge) (sector P ((rotation P).rot.symm a)) := by
  obtain ⟨⟨v,i⟩, he⟩ := (dartEquiv P).surjective ((rotation P).rot.symm a)
  have ha : dartEquiv P ⟨v,finRotate _ i⟩ = a := by
    rw [← rotation_dartEquiv, he, Equiv.apply_symm_apply]
  rw [← he, sector_dartEquiv, ← ha, dartEquiv_apply]
  exact (P v).right_incident i

theorem incident_iff_sectors (a : G.Dart) (f : TraceFace (A.drawing.trace G.edgeSet)) :
    TraceIncident (A.drawing.openEdgeTrace a.edge) f ↔
      f = sector P a ∨ f = sector P ((rotation P).rot.symm a) := by
  refine ⟨?_, fun h => h.elim (fun eq => eq.symm ▸ sector_incident P a)
    (fun eq => eq.symm ▸ predecessor_incident P a)⟩
  obtain ⟨⟨v,i⟩, rfl⟩ := (dartEquiv P).surjective a
  have hsymm : (rotation P).rot.symm (dartEquiv P ⟨v,i⟩) = dartEquiv P ⟨v, (finRotate _).symm i⟩ := by
    apply (rotation P).rot.injective
    rw [Equiv.apply_symm_apply, rotation_dartEquiv, Equiv.apply_symm_apply]
  rw [hsymm, sector_dartEquiv, sector_dartEquiv, dartEquiv_apply]
  exact (P v).incident_eq_sector

end PortOrders

end Finite

end FiveMinus.PlaneMap.RadialDrawing
