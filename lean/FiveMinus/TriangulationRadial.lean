module

public import FiveMinus.TriangulationClip

@[expose] public section

/-! Radial drawings in disjoint neighborhoods of the vertices. -/

noncomputable section

namespace FiveMinus.PlaneMap

open Function Metric Set SimpleGraph
open scoped Classical unitInterval

variable {V : Type*} {G : SimpleGraph V}

/-- Local straight segments of a drawing, with one port on a small circle
for each outgoing dart. -/
structure RadialDrawing (G : SimpleGraph V) where
  drawing : G.PlaneDrawing
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  balls_disjoint : ∀ {u v}, u ≠ v → Disjoint (closedBall (drawing.complexPos u) (radius u))
    (closedBall (drawing.complexPos v) (radius v))
  port : G.Dart → ℂ
  port_dist : ∀ e, dist (port e) (drawing.complexPos e.fst) = radius e.fst
  ports_distinct : ∀ {e f}, e.fst = f.fst → port e = port f → e = f
  edge_ball : ∀ (e : G.Dart) {z : ℂ}, z ∈ ball (drawing.complexPos e.fst) (radius e.fst) →
    (z ∈ range (dartPath drawing e) ↔ z ∈ range (Path.segment (drawing.complexPos e.fst) (port e)))
  offEdge_ball : ∀ (e : G.Dart) {v : V}, e.fst ≠ v → e.snd ≠ v → ∀ {z : ℂ},
    z ∈ range (dartPath drawing e) → z ∉ ball (drawing.complexPos v) (radius v)
  trace_ball : ∀ (v : V) {z : ℂ}, z ∈ ball (drawing.complexPos v) (radius v) →
    (z ∈ drawing.trace G.edgeSet ↔ z = drawing.complexPos v ∨
      ∃ e : G.Dart, e.fst = v ∧ z ∈ range (Path.segment (drawing.complexPos v) (port e)))

namespace VertexBalls

variable {d : G.PlaneDrawing} (B : VertexBalls d)

private def radial (e : G.Dart) : Path (d.complexPos e.fst) (B.port e) :=
  Path.segment _ _

private theorem radial_injective (e : G.Dart) : Injective (B.radial e) := by
  apply Path.segment_injective_of_ne
  intro eq
  have h := B.port_dist e
  rw [eq, _root_.dist_self] at h
  exact (B.positive e.fst).ne' h.symm

private theorem radial_closedBall (e : G.Dart) {z : ℂ} (hz : z ∈ range (B.radial e)) :
    z ∈ closedBall (d.complexPos e.fst) (B.r e.fst) := by
  obtain ⟨t, rfl⟩ := hz
  rw [Metric.mem_closedBall, show B.radial e = Path.segment _ _ from rfl,
    Contraction.dist_segment_center, B.port_dist e]
  exact mul_le_of_le_one_left (B.positive e.fst).le t.property.2

private theorem radial_on_circle (e : G.Dart) {z : ℂ} (hz : z ∈ range (B.radial e))
    (outside : z ∉ ball (d.complexPos e.fst) (B.r e.fst)) : z = B.port e := by
  obtain ⟨t, rfl⟩ := hz
  have h : B.r e.fst ≤ dist (B.radial e t) (d.complexPos e.fst) := le_of_not_gt outside
  rw [show B.radial e = Path.segment _ _ from rfl, Contraction.dist_segment_center, B.port_dist e] at h
  have h1 : (1 : ℝ) ≤ (t : ℝ) :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using h) (B.positive e.fst)
  have ht : t = 1 := Subtype.ext (t.property.2.antisymm h1)
  rw [ht, Path.target]

private def rawArc (e : G.Dart) : Path (d.complexPos e.fst) (d.complexPos e.snd) :=
  (B.radial e).trans ((B.middle e).trans (B.radial e.symm).symm)

private theorem rawArc_range (e : G.Dart) :
    range (B.rawArc e) = range (B.radial e) ∪ (range (B.middle e) ∪ range (B.radial e.symm)) := by
  unfold rawArc
  rw [Path.trans_range]
  apply congrArg (range (B.radial e) ∪ ·)
  exact (Path.trans_range (B.middle e) (B.radial e.symm).symm).trans
    (congrArg (range (B.middle e) ∪ ·) (Path.symm_range (B.radial e.symm)))

private theorem rawArc_injective (e : G.Dart) : Injective (B.rawArc e) := by
  let a := B.radial e
  let b := B.middle e
  let c := (B.radial e.symm).symm
  have hbc : Injective (b.trans c) := by
    refine Contraction.trans_injective (B.middle_injective e)
      ((B.radial_injective e.symm).comp unitInterval.symm_bijective.injective) ?_
    intro s t h
    exact B.radial_on_circle e.symm ⟨unitInterval.symm t, rfl⟩
      (h ▸ B.middle_outside e e.snd (mem_range_self s))
  refine Contraction.trans_injective (B.radial_injective e) hbc ?_
  intro s t h
  have ht := mem_range_self (f := b.trans c) t
  rw [Path.trans_range, show c = (B.radial e.symm).symm from rfl, Path.symm_range] at ht
  rcases ht with ht | ht
  · exact h ▸ B.radial_on_circle e (mem_range_self s)
      (h.symm ▸ B.middle_outside e e.fst ht)
  · exact ((Set.disjoint_left.mp (B.disjoint e.fst_ne_snd))
      (h ▸ B.radial_closedBall e (mem_range_self s)) (B.radial_closedBall e.symm ht)).elim

private theorem rawArc_range_symm (e : G.Dart) : range (B.rawArc e.symm) = range (B.rawArc e) := by
  rw [B.rawArc_range, B.rawArc_range, B.range_middle_symm]
  rw [congrArg (fun a => range (B.radial a)) e.symm_symm]
  ac_rfl

private theorem vertex_of_radial (e : G.Dart) {v : V}
    (h : d.complexPos v ∈ range (B.radial e)) : v = e.fst := by
  by_contra hne
  exact B.vertexOutside hne (B.radial_closedBall e h)

private theorem vertex_not_mem_middle (e : G.Dart) (v : V) :
    d.complexPos v ∉ range (B.middle e) := by
  intro h
  obtain ⟨t, h0, h1, h⟩ := B.middle_interior e h
  exact d.clear e.adj t h0 h1 v (Complex.equivRealProdCLM.symm.injective h)

private theorem vertex_of_rawArc (e : G.Dart) {v : V}
    (h : d.complexPos v ∈ range (B.rawArc e)) : v = e.fst ∨ v = e.snd := by
  rw [B.rawArc_range] at h
  exact h.imp (B.vertex_of_radial e) (fun h => h.elim
    (fun h => (B.vertex_not_mem_middle e v h).elim) (B.vertex_of_radial e.symm))

private theorem edges_eq_of_old_interiors {e f : G.Dart} {s t : I} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h : dartPath d e s = dartPath d f t) : e.edge = f.edge :=
  Sym2.eq_iff.mpr (d.disjoint e.adj f.adj s t h0 h1 (Complex.equivRealProdCLM.symm.injective h))

private theorem edges_eq_of_middle_meet {e f : G.Dart} {z : ℂ}
    (he : z ∈ range (B.middle e)) (hf : z ∈ range (B.middle f)) : e.edge = f.edge := by
  obtain ⟨s, hs0, hs1, hs⟩ := B.middle_interior e he
  obtain ⟨t, _, _, ht⟩ := B.middle_interior f hf
  exact edges_eq_of_old_interiors hs0 hs1 (hs.trans ht.symm)

private theorem edges_eq_of_middle_radial {e f : G.Dart} {z : ℂ}
    (he : z ∈ range (B.middle e)) (hf : z ∈ range (B.radial f)) : e.edge = f.edge := by
  have htip := B.radial_on_circle f hf (B.middle_outside e f.fst he)
  obtain ⟨s, hs0, hs1, hs⟩ := B.middle_interior e he
  exact edges_eq_of_old_interiors hs0 hs1 (hs.trans htip)

private theorem edges_eq_or_center_of_radial_meet {e f : G.Dart} {z : ℂ}
    (he : z ∈ range (B.radial e)) (hf : z ∈ range (B.radial f)) :
    e.edge = f.edge ∨ z = d.complexPos e.fst := by
  by_cases same : e.fst = f.fst
  · obtain ⟨s, hs⟩ := he
    obtain ⟨t, ht⟩ := hf
    change Path.segment (d.complexPos e.fst) (B.port e) s = z at hs
    change Path.segment (d.complexPos f.fst) (B.port f) t = z at ht
    have hd := B.port_dist f
    rw [← same] at ht hd
    rcases Contraction.segment_same_center (B.positive e.fst) (B.port_dist e) hd
      (hs.trans ht.symm) with port | center
    · exact Or.inl (congrArg Dart.edge (B.port_injective_fst same port))
    · exact Or.inr (hs.symm.trans center)
  · exact ((Set.disjoint_left.mp (B.disjoint same)) (B.radial_closedBall e he) (B.radial_closedBall f hf)).elim

private theorem edges_eq_or_vertex_of_rawArc_meet {e f : G.Dart} {z : ℂ}
    (he : z ∈ range (B.rawArc e)) (hf : z ∈ range (B.rawArc f)) :
    e.edge = f.edge ∨ ∃ v : V, z = d.complexPos v := by
  rw [B.rawArc_range] at he hf
  have middleRadials {e f : G.Dart} (hm : z ∈ range (B.middle e))
      (hr : z ∈ range (B.radial f) ∪ range (B.radial f.symm)) : e.edge = f.edge :=
    hr.elim (B.edges_eq_of_middle_radial hm) (fun h => (B.edges_eq_of_middle_radial hm h).trans f.edge_symm)
  have twoRadials {e f : G.Dart} (h₁ : z ∈ range (B.radial e)) (h₂ : z ∈ range (B.radial f)) :
      e.edge = f.edge ∨ ∃ v : V, z = d.complexPos v :=
    (B.edges_eq_or_center_of_radial_meet h₁ h₂).imp id (fun h => ⟨e.fst, h⟩)
  rcases he with he | he | he <;> rcases hf with hf | hf | hf
  · exact twoRadials he hf
  · exact Or.inl (B.edges_eq_of_middle_radial hf he).symm
  · exact (twoRadials he hf).imp (fun h => h.trans f.edge_symm) id
  · exact Or.inl (middleRadials he (Or.inl hf))
  · exact Or.inl (B.edges_eq_of_middle_meet he hf)
  · exact Or.inl (middleRadials he (Or.inr hf))
  · exact (twoRadials he hf).imp (fun h => e.edge_symm.symm.trans h) id
  · exact Or.inl (middleRadials hf (Or.inr he)).symm
  · exact (twoRadials he hf).imp (fun h => e.edge_symm.symm.trans (h.trans f.edge_symm)) id

private def redrawArc [LinearOrder V] (e : G.Dart) : Path (d.complexPos e.fst) (d.complexPos e.snd) :=
  if e.fst < e.snd then B.rawArc e else (B.rawArc e.symm).symm

private theorem redrawArc_lt [LinearOrder V] (e : G.Dart) (h : e.fst < e.snd) :
    B.redrawArc e = B.rawArc e := ite_eq_left h

private theorem redrawArc_gt [LinearOrder V] (e : G.Dart) (h : e.snd < e.fst) :
    B.redrawArc e = (B.rawArc e.symm).symm := ite_eq_right h.asymm

private theorem redrawArc_reverse [LinearOrder V] (e : G.Dart) :
    B.redrawArc e.symm = (B.redrawArc e).symm := by
  rcases lt_or_gt_of_ne e.fst_ne_snd with he | he
  · rw [B.redrawArc_gt e.symm he, B.redrawArc_lt e he]
    rfl
  · rw [B.redrawArc_lt e.symm he, B.redrawArc_gt e he]
    exact (Path.symm_symm (B.rawArc e.symm)).symm

private theorem redrawArc_range [LinearOrder V] (e : G.Dart) :
    range (B.redrawArc e) = range (B.rawArc e) := by
  rcases lt_or_gt_of_ne e.fst_ne_snd with he | he
  · rw [B.redrawArc_lt e he]
  · rw [B.redrawArc_gt e he]
    exact (Path.symm_range (B.rawArc e.symm)).trans (B.rawArc_range_symm e)

private theorem redrawArc_injective [LinearOrder V] (e : G.Dart) : Injective (B.redrawArc e) := by
  rcases lt_or_gt_of_ne e.fst_ne_snd with he | he
  · rw [B.redrawArc_lt e he]; exact B.rawArc_injective e
  · rw [B.redrawArc_gt e he]; exact (B.rawArc_injective e.symm).comp unitInterval.symm_bijective.injective

private theorem clear_redrawArc [LinearOrder V] (e : G.Dart) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1)
    (v : V) : B.redrawArc e t ≠ d.complexPos v := by
  intro he
  have hm : d.complexPos v ∈ range (B.rawArc e) := B.redrawArc_range e ▸ ⟨t, he⟩
  rcases B.vertex_of_rawArc e hm with hv | hv
  · exact h0 (B.redrawArc_injective e (he.trans (hv ▸ (B.redrawArc e).source.symm)))
  · exact h1 (B.redrawArc_injective e (he.trans (hv ▸ (B.redrawArc e).target.symm)))

private def redraw [LinearOrder V] : G.PlaneDrawing where
  pos := d.pos
  arc {a b} h := ((B.redrawArc ⟨(a,b), h⟩).map Complex.equivRealProdCLM.continuous).cast
    (by simp [SimpleGraph.PlaneDrawing.complexPos]) (by simp [SimpleGraph.PlaneDrawing.complexPos])
  simple {a b} h := Complex.equivRealProdCLM.injective.comp (B.redrawArc_injective ⟨(a,b), h⟩)
  reverse {a b} h := by
    apply Path.ext
    funext t
    have hr := congrArg (fun p : Path (d.complexPos b) (d.complexPos a) => Complex.equivRealProdCLM (p t))
      (B.redrawArc_reverse ⟨(a,b), h⟩)
    exact hr
  clear {a b} h t h0 h1 v he := by
    change Complex.equivRealProdCLM (B.redrawArc ⟨(a,b), h⟩ t) = d.pos v at he
    exact B.clear_redrawArc ⟨(a,b), h⟩ t h0 h1 v (Complex.equivRealProdCLM.injective
      (he.trans (Complex.equivRealProdCLM.apply_symm_apply _).symm))
  disjoint {a b c e} h k s t h0 h1 eq := by
    let left : G.Dart := ⟨(a,b), h⟩
    let right : G.Dart := ⟨(c,e), k⟩
    have oldEq : B.redrawArc left s = B.redrawArc right t := Complex.equivRealProdCLM.injective eq
    have hl : B.redrawArc left s ∈ range (B.rawArc left) := B.redrawArc_range left ▸ mem_range_self s
    have hr : B.redrawArc left s ∈ range (B.rawArc right) := B.redrawArc_range right ▸ ⟨t, oldEq.symm⟩
    rcases B.edges_eq_or_vertex_of_rawArc_meet hl hr with edge | ⟨v, hv⟩
    · exact Sym2.eq_iff.mp edge
    · exact (B.clear_redrawArc left s h0 h1 v hv).elim

private theorem redraw_pos [LinearOrder V] (v : V) : B.redraw.complexPos v = d.complexPos v := rfl

private theorem redraw_dartPath [LinearOrder V] (e : G.Dart) (t : I) :
    dartPath B.redraw e t = B.redrawArc e t := Complex.equivRealProdCLM.symm_apply_apply _

private theorem redraw_range [LinearOrder V] (e : G.Dart) :
    range (dartPath B.redraw e) = range (B.rawArc e) := by
  have h : (dartPath B.redraw e : I → ℂ) = B.redrawArc e := funext (B.redraw_dartPath e)
  rw [h, B.redrawArc_range]

private theorem radial_mem_ball_iff [LinearOrder V] (e : G.Dart) {z : ℂ}
    (h : z ∈ ball (d.complexPos e.fst) (B.r e.fst)) :
    z ∈ range (dartPath B.redraw e) ↔ z ∈ range (B.radial e) := by
  rw [B.redraw_range, B.rawArc_range]
  refine ⟨?_, Or.inl⟩
  rintro (left | middle | right)
  · exact left
  · exact (B.middle_outside e e.fst middle h).elim
  · exact ((Set.disjoint_left.mp (B.disjoint e.fst_ne_snd)) (ball_subset_closedBall h)
      (B.radial_closedBall e.symm right)).elim

private theorem offEdge_mem_ball [LinearOrder V] (e : G.Dart) {v : V} (ha : e.fst ≠ v) (hb : e.snd ≠ v)
    {z : ℂ} (hz : z ∈ range (dartPath B.redraw e)) : z ∉ ball (d.complexPos v) (B.r v) := by
  rw [B.redraw_range, B.rawArc_range] at hz
  rcases hz with left | middle | right
  · exact fun h => Set.disjoint_left.mp (B.disjoint ha) (B.radial_closedBall e left) (ball_subset_closedBall h)
  · exact B.middle_outside e v middle
  · exact fun h => Set.disjoint_left.mp (B.disjoint hb) (B.radial_closedBall e.symm right) (ball_subset_closedBall h)

private theorem trace_mem_ball_iff [LinearOrder V] (v : V) {z : ℂ}
    (h : z ∈ ball (d.complexPos v) (B.r v)) :
    z ∈ B.redraw.trace G.edgeSet ↔ z = d.complexPos v ∨
      ∃ e : G.Dart, e.fst = v ∧ z ∈ range (Path.segment (d.complexPos v) (B.port e)) := by
  constructor
  · rintro hz
    rcases B.redraw.mem_trace.mp hz with ⟨w, rfl⟩ | ⟨f, _, ⟨a, b, hab, rfl, hz⟩⟩
    · by_cases hw : w = v
      · exact Or.inl (congrArg d.complexPos hw)
      · exact (B.vertexOutside hw (ball_subset_closedBall h)).elim
    let e : G.Dart := ⟨(a,b), hab⟩
    have hz' : z ∈ range (dartPath B.redraw e) := hz
    rw [B.redraw_range, B.rawArc_range] at hz'
    have select {e : G.Dart} (he : z ∈ range (B.radial e)) : ∃ e : G.Dart, e.fst = v ∧
        z ∈ range (Path.segment (d.complexPos v) (B.port e)) := by
      have hv : e.fst = v := by
        by_contra hne
        exact (Set.disjoint_left.mp (B.disjoint hne)) (B.radial_closedBall e he) (ball_subset_closedBall h)
      refine ⟨e, hv, ?_⟩
      rw [← hv]
      exact he
    rcases hz' with left | middle | right
    · exact Or.inr (select left)
    · exact (B.middle_outside e v middle h).elim
    · exact Or.inr (select right)
  · rintro (rfl | ⟨e, he, hz⟩)
    · exact B.redraw.mem_trace.mpr (Or.inl ⟨v, rfl⟩)
    have radial : z ∈ range (B.radial e) := by
      change z ∈ range (Path.segment (d.complexPos e.fst) (B.port e))
      rw [he]
      exact hz
    have path : z ∈ range (dartPath B.redraw e) := by rw [B.redraw_range, B.rawArc_range]; exact Or.inl radial
    exact B.redraw.mem_trace.mpr (Or.inr ⟨e.edge, e.edge_mem, e.fst, e.snd, e.adj, rfl, path⟩)

end VertexBalls

theorem exists_radialDrawing [Finite V] (d : G.PlaneDrawing) : Nonempty (RadialDrawing G) := by
  let := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨B⟩ := exists_vertexBalls d
  exact ⟨⟨B.redraw, B.r, B.positive, B.disjoint, B.port, B.port_dist, B.port_injective_fst,
    B.radial_mem_ball_iff, B.offEdge_mem_ball, B.trace_mem_ball_iff⟩⟩

end FiveMinus.PlaneMap
