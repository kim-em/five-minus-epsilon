module

public import FiveMinus.ContractionDrawing
public import FiveMinus.ContractionPaths
public import FiveMinus.Planar

@[expose] public section

/-! Continuous plane drawings are closed under edge contraction. -/

noncomputable section

namespace FiveMinus.Contraction

open Function Metric Set SimpleGraph
open scoped Classical unitInterval

universe u

variable {V : Type u} {G : SimpleGraph V} {u v : V}

private abbrev Remaining (v : V) := {w : V // w ≠ v}

private def representative (G : SimpleGraph V) (u : V) {v : V}
    (a b : Remaining v) : V :=
  if a.val = u ∧ ¬ G.Adj u b.val then v else a.val

private theorem representative_eq_of_ne {a b : Remaining v} (ha : a.val ≠ u) :
    representative G u a b = a.val := by simp [representative, ha]

private theorem representative_adj_of_left {a b : Remaining v}
    (h : (G.contract u v).Adj a b) (ha : a.val = u) :
    G.Adj (representative G u a b) (representative G u b a) := by
  have hb : b.val ≠ u := fun hb => h.ne (Subtype.ext (ha.trans hb.symm))
  have e : G.Adj u b.val ∨ G.Adj v b.val := by
    rcases (contract_adj.mp h).2 with hadj | hadj | hadj
    · exact Or.inl (ha ▸ hadj)
    · exact Or.inr hadj.2
    · exact (hb hadj.1).elim
  rw [representative_eq_of_ne hb, representative]
  by_cases hab : G.Adj u b.val
  · simp [ha, hab]
  · simp only [ha, hab, not_false_eq_true, and_self]
    exact e.resolve_left hab

private theorem representative_adj {a b : Remaining v} (h : (G.contract u v).Adj a b) :
    G.Adj (representative G u a b) (representative G u b a) := by
  by_cases ha : a.val = u
  · exact representative_adj_of_left h ha
  by_cases hb : b.val = u
  · exact (representative_adj_of_left h.symm hb).symm
  rw [representative_eq_of_ne ha, representative_eq_of_ne hb]
  rcases (contract_adj.mp h).2 with e | e | e
  · exact e
  · exact (ha e.1).elim
  · exact (hb e.1).elim

private def mergeVertex (uv : G.Adj u v) (w : V) : Remaining v :=
  if h : w = v then ⟨u, uv.ne⟩ else ⟨w, h⟩

private theorem merge_representative (uv : G.Adj u v) (a b : Remaining v) :
    mergeVertex uv (representative G u a b) = a := by
  by_cases h : a.val = u ∧ ¬ G.Adj u b.val
  · exact Subtype.ext (by simp [representative, h, mergeVertex])
  · simp [representative, h, mergeVertex, a.property]

private theorem edge_eq_of_representative_eq (uv : G.Adj u v) {a b c e : Remaining v}
    (h : (representative G u a b = representative G u c e ∧
        representative G u b a = representative G u e c) ∨
      (representative G u a b = representative G u e c ∧
        representative G u b a = representative G u c e)) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have same {a b c e : Remaining v} (eq : representative G u a b = representative G u c e) :
      a = c := by
    simpa only [merge_representative] using congrArg (mergeVertex uv) eq
  exact h.imp (fun h => ⟨same h.1, same h.2⟩) (fun h => ⟨same h.1, same h.2⟩)

namespace BallPlacement

variable (p : BallPlacement G u v)

private def pos (a : Remaining v) : Plane :=
  if a.val = u then p.drawing.pos v else p.drawing.pos a.val

private theorem pos_injective : Injective p.pos := by
  intro a b eq
  by_cases ha : a.val = u <;> by_cases hb : b.val = u
  · exact Subtype.ext (ha.trans hb.symm)
  · exact (b.property ((p.drawing.pos.injective (by simpa [pos, ha, hb] using eq)).symm)).elim
  · exact (a.property (p.drawing.pos.injective (by simpa [pos, ha, hb] using eq))).elim
  · exact Subtype.ext (p.drawing.pos.injective (by simpa [pos, ha, hb] using eq))

private theorem pos_eq_representative {a b : Remaining v} (ha : a.val ≠ u) :
    p.pos a = p.drawing.pos (representative G u a b) := by
  simp [pos, ha, representative]

private def original {a b : Remaining v} (h : (G.contract u v).Adj a b) :
    Path (p.drawing.pos (representative G u a b)) (p.drawing.pos (representative G u b a)) :=
  p.drawing.arc (representative_adj h)

private theorem original_reverse {a b : Remaining v} (h : (G.contract u v).Adj a b) :
    p.original h.symm = (p.original h).symm := p.drawing.reverse _

private theorem representative_inside {a b : Remaining v} (ha : a.val = u) :
    p.drawing.pos (representative G u a b) ∈ ball (p.drawing.pos v) p.radius := by
  by_cases edge : G.Adj u b.val
  · simpa [representative, ha, edge] using p.source_inside
  · simpa [representative, ha, edge] using mem_ball_self (x := p.drawing.pos v) p.radius_pos

private def incident {a b : Remaining v} (h : (G.contract u v).Adj a b) (ha : a.val = u) :
    RadialSplice (p := p.drawing.pos v) p.radius (p.original h) := by
  have hb : b.val ≠ u := fun hb => h.ne (Subtype.ext (ha.trans hb.symm))
  apply radialSplice (p.drawing.simple _)
  · exact p.representative_inside ha
  · rw [representative_eq_of_ne hb]
    exact p.vertices_outside b.val hb b.property

private def incidentPath {a b : Remaining v} (h : (G.contract u v).Adj a b) (ha : a.val = u) :
    Path (p.pos a) (p.pos b) :=
  (p.incident h ha).path.cast (by simp [pos, ha])
    (p.pos_eq_representative (fun hb => h.ne (Subtype.ext (ha.trans hb.symm))))

private def arc {a b : Remaining v} (h : (G.contract u v).Adj a b) : Path (p.pos a) (p.pos b) :=
  if ha : a.val = u then p.incidentPath h ha
  else if hb : b.val = u then (p.incidentPath h.symm hb).symm
  else (p.original h).cast (p.pos_eq_representative ha) (p.pos_eq_representative hb)

private theorem arc_reverse {a b : Remaining v} (h : (G.contract u v).Adj a b) :
    p.arc h.symm = (p.arc h).symm := by
  by_cases ha : a.val = u <;> by_cases hb : b.val = u
  · exact (h.ne (Subtype.ext (ha.trans hb.symm))).elim
  · simp [arc, ha, hb]
  · simp [arc, ha, hb]
  · apply Path.ext
    funext t
    simp only [arc, ha, hb, dite_false]
    change p.original h.symm t = (p.original h).symm t
    rw [p.original_reverse h]

private theorem arc_injective {a b : Remaining v} (h : (G.contract u v).Adj a b) :
    Injective (p.arc h) := by
  unfold arc
  split_ifs with ha hb
  · exact (p.incident h ha).simple
  · exact (p.incident h.symm hb).simple.comp unitInterval.symm_bijective.injective
  · exact p.drawing.simple _

private def OriginalInterior {a b : Remaining v} (h : (G.contract u v).Adj a b) (z : Plane) : Prop :=
  ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ p.original h t = z

private theorem originalInterior_symm {a b : Remaining v} {h : (G.contract u v).Adj a b}
    {z : Plane} (hz : p.OriginalInterior h z) : p.OriginalInterior h.symm z := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hz
  refine ⟨unitInterval.symm t, ?_, ?_, ?_⟩
  · simpa using ht1
  · simpa using ht0
  · rw [p.original_reverse h]
    simp [Path.symm_apply]

private inductive ArcSupport {a b : Remaining v} (h : (G.contract u v).Adj a b) : Plane → Prop
  | old {z : Plane} : z ∈ range (p.original h) → z ∉ ball (p.drawing.pos v) p.radius →
      ArcSupport h z
  | radial {z exit : Plane} : (a.val = u ∨ b.val = u) →
      dist exit (p.drawing.pos v) = p.radius → p.OriginalInterior h exit →
      z ∈ range (Path.segment (p.drawing.pos v) exit) → ArcSupport h z

private theorem ArcSupport.symm {a b : Remaining v} {h : (G.contract u v).Adj a b}
    {z : Plane} (hz : p.ArcSupport h z) : p.ArcSupport h.symm z := by
  rcases hz with ⟨old, exterior⟩ | ⟨incident, circle, interior, radial⟩
  · exact .old (by simpa [p.original_reverse h, Path.symm_range] using old) exterior
  · exact .radial incident.symm circle (p.originalInterior_symm interior) radial

private theorem incident_support {a b : Remaining v} (h : (G.contract u v).Adj a b)
    (ha : a.val = u) {z : Plane} (hz : z ∈ range (p.incidentPath h ha)) : p.ArcSupport h z := by
  let s := p.incident h ha
  have hs : z ∈ range s.path := hz
  rcases s.range_sub hs with radial | ⟨t, ht, rfl⟩
  · exact .radial (Or.inl ha) s.exit_dist
      ⟨s.exit, ne_of_gt s.exit_pos, ne_of_lt s.exit_lt_one, rfl⟩ radial
  · exact .old (mem_range_self t) (s.tail_outside _ ht)

private theorem arc_support {a b : Remaining v} (h : (G.contract u v).Adj a b) {z : Plane}
    (hz : z ∈ range (p.arc h)) : p.ArcSupport h z := by
  unfold arc at hz
  split_ifs at hz with ha hb
  · exact p.incident_support h ha hz
  · rw [Path.symm_range] at hz
    exact (p.incident_support h.symm hb hz).symm p
  · obtain ⟨t, rfl⟩ := (show z ∈ range (p.original h) from hz)
    apply ArcSupport.old (mem_range_self t)
    have oldA := representative_eq_of_ne (G := G) (b := b) ha
    have oldB := representative_eq_of_ne (G := G) (b := a) hb
    exact fun interior => p.edges_outside (representative_adj h)
      (oldA.symm ▸ ha) (oldA.symm ▸ a.property) (oldB.symm ▸ hb) (oldB.symm ▸ b.property)
      t (ball_subset_closedBall interior)

private theorem pos_mem_arc (uv : G.Adj u v) {a b w : Remaining v}
    (h : (G.contract u v).Adj a b) (hw : p.pos w ∈ range (p.arc h)) : w = a ∨ w = b := by
  rcases p.arc_support h hw with ⟨old, exterior⟩ | ⟨incident, circle, _, radial⟩
  · by_cases center : w.val = u
    · exact (exterior (by simpa [pos, center] using mem_ball_self (x := p.drawing.pos v) p.radius_pos)).elim
    · have hv : p.drawing.pos w.val ∈ range (p.original h) := by simpa [pos, center] using old
      have same {a b : Remaining v} (eq : w.val = representative G u a b) : w = a := by
        have mapped := congrArg (mergeVertex uv) eq
        rw [merge_representative] at mapped
        simpa [mergeVertex, w.property] using mapped
      exact ((vertex_mem_arc p.drawing (representative_adj h)).mp hv).imp same same
  · by_cases center : w.val = u
    · exact incident.imp (fun h => Subtype.ext (center.trans h.symm))
        (fun h => Subtype.ext (center.trans h.symm))
    · obtain ⟨t, ht⟩ := radial
      have inside : p.pos w ∈ closedBall (p.drawing.pos v) p.radius := by
        rw [← ht, Metric.mem_closedBall, dist_segment_center, circle]
        exact mul_le_of_le_one_left p.radius_pos.le t.property.2
      exact (p.vertices_outside w.val center w.property (by simpa [pos, center] using inside)).elim

private theorem arc_clear (uv : G.Adj u v) {a b : Remaining v} (h : (G.contract u v).Adj a b)
    (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) (w : Remaining v) : p.arc h t ≠ p.pos w := by
  intro eq
  rcases p.pos_mem_arc uv h ⟨t, eq⟩ with rfl | rfl
  · exact h0 (p.arc_injective h (eq.trans (p.arc h).source.symm))
  · exact h1 (p.arc_injective h (eq.trans (p.arc h).target.symm))

private theorem old_endpoint {a b : Remaining v} {h : (G.contract u v).Adj a b} {t : I}
    (ht : t = 0 ∨ t = 1) (exterior : p.original h t ∉ ball (p.drawing.pos v) p.radius) :
    p.original h t = p.pos a ∨ p.original h t = p.pos b := by
  rcases ht with rfl | rfl
  · have source := (p.original h).source
    have ha : a.val ≠ u := fun ha => exterior (by rw [source]; exact p.representative_inside (b := b) ha)
    exact Or.inl (source.trans (p.pos_eq_representative (b := b) ha).symm)
  · have target := (p.original h).target
    have hb : b.val ≠ u := fun hb => exterior (by rw [target]; exact p.representative_inside (b := a) hb)
    exact Or.inr (target.trans (p.pos_eq_representative (b := a) hb).symm)

private theorem same_of_interior_eq (uv : G.Adj u v) {a b c e : Remaining v}
    {h : (G.contract u v).Adj a b} {k : (G.contract u v).Adj c e} {q : Plane}
    (interior : p.OriginalInterior h q) (old : q ∈ range (p.original k)) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  obtain ⟨t, ht0, ht1, ht⟩ := interior
  obtain ⟨s, hs⟩ := old
  exact edge_eq_of_representative_eq uv
    (p.drawing.disjoint (representative_adj h) (representative_adj k) t s ht0 ht1 (ht.trans hs.symm))

private theorem exit_of_radial_outside {q exit : Plane} (circle : dist exit (p.drawing.pos v) = p.radius)
    (radial : q ∈ range (Path.segment (p.drawing.pos v) exit))
    (exterior : q ∉ ball (p.drawing.pos v) p.radius) : q = exit := by
  obtain ⟨t, rfl⟩ := radial
  have exterior' : p.radius ≤ dist (Path.segment (p.drawing.pos v) exit t) (p.drawing.pos v) :=
    le_of_not_gt exterior
  rw [dist_segment_center, circle] at exterior'
  have ht : (1 : ℝ) ≤ (t : ℝ) :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using exterior') p.radius_pos
  have ht1 : t = 1 := Subtype.ext (t.property.2.antisymm ht)
  rw [ht1, Path.target]

private theorem arc_disjoint (uv : G.Adj u v) {a b c e : Remaining v}
    (h : (G.contract u v).Adj a b) (k : (G.contract u v).Adj c e) (s t : I)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (eq : p.arc h s = p.arc k t) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  let q := p.arc h s
  have left := p.arc_support h (show q ∈ range (p.arc h) from ⟨s, rfl⟩)
  have right := p.arc_support k (show q ∈ range (p.arc k) from ⟨t, eq.symm⟩)
  rcases left with ⟨old, exterior⟩ | ⟨incident, circle, interior, radial⟩
  · rcases right with ⟨old', _⟩ | ⟨_, circle, interior, radial⟩
    · by_contra distinct
      obtain ⟨i, hi⟩ := old
      obtain ⟨j, hj⟩ := old'
      have hEnd := eq_endpoint p.drawing (representative_adj h) (representative_adj k)
        (fun eq => distinct (edge_eq_of_representative_eq uv eq)) (hi.trans hj.symm)
      rcases p.old_endpoint hEnd (fun inside => exterior (hi ▸ inside)) with hpos | hpos
      · exact p.arc_clear uv h s hs0 hs1 a (hi.symm.trans hpos)
      · exact p.arc_clear uv h s hs0 hs1 b (hi.symm.trans hpos)
    · have atExit := p.exit_of_radial_outside circle radial exterior
      rcases p.same_of_interior_eq uv interior (atExit ▸ old) with same | same
      · exact Or.inl ⟨same.1.symm, same.2.symm⟩
      · exact Or.inr ⟨same.2.symm, same.1.symm⟩
  · rcases right with ⟨old, exterior⟩ | ⟨_, circle', interior', radial'⟩
    · have atExit := p.exit_of_radial_outside circle radial exterior
      exact p.same_of_interior_eq uv interior (atExit ▸ old)
    · obtain ⟨i, hi⟩ := radial
      obtain ⟨j, hj⟩ := radial'
      rcases segment_same_center p.radius_pos circle circle' (hi.trans hj.symm) with same | center
      · obtain ⟨t, _, _, ht⟩ := interior'
        exact p.same_of_interior_eq uv interior ⟨t, ht.trans same.symm⟩
      · have atCenter := hi.symm.trans center
        change p.arc h s = p.drawing.pos v at atCenter
        rcases incident with ha | hb
        · exact (p.arc_clear uv h s hs0 hs1 a (by simpa [pos, ha] using atCenter)).elim
        · exact (p.arc_clear uv h s hs0 hs1 b (by simpa [pos, hb] using atCenter)).elim

@[no_expose] def contractedDrawing (uv : G.Adj u v) : (G.contract u v).PlaneDrawing where
  pos := ⟨p.pos, p.pos_injective⟩
  arc := p.arc
  simple := p.arc_injective
  reverse := p.arc_reverse
  clear := p.arc_clear uv
  disjoint := p.arc_disjoint uv

end BallPlacement

end FiveMinus.Contraction

namespace SimpleGraph

universe u

/-- Contracting an edge of a finite graph preserves planarity defined by continuous arcs. -/
theorem IsPlanar.contract {V : Type u} [Finite V] {G : SimpleGraph V}
    (hp : G.IsPlanar) {a b : V} (h : G.Adj a b) : (G.contract a b).IsPlanar := by
  obtain ⟨d⟩ := hp
  obtain ⟨p⟩ := FiveMinus.Contraction.exists_ball_placement d h
  exact ⟨p.contractedDrawing h⟩

end SimpleGraph

namespace FiveMinus

universe u

theorem contractionClosed : ContractionClosed.{u} := by
  intro W inst G a b hp h
  exact hp.contract h

end FiveMinus
