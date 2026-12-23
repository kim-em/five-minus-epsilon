module

public import FiveMinus.Drawing
public import FiveMinus.ContractionMotion

@[expose] public section

/-! Preparing a continuous drawing for contraction by bringing the two
endpoints into a ball disjoint from the nonincident part of the drawing. -/

noncomputable section

namespace FiveMinus.Contraction

open Function Metric Set SimpleGraph
open scoped unitInterval

universe u

abbrev Plane := ℝ × ℝ

variable {V : Type u} {G : SimpleGraph V}

theorem vertex_mem_arc (d : G.PlaneDrawing) {a b w : V} (h : G.Adj a b) :
    d.pos w ∈ range (d.arc h) ↔ w = a ∨ w = b := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases h0 : t = 0
    · exact Or.inl (d.pos.injective (by simpa [h0] using ht.symm))
    by_cases h1 : t = 1
    · exact Or.inr (d.pos.injective (by simpa [h1] using ht.symm))
    exact (d.clear h t h0 h1 w ht).elim
  · rintro (rfl | rfl)
    · exact ⟨0, (d.arc h).source⟩
    · exact ⟨1, (d.arc h).target⟩

theorem eq_endpoint (d : G.PlaneDrawing) {a b c e : V} (h : G.Adj a b) (k : G.Adj c e)
    (distinct : ¬ ((a = c ∧ b = e) ∨ (a = e ∧ b = c))) {s t : I}
    (eq : d.arc h s = d.arc k t) : s = 0 ∨ s = 1 := by
  by_contra! hst
  exact distinct (d.disjoint h k s t hst.1 hst.2 eq)

def drawingHomeomorph (d : G.PlaneDrawing) (e : Plane ≃ₜ Plane) : G.PlaneDrawing := by
  refine ⟨d.pos.trans e.toEquiv.toEmbedding, fun h => (d.arc h).map e.continuous,
    fun h => e.injective.comp (d.simple h), ?_, ?_, ?_⟩
  · intro a b h
    apply Path.ext
    funext t
    change e (d.arc h.symm t) = e (d.arc h (unitInterval.symm t))
    rw [d.reverse h]
    rfl
  · intro a b h t ht0 ht1 w eq
    exact d.clear h t ht0 ht1 w (e.injective eq)
  · intro a b c f h k s t hs0 hs1 eq
    exact d.disjoint h k s t hs0 hs1 (e.injective eq)

private abbrev OutsideVertex (u v : V) := {w : V // w ≠ u ∧ w ≠ v}

private abbrev OutsideEdge (G : SimpleGraph V) (u v : V) :=
  {f : V × V // G.Adj f.1 f.2 ∧ f.1 ≠ u ∧ f.1 ≠ v ∧ f.2 ≠ u ∧ f.2 ≠ v}

private def obstacle (d : G.PlaneDrawing) (u v : V) : Set Plane :=
  range (fun w : OutsideVertex u v => d.pos w.val) ∪
    ⋃ f : OutsideEdge G u v, range (d.arc f.property.1)

private theorem obstacle_closed [Finite V] (d : G.PlaneDrawing) (u v : V) :
    IsClosed (obstacle d u v) :=
  (finite_range _).isClosed.union (isClosed_iUnion_of_finite fun f =>
    (isCompact_range (d.arc f.property.1).continuous).isClosed)

private theorem edge_avoids_obstacle (d : G.PlaneDrawing) {u v : V} (uv : G.Adj u v) :
    ∀ t : I, d.arc uv t ∉ obstacle d u v := by
  intro t hit
  rcases hit with ⟨w, hw⟩ | hf
  · have incident := (vertex_mem_arc d uv).mp ⟨t, hw.symm⟩
    exact incident.elim w.property.1 w.property.2
  · obtain ⟨f, s, eq⟩ := mem_iUnion.mp hf
    have distinct : ¬ ((u = f.val.1 ∧ v = f.val.2) ∨ (u = f.val.2 ∧ v = f.val.1)) := by
      rintro (h | h)
      · exact f.property.2.1 h.1.symm
      · exact f.property.2.2.2.1 h.1.symm
    rcases eq_endpoint d uv f.property.1 distinct eq.symm with ht | ht
    · have h := (vertex_mem_arc d f.property.1).mp ⟨s, by simpa [ht] using eq⟩
      exact h.elim (fun he => f.property.2.1 he.symm) (fun he => f.property.2.2.2.1 he.symm)
    · have h := (vertex_mem_arc d f.property.1).mp ⟨s, by simpa [ht] using eq⟩
      exact h.elim (fun he => f.property.2.2.1 he.symm) (fun he => f.property.2.2.2.2 he.symm)

/-- Both endpoints lie inside the ball. Every remaining vertex and every
edge with both endpoints remaining lies outside the closed ball. -/
structure BallPlacement (G : SimpleGraph V) (u v : V) where
  drawing : G.PlaneDrawing
  radius : ℝ
  radius_pos : 0 < radius
  source_inside : drawing.pos u ∈ ball (drawing.pos v) radius
  vertices_outside : ∀ w : V, w ≠ u → w ≠ v →
    drawing.pos w ∉ closedBall (drawing.pos v) radius
  edges_outside : ∀ {a b : V} (h : G.Adj a b), a ≠ u → a ≠ v → b ≠ u → b ≠ v →
    ∀ t : I, drawing.arc h t ∉ closedBall (drawing.pos v) radius

theorem exists_ball_placement [Finite V] (d : G.PlaneDrawing) {u v : V} (uv : G.Adj u v) :
    Nonempty (BallPlacement G u v) := by
  let blocked := obstacle d u v
  have openClear : IsOpen blockedᶜ := (obstacle_closed d u v).isOpen_compl
  have centerClear : d.pos v ∈ blockedᶜ := by simpa using edge_avoids_obstacle d uv 1
  obtain ⟨r, hr, hball⟩ := exists_closed_ball_subset openClear centerClear
  obtain ⟨t, ht, htBall⟩ := exists_before_one_mem_ball (d.arc uv) hr
  let U := blockedᶜ \ {d.pos v}
  have hU : IsOpen U := openClear.sdiff isClosed_singleton
  let S := d.arc uv '' Iio (1 : I)
  have hS : IsPreconnected S := isPreconnected_Iio.image _ (d.arc uv).continuous.continuousOn
  have sub : S ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨edge_avoids_obstacle d uv s, ?_⟩
    intro h
    exact hs.ne (congrArg Subtype.val (d.simple uv ((mem_singleton_iff.mp h).trans (d.arc uv).target.symm)))
  have hu : d.pos u ∈ S := ⟨0, by change (0 : ℝ) < 1; norm_num, (d.arc uv).source⟩
  have hy : d.arc uv t ∈ S := ⟨t, ht, rfl⟩
  obtain ⟨e, move, fix⟩ := exists_homeomorph_eq_of_isPreconnected hU hS sub hu hy
  have fixBlocked (x : Plane) (hx : x ∈ blocked) : e x = x :=
    fix x (fun h => h.1 hx)
  have fixCenter := fix (d.pos v) (fun h => h.2 (mem_singleton _))
  refine ⟨⟨drawingHomeomorph d e, r, hr, ?_, ?_, ?_⟩⟩
  · change e (d.pos u) ∈ ball (e (d.pos v)) r
    rwa [move, fixCenter]
  · intro w hwu hwv
    have h : d.pos w ∈ blocked := Or.inl ⟨⟨w, hwu, hwv⟩, rfl⟩
    change e (d.pos w) ∉ closedBall (e (d.pos v)) r
    rw [fixBlocked _ h, fixCenter]
    exact fun inBall => hball inBall h
  · intro a b h hau hav hbu hbv s
    have h' : d.arc h s ∈ blocked := Or.inr (mem_iUnion.mpr ⟨⟨(a, b), h, hau, hav, hbu, hbv⟩,
      s, rfl⟩)
    change e (d.arc h s) ∉ closedBall (e (d.pos v)) r
    rw [fixBlocked _ h', fixCenter]
    exact fun inBall => hball inBall h'

end FiveMinus.Contraction
