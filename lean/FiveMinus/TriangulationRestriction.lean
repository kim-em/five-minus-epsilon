module

public import FiveMinus.TriangulationRadial
public import FiveMinus.EulerProofFaces

@[expose] public section

/-! A subdrawing induced on selected vertices inherits the radial stars. -/

noncomputable section

namespace FiveMinus.PlaneMap.RadialDrawing

open Function Metric Set SimpleGraph
open scoped Classical unitInterval

variable {V W : Type*} {G : SimpleGraph V} (A : RadialDrawing G) (f : W ↪ V)

def mapDart (e : (G.comap f).Dart) : G.Dart := ⟨(f e.fst, f e.snd), e.adj⟩

theorem mapDart_injective : Injective (mapDart f : (G.comap f).Dart → G.Dart) := by
  intro a b h
  apply Dart.ext
  exact Prod.ext (f.injective (congrArg (fun d : G.Dart => d.fst) h))
    (f.injective (congrArg (fun d : G.Dart => d.snd) h))

def comapDrawing : (G.comap f).PlaneDrawing where
  pos := f.trans A.drawing.pos
  arc e := A.drawing.arc (SimpleGraph.comap_adj.mp e)
  simple e := A.drawing.simple (SimpleGraph.comap_adj.mp e)
  reverse e := A.drawing.reverse (SimpleGraph.comap_adj.mp e)
  clear e t h₀ h₁ w := A.drawing.clear (SimpleGraph.comap_adj.mp e) t h₀ h₁ (f w)
  disjoint e k s t h₀ h₁ he := by
    simpa using A.drawing.disjoint (SimpleGraph.comap_adj.mp e) (SimpleGraph.comap_adj.mp k) s t h₀ h₁ he

def comap : RadialDrawing (G.comap f) where
  drawing := A.comapDrawing f
  radius w := A.radius (f w)
  radius_pos w := A.radius_pos (f w)
  balls_disjoint h := A.balls_disjoint (f.injective.ne h)
  port e := A.port (mapDart f e)
  port_dist e := A.port_dist (mapDart f e)
  ports_distinct h he := mapDart_injective f (A.ports_distinct (congrArg f h) he)
  edge_ball e {z} h := A.edge_ball (mapDart f e) h
  offEdge_ball e {v} ha hb {z} he := A.offEdge_ball (mapDart f e) (f.injective.ne ha) (f.injective.ne hb) he
  trace_ball w z hz := by
    let d := A.comapDrawing f
    change z ∈ d.trace (G.comap f).edgeSet ↔ z = A.drawing.complexPos (f w) ∨
      ∃ e : (G.comap f).Dart, e.fst = w ∧
        z ∈ range (Path.segment (A.drawing.complexPos (f w)) (A.port (mapDart f e)))
    constructor
    · intro h
      rcases d.mem_trace.mp h with ⟨v, rfl⟩ | ⟨e, _, ⟨x, y, hxy, rfl, h⟩⟩
      · change A.drawing.complexPos (f v) ∈ ball (A.drawing.complexPos (f w)) (A.radius (f w)) at hz
        by_cases hv : v = w
        · exact Or.inl (congrArg (A.drawing.complexPos ∘ f) hv)
        · exact ((Set.disjoint_left.mp (A.balls_disjoint (f.injective.ne hv)))
            (mem_closedBall_self (A.radius_pos (f v)).le) (ball_subset_closedBall hz)).elim
      let e : (G.comap f).Dart := ⟨(x,y),hxy⟩
      have hr : z ∈ range (dartPath A.drawing (mapDart f e)) := h
      have select {a : (G.comap f).Dart} (ha : a.fst = w)
          (h : z ∈ range (dartPath A.drawing (mapDart f a))) :
          ∃ a : (G.comap f).Dart, a.fst = w ∧
            z ∈ range (Path.segment (A.drawing.complexPos (f w)) (A.port (mapDart f a))) := by
        subst w
        exact ⟨a, rfl, (A.edge_ball (mapDart f a) hz).mp h⟩
      by_cases hx : x = w
      · exact Or.inr (select hx hr)
      by_cases hy : y = w
      · have hs : z ∈ range (dartPath d e.symm) := by
          obtain ⟨t, ht⟩ := h
          refine ⟨unitInterval.symm t, (dartPath_symm_apply d e _).trans ?_⟩
          rw [unitInterval.symm_symm]
          exact ht
        exact Or.inr (select (a := e.symm) hy hs)
      · exact (A.offEdge_ball (mapDart f e) (f.injective.ne hx) (f.injective.ne hy) hr hz).elim
    · rintro (rfl | ⟨e, h, he⟩)
      · exact d.mem_trace.mpr (Or.inl ⟨w,rfl⟩)
      · subst w
        have hr := (A.edge_ball (mapDart f e) hz).mpr he
        exact d.mem_trace.mpr (Or.inr ⟨e.edge, e.edge_mem, e.fst, e.snd, e.adj, rfl, hr⟩)

@[simp] theorem comap_pos (w : W) : (A.comap f).drawing.complexPos w = A.drawing.complexPos (f w) := rfl

theorem comap_trace_subset : (A.comap f).drawing.trace (G.comap f).edgeSet ⊆
    A.drawing.trace G.edgeSet := by
  intro z hz
  rcases (A.comap f).drawing.mem_trace.mp hz with ⟨w, rfl⟩ | ⟨e, _, ⟨a,b,hab,rfl,hz⟩⟩
  · exact A.drawing.mem_trace.mpr (Or.inl ⟨f w,rfl⟩)
  · exact A.drawing.mem_trace.mpr (Or.inr ⟨s(f a,f b), SimpleGraph.comap_adj.mp hab,
      f a, f b, SimpleGraph.comap_adj.mp hab, rfl, hz⟩)

theorem face_carrierIn_subset_comap (g : TraceFace (A.drawing.trace G.edgeSet)) :
    g.carrierIn ⊆ (traceFaceMap (A.comap_trace_subset f) g).carrierIn := by
  intro z hz
  obtain ⟨h, hz⟩ := ConnectedComponents.mem_carrierIn_iff.mp hz
  exact ConnectedComponents.mem_carrierIn_iff.mpr
    ⟨compl_subset_compl.mpr (A.comap_trace_subset f) h, congrArg (traceFaceMap (A.comap_trace_subset f)) hz⟩

end FiveMinus.PlaneMap.RadialDrawing
