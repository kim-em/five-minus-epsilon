module

public import FiveMinus.SmallPiece
public import FiveMinus.DiscTests

@[expose] public section
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Finset
open scoped Classical
universe u
variable {D V : Type u} [Fintype D] [Fintype V] {G : SimpleGraph V} {M : RotationSystem D}
namespace Regions
variable (h : M.Sphere) (d : M.Regions)
    (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : ∀ f, M.perimeter f = 3)
    (small : n h d ≤ N) (pos : 0 < m h d)
    (p : Piece (disc h d).graph.edgeFinset)
    (w : Witness h d simple e hp closed eu tri small pos p)

include w in
theorem degree (hk : k h d ≤ K) (col : G.Coloring (Fin 5)) (v : Fin p.order) :
    5 ≤ ((NamedTest.ofGraph (components p.edges) univ).neighbors (.inr v)).card := by
  have crit := w.rootedCritical_of_colouring (decomposition h d simple e hp closed eu tri small pos) col
  apply crit.degree_ge_five (mem_univ _)
  · change Sum.inr v ∉ univ.image (Sum.inl : Fin (k h d) → Fin (k h d) ⊕ Fin p.order)
    simp
  · have g := ((disc h d).pieceDrawn p).support (fun _ => mem_univ _)
    exact (NamedTest.hosted_graph g).canRepeat (fun _ => by simp) (mem_univ _)
      (components p.edges).irrefl (subset_univ _) (admitTest h d simple e hp closed eu tri small pos p w hk)

include w in
theorem singleton (hk : k h d ≤ K) (col : G.Coloring (Fin 5)) (one : p.order = 1) :
    2 ≤ Area.defect (k h d) p.order p.edges.card := by
  let v : Fin p.order := ⟨0,by omega⟩
  have he : k h d + 5 ≤ p.edges.card := count_spokes w.rim (disc h d).length v
    (degree h d simple e hp closed eu tri small pos p w hk col v)
  have hr : (k h d : ℚ) + 5 ≤ p.edges.card := by exact_mod_cast he
  unfold Area.defect
  have ho : (p.order : ℚ) = 1 := by exact_mod_cast one
  rw [ho]
  push_cast
  linarith
end Regions
end FiveMinus.PlaneMap.RotationSystem
