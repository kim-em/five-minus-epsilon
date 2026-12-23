module

public import FiveMinus.TestHost
public import FiveMinus.Regions

@[expose] public section

/-! All smaller tests drawable in a bounded region are admissible. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Finset
open scoped Classical
universe u
variable {D V : Type u} [Fintype D] [Fintype V] {G : SimpleGraph V} {M : RotationSystem D}

theorem Disc.drawn (P : M.Disc) : Drawn.{u} P.graph Sum.inl := by
  let B : M.BoundaryOrder P.rimLength := ⟨P.dart,P.next_dart⟩
  have hd : Drawn.{u} M.underlyingGraph (M.tail ∘ P.dart) :=
    ⟨⟨P.front.frame⟩, B.crossFree P.sphere⟩
  exact hd.restrict P.number.toEmbedding (fun _ => rfl) le_rfl

theorem Disc.pieceDrawn (P : M.Disc) (p : Piece P.graph.edgeFinset) :
    Drawn.{u} (components p.edges) Sum.inl := by
  apply P.drawn.restrict p.emb (fun _ => rfl)
  intro x y h
  exact mem_edgeFinset.mp (p.sub ((mem_pairs _ _ _).mpr ⟨s(x,y),h.1,rfl⟩))

namespace Regions
variable (h : M.Sphere) (d : M.Regions)
    (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : ∀ f, M.perimeter f = 3)
    (small : n h d ≤ N) (pos : 0 < m h d)
    (p : Piece (disc h d).graph.edgeFinset)
    (w : Witness h d simple e hp closed eu tri small pos p)

include tri small in
theorem budget (hk : k h d ≤ K) : 4 * (k h d + p.order) ≤ 3 * L := by
  have ho : p.order ≤ m h d := by
    simpa only [m,Fintype.card_fin] using Fintype.card_le_of_embedding p.inclusion
  have eq := triangles h d tri
  have c : 2 * K ≤ N := by decide
  rw [L_eq]
  omega

abbrev eval := w.starEvaluation (decomposition h d simple e hp closed eu tri small pos)

theorem admitTest (hk : k h d ≤ K) (t : NamedTest (Fin (k h d) ⊕ Fin p.order))
    (ht : t.Hosted.{u} Sum.inl) (lt : t.live ⊂ univ) :
    (eval h d simple e hp closed eu tri small pos p w).admissible t := by
  let C := d.2.1
  let i := d.2.2
  refine ht.admit (C.outside h i) (C.oppositeFrame h i) (C.oppositeBoundary h i).injective
    closed eu (disc h d).length (budget h d tri small p hk) ?_ lt
  have eq := Fintype.card_congr (C.combine h i)
  rw [Fintype.card_sum,Fintype.card_fin] at eq
  have ho := Fintype.card_le_of_embedding p.inclusion
  rw [Fintype.card_fin,Fintype.card_fin] at ho
  exact (Nat.add_le_add_left ho _).trans_eq (eq.trans (Fintype.card_congr e.toEquiv))

end Regions
end FiveMinus.PlaneMap.RotationSystem
