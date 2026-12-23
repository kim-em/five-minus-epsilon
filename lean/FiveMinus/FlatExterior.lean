module

public import FiveMinus.FlatNames
public import FiveMinus.FlatWitness

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite
open SimpleGraph Certificate
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
  (S : FlatSite P) (B : Chart P k m)

theorem outside (v : S.retained.map.Vertex) :
    S.retained.vertexEmbedding v ∉ Set.range S.core := by
  obtain ⟨d,rfl⟩ := S.retained.map.tail_surjective v
  exact d.property.1

def label (v : S.retained.map.Vertex) := (S.covers B (S.outside v)).choose

theorem decode_label (v) : S.decode B (S.label B v) = S.retained.vertexEmbedding v :=
  (S.covers B (S.outside v)).choose_spec

theorem label_adj {v w} (h : S.retained.map.underlyingGraph.Adj v w) :
    (S.keptGraph B).Adj (S.label B v) (S.label B w) := by
  change M.underlyingGraph.Adj (S.decode B (S.label B v)) (S.decode B (S.label B w))
  rw [S.decode_label,S.decode_label]
  exact S.retained.vertexHom.map_adj h

theorem branches (cov : ∀ x ∉ Set.range S.core, ∃ v, S.retained.vertexEmbedding v = x) :
    Branches S.retained.map.underlyingGraph (components (S.piece B).edges) (S.label B) := by
  change Branches _ (components (S.keptGraph B).edgeFinset) _
  rw [components,coe_edgeFinset,fromEdgeSet_edgeSet]
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := cov _ (S.avoids B x)
    exact ⟨v,(S.decode B).injective ((S.decode_label B v).trans hv)⟩
  · intro x y e
    obtain ⟨ne,d,hx,hy⟩ := (show M.underlyingGraph.Adj (S.decode B x) (S.decode B y) from e)
    let a : S.retained.Dart := ⟨d,⟨hx.symm ▸ S.avoids B x,hy.symm ▸ S.avoids B y⟩⟩
    have ha : S.retained.map.tail a ≠ S.retained.map.head a := fun t =>
      ne (hx.symm.trans ((congrArg S.retained.vertexEmbedding t).trans hy))
    exact ⟨_,_,⟨ha,a,rfl,rfl⟩,(S.decode B).injective ((S.decode_label B _).trans hx),
      (S.decode B).injective ((S.decode_label B _).trans hy)⟩
  · intro f _ v w he
    exact congrArg f (S.retained.vertexEmbedding.injective ((S.decode_label B v).symm.trans
      ((congrArg (S.decode B) he).trans (S.decode_label B w))))

namespace Exposure
variable {S} (X : S.Exposure)

def inner (i : Fin 14) := S.label B (S.retained.map.tail (X.r i.rev).val)

theorem inner_edge (hs : M.SimpleEdges) {i j} (e : (cycleGraph 14).Adj i j) :
    (S.keptGraph B).Adj (X.inner B i) (X.inner B j) := by
  have step (i j : Fin 14) (eq : i.rev + 1 = j.rev) :
      (S.keptGraph B).Adj (X.inner B i) (X.inner B j) := by
    apply S.label_adj
    have h := X.next i.rev
    rw [eq] at h
    have he := ((S.retained.map.tail_facePerm _).symm.trans (congrArg S.retained.map.tail h))
    exact ⟨fun t => (S.retained.simpleEdges hs).noLoop _ (t.trans he.symm),_,rfl,he⟩
  have aux : ∀ a b : Fin 14, (a-b).val = 1 → a.rev + 1 = b.rev := by decide
  exact (cycleGraph_adj'.mp e).elim (fun h => step i j (aux i j h))
    (fun h => (step j i (aux j i h)).symm)

def exterior (hs : M.SimpleEdges) : RimExterior k (cycleGraph 14) (Fin k ⊕ Fin (S.count B)) where
  outside := (S.piece B).fill
  inner := X.inner B
  innerEdges := fun {_ _} e => mem_edgeFinset.mpr (X.inner_edge B hs e)

end Exposure
end FiveMinus.PlaneMap.RotationSystem.FlatSite
