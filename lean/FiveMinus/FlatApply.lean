module

public import FiveMinus.FlatEdges
public import FiveMinus.FlatSiteRoom
public import FiveMinus.FlatSiteSphere
public import FiveMinus.FlatCollar
public import FiveMinus.CriticalDisc

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
open SimpleGraph Certificate Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
  {S : FlatSite P} (X : S.Exposure) (B : Chart P k m) (hs : M.SimpleEdges)
  {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)

def collar : (X.exterior B hs).Annulus.{u} := by
  refine RimExterior.Annulus.ofFaceWalk _ (X.front hs B) X.f
    (fun i => X.dis _ (by simpa only [X.front_dart_val] using B.facial i)) X.r (by decide) ?_ (S.label B)
    (S.branches B (X.cover hs)) ?_ (fun _ => rfl)
  · intro i t e
    apply Subtype.ext
    have eq : i + 1 = t := Fin.ext (by
      rw [Fin.val_add]
      change (i.val + 1) % 14 = t.val
      rw [e, Nat.mod_eq_of_lt t.isLt])
    exact (X.next i).trans (congrArg (fun j => (X.r j).val) eq)
  · intro i
    apply (S.decode B).injective
    rw [S.decode_label]
    change S.retained.vertexEmbedding (S.retained.map.tail ((X.front hs B).dart i)) = _
    rw [S.retained.vertexEmbedding_tail, X.front_dart_val]
    exact (B.rim i).symm

def hole (ho : Function.Injective o.b) (Q : Backing o.G o.b)
    (hm : 0 < m) (fit : 4 * (k + m) ≤ 3 * L) :
    FlatHole (d := B.decomp o ho Q hm fit) (s := B.graph.edgeFinset) o (Piece.whole B.graph.edgeFinset) where
  kept := S.piece B
  keepsRim := fun {_ _} e => ⟨mem_edgeFinset.mpr (show (S.keptGraph B).Adj _ _ from B.proper e),
    Sum.inl_injective.ne e.ne⟩
  exterior := X.exterior B hs
  outside_eq := rfl
  number := S.number B
  edges_eq := X.assembled B hs
  annulus := X.collar B hs
  backing := Q
  rimInj := ho
  edgeRoom := X.room B (S.keep B) (fun i => S.avoids B (.inr i))

end FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
