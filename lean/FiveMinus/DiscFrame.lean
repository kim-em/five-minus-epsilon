module

public import FiveMinus.Exposed
public import FiveMinus.RimTraversal
public import FiveMinus.MapDrawing
public import FiveMinus.BoundaryOrder
public import FiveMinus.Recombine

@[expose] public section

/-! Each simple face provides a free side for the equality forests. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u v

namespace PlaneMap.RotationSystem.Front
variable {D : Type u} [Fintype D] {M : RotationSystem D} {k : ℕ} (P : M.Front k)

theorem exposed {T : M.Traversal} (h : P.StartsAt T) : Book.Exposed T.layout P.dart where
  increasing := by
    intro i j ij
    change (T.idx (P.dart i) : ℝ) < T.idx (P.dart j)
    rw [h.numbered,h.numbered]
    exact_mod_cast (show i.val < j.val from ij)
  clear := by
    intro x y xy page i xi iy
    change decide (T.rev x = y) = true at page
    change (T.idx x : ℝ) < T.idx (P.dart i) at xi
    norm_cast at xi
    rw [h.numbered] at xi
    let j : Fin k := ⟨T.idx x, xi.trans i.isLt⟩
    have eq : P.dart j = x := T.idx_inj (h.numbered j)
    have fix := h.fixed j (show T.idx x + 1 < k by omega)
    rw [eq, of_decide_eq_true page] at fix
    exact xy.ne fix.symm

def frame : Book.Frame.{u} M.underlyingGraph P.boundaryVertex := by
  let T := P.exists_traversal.choose
  exact ⟨D, T.graph, T.layout, M.tail, T.branches,
    P.dart, P.exposed P.exists_traversal.choose_spec, rfl⟩

end PlaneMap.RotationSystem.Front

namespace PlaneMap.RotationSystem.Disc
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem nc : (ordinary P.graph.edgeFinset).fill.NoCrossing := by
  let B : M.BoundaryOrder P.rimLength := ⟨P.dart,P.next_dart⟩
  apply B.noncrossing P.sphere P.number.toEmbedding _ (fun _ => rfl)
  intro i j h _
  apply P.graph_adj
  simpa [ordinary, Insert.fill] using h

end PlaneMap.RotationSystem.Disc

namespace Outside
variable {k : ℕ} {H : SimpleGraph (Fin k)} {W : Type v} [Fintype W] (o : Outside H W)

theorem augmented_le (F : SimpleGraph (Fin k)) :
    components (pairs o.b F.edgeFinset ∪ o.G.edgeFinset) ≤ o.G ⊔ F.map o.b := by
  intro x y h
  rcases mem_union.mp (show s(x,y) ∈ pairs o.b F.edgeFinset ∪ o.G.edgeFinset from h.1) with he | he
  · right
    obtain ⟨e, hF, eq⟩ := (mem_pairs _ _ _).mp he
    induction e using Sym2.ind with
    | mk i j =>
      have ij : F.Adj i j := by simpa using hF
      rcases Sym2.eq_iff.mp (show s(o.b i,o.b j) = s(x,y) from eq) with e | e
      · exact ⟨h.ne,i,j,ij,e⟩
      · exact ⟨h.ne,j,i,ij.symm,e.2,e.1⟩
  · left; simpa using he

def augmentation (B : Book.Frame.{u} o.G o.b) (closed : ContractionClosed.{u})
    (i : RimIndex H) : o.Augmentation i where
  edges := pairs o.b i.forest.edgeFinset
  planar := (B.augment closed i.forest i.chords).mono (o.augmented_le _)
  agrees _ _ := (matches_pairs _ _ _).trans (i.matches_forest _)

end Outside
end FiveMinus
