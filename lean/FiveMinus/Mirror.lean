module

public import FiveMinus.Exposed

@[expose] public section

/-! Reverse the boundary order by reflecting a book drawing. -/
noncomputable section
namespace FiveMinus.Book
open SimpleGraph
open scoped Classical
universe u
variable {D W : Type*} {G : SimpleGraph D} {J : SimpleGraph W} {k : ℕ}

def Layout.flip (L : Layout G) : Layout G where
  coord := ⟨fun x => -L.coord x, fun _ _ h => L.coord.injective (neg_injective h)⟩
  page := L.page
  symm := L.symm
  uncrossed := by
    intro a c b d ac bd h ab bc cd
    exact L.uncrossed bd.symm ac.symm
      ((L.symm d b).trans (h.symm.trans (L.symm a c)))
      (neg_lt_neg_iff.mp cd) (neg_lt_neg_iff.mp bc) (neg_lt_neg_iff.mp ab)

def Frame.mirror {b : Fin k → W} (B : Frame.{u} J b) : Frame.{u} J (b ∘ Fin.rev) where
  points := B.points
  graph := B.graph
  layout := B.layout.flip
  label := B.label
  branches := B.branches
  slots := B.slots ∘ Fin.rev
  agree := by rw [← Function.comp_assoc, B.agree]
  exposed := by
    constructor
    · intro i j ij
      apply neg_lt_neg
      exact B.exposed.increasing (Fin.rev_lt_rev.mpr ij)
    · intro x y h e i a c
      exact B.exposed.clear h.symm ((B.layout.symm y x).trans e) i.rev
        (neg_lt_neg_iff.mp c) (neg_lt_neg_iff.mp a)
end FiveMinus.Book
