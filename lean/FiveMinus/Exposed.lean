module

public import FiveMinus.Book
public import FiveMinus.QuotientDrawing
public import FiveMinus.Chords

@[expose] public section

/-! Boundary positions exposed to one side of a book drawing admit
arbitrary noncrossing chord systems. -/
noncomputable section
namespace FiveMinus.Book
open SimpleGraph Finset
open scoped Classical
universe u
variable {D : Type u} {k : ℕ} {G : SimpleGraph D}

/-- No upper edge spans a boundary position. -/
structure Exposed (L : Layout G) (r : Fin k → D) : Prop where
  increasing : StrictMono (L.coord ∘ r)
  clear : ∀ {x y}, G.Adj x y → L.page x y = true → ∀ i,
    L.coord x < L.coord (r i) → L.coord (r i) < L.coord y → False

namespace Layout
variable (L : Layout G) (r : Fin k → D) (F : SimpleGraph (Fin k))

def addPage (a b : D) := if (F.map r).Adj a b then true else L.page a b

theorem addPage_eq {a b : D} (e : ¬(F.map r).Adj a b) : L.addPage r F a b = L.page a b := by
  simp [addPage, e]

def add (hr : Exposed L r) (hF : Chords F) : Layout (G ⊔ F.map r) where
  coord := L.coord
  page := L.addPage r F
  symm a b := by simp only [addPage, (F.map r).adj_comm b a, L.symm b a]
  uncrossed := by
    intro a c b d h k page ab bc cd
    change G.Adj a c ∨ (F.map r).Adj a c at h
    change G.Adj b d ∨ (F.map r).Adj b d at k
    by_cases ac : (F.map r).Adj a c
    · have he : L.addPage r F b d = true := page.symm.trans (by simp [addPage, ac])
      obtain ⟨_, i,j,ij,rfl,rfl⟩ := ac
      by_cases bd : (F.map r).Adj b d
      · obtain ⟨_,s,t,st,rfl,rfl⟩ := bd
        exact hF (hr.increasing.lt_iff_lt.mp ab) (hr.increasing.lt_iff_lt.mp bc)
          (hr.increasing.lt_iff_lt.mp cd) ij st
      · rw [L.addPage_eq _ _ bd] at he
        exact hr.clear (k.resolve_right bd) he j bc cd
    rw [L.addPage_eq _ _ ac] at page
    by_cases bd : (F.map r).Adj b d
    · have he : L.page a c = true := page.trans (by simp [addPage,bd])
      obtain ⟨_,s,t,st,rfl,rfl⟩ := bd
      exact hr.clear (h.resolve_right ac) he s ab bc
    rw [L.addPage_eq _ _ bd] at page
    exact L.uncrossed (h.resolve_right ac) (k.resolve_right bd) page ab bc cd

end Layout

variable {W : Type*} {J : SimpleGraph W} {p : D → W} {r : Fin k → D}

theorem augmented_branches (S : Branches G J p) (F : SimpleGraph (Fin k)) :
    Branches (G ⊔ F.map r) (J ⊔ F.map (p ∘ r)) p where
  onto := S.onto
  connected f hf := S.connected f fun x y e h => hf x y (Or.inl e) h
  lift := by
    intro x y xy
    rcases xy with h | ⟨ne,i,j,ij,rfl,rfl⟩
    · obtain ⟨a,b,e,rfl,rfl⟩ := S.lift h
      exact ⟨a,b,Or.inl e,rfl,rfl⟩
    · exact ⟨r i,r j,Or.inr ⟨fun h => ne (congrArg p h),i,j,ij,rfl,rfl⟩,rfl,rfl⟩

structure Frame (J : SimpleGraph W) (b : Fin k → W) where
  points : Type u
  [finite : Fintype points]
  graph : SimpleGraph points
  layout : Layout graph
  label : points → W
  branches : Branches graph J label
  slots : Fin k → points
  exposed : Exposed layout slots
  agree : label ∘ slots = b

attribute [instance] Frame.finite

theorem Frame.augment {b : Fin k → W} (B : Frame.{u} J b) (closed : ContractionClosed.{u})
    (F : SimpleGraph (Fin k)) (hF : Chords F) : (J ⊔ F.map b).IsPlanar := by
  rw [← B.agree]
  exact (augmented_branches (r := B.slots) B.branches F).planar closed
    ⟨(B.layout.add B.slots F B.exposed hF).drawing⟩

end FiveMinus.Book
