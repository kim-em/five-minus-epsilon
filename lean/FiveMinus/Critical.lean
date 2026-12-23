module

public import FiveMinus.Single
public import FiveMinus.Discharge
public import FiveMinus.Area

@[expose] public section

/-! Critical classes and the marked-vertex coverage condition used in area induction. -/
noncomputable section
namespace FiveMinus
open Discharge
open scoped Classical

def Covered {V O F : Type} [Fintype V] [Fintype O] [Fintype F]
    (C : DiscCounts V O F) : Prop := (Finset.univ : Finset V) ⊆
    (C.marked ∪ (C.marked.biUnion C.neighbors \ C.marked)) ∪
      (C.marked.biUnion C.neighbors \ C.marked).biUnion C.neighbors

/-- The class can contain all critical discs on all rims, including the
ones made by identification, which need not be subdiscs of the input. -/
structure CriticalClass where
  member : ℕ → ℕ → ℕ → ℕ → Prop
  localData : ∀ k m e f, member k m e f → 2 ≤ m →
    (∀ k' m' e' f', e' < e → member k' m' e' f' → 2 ≤ m' →
      283 / 100 + Area.rho * m' ≤ Area.discountedDefect k' m' e' f') →
    Area.discountedDefect k m e f < 283 / 100 + Area.rho * m →
      False

open Area in
theorem CriticalClass.bound (c : CriticalClass) {k m e f : ℕ}
    (h : c.member k m e f) (hm : 2 ≤ m) :
    283 / 100 + rho * m ≤ discountedDefect k m e f := by
  induction e using Nat.strongRecOn generalizing k m f with
  | ind e ih =>
    by_contra! bad
    exact c.localData k m e f h hm (fun _ _ e' _ lt => ih e' lt) bad

open Area in
def CriticalClass.upgrade (c : CriticalClass) {D : Type*} {n k m : D → ℕ} {d : D}
    (s : Skeleton n k m d)
    (h : c.member (k d) s.order s.edges (longFaceCount k s.face)) :
    CriticalSkeleton n k m d where
  toSkeleton := s
  area_bound := c.bound h

end FiveMinus
