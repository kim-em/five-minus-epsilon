module

public import FiveMinus.ChartJoin
public import FiveMinus.ChargesSplitAccounting
public import FiveMinus.PlaneMapRealise

@[expose] public section

/-! A critical disc carries an actual exterior drawing and a normalized
separating functional for its full edge set. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

def Disc.Critical : Prop :=
  M.SimpleEdges ∧ ∃ (k m : ℕ) (B : Chart P k m) (W : Type u) (_inst : Fintype W)
    (o : Outside (cycleGraph k) W) (ho : Function.Injective o.b) (Q : Backing o.G o.b)
    (hm : 0 < m) (fit : 4 * (k + m) ≤ 3 * L),
    Nonempty ((B.decomp o ho Q hm fit).Witness B.graph.edgeFinset rfl
      (Piece.whole B.graph.edgeFinset))

def Disc.Larger : Prop :=
  2 ≤ P.order → 283 / 100 + Area.rho * P.order ≤
    Area.discountedDefect P.rimLength P.order M.edgeCount P.longInnerFaces

def SmallerDiscs (e : ℕ) : Prop :=
  ∀ {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc),
    M.edgeCount < e → P.Critical → P.Larger

def Disc.LocalStep : Prop :=
  P.Critical → SmallerDiscs.{u} M.edgeCount → P.Larger

theorem all_larger
    (step : ∀ {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc), P.LocalStep)
    (crit : P.Critical) : P.Larger := by
  suffices ∀ e, SmallerDiscs.{u} e from this _ P (Nat.lt_succ_self _) crit
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro D inst M P he h
    exact step P h (ih _ he)

def criticalClass : CriticalClass where
  member k m e f := 2 ≤ m → 283 / 100 + Area.rho * m ≤ Area.discountedDefect k m e f
  localData _ _ _ _ h hm _ bad := not_lt_of_ge (h hm) bad

end FiveMinus.PlaneMap.RotationSystem
