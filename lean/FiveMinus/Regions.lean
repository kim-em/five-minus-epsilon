module

public import FiveMinus.JoinedCut
public import FiveMinus.Separator

@[expose] public section

/-! All oriented cycle cuts of a single triangulated sphere. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph
open scoped Classical
universe u
variable {D V : Type u} [Fintype D] [Fintype V]
  {M : RotationSystem D} {G : SimpleGraph V}

abbrev Regions (M : RotationSystem D) := Σ k : ℕ, M.Cycle (Fin k) × Fin k

namespace Regions
variable (h : M.Sphere) (d : M.Regions)
abbrev side := d.2.1.leftSide d.2.2
abbrev disc := d.2.1.leftDisc h d.2.2
def n := (disc h d).area
def k := (disc h d).rimLength
def m := (disc h d).order

theorem perimeter : k h d = d.1 := by
  exact (d.2.1.leftSide_perimeter d.2.2).trans (Fintype.card_fin _)

theorem triangles (tri : ∀ f, M.perimeter f = 3) : n h d + 2 = 2 * m h d + k h d :=
  (disc h d).triangulated_area (d.2.1.leftDisc_triangulated h d.2.2 tri)

def SplitAll : Prop := ∀ d : M.Regions, N < n h d → SeparatorStep (n h) (k h) d

variable (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : ∀ f, M.perimeter f = 3)
    (small : n h d ≤ N) (pos : 0 < m h d)

abbrev decomposition := d.2.1.decompose h d.2.2 simple e hp closed eu
  (d.2.1.leftDisc_triangulated h d.2.2 tri) small pos

theorem lengthPositive : 0 < L := by rw [L_eq]; omega

private theorem power_bound {a b r : ℕ} (h : a ≤ b) (e : r = 4 ^ b) : 4 ^ a ≤ r :=
  (Nat.pow_le_pow_right (show 0 < 4 by decide) h).trans_eq e.symm

theorem dim (hk : k h d ≤ K) : 4 ^ k h d ≤ R := by
  exact power_bound hk R_eq

variable (c : G.Coloring (Fin 5)) (hk : k h d ≤ K)

abbrev patch : Patch G L R :=
  (decomposition h d simple e hp closed eu tri small pos).allPatch closed
    lengthPositive (dim h d hk) c

theorem full : (patch h d simple e hp closed eu tri small pos c hk).Full :=
  (decomposition h d simple e hp closed eu tri small pos).full closed
    lengthPositive (dim h d hk) id c


abbrev Witness (p : Piece (disc h d).graph.edgeFinset) :=
  (decomposition h d simple e hp closed eu tri small pos).Witness
    (disc h d).graph.edgeFinset rfl p

def Realise (C : CriticalClass) : Prop :=
  ∀ d : M.Regions, ∀ hs : n h d ≤ N, k h d ≤ K → ∀ hm : 0 < m h d,
    ∀ p : Piece (disc h d).graph.edgeFinset,
    Witness h d simple e hp closed eu tri hs hm p →
    ∃ sk : Area.Skeleton (n h) (k h) (m h) d,
      C.member (k h d) sk.order sk.edges (Area.longFaceCount (k h) sk.face)

def system (root : M.Regions) (initial : N ≤ n h root) (rim : k h root = 3)
    (split : SplitAll h) (C : CriticalClass) (realise : Realise h simple e hp closed eu tri C)
    (colour : G.Coloring (Fin 5)) : DiscSystem G where
  D := M.Regions
  n := n h
  k := k h
  m := m h
  start := root
  initial := initial
  rim := rim
  simple t := (disc h t).length
  triangles t := triangles h t tri
  split := split
  patch t a b z := patch h t simple e hp closed eu tri a z colour b
  full t a b z := full h t simple e hp closed eu tri a z colour b
  critical := C
  extract t a b z := by
    apply (decomposition h t simple e hp closed eu tri a z).extraction closed
      lengthPositive (dim h t b) colour (disc h t).graph.edgeFinset rfl _ C (realise t a b z)
    intro i j hij
    have ha := (disc h t).graph_rim hij
    exact ⟨mem_edgeFinset.mpr ha, ha.ne⟩
end Regions
end FiveMinus.PlaneMap.RotationSystem
