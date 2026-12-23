module

public import FiveMinus.Regions
public import FiveMinus.Initial

@[expose] public section

/-! An arbitrarily chosen triangular face leaves a disc with at least
N faces in each of the large graphs of the induction. -/
noncomputable section
namespace FiveMinus.PlaneMap.SphericalTriangulation
open SimpleGraph RotationSystem Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} (T : SphericalTriangulation G)

theorem sphere_faces :
    T.map.faceCount + 4 = 2 * Fintype.card V := by
  have e := T.sphere.2
  unfold RotationSystem.Euler at e
  have h := T.map.sum_perimeter
  simp only [T.triangles, sum_const, card_univ, smul_eq_mul, ← T.map.faceCount_eq] at h
  rw [T.vertexCount T.nonisolated] at e
  omega

theorem start (large : L < Nat.card V) :
    ∃ d : T.map.Regions, N ≤ Regions.n T.sphere d ∧ Regions.k T.sphere d = 3 := by
  rw [Nat.card_eq_fintype_card, L_eq] at large
  have count := T.sphere_faces
  have pos : 0 < Fintype.card T.map.Face := by rw [← T.map.faceCount_eq]; omega
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp pos
  let P := T.disc f
  have h : P.rimLength = 3 := T.triangles f
  let C := P.triangle h
  refine ⟨⟨3,C,0⟩, ?_, Regions.perimeter T.sphere _⟩
  change N ≤ (C.leftDisc T.sphere 0).area
  have tot := C.cut_area T.sphere 0
  have small : (C.rightDisc T.sphere 0).area ≤ 1 := P.triangle_area h
  omega

theorem system (large : L < Nat.card V) (hp : G.IsPlanar)
    (closed : ContractionClosed.{u}) (eu : EulerBound.{0}) (col : G.Coloring (Fin 5))
    (split : Regions.SplitAll T.sphere) (C : CriticalClass)
    (realise : Regions.Realise T.sphere T.simple T.iso hp closed eu T.triangles C) :
    Nonempty (DiscSystem G) := by
  obtain ⟨root,hn,hk⟩ := T.start large
  exact ⟨Regions.system T.sphere T.simple T.iso hp closed eu T.triangles root hn hk split C realise col⟩

end FiveMinus.PlaneMap.SphericalTriangulation
