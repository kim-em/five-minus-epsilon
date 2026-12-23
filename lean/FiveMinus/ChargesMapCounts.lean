module

public import FiveMinus.ChargesMap
public import FiveMinus.ChargesCritical

@[expose] public section

/-! Recover the finite incidence counts from the face cycles of the interior
rotation system. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.MapNeighbors

open FiveMinus.PlaneMap
open Finset
open scoped BigOperators Classical

variable {D V O F : Type*} [Fintype D] [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F} {M : RotationSystem D} {J : Identification C M}

namespace Identification

omit [Fintype O] [Fintype F] in
theorem card_darts_sum_neighbors (J : Identification C M) :
    Fintype.card D = ∑ v, (C.neighbors v).card := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv fun d => J.vertex (M.tail d)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (Fintype.card_congr (J.atVertex v)).trans (Fintype.card_coe _)

omit [Fintype O] [Fintype F] in
theorem graph_edgeCount (J : Identification C M) (G : InteriorGraph C) :
    G.graph.edgeFinset.card = M.edgeCount := by
  have h := G.graph.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree, G.graph_neighbors, ← J.card_darts_sum_neighbors, M.card_darts] at h
  omega

end Identification

namespace FaceLayout

variable (A : FaceLayout C M J)

def long : Finset M.Face := Finset.univ.map A.longFace
def triangles : Finset M.Face := Finset.univ \ (A.outer ∪ A.long)

omit [Fintype V] [Fintype O] in
theorem long_card : A.long.card = Fintype.card F := by simp [long]

omit [Fintype V] [Fintype O] in
theorem disjoint_outer_long : Disjoint A.outer A.long := by
  apply Finset.disjoint_left.mpr
  intro f ho hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hf
  exact A.longNotOuter i ho

omit [Fintype V] [Fintype O] in
theorem triangles_perimeter {f : M.Face} (hf : f ∈ A.triangles) : M.perimeter f = 3 := by
  have hn := Finset.mem_sdiff.mp hf |>.2
  exact A.otherTriangle f (fun h => hn (Finset.mem_union_left _ h)) fun i hi =>
    hn (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩))

omit [Fintype V] [Fintype O] in
theorem faceCount : M.faceCount = A.outer.card + Fintype.card F + A.triangles.card := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (A.outer ∪ A.long))
  rw [Finset.card_union_of_disjoint A.disjoint_outer_long, A.long_card, Finset.card_univ,
    ← M.faceCount_eq] at h
  exact h.symm.trans (Nat.add_comm _ _)

omit [Fintype V] [Fintype F] in
theorem outer_perimeter : (∑ f ∈ A.outer, M.perimeter f) = Fintype.card O := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D) A.outer M.face
  simp only [← Fintype.card_subtype] at h
  exact h.trans (Fintype.card_congr A.outerDart).symm

omit [Fintype V] [Fintype O] in
theorem long_perimeter : ∑ f ∈ A.long, M.perimeter f = ∑ f, C.length f := by
  rw [long, Finset.sum_map]
  exact Finset.sum_congr rfl fun f _ => A.lengthEq f

omit [Fintype V] in
theorem faceDegrees : 2 * M.edgeCount =
    Fintype.card O + 3 * A.triangles.card + ∑ f, C.length f := by
  have h := Finset.sum_sdiff
    (s₁ := A.outer ∪ A.long) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := M.perimeter)
  change (∑ f ∈ A.triangles, M.perimeter f) + (∑ f ∈ A.outer ∪ A.long, M.perimeter f) =
    ∑ f, M.perimeter f at h
  rw [Finset.sum_congr rfl (fun _ hf => A.triangles_perimeter hf),
    Finset.sum_const_nat (m := 3) (by simp), Finset.sum_union A.disjoint_outer_long,
    A.outer_perimeter, A.long_perimeter, M.sum_perimeter] at h
  omega

omit [Fintype O] in
theorem euler (heuler : M.Euler = 2 * (C.components : ℤ))
    (edges : C.interiorEdges = M.edgeCount) (outerCount : A.outer.card = C.components) :
    (Fintype.card V : ℝ) - C.interiorEdges + A.triangles.card + Fintype.card F = C.components := by
  unfold RotationSystem.Euler at heuler
  rw [M.vertexCount_eq, Fintype.card_congr J.vertex, ← edges, A.faceCount, outerCount] at heuler
  push_cast at heuler
  have h := (show (Fintype.card V : ℤ) - C.interiorEdges + A.triangles.card + Fintype.card F =
      C.components by omega)
  exact_mod_cast h

end FaceLayout

end FiveMinus.Discharge.MapNeighbors
