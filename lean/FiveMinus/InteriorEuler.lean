module

public import FiveMinus.InteriorDual
public import FiveMinus.RetentionFaces

@[expose] public section

/-! Comparing the Euler inequalities for retained edges and deleted dual
edges makes both inequalities exact, including for disconnected interiors. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm Finset TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Retained
variable (S : M.Retained)

def deleted : M.Retained where
  darts := S.dartsᶜ
  rev_mem d := not_congr (S.rev_mem d)

theorem edge_sum : S.map.edgeCount + S.deleted.map.edgeCount = M.edgeCount := by
  have h := Nat.card_congr (Equiv.sumCompl (· ∈ S.darts))
  rw [Nat.card_sum] at h
  change Nat.card S.Dart + Nat.card S.deleted.Dart = Nat.card D at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,S.map.card_darts,S.deleted.map.card_darts,M.card_darts] at h
  omega

theorem partial_dual : M.facePerm * S.deleted.partialRev = M.rot * S.partialRev := by
  ext d
  rw [facePerm, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,partialRev_apply,partialRev_apply]
  by_cases h : d ∈ S.darts <;> simp [deleted,h,M.rev_invol d]

end Retained
namespace Disc
variable (P : M.Disc)

theorem core_dual :
    P.core.map.faceCount + P.core.map.edgeCount ≤ P.core.map.vertexCount + 2 * P.core.intact.card := by
  let S := P.core
  have h := M.facePerm.orbitCount_add_orbitCount_add_orbitCount_mul_le S.deleted.partialRev
  rw [orbitCount_mul_comm S.deleted.partialRev, S.partial_dual,S.orbitCount_partialFace] at h
  have hc := P.dual_components S.deleted.partialRev (fun d hd => by
    rw [Retained.partialRev_apply,ite_eq_left (show d ∈ S.deleted.darts from hd)])
  have hv := S.vertexCount_add_isolated
  have he := S.edge_sum
  have hr := S.deleted.orbitCount_partialRev_add_edgeCount
  have hn : Nat.card D = 2 * M.edgeCount := Nat.card_eq_fintype_card.trans M.card_darts
  have hm := P.sphere.2
  unfold Euler at hm
  change M.faceCount + _ + _ ≤ _ at h
  change S.map.faceCount + S.map.edgeCount ≤ S.map.vertexCount + 2 * S.intact.card
  dsimp only [S] at *
  omega

theorem core_counts :
    P.core.map.Euler = 2 * (Fintype.card P.core.map.Component : ℤ) ∧
    P.core.outer.card = Fintype.card P.core.map.Component ∧
    P.core.intact.card + P.core.outer.card = P.core.map.faceCount := by
  have h := P.core.map.euler_le_twice_components
  have a := P.core.intact_le
  have b := P.core.components_le_outer P.sphere.1 P.lost
  have c := P.core_dual
  unfold Euler at *
  omega

end Disc
end FiveMinus.PlaneMap.RotationSystem
