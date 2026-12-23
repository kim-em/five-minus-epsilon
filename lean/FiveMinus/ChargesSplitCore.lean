module

public import FiveMinus.ChargesFlanks
public import FiveMinus.ChargesRestoreGraph

@[expose] public section

/-! Extract the identified zero graph and restore the two flanks in the
original embedding. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset
open scoped Classical

variable {V : Type*} {P R : SupportedGraph V}

theorem merge_preserves_rim {a v b : V} (hr : R.Below P) (ha : a ∉ R.live) (hv : v ∉ R.live) :
    R.Below (P.merge v a b) := by
  have hsub : R.live ⊆ (P.merge v a b).live := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => ha (he ▸ hx),
      Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hx), hr.1 hx⟩⟩
  refine ⟨hsub, ?_⟩
  intro x y hxy
  have hx := R.supported hxy
  have hy := R.supported hxy.symm
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  have hya : y ≠ a := fun e => ha (e ▸ hy)
  have hxv : x ≠ v := fun e => hv (e ▸ hx)
  have hyv : y ≠ v := fun e => hv (e ▸ hy)
  exact ⟨hxy.ne, hsub hx, hsub hy, x, Finset.mem_erase.mpr ⟨hxv, hr.1 hx⟩,
    y, Finset.mem_erase.mpr ⟨hyv, hr.1 hy⟩,
    by simp [NamedTest.replace, hxa], by simp [NamedTest.replace, hya], hr.2 hxy⟩

end FiveMinus.Discharge.SupportedGraph

namespace FiveMinus.PlaneMap.RotationSystem.FiveSpokes

open FiveMinus.Discharge
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (L : FiveSpokes M)

local instance (priority := 2000) : DecidableEq M.Vertex := Classical.decEq _

omit [Fintype D] in
theorem center_adj (i : Fin 5) : M.underlyingGraph.Adj L.center (L.neighbor i) :=
  ⟨(L.noLoop i).symm, L.spoke i, L.central i, rfl⟩

/-- The original critical data give a genuine identified graph with a
minimal zero value, together with its restored choice of edge representatives. -/
theorem extract_restored (sphere : M.Sphere) (short : EmptySideThrough M sphere L.center)
    {P rim : SupportedGraph M.Vertex} (graphEq : P.graph = M.underlyingGraph)
    {E : StarEvaluation M.Vertex} (critical : SupportedGraph.MinimalZero E rim P)
    (rimNames : rim.live = E.rim) (centerIn : L.center ∉ E.rim)
    (aInterior : L.neighbor 0 ∉ E.rim) (bInterior : L.neighbor 2 ∉ E.rim)
    (degreeFive : (P.test.neighbors L.center).card = 5)
    (repeatAllowed : E.CanRepeat P.test L.center)
    (smallerNonnegative : ∀ H, rim.Below H → H.Below (P.merge L.center (L.neighbor 0) (L.neighbor 2)) →
      0 ≤ E.value H.test) :
    ∃ R : M.Restored, R.original = P ∧ R.a = L.neighbor 0 ∧ R.v = L.center ∧ R.b = L.neighbor 2 ∧
      SupportedGraph.MinimalZero E rim R.identified := by
  have hva : P.graph.Adj L.center (L.neighbor 0) := graphEq.symm ▸ L.center_adj 0
  have hvb : P.graph.Adj L.center (L.neighbor 2) := graphEq.symm ▸ L.center_adj 2
  have hcv := P.supported hva
  have hca := P.supported hva.symm
  have hab := L.neighbor_ne (by decide : (0 : Fin 5) ≠ 2)
  have hna : L.neighbor 0 ∈ P.test.neighbors L.center :=
    (NamedTest.mem_neighbors _ _ _).mpr ⟨hca, hva⟩
  have hnb : L.neighbor 2 ∈ P.test.neighbors L.center :=
    (NamedTest.mem_neighbors _ _ _).mpr ⟨P.supported hvb.symm, hvb⟩
  have hno : ¬ P.graph.Adj (L.neighbor 0) (L.neighbor 2) :=
    graphEq.symm ▸ L.flanks_nonadjacent sphere short
  have hzero := P.merge_zero E hcv centerIn aInterior hab hna hnb degreeFive hno repeatAllowed critical.zero
  have hrim := SupportedGraph.merge_preserves_rim (b := L.neighbor 2) critical.rimBelow
    (by simpa only [rimNames] using aInterior) (by simpa only [rimNames] using centerIn)
  obtain ⟨H, hH, hcrit⟩ := SupportedGraph.extract_zero E rim _ hrim hzero smallerNonnegative
  have onlyA := SupportedGraph.removed_end_essential critical hH hcrit.rimBelow hcrit.zero hcv
  have onlyB := SupportedGraph.kept_end_essential critical hH hcrit.rimBelow hcrit.zero
    rimNames aInterior bInterior hcv hca (L.noLoop 0).symm
  exact ⟨⟨P, graphEq, H, L.neighbor 0, L.center, L.neighbor 2, hab, hva, hvb, hH, onlyA, onlyB⟩,
    rfl, rfl, rfl, rfl, hcrit⟩

end FiveMinus.PlaneMap.RotationSystem.FiveSpokes
