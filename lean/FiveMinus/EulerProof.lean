module

public import FiveMinus.Euler
public import FiveMinus.EulerProofCounting

@[expose] public section

/-! Euler's edge bound for the continuous-arc definition of planarity. -/

noncomputable section
open SimpleGraph

namespace FiveMinus
universe u

/-- Every finite simple planar graph on at least three vertices satisfies the Euler edge bound. -/
theorem eulerBound : EulerBound.{u} := by
  classical
  intro V inst G hp hn
  obtain ⟨d⟩ := hp
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard]
  by_cases hm : 3 ≤ G.edgeSet.ncard
  · have hpos : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hpos
    obtain ⟨hfin, hupper⟩ := d.finite_faces_and_face_bound hm
    have hlower := d.edge_vertex_face_bound G le_rfl hfin
    rw [Nat.card_eq_fintype_card] at hlower
    omega
  · omega

end FiveMinus
