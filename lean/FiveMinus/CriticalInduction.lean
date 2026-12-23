module

public import FiveMinus.CriticalCut
public import FiveMinus.CriticalBounds
public import FiveMinus.ChartTests
public import FiveMinus.CutReverse
public import FiveMinus.InteriorCountsMap

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open SimpleGraph Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem Critical.minimum (h : P.Critical) (v : M.Vertex) (hv : v ∉ P.rim) :
    5 ≤ M.underlyingGraph.degree v := by
  obtain ⟨_,k,m,B,W,inst,o,ho,Q,hm,fit,⟨w⟩⟩ := h
  exact B.minimumDegree o ho Q hm fit w v hv

theorem Critical.actualMinimum (h : P.Critical) (i : Fin P.order) : 5 ≤ P.actualDegree i := by
  rw [← P.graph_degree_eq]
  exact le_trans (h.minimum _ (P.number_off i)) (P.chart.graphIso.degree_eq (.inr i)).le

theorem Critical.induction (h : P.Critical) (large : P.Larger) :
    (Split.Filling.ofDisc P).Induction :=
  induction_of_minimum h.1 (fun _ => h.minimum) large

theorem Critical.cuts (h : P.Critical) (ih : SmallerDiscs.{u} M.edgeCount) :
    P.LeftCutInduction := by
  intro I inst C i hout lt
  apply induction_of_minimum (C.side_simpleEdges P.sphere h.1 _)
  · exact fun pos => (h.cut C i hout pos).minimum
  · exact fun big => ih _ lt (h.cut C i hout (lt_of_lt_of_le (by decide : 0 < 2) big)) big

theorem Critical.noniso (h : P.Critical) (ih : SmallerDiscs.{u} M.edgeCount)
    (hm : 2 ≤ P.order) (small : P.score < 283 / 100 + Area.rho * P.order) :
    P.NoIsolated := by
  intro i
  obtain ⟨v,hv,e⟩ := P.interior_neighbor_of_small_score h.1 hm small (P.number_off i)
    (h.minimum _ (P.number_off i)) (LeftCutInduction.retainedVertices P (h.cuts ih) _)
  obtain ⟨j,hj⟩ := P.interior.surjective ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
  refine ⟨j,(P.mem_neighbors i j).mpr ?_⟩
  change M.underlyingGraph.Adj _ (P.interior j).val
  rw [hj]
  exact e

theorem Critical.chordless (h : P.Critical) (ih : SmallerDiscs.{u} M.edgeCount)
    (hm : 2 ≤ P.order) (small : P.score < 283 / 100 + Area.rho * P.order) :
    P.NoRimChords := by
  have name (x : M.Vertex) (hx : x ∈ P.rim) : ∃ i, P.boundaryVertex i = x := by
    obtain ⟨d, _, hd⟩ := mem_image.mp hx
    obtain ⟨i, hi⟩ := P.dart_surj_boundary d.property
    exact ⟨i, (congrArg M.tail hi).trans hd⟩
  have aux (d : D) (a b : Fin P.rimLength) (ha : P.boundaryVertex a = M.tail d)
      (hb : P.boundaryVertex b = M.head d) (e : (b-a).val = 1) : M.face d = P.outside := by
    have eq : P.dart a = d := h.1.unique ha
      (((M.tail_facePerm _).symm.trans (congrArg M.tail (P.successor e))).trans hb)
    exact eq ▸ P.dart_face a
  intro d hd he
  obtain ⟨a,ha⟩ := name _ hd
  obtain ⟨b,hb⟩ := name _ he
  have adj : M.underlyingGraph.Adj (P.boundaryVertex a) (P.boundaryVertex b) := by
    rw [ha,hb]
    exact ⟨h.1.noLoop d,d,rfl,rfl⟩
  have e := P.adjacent_rim_vertices_of_small_score h.1 hm small
    (LeftCutInduction.retainedVertices P (h.cuts ih) _) adj
  rcases cycleGraph_adj'.mp e with g | g
  · exact .inr (aux (M.rev d) b a hb (ha.trans (congrArg M.tail (M.rev_invol d)).symm) g)
  · exact .inl (aux d a b ha hb g)
end FiveMinus.PlaneMap.RotationSystem.Disc
