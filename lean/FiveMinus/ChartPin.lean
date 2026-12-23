module

public import FiveMinus.ChartTests
public import FiveMinus.ChargesPinConnected
public import FiveMinus.ChargesPinning
public import FiveMinus.ChargesActualSplit
public import FiveMinus.ChargesSplitCore

@[expose] public section

/-! Pinning in chart labels and restoration on the original map. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Chart

open Discharge Finset SimpleGraph
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
variable (B : Chart P k m)

section Witness

variable {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)
variable (ho : Function.Injective o.b) (Q : Backing o.G o.b) (hm : 0 < m)
variable (fit : 4 * (k + m) ≤ 3 * L)
variable (w : (B.decomp o ho Q hm fit).Witness B.graph.edgeFinset rfl (Piece.whole _))

/-- Pin two nonadjacent interior neighbours of an interior five in chart labels. -/
theorem pin {v a b : Fin k ⊕ Fin m} (hv : B.num v ∉ P.rim) (ha : B.num a ∉ P.rim)
    (hb : B.num b ∉ P.rim) (hab : a ≠ b) (hva : B.graph.Adj v a) (hvb : B.graph.Adj v b)
    (five : M.underlyingGraph.degree (B.num v) = 5) (nonadj : ¬ B.graph.Adj a b) :
    Nonempty (SupportedGraph.PinResult.{u} (B.evaluation o ho Q hm fit w)
      Sum.inl B.rimGraph B.ambient v a b) := by
  have off {x : Fin k ⊕ Fin m} (hx : B.num x ∉ P.rim) :
      x ∉ (B.evaluation o ho Q hm fit w).rim := fun h => hx ((B.num_mem_rim_iff x).mpr h)
  have hva' : B.ambient.graph.Adj v a := B.ambient_graph.symm ▸ hva
  have hvb' : B.ambient.graph.Adj v b := B.ambient_graph.symm ▸ hvb
  have hn : ¬ B.ambient.graph.Adj a b := B.ambient_graph.symm ▸ nonadj
  exact (B.minimalZero o ho Q hm fit w).pin B.ambient_supported rfl
    (fun i => mem_image_of_mem Sum.inl (mem_univ i)) (fun _ => B.admits o ho Q hm fit w)
    (off hv) (off ha) (off hb) hab hva' hvb' ((B.ambient_degree v).trans five) hn

end Witness

include B in
private theorem cycle_step (i : Fin k) : (cycleGraph k).Adj i (finRotate k i) := by
  have := i.neZero
  have h : 1 < k := by have := B.front.length; omega
  apply cycleGraph_adj'.mpr
  right
  rw [finRotate_apply, add_comm i 1, add_sub_cancel_right]
  exact Nat.mod_eq_of_lt h

theorem ambient_mapNames_graph : (B.ambient.mapNames B.num).graph = M.underlyingGraph := by
  ext x y
  change B.ambient.graph.Adj (B.num.symm x) (B.num.symm y) ↔ _
  rw [B.ambient_graph]
  change M.underlyingGraph.Adj (B.num (B.num.symm x)) (B.num (B.num.symm y)) ↔ _
  rw [B.num.apply_symm_apply, B.num.apply_symm_apply]

section Restored

variable {E : StarEvaluation (Fin k ⊕ Fin m)} {v a b : Fin k ⊕ Fin m}
variable (T : SupportedGraph.PinResult.{u} E Sum.inl B.rimGraph B.ambient v a b)
variable (hne : a ≠ b) (ha : B.graph.Adj v a) (hb : B.graph.Adj v b)

/-- Restore the pinning path using the chart's numbering. -/
def restorePin : M.Restored where
  original := B.ambient.mapNames B.num
  originalGraph := B.ambient_mapNames_graph
  identified := T.H.mapNames B.num
  a := B.num a
  v := B.num v
  b := B.num b
  endsNe := B.num.injective.ne hne
  leftEdge := (B.ambient.mapNames_adj B.num).mpr (B.ambient_graph.symm ▸ ha)
  rightEdge := (B.ambient.mapNames_adj B.num).mpr (B.ambient_graph.symm ▸ hb)
  below := B.ambient.mapNames_merge_below B.num T.below
  onlyA := by
    obtain ⟨x, hx, hx', hn⟩ := T.removed
    exact ⟨B.num x, (T.H.mapNames_adj B.num).mpr hx, (B.ambient.mapNames_adj B.num).mpr hx',
      fun h => hn ((B.ambient.mapNames_adj B.num).mp h)⟩
  onlyB := by
    obtain ⟨x, hx, hx', hn⟩ := T.kept
    exact ⟨B.num x, (T.H.mapNames_adj B.num).mpr hx, (B.ambient.mapNames_adj B.num).mpr hx',
      fun h => hn ((B.ambient.mapNames_adj B.num).mp h)⟩

theorem restorePin_rimLive : P.rim ⊆ (B.restorePin T hne ha hb).identified.live := by
  intro x hx
  obtain ⟨i, rfl⟩ := B.mem_rim_iff.mp hx
  exact (T.H.mapNames_mem B.num).mpr (T.minimal.rimBelow.1 (mem_image_of_mem Sum.inl (mem_univ i)))

theorem restorePin_keepsRim (hA : B.num a ∉ P.rim)
    (d : D) (hd : M.face d = P.outside) : d ∈ (B.restorePin T hne ha hb).retained.darts := by
  let R := B.restorePin T hne ha hb
  obtain ⟨i, rfl⟩ := B.front_surj hd
  let j := finRotate k i
  have ht : M.tail (B.front.dart i) = B.num (.inl i) := (B.rim i).symm
  have hh : M.head (B.front.dart i) = B.num (.inl j) := (M.tail_facePerm _).symm.trans
    ((congrArg M.tail (B.cyclic i)).trans (B.rim j).symm)
  have hta : M.tail (B.front.dart i) ≠ R.a := by
    intro e
    change M.tail (B.front.dart i) = B.num a at e
    exact hA (e ▸ B.mem_rim_iff.mpr ⟨i, ht.symm⟩)
  have hha : M.head (B.front.dart i) ≠ R.a := by
    intro e
    change M.head (B.front.dart i) = B.num a at e
    exact hA (e ▸ B.mem_rim_iff.mpr ⟨j, hh.symm⟩)
  have hadj : R.identified.graph.Adj (M.tail (B.front.dart i)) (M.head (B.front.dart i)) := by
    rw [ht, hh]
    exact (T.H.mapNames_adj B.num).mpr (T.minimal.rimBelow.2 (B.rimGraph_edges (B.cycle_step i)))
  change R.graphModel.graph.Adj (M.tail (B.front.dart i)) (M.head (B.front.dart i))
  apply Or.inl
  refine ⟨R.originalGraph.symm ▸ ⟨hadj.ne, B.front.dart i, rfl, rfl⟩, ?_,
    fun h => (hta h).elim, fun h => (hha h).elim⟩
  simpa [NamedTest.replace, hta, hha] using hadj

theorem restorePin_deleted
    (base : ∀ c : T.H.live, ((T.H.graph.induce (T.H.live : Set _)).induce {x | x ≠ c}).Preconnected)
    {x : M.Vertex} (hx : x ∈ (B.restorePin T hne ha hb).identified.live) :
    (Restored.deleted (B.restorePin T hne ha hb).identified x).Preconnected := by
  obtain ⟨y, rfl⟩ := B.num.surjective x
  let c : T.H.live := ⟨y, (T.H.mapNames_mem B.num).mp hx⟩
  let Q := T.H.graph.induce (T.H.live : Set _)
  let J := Restored.deleted (B.restorePin T hne ha hb).identified (B.num y)
  let e : Q.induce {x | x ≠ c} ≃g J := by
    refine ⟨⟨fun x => ⟨B.num x.val.val, (T.H.mapNames_mem B.num).mpr x.val.property,
      fun h => x.property (Subtype.ext (B.num.injective h))⟩,
      fun x => ⟨⟨B.num.symm x.val, (T.H.mapNames_mem B.num).mp
        ((B.num.apply_symm_apply x.val).symm ▸ x.property.1)⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro h
      exact x.property.2 ((B.num.apply_symm_apply x.val).symm.trans
        (congrArg (B.num ∘ Subtype.val) h))
    · intro x
      exact Subtype.ext (Subtype.ext (B.num.symm_apply_apply x.val.val))
    · intro x
      exact Subtype.ext (B.num.apply_symm_apply x.val)
    · intro x y
      exact T.H.mapNames_adj B.num
  exact e.preconnected_iff.mp (base c)

theorem restorePin_minimum (rimNames : E.rim = univ.image Sum.inl)
    {x : M.Vertex} (hx : x ∈ (B.restorePin T hne ha hb).identified.live) (hi : x ∉ P.rim) :
    5 ≤ ((B.restorePin T hne ha hb).identified.test.neighbors x).card := by
  obtain ⟨y, rfl⟩ := B.num.surjective x
  have h : y ∉ E.rim := fun h => hi ((B.num_mem_rim_iff y).mpr (rimNames ▸ h))
  change 5 ≤ ((T.H.mapNames B.num).test.neighbors (B.num y)).card
  rw [T.H.mapNames_neighbors B.num]
  exact T.degree y ((T.H.mapNames_mem B.num).mp hx) h

theorem restorePin_nonisolated (rimNames : E.rim = univ.image Sum.inl)
    {x : M.Vertex} (hx : x ∈ (B.restorePin T hne ha hb).identified.live) :
    ∃ y, (B.restorePin T hne ha hb).identified.graph.Adj x y := by
  by_cases h : x ∈ P.rim
  · obtain ⟨i, rfl⟩ := B.mem_rim_iff.mp h
    exact ⟨B.num (.inl (finRotate k i)), (T.H.mapNames_adj B.num).mpr
      (T.minimal.rimBelow.2 (B.rimGraph_edges (B.cycle_step i)))⟩
  · have hdeg := B.restorePin_minimum T hne ha hb rimNames hx h
    have hpos : 0 < ((B.restorePin T hne ha hb).identified.test.neighbors x).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, ((NamedTest.mem_neighbors _ _ _).mp hy).2⟩

/-- The restored chart vertices supply the geometric splitting input. -/
def pinGeometry (hs : M.SimpleEdges) (S : M.FiveSpokes)
    (center : S.center = B.num v) (left : S.neighbor 0 = B.num a) (right : S.neighbor 2 = B.num b)
    (centerInterior : B.num v ∉ P.rim) (aInterior : B.num a ∉ P.rim) (bInterior : B.num b ∉ P.rim)
    (xInterior : S.neighbor 1 ∉ P.rim) (yzInterior : S.neighbor 3 ∉ P.rim ∨ S.neighbor 4 ∉ P.rim)
    (tri₀ : M.perimeter (M.face (S.spoke 1)) = 3) (tri₁ : M.perimeter (M.face (S.spoke 2)) = 3)
    (rimNames : E.rim = univ.image Sum.inl)
    (base : ∀ c : T.H.live, ((T.H.graph.induce (T.H.live : Set _)).induce {x | x ≠ c}).Preconnected)
    (minimum : ∀ x ∉ P.rim, 5 ≤ M.underlyingGraph.degree x)
    (innerLengths : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f) :
    (B.restorePin T hne ha hb).SplitGeometry P where
  simpleEdges := hs
  spokes := S
  center := center
  a := left
  b := right
  centerInterior := centerInterior
  aInterior := aInterior
  bInterior := bInterior
  xInterior := xInterior
  yzInterior := yzInterior
  tri₀ := tri₀
  tri₁ := tri₁
  retainedRim := B.restorePin_keepsRim T hne ha hb aInterior
  rimLive := B.restorePin_rimLive T hne ha hb
  nonisolated := fun _ => B.restorePin_nonisolated T hne ha hb rimNames
  deleted := fun _ => B.restorePin_deleted T hne ha hb base
  minimum := fun _ => B.restorePin_minimum T hne ha hb rimNames
  originalMinimum := by
    intro x h
    obtain ⟨y, rfl⟩ := B.num.surjective x
    change 5 ≤ ((B.ambient.mapNames B.num).test.neighbors (B.num y)).card
    rw [B.ambient.mapNames_neighbors B.num, B.ambient_degree]
    exact minimum _ h
  innerLengths := innerLengths

end Restored

section Split

variable {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)
variable (ho : Function.Injective o.b) (Q : Backing o.G o.b) (hm : 0 < m)
variable (fit : 4 * (k + m) ≤ 3 * L)
variable (w : (B.decomp o ho Q hm fit).Witness B.graph.edgeFinset rfl (Piece.whole _))

/-- Apply pinning to the two flanks and retain the named minimal zero graph for rebasing. -/
theorem pinSplit (hs : M.SimpleEdges) (S : M.FiveSpokes) (short : M.EmptySideThrough P.sphere S.center)
    (degree : M.underlyingGraph.degree S.center = 5)
    (hv : S.center ∉ P.rim) (ha : S.neighbor 0 ∉ P.rim) (hb : S.neighbor 2 ∉ P.rim)
    (hx : S.neighbor 1 ∉ P.rim) (hyz : S.neighbor 3 ∉ P.rim ∨ S.neighbor 4 ∉ P.rim)
    (tri₀ : M.perimeter (M.face (S.spoke 1)) = 3) (tri₁ : M.perimeter (M.face (S.spoke 2)) = 3)
    (innerLengths : ∀ f ∈ P.innerFaces, 3 ≤ M.perimeter f) :
    ∃ R : M.Restored, ∃ g : R.SplitGeometry P, g.spokes = S ∧
      R.a = S.neighbor 0 ∧ R.v = S.center ∧ R.b = S.neighbor 2 ∧
      ∃ T : SupportedGraph.PinResult.{u} (B.evaluation o ho Q hm fit w)
        Sum.inl B.rimGraph B.ambient (B.num.symm S.center)
        (B.num.symm (S.neighbor 0)) (B.num.symm (S.neighbor 2)),
        R.identified = T.H.mapNames B.num := by
  let v := B.num.symm S.center
  let a := B.num.symm (S.neighbor 0)
  let b := B.num.symm (S.neighbor 2)
  have vn : B.num v = S.center := B.num.apply_symm_apply _
  have an : B.num a = S.neighbor 0 := B.num.apply_symm_apply _
  have bn : B.num b = S.neighbor 2 := B.num.apply_symm_apply _
  have hab : a ≠ b := fun h => S.neighbor_ne (by decide : (0 : Fin 5) ≠ 2)
    (an.symm.trans ((congrArg B.num h).trans bn))
  have hva : B.graph.Adj v a := by
    change M.underlyingGraph.Adj (B.num v) (B.num a)
    rw [vn, an]
    exact S.center_adj 0
  have hvb : B.graph.Adj v b := by
    change M.underlyingGraph.Adj (B.num v) (B.num b)
    rw [vn, bn]
    exact S.center_adj 2
  have hnot : ¬ B.graph.Adj a b := by
    intro h
    change M.underlyingGraph.Adj (B.num a) (B.num b) at h
    rw [an, bn] at h
    exact S.flanks_nonadjacent P.sphere short h
  have hv' : B.num v ∉ P.rim := vn.symm ▸ hv
  have ha' : B.num a ∉ P.rim := an.symm ▸ ha
  have hb' : B.num b ∉ P.rim := bn.symm ▸ hb
  obtain ⟨T⟩ := B.pin o ho Q hm fit w hv' ha' hb' hab hva hvb (vn.symm ▸ degree) hnot
  have lower : ∀ {t : NamedTest (Fin k ⊕ Fin m)}, t.AdmitsReplacement o L (Fintype.card (W ⊕ Fin m)) →
      0 ≤ w.f (t.boundaryVector Sum.inl (cycleGraph k)) := by
    rintro _ ⟨A, hA⟩
    rw [← hA]
    exact w.lower A
  have base := (T.twoConnected (a := a) (b := b) (lower := lower) rfl B.front.length
    Sum.inl_injective B.rimGraph_edges contractionClosed).2
  exact ⟨B.restorePin T hab hva hvb, B.pinGeometry T hab hva hvb hs S vn.symm an.symm bn.symm
    hv' ha' hb' hx hyz tri₀ tri₁ rfl base (B.minimumDegree o ho Q hm fit w) innerLengths,
    rfl, an, vn, bn, T, rfl⟩

end Split
end FiveMinus.PlaneMap.RotationSystem.Chart
