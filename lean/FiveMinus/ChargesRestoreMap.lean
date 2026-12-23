module

public import FiveMinus.ChargesRepresentatives
public import FiveMinus.ChargesPathVertices

@[expose] public section

/-! The restored graph is a retained dart map, with exactly two darts at
the centre of its restored path. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open FiveMinus.Discharge Equiv Equiv.Perm Finset
open scoped Classical

variable {D : Type*} [Fintype D] (M : RotationSystem D)

structure Restored (M : RotationSystem D) where
  original : SupportedGraph M.Vertex
  originalGraph : original.graph = M.underlyingGraph
  identified : SupportedGraph M.Vertex
  a : M.Vertex
  v : M.Vertex
  b : M.Vertex
  endsNe : a ≠ b
  leftEdge : original.graph.Adj v a
  rightEdge : original.graph.Adj v b
  below : identified.Below (original.merge v a b)
  onlyA : ∃ y, identified.graph.Adj b y ∧ original.graph.Adj a y ∧ ¬ original.graph.Adj b y
  onlyB : ∃ y, identified.graph.Adj b y ∧ original.graph.Adj b y ∧ ¬ original.graph.Adj a y

namespace Restored
variable {M} (R : M.Restored)

omit [Fintype D] in
theorem liveB : R.b ∈ R.identified.live := by
  obtain ⟨_, h, _⟩ := R.onlyA
  exact R.identified.supported h

def graphModel : SupportedGraph M.Vertex :=
  R.original.restore R.identified R.a R.v R.b R.leftEdge R.rightEdge R.liveB

theorem graphBelow : R.graphModel.Below R.original :=
  SupportedGraph.restore_below R.below R.leftEdge R.rightEdge R.liveB

def retained : M.Retained where
  darts := {d | R.graphModel.graph.Adj (M.tail d) (M.head d)}
  rev_mem := by
    intro d
    change R.graphModel.graph.Adj (M.head d) (M.tail (M.rev (M.rev d))) ↔
      R.graphModel.graph.Adj (M.tail d) (M.head d)
    rw [M.rev_invol]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩

theorem edge_exists {x y : M.Vertex} (e : R.graphModel.graph.Adj x y) :
    ∃ d, M.tail d = x ∧ M.head d = y := by
  have h := R.graphBelow.2 e
  rw [R.originalGraph] at h
  exact h.2

def edgeDart {x y : M.Vertex} (e : R.graphModel.graph.Adj x y) : R.retained.Dart := by
  let d := Classical.choose (R.edge_exists e)
  obtain ⟨ht, hh⟩ := Classical.choose_spec (R.edge_exists e)
  refine ⟨d, ?_⟩
  change R.graphModel.graph.Adj (M.tail d) (M.head d)
  rw [show M.tail d = x from ht, show M.head d = y from hh]
  exact e

theorem edgeDart_tail {x y : M.Vertex} (e : R.graphModel.graph.Adj x y) :
    M.tail (R.edgeDart e).val = x := (Classical.choose_spec (R.edge_exists e)).1

theorem edgeDart_head {x y : M.Vertex} (e : R.graphModel.graph.Adj x y) :
    M.head (R.edgeDart e).val = y := (Classical.choose_spec (R.edge_exists e)).2

def p : R.retained.Dart := R.edgeDart (show R.graphModel.graph.Adj R.b R.v from
  Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))

def q : R.retained.Dart := R.edgeDart (show R.graphModel.graph.Adj R.v R.a from
  Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))

@[simp] theorem tail_p : M.tail R.p.val = R.b := R.edgeDart_tail _
@[simp] theorem head_p : M.head R.p.val = R.v := R.edgeDart_head _
@[simp] theorem tail_q : M.tail R.q.val = R.v := R.edgeDart_tail _
@[simp] theorem head_q : M.head R.q.val = R.a := R.edgeDart_head _
@[simp] theorem tail_rev_p : M.tail (R.retained.map.rev R.p).val = R.v := R.head_p
@[simp] theorem tail_rev_q : M.tail (R.retained.map.rev R.q).val = R.a := R.head_q

@[simp] theorem head_rev_p : M.head (R.retained.map.rev R.p).val = R.b := by
  change M.tail (M.rev (M.rev R.p.val)) = R.b
  rw [M.rev_invol, R.tail_p]

@[simp] theorem head_rev_q : M.head (R.retained.map.rev R.q).val = R.v := by
  change M.tail (M.rev (M.rev R.q.val)) = R.v
  rw [M.rev_invol, R.tail_q]

theorem same_tail_rot (d : R.retained.Dart) : M.tail (R.retained.map.rot d).val = M.tail d.val :=
  (R.retained.tail_eq_iff _ _).mp (R.retained.map.tail_rot d)

theorem center_outgoing (hs : M.SimpleEdges) {d : R.retained.Dart} (ht : M.tail d.val = R.v) :
    d = R.retained.map.rev R.p ∨ d = R.q := by
  have h := d.property
  change R.graphModel.graph.Adj (M.tail d.val) (M.head d.val) at h
  rw [ht] at h
  have hm : M.head d.val ∈ R.graphModel.test.neighbors R.v :=
    (NamedTest.mem_neighbors _ _ _).mpr ⟨R.graphModel.supported h.symm, h⟩
  have hEq := SupportedGraph.restore_center_neighbors R.below R.leftEdge R.rightEdge R.liveB
  change M.head d.val ∈ (R.original.restore R.identified R.a R.v R.b _ _ _).test.neighbors R.v at hm
  rw [hEq] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · exact Or.inr (Subtype.ext (hs.unique (ht.trans R.tail_q.symm) (hm.trans R.head_q.symm)))
  · exact Or.inl (Subtype.ext (hs.unique (ht.trans R.tail_rev_p.symm) (hm.trans R.head_rev_p.symm)))

theorem nonfixed_with_other {d e : R.retained.Dart}
    (ht : M.tail d.val = M.tail e.val) (hne : d ≠ e) : R.retained.map.rot d ≠ d := by
  have h := R.retained.map.tail_eq_iff.mp ((R.retained.tail_eq_iff _ _).mpr ht)
  exact fun he => hne (h.eq_of_left he)

theorem center_darts_ne : R.q ≠ R.retained.map.rev R.p := by
  intro he
  have hh := congrArg (fun d : R.retained.Dart => M.head d.val) he
  exact R.endsNe (R.head_q.symm.trans (hh.trans R.head_rev_p))

theorem center_turn_one (hs : M.SimpleEdges) :
    R.retained.map.rot (R.retained.map.rev R.p) = R.q := by
  rcases R.center_outgoing hs ((R.same_tail_rot _).trans R.tail_rev_p) with h | h
  · exact (R.nonfixed_with_other (R.tail_rev_p.trans R.tail_q.symm) R.center_darts_ne.symm h).elim
  · exact h

theorem center_turn_two (hs : M.SimpleEdges) :
    R.retained.map.rot R.q = R.retained.map.rev R.p := by
  rcases R.center_outgoing hs ((R.same_tail_rot _).trans R.tail_q) with h | h
  · exact h
  · exact (R.nonfixed_with_other (R.tail_q.trans R.tail_rev_p.symm) R.center_darts_ne h).elim

omit [Fintype D] in
theorem selected_onlyB {y : M.Vertex} (hy : R.identified.graph.Adj R.b y)
    (hyP : R.original.graph.Adj R.b y) : SupportedGraph.selectedEdge R.original R.identified R.a R.b R.b y := by
  have hya : y ≠ R.a := fun h =>
    (SupportedGraph.merge_absent_removed_end R.below) (h ▸ R.identified.supported hy.symm)
  exact ⟨hyP, by simpa [NamedTest.replace, R.endsNe.symm, hya] using hy,
    (by simp [R.endsNe.symm]), (by simp [hya])⟩

omit [Fintype D] in
theorem selected_onlyA {y : M.Vertex} (hy : R.identified.graph.Adj R.b y)
    (hyP : R.original.graph.Adj R.a y) (hyB : ¬ R.original.graph.Adj R.b y) :
    SupportedGraph.selectedEdge R.original R.identified R.a R.b R.a y := by
  have hya : y ≠ R.a := fun h =>
    (SupportedGraph.merge_absent_removed_end R.below) (h ▸ R.identified.supported hy.symm)
  exact ⟨hyP, by simpa [NamedTest.replace, hya] using hy, fun _ => hyB, (by simp [hya])⟩

theorem leave_left : R.retained.map.rot R.p ≠ R.p := by
  obtain ⟨y, hy, hyP, _⟩ := R.onlyB
  let d := R.edgeDart (show R.graphModel.graph.Adj R.b y from Or.inl (R.selected_onlyB hy hyP))
  have ht : M.tail d.val = R.b := R.edgeDart_tail _
  have hh : M.head d.val = y := R.edgeDart_head _
  refine R.nonfixed_with_other (e := d) (R.tail_p.trans ht.symm) ?_
  intro he
  have hvy : R.v = y :=
    R.head_p.symm.trans ((congrArg (fun d : R.retained.Dart => M.head d.val) he).trans hh)
  exact (SupportedGraph.merge_absent_center R.below) (hvy.symm ▸ R.identified.supported hy.symm)

theorem leave_right : R.retained.map.rot (R.retained.map.rev R.q) ≠ R.retained.map.rev R.q := by
  obtain ⟨y, hy, hyP, hyB⟩ := R.onlyA
  let d := R.edgeDart (show R.graphModel.graph.Adj R.a y from Or.inl (R.selected_onlyA hy hyP hyB))
  have ht : M.tail d.val = R.a := R.edgeDart_tail _
  have hh : M.head d.val = y := R.edgeDart_head _
  refine R.nonfixed_with_other (e := d) (R.tail_rev_q.trans ht.symm) ?_
  intro he
  have hvy : R.v = y :=
    R.head_rev_q.symm.trans ((congrArg (fun d : R.retained.Dart => M.head d.val) he).trans hh)
  exact (SupportedGraph.merge_absent_center R.below) (hvy.symm ▸ R.identified.supported hy.symm)

def path (hs : M.SimpleEdges) : R.retained.map.SmoothPath where
  p := R.p
  q := R.q
  distinct := by
    intro h
    have ht := (R.retained.tail_eq_iff R.p (R.retained.map.rev R.q)).mp h
    rw [R.tail_p, R.tail_rev_q] at ht
    exact R.endsNe ht.symm
  leftCenter := by
    intro h
    have ht := (R.retained.tail_eq_iff (R.retained.map.rev R.p) R.p).mp h
    rw [R.tail_rev_p, R.tail_p] at ht
    exact R.original.graph.irrefl (ht ▸ R.rightEdge)
  rightCenter := by
    intro h
    have ht := (R.retained.tail_eq_iff R.q (R.retained.map.rev R.q)).mp h
    rw [R.tail_q, R.tail_rev_q] at ht
    exact R.original.graph.irrefl (ht ▸ R.leftEdge)
  central₁ := R.center_turn_one hs
  central₂ := R.center_turn_two hs
  leaveRight := R.leave_right
  leaveLeft := R.leave_left

end Restored
end FiveMinus.PlaneMap.RotationSystem
