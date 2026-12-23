module

public import FiveMinus.PlaneMapDisc
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-! The two discs cut from a simple sphere carry subgraphs of the original graph. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm
open scoped Classical

universe u v

variable {D : Type u} (M : RotationSystem D)

/-- The simple graph on the vertex orbits, with adjacency witnessed by darts. -/
def underlyingGraph : SimpleGraph M.Vertex where
  Adj x y := x ≠ y ∧ ∃ d, M.tail d = x ∧ M.head d = y
  symm := ⟨by
    rintro x y ⟨hne, d, rfl, rfl⟩
    exact ⟨hne.symm, M.rev d, rfl, congrArg M.tail (M.rev_invol d)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure SimpleEdges : Prop where
  noLoop : ∀ d, M.tail d ≠ M.head d
  unique : ∀ ⦃d e⦄, M.tail d = M.tail e → M.head d = M.head e → d = e

def dartEquiv (h : M.SimpleEdges) : D ≃ M.underlyingGraph.Dart :=
  Equiv.ofBijective (fun d => ⟨(M.tail d, M.head d), h.noLoop d, d, rfl, rfl⟩) (by
    refine ⟨?_, ?_⟩
    · intro d e he
      exact h.unique (congrArg (fun a : M.underlyingGraph.Dart => a.fst) he)
        (congrArg (fun a : M.underlyingGraph.Dart => a.snd) he)
    · intro d
      obtain ⟨_, e, ht, hh⟩ := d.adj
      exact ⟨e, SimpleGraph.Dart.ext _ _ (Prod.ext ht hh)⟩)

def vertexComponent : M.Vertex → M.Component :=
  Quotient.lift M.component (fun _ _ h => M.same_component_of_sameVertex (Quotient.sound h))

@[simp] theorem vertexComponent_tail (d : D) : M.vertexComponent (M.tail d) = M.component d := rfl

@[simp] theorem vertexComponent_head (d : D) : M.vertexComponent (M.head d) = M.component d :=
  M.component_eq_rev d

theorem vertexComponent_eq_of_reachable {u v : M.Vertex} (h : M.underlyingGraph.Reachable u v) :
    M.vertexComponent u = M.vertexComponent v := by
  refine h.elim (fun p => ?_)
  clear h
  induction p with
  | nil => rfl
  | cons a p ih =>
      obtain ⟨_, d, rfl, rfl⟩ := a
      exact ((M.vertexComponent_tail d).trans (M.vertexComponent_head d).symm).trans ih

theorem connected_of_preconnected (h : M.underlyingGraph.Preconnected) : M.Connected :=
  fun a b => M.vertexComponent_eq_of_reachable (h (M.tail a) (M.tail b))

namespace Cycle

variable {M} {I : Type v} [Fintype I] (C : M.Cycle I) [Fintype D]

/-- Project a vertex of a cut component to its original vertex. -/
def sideVertex (c : C.cut.Component) : (C.cut.restrict c).Vertex → M.Vertex :=
  Quotient.lift (fun d : C.cut.ComponentDarts c => C.originalTail d.val) (fun a b h => by
    have h' : (C.cut.restrict c).tail a = (C.cut.restrict c).tail b := Quotient.sound h
    exact (C.cut.tail_eq_iff.mp ((C.cut.restrict_tail_eq_iff c).mp h')).apply_eq_of_apply_eq
      C.originalTail_rot)

omit [Fintype D] in
theorem sideVertex_tail (c : C.cut.Component) (d : C.cut.ComponentDarts c) :
    C.sideVertex c ((C.cut.restrict c).tail d) = M.tail (C.originalDart d.val) :=
  (C.tail_originalDart d.val).symm

theorem sideVertex_injective (hM : M.Sphere) (c : C.cut.Component) :
    Function.Injective (C.sideVertex c) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (C.cut.restrict c).tail_surjective x
  obtain ⟨b, rfl⟩ := (C.cut.restrict c).tail_surjective y
  apply (C.cut.restrict_tail_eq_iff c).mpr
  exact C.cut_sameVertex hM h (a.property.trans b.property.symm)

def sideVertexEmbedding (hM : M.Sphere) (c : C.cut.Component) :
    (C.cut.restrict c).Vertex ↪ M.Vertex :=
  ⟨C.sideVertex c, C.sideVertex_injective hM c⟩

def sideDartEmbedding (hM : M.Sphere) (c : C.cut.Component) : C.cut.ComponentDarts c ↪ D :=
  ⟨fun d => C.originalDart d.val, fun a b h =>
    Subtype.ext (C.originalDart_injective_onComponent hM (a.property.trans b.property.symm) h)⟩

omit [Fintype D] in
theorem sideVertex_head (c : C.cut.Component) (d : C.cut.ComponentDarts c) :
    C.sideVertex c ((C.cut.restrict c).head d) = M.head (C.originalDart d.val) := by
  rw [head, C.sideVertex_tail]
  exact congrArg M.tail (C.originalDart_rev d.val)

/-- A simple cycle in a cut component gives the same simple cycle in the host. -/
def liftSideCycle (hM : M.Sphere) (c : C.cut.Component) {J : Type*} [Fintype J]
    (B : (C.cut.restrict c).Cycle J) : M.Cycle J where
  next := B.next
  next_connected := B.next_connected
  length := B.length
  forward := B.forward.trans (C.sideDartEmbedding hM c)
  distinct := by
    intro i j h
    change M.tail (C.originalDart (B.forward i).val) =
      M.tail (C.originalDart (B.forward j).val) at h
    exact B.distinct ((C.sideVertexEmbedding hM c).injective
      ((C.sideVertex_tail c _).trans (h.trans (C.sideVertex_tail c _).symm)))
  path i := by
    change M.head (C.originalDart (B.forward i).val) =
      M.tail (C.originalDart (B.forward (B.next i)).val)
    exact (C.sideVertex_head c _).symm.trans
      ((congrArg (C.sideVertex c) (B.path i)).trans (C.sideVertex_tail c _))
  noReverse := by
    intro i j h
    apply B.noReverse i j
    apply (C.sideDartEmbedding hM c).injective
    change C.originalDart (B.forward i).val = C.originalDart (C.cut.rev (B.forward j).val)
    rw [C.originalDart_rev]
    exact h

theorem side_simpleEdges (hM : M.Sphere) (h : M.SimpleEdges) (c : C.cut.Component) :
    (C.cut.restrict c).SimpleEdges := by
  refine ⟨?_, ?_⟩
  · intro d hd
    apply h.noLoop (C.sideDartEmbedding hM c d)
    exact (C.sideVertex_tail c d).symm.trans
      ((congrArg (C.sideVertex c) hd).trans (C.sideVertex_head c d))
  · intro a b ht hh
    apply (C.sideDartEmbedding hM c).injective
    apply h.unique
    · exact (C.sideVertex_tail c a).symm.trans
        ((congrArg (C.sideVertex c) ht).trans (C.sideVertex_tail c b))
    · exact (C.sideVertex_head c a).symm.trans
        ((congrArg (C.sideVertex c) hh).trans (C.sideVertex_head c b))

/-- The projected simple graph of a side is a subgraph of the original graph. -/
theorem side_graph_le (hM : M.Sphere) (c : C.cut.Component) :
    ((C.cut.restrict c).underlyingGraph.map (C.sideVertexEmbedding hM c)) ≤ M.underlyingGraph := by
  rintro u v ⟨hne, x, y, ⟨_, d, ht, hh⟩, hx, hy⟩
  refine ⟨hne, C.originalDart d.val, ?_, ?_⟩
  · exact (C.sideVertex_tail c d).symm.trans ((congrArg (C.sideVertex c) ht).trans hx)
  · exact (C.sideVertex_head c d).symm.trans ((congrArg (C.sideVertex c) hh).trans hy)

theorem common_vertices (hM : M.Sphere) (i : I) {v : M.Vertex} :
    v ∈ Set.range (C.sideVertex (C.cut.component (C.leftRim i))) ∧
      v ∈ Set.range (C.sideVertex (C.cut.component (C.rightRim i))) ↔
      v ∈ Set.range (M.tail ∘ C.forward) := by
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    by_contra h
    obtain ⟨a, rfl⟩ := (C.leftSide i).tail_surjective u
    obtain ⟨b, rfl⟩ := (C.rightSide i).tail_surjective w
    change C.originalTail a.val = v at hu
    change C.originalTail b.val = v at hw
    have hcut := C.cut_sameVertex_offCycle a.val b.val (hu.trans hw.symm) (hu.symm ▸ h)
    have hc := C.cut.same_component_of_sameVertex hcut
    exact C.cut_separates hM i i (a.property.symm.trans (hc.trans b.property))
  · rintro ⟨j, rfl⟩
    have hl := C.cut.same_component_of_sameFace (C.leftRim_sameFace j i)
    have hr := C.cut.same_component_of_sameFace (C.rightRim_sameFace j i)
    refine ⟨⟨(C.leftSide i).tail ⟨C.leftRim j, hl⟩, ?_⟩,
      ⟨(C.rightSide i).tail ⟨.inl (C.forward j), (C.cut_component_forward j).trans hr⟩, rfl⟩⟩
    exact C.tail_incoming j

end Cycle

end FiveMinus.PlaneMap.RotationSystem
