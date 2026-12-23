module

public import FiveMinus.PlaneMapArea
public import FiveMinus.PlaneMapFaces
public import FiveMinus.MillerCycle

@[expose] public section

/-! In a retained map, two occurrences of the same vertex on one face
would lie on opposite sides of a cycle through the two incident darts. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm SimpleGraph
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

/-- A two-connected retained graph has simple facial cycles without any
prior assumption on the Euler characteristic of the retained rotation. -/
theorem simpleFace_of_vertex_deletion (hM : M.Sphere) (hs : M.SimpleEdges)
    (connected : ∀ v, (S.map.underlyingGraph.induce {w | w ≠ v}).Preconnected)
    (f : S.map.Face) : S.map.SimpleFace f := by
  intro a b ha hb ht
  by_contra ne
  let v := S.map.tail a
  let u := S.map.head a
  let w := S.map.head b
  let K := S.map.underlyingGraph
  have huv : u ≠ v := (S.simpleEdges hs).noLoop a |>.symm
  have hwv : w ≠ v := fun h => (S.simpleEdges hs).noLoop b (ht.symm.trans h.symm)
  have huw : u ≠ w := fun he => ne ((S.simpleEdges hs).unique ht he)
  obtain ⟨p₀, hp₀⟩ := (connected v).exists_isPath ⟨u, huv⟩ ⟨w, hwv⟩
  let p : K.Walk u w := p₀.map (SimpleGraph.Embedding.induce {x | x ≠ v}).toHom
  have hp : p.IsPath := hp₀.map Subtype.val_injective
  have hv : v ∉ p.support := by
    rw [show p.support = p₀.support.map Subtype.val by exact p₀.support_map _]
    rintro hm
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
    exact x.property hx
  have hva : K.Adj v u := ⟨huv.symm, a, rfl, rfl⟩
  have hbv : K.Adj w v := ⟨hwv, S.map.rev b, rfl, by
    change S.map.tail (S.map.rev (S.map.rev b)) = _
    rw [S.map.rev_invol]
    exact ht.symm⟩
  let r : K.Walk v v := .cons hva (p.concat hbv)
  have hr : r.IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hp.concat hv hbv, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hv (p.fst_mem_support_of_mem_edges h)
    · rcases Sym2.eq_iff.mp h with h | h
      · exact hwv h.1.symm
      · exact huw h.2
  let q : (Miller.primal M).Walk (S.vertexEmbedding v) (S.vertexEmbedding v) := r.map S.vertexHom
  have hq : q.IsCycle := hr.map S.vertexEmbedding.injective
  let C := Miller.cycleOfWalk M q hq
  have hd (j : Fin q.length) : C.forward j ∈ S.darts := by
    have length_eq : q.length = r.length := Walk.length_map S.vertexHom r
    have hj := j.isLt.trans_le length_eq.le
    obtain ⟨_, d, hdt, hdh⟩ := r.adj_getVert_succ hj
    have h₁ := Miller.cycleOfWalk_tail M q hq j
    have h₂ := Miller.cycleOfWalk_head M q hq j
    change M.tail (C.forward j) = (r.map S.vertexHom).getVert j at h₁
    change M.head (C.forward j) = (r.map S.vertexHom).getVert (j.val + 1) at h₂
    rw [Walk.getVert_map] at h₁ h₂
    have he := hs.unique (h₁.trans (congrArg S.vertexEmbedding hdt).symm)
      (h₂.trans (congrArg S.vertexEmbedding hdh).symm)
    exact he.symm ▸ d.property
  let first : Fin q.length := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hq.three_le_length⟩
  let last : Fin q.length := ⟨q.length - 1, by have := hq.three_le_length; omega⟩
  have ha' : C.forward first = a.val := by
    apply hs.unique
    · rw [Miller.cycleOfWalk_tail, show first.val = 0 from rfl, Walk.getVert_zero]
      rfl
    · rw [Miller.cycleOfWalk_head, show first.val + 1 = 1 from rfl]
      change (r.map S.vertexHom).getVert 1 = _
      rw [Walk.getVert_map]
      change S.vertexEmbedding ((Walk.cons hva (p.concat hbv)).getVert 1) = _
      simp [Walk.getVert_cons_succ, u]
      rfl
  have hb' : C.forward last = M.rev b.val := by
    apply hs.unique
    · rw [Miller.cycleOfWalk_tail, show last.val = q.length - 1 from rfl]
      change q.penultimate = _
      change (r.map S.vertexHom).getVert ((r.map S.vertexHom).length - 1) = _
      rw [Walk.length_map, Walk.getVert_map]
      change S.vertexEmbedding r.penultimate = _
      have hlast : r = (Walk.cons hva p).concat hbv := by simp only [r, Walk.concat_cons]
      rw [hlast, Walk.penultimate_concat]
      rfl
    · have hi : last.val + 1 = q.length := by
        change q.length - 1 + 1 = q.length
        have := hq.three_le_length
        omega
      rw [Miller.cycleOfWalk_head, hi, Walk.getVert_length]
      change M.tail a.val = M.tail (M.rev (M.rev b.val))
      rw [M.rev_invol]
      exact (S.tail_eq_iff a b).mp ht
  have hcomponent := S.cut_component_of_same_face C hd (ha.trans hb.symm)
  rw [← ha', show b.val = M.rev (C.forward last) by rw [hb', M.rev_invol],
    C.cut_component_forward, C.cut_component_reverse] at hcomponent
  exact C.cut_separates hM last first hcomponent.symm

/-- A two-connected retained graph with a nontrivial rotation at each vertex
has the face data needed to construct its fillings. -/
theorem facial_of_vertex_deletion (hM : M.Sphere) (hs : M.SimpleEdges)
    (nonempty : Nonempty S.Dart) (preconnected : S.map.underlyingGraph.Preconnected)
    (deleted : ∀ v, (S.map.underlyingGraph.induce {w | w ≠ v}).Preconnected)
    (large : 3 ≤ S.map.vertexCount) : S.Facial where
  nonempty := nonempty
  connected := S.map.connected_of_preconnected preconnected
  simple := S.simpleFace_of_vertex_deletion hM hs deleted
  length := S.map.perimeter_ge_three (S.simpleEdges hs)
    (S.map.rot_ne_of_vertex_deletion (S.simpleEdges hs) large deleted)

theorem facial_of_graph (K : SimpleGraph M.Vertex) (le : K ≤ M.underlyingGraph)
    (hM : M.Sphere) (hs : M.SimpleEdges) (large : 3 ≤ Fintype.card K.support)
    (connected : (K.induce K.support).Preconnected)
    (deleted : ∀ v : K.support, ((K.induce K.support).induce {w | w ≠ v}).Preconnected) :
    (ofGraph K).Facial := by
  let T := ofGraph K
  let e := ofGraphIso K le
  have hn : 3 ≤ T.map.vertexCount := by
    rw [T.map.vertexCount_eq, Fintype.card_congr e.toEquiv]
    exact large
  have hne : Nonempty T.Dart := by
    have nonempty : Nonempty T.map.Vertex := Fintype.card_pos_iff.mp (by
      rw [← T.map.vertexCount_eq]
      omega)
    exact ⟨(T.map.tail_surjective (Classical.choice nonempty)).choose⟩
  apply T.facial_of_vertex_deletion hM hs hne (e.preconnected_iff.mpr connected) _ hn
  intro v
  have hb : Set.BijOn e {w | w ≠ v} {w | w ≠ e v} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro w hw
      exact fun h => hw (e.injective h)
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      exact fun h => hw (by rw [← h, e.apply_symm_apply])
  exact (e.induce hb).preconnected_iff.mpr (deleted (e v))

end FiveMinus.PlaneMap.RotationSystem.Retained
