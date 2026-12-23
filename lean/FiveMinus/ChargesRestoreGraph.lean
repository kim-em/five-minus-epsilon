module

public import FiveMinus.ChargesRestoreMap

@[expose] public section

/-! Smoothing the retained restored graph gives back the identified graph
with its original vertex names. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge Equiv Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored) (hs : M.SimpleEdges)

omit [Fintype D] in
theorem center_ne_removed_end : R.v ≠ R.a := fun h => R.original.graph.irrefl (h ▸ R.leftEdge)

theorem core_of_kept (d : (R.path hs).Kept) :
    SupportedGraph.selectedEdge R.original R.identified R.a R.b (M.tail d.val.val) (M.head d.val.val) := by
  have h := d.val.property
  change R.graphModel.graph.Adj (M.tail d.val.val) (M.head d.val.val) at h
  rcases h with h | ⟨ht, hh | hh⟩ | ⟨hh, ht | ht⟩
  · exact h
  · exact (d.property.2.2.1 (Subtype.ext (hs.unique (ht.trans R.tail_q.symm) (hh.trans R.head_q.symm)))).elim
  · exact (d.property.2.1 (Subtype.ext (hs.unique (ht.trans R.tail_rev_p.symm) (hh.trans R.head_rev_p.symm)))).elim
  · exact (d.property.2.2.2 (Subtype.ext (hs.unique (ht.trans R.tail_rev_q.symm) (hh.trans R.head_rev_q.symm)))).elim
  · exact (d.property.1 (Subtype.ext (hs.unique (ht.trans R.tail_p.symm) (hh.trans R.head_p.symm)))).elim

theorem kept_of_core (d : R.retained.Dart)
    (h : SupportedGraph.selectedEdge R.original R.identified R.a R.b (M.tail d.val) (M.head d.val)) :
    (R.path hs).kept d := by
  have nv₁ : M.tail d.val ≠ R.v := by
    intro htv
    have hm := R.identified.supported h.2.1
    rw [htv] at hm
    exact (SupportedGraph.merge_absent_center R.below)
      (by simpa [NamedTest.replace, R.center_ne_removed_end] using hm)
  have nv₂ : M.head d.val ≠ R.v := by
    intro htv
    have hm := R.identified.supported h.2.1.symm
    rw [htv] at hm
    exact (SupportedGraph.merge_absent_center R.below)
      (by simpa [NamedTest.replace, R.center_ne_removed_end] using hm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    exact nv₂ ((congrArg (fun d : R.retained.Dart => M.head d.val) he).trans R.head_p)
  · intro he
    exact nv₁ ((congrArg (fun d : R.retained.Dart => M.tail d.val) he).trans R.tail_rev_p)
  · intro he
    exact nv₁ ((congrArg (fun d : R.retained.Dart => M.tail d.val) he).trans R.tail_q)
  · intro he
    exact nv₂ ((congrArg (fun d : R.retained.Dart => M.head d.val) he).trans R.head_rev_q)

abbrev replaceName {T : Type*} (a b x : T) : T :=
  @NamedTest.replace T (fun u v => Classical.propDecidable (u = v)) a b x

def label : (R.path hs).map.Vertex ↪ M.Vertex :=
  ((R.path hs).vertexEmbedding.trans (Function.Embedding.subtype _)).trans R.retained.vertexEmbedding

theorem collapse_label (x : R.retained.map.Vertex) :
    R.retained.vertexEmbedding ((R.path hs).collapse x) =
      replaceName R.a R.b (R.retained.vertexEmbedding x) := by
  have hleft : R.retained.vertexEmbedding (R.retained.map.tail R.p) = R.b := R.tail_p
  have hright : R.retained.vertexEmbedding (R.retained.map.head R.q) = R.a := R.head_q
  change R.retained.vertexEmbedding
    (if x = R.retained.map.head R.q then R.retained.map.tail R.p else x) =
      replaceName R.a R.b (R.retained.vertexEmbedding x)
  by_cases h : x = R.retained.map.head R.q
  · simp [h, replaceName, NamedTest.replace, hleft, hright]
  · have h' : R.retained.vertexEmbedding x ≠ R.a := fun he =>
      h (R.retained.vertexEmbedding.injective (he.trans hright.symm))
    simp [h, replaceName, NamedTest.replace, h']

theorem label_tail (d : (R.path hs).Kept) :
    R.label hs ((R.path hs).map.tail d) = replaceName R.a R.b (M.tail d.val.val) := by
  change R.retained.vertexEmbedding (((R.path hs).vertexEmbedding ((R.path hs).map.tail d)).val) = _
  rw [(R.path hs).vertexEmbedding_tail, R.collapse_label]
  rfl

theorem label_head (d : (R.path hs).Kept) :
    R.label hs ((R.path hs).map.head d) = replaceName R.a R.b (M.head d.val.val) :=
  R.label_tail hs ((R.path hs).map.rev d)

theorem label_live (x : (R.path hs).map.Vertex) : R.label hs x ∈ R.identified.live := by
  obtain ⟨d, rfl⟩ := (R.path hs).map.tail_surjective x
  rw [R.label_tail]
  exact R.identified.supported (R.core_of_kept hs d).2.1

theorem label_adj {x y : (R.path hs).map.Vertex} :
    (R.path hs).map.underlyingGraph.Adj x y ↔ R.identified.graph.Adj (R.label hs x) (R.label hs y) := by
  constructor
  · rintro ⟨_, d, rfl, rfl⟩
    rw [R.label_tail, R.label_head]
    exact (R.core_of_kept hs d).2.1
  · intro h
    obtain ⟨u, z, he, hu, hz⟩ := SupportedGraph.selectedEdge_exists R.below R.endsNe h
    let d := R.edgeDart (show R.graphModel.graph.Adj u z from Or.inl he)
    have ht : M.tail d.val = u := R.edgeDart_tail _
    have hh : M.head d.val = z := R.edgeDart_head _
    let e : (R.path hs).Kept := ⟨d, R.kept_of_core hs d (by simpa only [ht, hh] using he)⟩
    refine ⟨fun eq => R.identified.graph.irrefl (eq ▸ h), e,
      (R.label hs).injective ?_, (R.label hs).injective ?_⟩
    · rw [R.label_tail]
      exact (congrArg (replaceName R.a R.b) ht).trans hu
    · rw [R.label_head]
      exact (congrArg (replaceName R.a R.b) hh).trans hz

theorem label_surj (hasNeighbor : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y)
    {x : M.Vertex} (hx : x ∈ R.identified.live) : ∃ y, R.label hs y = x := by
  obtain ⟨y, hy⟩ := hasNeighbor x hx
  obtain ⟨u, z, he, hu, _⟩ := SupportedGraph.selectedEdge_exists R.below R.endsNe hy
  let d := R.edgeDart (show R.graphModel.graph.Adj u z from Or.inl he)
  have ht : M.tail d.val = u := R.edgeDart_tail _
  have hh : M.head d.val = z := R.edgeDart_head _
  let e : (R.path hs).Kept := ⟨d, R.kept_of_core hs d (by simpa only [ht, hh] using he)⟩
  exact ⟨(R.path hs).map.tail e, (R.label_tail hs e).trans
    ((congrArg (replaceName R.a R.b) ht).trans hu)⟩

/-- The identified critical graph and the smoothed rotation have the same
graph, with the merged vertex using its original chosen representative. -/
def graphIso (hasNeighbor : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y) :
    (R.path hs).map.underlyingGraph ≃g R.identified.graph.induce (R.identified.live : Set M.Vertex) := by
  let e := Equiv.ofBijective (fun x => (⟨R.label hs x, R.label_live hs x⟩ : {v // v ∈ R.identified.live}))
    ⟨fun _ _ h => (R.label hs).injective (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy⟩ := R.label_surj hs hasNeighbor x.property
      exact ⟨y, Subtype.ext hy⟩⟩
  exact ⟨e, (R.label_adj hs).symm⟩

end FiveMinus.PlaneMap.RotationSystem.Restored
