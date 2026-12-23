module

public import FiveMinus.MillerFundamental
public import FiveMinus.PlaneMapDisc
public import TauCeti.GroupTheory.Perm.Fin

@[expose] public section

/-! Viewing a simple primal closed walk as an oriented cycle in the rotation system. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap
open scoped Classical

noncomputable section

variable {D : Type*} (M : RotationSystem D) {v : M.Vertex} (p : (primal M).Walk v v)

private def walkDart (i : Fin p.length) : D := (p.adj_getVert_succ i.isLt).2.choose

private theorem walkDart_tail (i : Fin p.length) : M.tail (walkDart M p i) = p.getVert i :=
  (p.adj_getVert_succ i.isLt).2.choose_spec.1

private theorem walkDart_head (i : Fin p.length) : M.head (walkDart M p i) = p.getVert (i.val + 1) :=
  (p.adj_getVert_succ i.isLt).2.choose_spec.2

private theorem walkDart_edge (i : Fin p.length) :
    primalEdge M (M.edge (walkDart M p i)) = p.edges[i.val]'(by simp) := by
  rw [Walk.getElem_edges, primalEdge_edge, walkDart_tail, walkDart_head]

private theorem cycle_getVert_rotate (hp : p.IsCycle) (i : Fin p.length) :
    p.getVert (finRotate p.length i) = p.getVert (i.val + 1) := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add]
  change p.getVert ((i.val + 1 % p.length) % p.length) = p.getVert (i.val + 1)
  rw [Nat.mod_eq_of_lt (show 1 < p.length from (by decide : 1 < 3).trans_le hp.three_le_length)]
  have hi := i.isLt
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have he : i.val + 1 = p.length := by omega
    rw [he, Nat.mod_self, p.getVert_length]
    simp

/-- The cycle uses the successive darts of a simple primal closed walk. -/
@[no_expose] def cycleOfWalk (hp : p.IsCycle) : M.Cycle (Fin p.length) where
  next := finRotate p.length
  next_connected i j := TauCeti.isCycleOn_finRotate.2 (Set.mem_univ i) (Set.mem_univ j)
  length := by simpa using hp.three_le_length
  forward := ⟨walkDart M p, fun i j h => Fin.ext (hp.getVert_injOn' i.isLt j.isLt
    ((walkDart_tail M p i).symm.trans ((congrArg M.tail h).trans (walkDart_tail M p j))))⟩
  distinct := fun i j h => Fin.ext (hp.getVert_injOn' i.isLt j.isLt
    ((walkDart_tail M p i).symm.trans (h.trans (walkDart_tail M p j))))
  path i := by
    change M.head (walkDart M p i) = M.tail (walkDart M p (finRotate p.length i))
    rw [walkDart_head, walkDart_tail, cycle_getVert_rotate M p hp]
  noReverse i j h := by
    have he : primalEdge M (M.edge (walkDart M p i)) = primalEdge M (M.edge (walkDart M p j)) := by
      change walkDart M p i = M.rev (walkDart M p j) at h
      rw [h, M.edge_rev]
    rw [walkDart_edge, walkDart_edge] at he
    have hij : i = j := Fin.ext (hp.isTrail.edges_nodup.getElem_inj_iff.mp he)
    exact M.rev_ne _ (hij ▸ h).symm

@[simp] theorem cycleOfWalk_tail (hp : p.IsCycle) (i : Fin p.length) :
    M.tail ((cycleOfWalk M p hp).forward i) = p.getVert i := walkDart_tail M p i

@[simp] theorem cycleOfWalk_head (hp : p.IsCycle) (i : Fin p.length) :
    M.head ((cycleOfWalk M p hp).forward i) = p.getVert (i.val + 1) := walkDart_head M p i

/-- The cut duplicates exactly the unoriented edges of the original walk. -/
theorem cycleOfWalk_edgeSet (hp : p.IsCycle) :
    Set.range (fun i => primalEdge M (M.edge ((cycleOfWalk M p hp).forward i))) = p.edgeSet := by
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    change primalEdge M (M.edge (walkDart M p i)) ∈ p.edges
    rw [walkDart_edge]
    exact List.getElem_mem _
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ p.edges from he)
    exact ⟨⟨i, by simpa using hi⟩, walkDart_edge M p _⟩

section Cut

variable [Fintype D] {I : Type*} [Fintype I] (C : M.Cycle I)

/-- The original faces assigned to the left side of the cut. -/
def leftFaces (i : I) : Set M.Face :=
  {f | C.faceComponent f = C.cut.component (C.leftRim i)}

theorem cut_edge_iff (hs : M.Sphere) (i : I) (d : D) :
    (M.face d ∈ leftFaces M C i) ≠ (M.face (M.rev d) ∈ leftFaces M C i) ↔
      M.edge d ∈ Set.range (M.edge ∘ C.forward) := by
  have he : M.edge d ∈ Set.range (M.edge ∘ C.forward) ↔
      d ∈ Set.range C.forward ∨ M.rev d ∈ Set.range C.forward := by
    constructor
    · rintro ⟨j, hj⟩
      rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp hj.symm) with h | h
      · exact .inl ⟨j, h.symm⟩
      · exact .inr ⟨j, by rw [h, M.rev_invol]⟩
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨j, congrArg M.edge hj⟩
      · exact ⟨j, (congrArg M.edge hj).trans (M.edge_rev d)⟩
  rw [he]
  have hf (j : I) : M.face (C.forward j) ∉ leftFaces M C i := by
    rw [leftFaces, Set.mem_ofPred_eq, C.faceComponent_face, C.cut_component_forward]
    exact fun h => C.cut_separates hs i j h.symm
  have hr (j : I) : M.face (M.rev (C.forward j)) ∈ leftFaces M C i := by
    rw [leftFaces, Set.mem_ofPred_eq, C.faceComponent_face, C.cut_component_reverse]
    exact C.cut.same_component_of_sameFace (C.leftRim_sameFace j i)
  constructor
  · intro h
    by_contra! hab
    apply h
    have hh := C.cut.component_eq_rev (.inl d)
    change C.cut.component (C.cutRev (.inl d)) = _ at hh
    rw [C.cutRev_other hab.1 hab.2] at hh
    simp only [leftFaces, Set.mem_ofPred_eq, C.faceComponent_face, hh]
  · rintro (⟨j, rfl⟩ | ⟨j, hj⟩)
    · exact fun h => hf j (h.symm ▸ hr j)
    · have hd : d = M.rev (C.forward j) := by rw [hj, M.rev_invol]
      rw [← hj, hd]
      exact fun h => hf j (h ▸ hr j)

theorem cut_boundary (hm : SimplePrimal M) (hs : M.Sphere) (i : I) :
    (boundary M (leftFaces M C i)).edgeSet =
      Set.range (fun j => primalEdge M (M.edge (C.forward j))) := by
  ext e
  refine e.inductionOn fun u v => ?_
  constructor
  · rintro ⟨_, d, rfl, rfl, hd⟩
    obtain ⟨j, hj⟩ := (cut_edge_iff M C hs i d).mp hd
    exact ⟨j, congrArg (primalEdge M) hj⟩
  · rintro ⟨j, hj⟩
    rw [← hj]
    change primalEdge M (M.edge (C.forward j)) ∈ (boundary M (leftFaces M C i)).edgeSet
    rw [primalEdge_edge, mem_edgeSet, boundary_dart_iff M hm]
    exact (cut_edge_iff M C hs i (C.forward j)).mpr ⟨j, rfl⟩

/-- Another description of the boundary of a simple cycle gives the same
division of the faces, with a possible exchange of the two sides. -/
theorem cycleOfWalk_partition (hm : SimplePrimal M) (hs : M.Sphere) (hp : p.IsCycle)
    {S : Set M.Face} (hS : p.edgeSet = (boundary M S).edgeSet) (i : Fin p.length) :
    leftFaces M (cycleOfWalk M p hp) i = S ∨ leftFaces M (cycleOfWalk M p hp) i = Sᶜ := by
  apply (boundary_eq_iff M hs.1 hm).mp
  apply edgeSet_inj.mp
  rw [cut_boundary M _ hm hs, cycleOfWalk_edgeSet M p hp, hS]

end Cut

section TwoSides

variable [Fintype D]

/-- The face adjacency graph includes every edge of the map. -/
abbrev dual := cotree M ⊥

/-- If both sides of a nontrivial face partition are connected in the dual,
its boundary is one simple cycle. -/
theorem boundary_cycle_of_connected_sides (hm : SimplePrimal M) (hs : M.Sphere)
    (S : Set M.Face) {f g : M.Face} (hf : f ∈ S) (hg : g ∉ S)
    (hin : ((dual M).induce S).Preconnected) (hout : ((dual M).induce Sᶜ).Preconnected) :
    ∃ (v : M.Vertex) (c : (primal M).Walk v v), c.IsCycle ∧
      c.edgeSet = (boundary M S).edgeSet := by
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_forall_degree_ne_one
    (fun v h => Nat.not_even_one (h ▸ boundary_even M hm S v))
    (boundary_ne_bot M hs.1 hm hf hg)
  let c := p.mapLe (boundary_le_primal M S)
  have hc := hp.mapLe (boundary_le_primal M S)
  let C := cycleOfWalk M c hc
  let i : Fin c.length := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length⟩
  let U := leftFaces M C i
  have hedge : (boundary M U).edgeSet = c.edgeSet :=
    (cut_boundary M C hm hs i).trans (cycleOfWalk_edgeSet M c hc)
  have hsub : boundary M U ≤ boundary M S := by
    rw [← edgeSet_subset_edgeSet, hedge, Walk.edgeSet_mapLe_eq_edgeSet]
    exact p.edgeSet_subset_edgeSet
  have hlocal {a b : M.Face} (hadj : (dual M).Adj a b) (heq : (a ∈ S) = (b ∈ S)) :
      (a ∈ U) = (b ∈ U) := by
    obtain ⟨_, d, rfl, rfl, _⟩ := show (cotree M ⊥).Adj a b from hadj
    by_contra hn
    exact (boundary_dart_iff M hm S d).mp
      (hsub ((boundary_dart_iff M hm U d).mpr hn)) heq
  have hIn (a : M.Face) (ha : a ∈ S) : (a ∈ U) = (f ∈ U) :=
    (hin ⟨a, ha⟩ ⟨f, hf⟩).apply_eq_apply (f := fun x : S => x.val ∈ U)
      (fun x y h => hlocal h (propext (iff_of_true x.property y.property)))
  have hOut (a : M.Face) (ha : a ∉ S) : (a ∈ U) = (g ∈ U) :=
    (hout ⟨a, ha⟩ ⟨g, hg⟩).apply_eq_apply (f := fun x : {x // x ∉ S} => x.val ∈ U)
      (fun x y h => hlocal h (propext (iff_of_false x.property y.property)))
  have hdistinct : (f ∈ U) ≠ (g ∈ U) := by
    intro hsides
    have hall (a : M.Face) : (a ∈ U) = (f ∈ U) := by
      by_cases ha : a ∈ S
      · exact hIn a ha
      · exact (hOut a ha).trans hsides.symm
    exact (cut_edge_iff M C hs i (C.forward i)).mpr ⟨i, rfl⟩
      ((hall _).trans (hall _).symm)
  have hS : U = S ∨ U = Sᶜ := by
    by_cases hfU : f ∈ U
    · have hgU : g ∉ U := fun h => hdistinct (propext (iff_of_true hfU h))
      left
      ext a
      by_cases ha : a ∈ S
      · rw [hIn a ha]; simp [hfU, ha]
      · rw [hOut a ha]; simp [hgU, ha]
    · have hgU : g ∈ U := by
        by_contra hn
        exact hdistinct (propext (iff_of_false hfU hn))
      right
      ext a
      by_cases ha : a ∈ S
      · rw [hIn a ha]; simp [hfU, ha]
      · rw [hOut a ha]; simp [hgU, ha]
  exact ⟨v, c, hc, hedge.symm.trans (congrArg SimpleGraph.edgeSet ((boundary_eq_iff M hs.1 hm).mpr hS))⟩

end TwoSides

end

end FiveMinus.Miller
