module

public import FiveMinus.PlaneMap
public import FiveMinus.MillerTree
public import TauCeti.Combinatorics.SimpleGraph.EvenDegree

@[expose] public section

/-! The complementary dual tree of a spanning tree in a sphere rotation system. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap Equiv
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} (M : RotationSystem D)

/-- The primal edges have no loops or parallel edges. -/
structure SimplePrimal : Prop where
  no_loop : ∀ d, M.tail d ≠ M.head d
  unique_dart : ∀ ⦃d e⦄, M.tail d = M.tail e → M.head d = M.head e → d = e

/-- The graph on the vertices of the map. -/
def primal : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ d, M.tail d = u ∧ M.head d = v
  symm := ⟨by
    rintro u v ⟨hne, d, hu, hv⟩
    exact ⟨hne.symm, M.rev d, hv, by simpa [RotationSystem.head, M.rev_invol d] using hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph on the faces joined by edges outside a primal subgraph. -/
def cotree (T : SimpleGraph M.Vertex) : SimpleGraph M.Face where
  Adj f g := f ≠ g ∧ ∃ d, M.face d = f ∧ M.face (M.rev d) = g ∧ ¬ T.Adj (M.tail d) (M.head d)
  symm := ⟨by
    rintro f g ⟨hne, d, hf, hg, ht⟩
    refine ⟨hne.symm, M.rev d, hg, by simpa [M.rev_invol d] using hf, ?_⟩
    simpa [RotationSystem.head, M.rev_invol d, T.adj_comm] using ht⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Edges with one face in the set and the opposite face outside it. -/
def boundary (S : Set M.Face) : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ d, M.tail d = u ∧ M.head d = v ∧
    ((M.face d ∈ S) ≠ (M.face (M.rev d) ∈ S))
  symm := ⟨by
    rintro u v ⟨hne, d, hu, hv, hs⟩
    refine ⟨hne.symm, M.rev d, hv, by simpa [RotationSystem.head, M.rev_invol d] using hu, ?_⟩
    simpa [M.rev_invol d] using hs.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem boundary_le_primal (S : Set M.Face) : boundary M S ≤ primal M := by
  rintro u v ⟨hne, d, hu, hv, _⟩
  exact ⟨hne, d, hu, hv⟩

theorem boundary_dart_iff (hm : SimplePrimal M) (S : Set M.Face) (d : D) :
    (boundary M S).Adj (M.tail d) (M.head d) ↔
      (M.face d ∈ S) ≠ (M.face (M.rev d) ∈ S) := by
  constructor
  · rintro ⟨_, e, ht, hh, he⟩
    rwa [hm.unique_dart ht hh] at he
  · exact fun h => ⟨hm.no_loop d, d, rfl, rfl, h⟩

/-- Advancing the vertex rotation passes the face of the opposite dart. -/
theorem face_rot (d : D) : M.face (M.rot d) = M.face (M.rev d) := by
  simpa [RotationSystem.facePerm, M.rev_invol d] using M.face_facePerm (M.rev d)

private def rotateAt (u : M.Vertex) : Perm {d : D // M.tail d = u} :=
  Equiv.subtypeEquiv M.rot (by simp)

/-- Neighbours in the boundary correspond to precisely the darts at which its
two incident face colours differ. -/
private def boundaryNeighbors (hm : SimplePrimal M) (S : Set M.Face) (u : M.Vertex) :
    (boundary M S).neighborSet u ≃
      {d : {d : D // M.tail d = u} // (M.face d.val ∈ S) ≠ (M.face (M.rev d.val) ∈ S)} := by
  let B := {d : {d : D // M.tail d = u} // (M.face d.val ∈ S) ≠ (M.face (M.rev d.val) ∈ S)}
  let k (d : B) : (boundary M S).neighborSet u :=
    ⟨M.head d.val.val, fun he => hm.no_loop d.val.val (d.val.property.trans he),
      d.val.val, d.val.property, rfl, d.property⟩
  apply (Equiv.ofBijective k ?_).symm
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (Subtype.ext (hm.unique_dart (a.val.property.trans b.val.property.symm)
      (congrArg Subtype.val hab)))
  · rintro ⟨v, _, d, hd, rfl, hs⟩
    exact ⟨⟨⟨d, hd⟩, hs⟩, rfl⟩

/-- A face boundary has even degree at every vertex. The counts of the two
kinds of colour transition agree around a vertex rotation. -/
theorem boundary_even [Fintype D] (hm : SimplePrimal M) (S : Set M.Face) (u : M.Vertex) :
    Even ((boundary M S).degree u) := by
  let A := {d : D // M.tail d = u}
  let c (d : A) : Prop := M.face d.val ∈ S
  let r (d : A) : Prop := M.face (M.rev d.val) ∈ S
  let flip (d : A) := c d ≠ r d
  have heq : (∑ d : A, if c d then (1 : ℤ) else 0) = ∑ d : A, if r d then (1 : ℤ) else 0 := by
    apply Fintype.sum_equiv (rotateAt M u).symm
    intro d
    have h := face_rot M ((rotateAt M u).symm d).val
    change M.face ((rotateAt M u) ((rotateAt M u).symm d)).val = _ at h
    simpa [c, r] using congrArg (fun f => if f ∈ S then (1 : ℤ) else 0) h
  have hflip (d : A) :
      (if flip d then (1 : ℤ) else 0) =
        ((if c d then 1 else 0) - (if r d then 1 else 0)) + 2 * (if ¬ c d ∧ r d then 1 else 0) := by
    by_cases hc : c d <;> by_cases hr : r d <;> simp [flip, hc, hr]
  have hcard : (boundary M S).degree u = Fintype.card {d : A // flip d} := by
    rw [← card_neighborSet_eq_degree]
    exact Fintype.card_congr (boundaryNeighbors M hm S u)
  let k := (univ.filter fun d : A => ¬ c d ∧ r d).card
  have hcount : (∑ d : A, if flip d then (1 : ℤ) else 0) =
      2 * ∑ d : A, if ¬ c d ∧ r d then (1 : ℤ) else 0 := by
    simp only [hflip, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← heq, sub_self, zero_add]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hcount
  change ((univ.filter flip).card : ℤ) = 2 * (k : ℤ) at hcount
  refine ⟨k, hcard.trans ((Fintype.card_subtype flip).trans ?_)⟩
  exact_mod_cast (hcount.trans (two_mul (k : ℤ)))

/-- The primal graph is connected when the rotation system is connected. -/
theorem primal_connected [Nonempty D] (hc : M.Connected) (hm : SimplePrimal M) :
    (primal M).Connected := by
  have : Nonempty M.Vertex := Nonempty.map M.tail inferInstance
  refine ⟨fun u v => ?_⟩
  obtain ⟨d, rfl⟩ := M.tail_surjective u
  obtain ⟨e, rfl⟩ := M.tail_surjective v
  exact ConnectedComponent.exact (M.eq_of_sameComponent
    (f := fun d => (primal M).connectedComponentMk (M.tail d))
    (fun d => congrArg _ (M.tail_rot d))
    (fun d => ConnectedComponent.sound ((show (primal M).Adj (M.tail d) (M.head d) from
      ⟨hm.no_loop d, d, rfl, rfl⟩).reachable.symm)) (hc d e))

/-- In a connected loopless map, a proper, nonempty set of faces has a nonempty boundary. -/
theorem boundary_ne_bot (hc : M.Connected) (hm : SimplePrimal M) {S : Set M.Face}
    {f g : M.Face} (hf : f ∈ S) (hg : g ∉ S) : boundary M S ≠ ⊥ := by
  intro h
  have hrev (d : D) : (M.face (M.rev d) ∈ S) = (M.face d ∈ S) := by
    by_contra hd
    exact (bot_adj _ _).mp (h ▸ (show (boundary M S).Adj (M.tail d) (M.head d) from
      ⟨hm.no_loop d, d, rfl, rfl, Ne.symm hd⟩))
  obtain ⟨d, rfl⟩ := M.face_surjective f
  obtain ⟨e, rfl⟩ := M.face_surjective g
  exact hg ((M.eq_of_sameComponent (f := fun d => M.face d ∈ S)
    (fun d => (congrArg (fun f => f ∈ S) (face_rot M d)).trans (hrev d)) hrev (hc d e)) ▸ hf)

/-- A face set with a given boundary is unique up to taking its complement. -/
theorem boundary_eq_iff (hc : M.Connected) (hm : SimplePrimal M) {S U : Set M.Face} :
    boundary M S = boundary M U ↔ S = U ∨ S = Uᶜ := by
  constructor
  · intro h
    let c (d : D) := (M.face d ∈ S) = (M.face d ∈ U)
    have hrev (d : D) : c (M.rev d) = c d := by
      have he := (boundary_dart_iff M hm S d).symm.trans
        (h ▸ boundary_dart_iff M hm U d : (boundary M S).Adj (M.tail d) (M.head d) ↔ _)
      unfold c
      apply propext
      by_cases hfS : M.face d ∈ S <;> by_cases hfU : M.face d ∈ U <;>
        by_cases hgS : M.face (M.rev d) ∈ S <;> by_cases hgU : M.face (M.rev d) ∈ U <;>
        simp_all only [eq_self, ne_eq, not_true_eq_false, iff_true,
          iff_false, not_false_eq_true, true_ne_false, false_ne_true]
    have hrot (d : D) : c (M.rot d) = c d := by
      simpa only [c, face_rot M d] using hrev d
    by_cases hv : Nonempty D
    · obtain ⟨d⟩ := hv
      have hall (e : D) := M.eq_of_sameComponent hrot hrev (hc e d)
      by_cases hbase : c d
      · left
        ext f
        obtain ⟨e, rfl⟩ := M.face_surjective f
        have he : c e := (hall e).symm ▸ hbase
        exact Iff.of_eq he
      · right
        ext f
        obtain ⟨e, rfl⟩ := M.face_surjective f
        have hne : ¬ c e := (hall e).symm ▸ hbase
        change M.face e ∈ S ↔ M.face e ∉ U
        change (M.face e ∈ S) ≠ (M.face e ∈ U) at hne
        by_cases h : M.face e ∈ U <;> simp_all
    · left
      ext f
      obtain ⟨e, _⟩ := M.face_surjective f
      exact (hv ⟨e⟩).elim
  · rintro (rfl | rfl)
    · rfl
    · ext u v
      simp only [boundary, Set.mem_compl_iff]
      exact and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ =>
        and_congr_right fun _ => not_congr ⟨fun h => propext
          (not_not.symm.trans ((not_congr (Iff.of_eq h)).trans not_not)),
          fun h => propext (not_congr (Iff.of_eq h))⟩

/-- A dual cut cannot have its entire boundary in a primal forest. -/
theorem cotree_preconnected [Fintype D] (hc : M.Connected) (hm : SimplePrimal M)
    {T : SimpleGraph M.Vertex} (ht : T.IsAcyclic) : (cotree M T).Preconnected := by
  intro f g
  by_contra hfg
  let S : Set M.Face := {g | (cotree M T).Reachable f g}
  have hB : boundary M S ≤ T := by
    rintro u v ⟨_, d, rfl, rfl, hdiff⟩
    by_contra hd
    have hfaces : M.face d ≠ M.face (M.rev d) := fun he => hdiff (congrArg (· ∈ S) he)
    have hdual : (cotree M T).Adj (M.face d) (M.face (M.rev d)) :=
      ⟨hfaces, d, rfl, rfl, hd⟩
    exact hdiff (propext ⟨fun he => he.trans hdual.reachable, fun he => he.trans hdual.reachable.symm⟩)
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_forall_degree_ne_one
    (fun v h => Nat.not_even_one (h ▸ boundary_even M hm S v))
    (boundary_ne_bot M hc hm (S := S) (f := f) (g := g) Reachable.rfl hfg)
  exact ht (p.mapLe hB) (hp.mapLe hB)

/-- The unoriented primal endpoints of a map edge. -/
def primalEdge (e : M.Edge) : Sym2 M.Vertex :=
  Quotient.liftOn' e (fun d => s(M.tail d, M.head d)) (by
    intro d e he
    rcases (M.rev_invol.sameCycle_iff d e).mp he with rfl | rfl
    · rfl
    · change s(M.tail (M.rev e), M.tail (M.rev (M.rev e))) = s(M.tail e, M.tail (M.rev e))
      rw [M.rev_invol e, Sym2.eq_swap])

/-- The unoriented incident faces of a map edge. -/
def dualEdge (e : M.Edge) : Sym2 M.Face :=
  Quotient.liftOn' e (fun d => s(M.face d, M.face (M.rev d))) (by
    intro d e he
    rcases (M.rev_invol.sameCycle_iff d e).mp he with rfl | rfl
    · rfl
    · rw [M.rev_invol e, Sym2.eq_swap])

@[simp] theorem primalEdge_edge (d : D) : primalEdge M (M.edge d) = s(M.tail d, M.head d) := rfl
@[simp] theorem dualEdge_edge (d : D) : dualEdge M (M.edge d) = s(M.face d, M.face (M.rev d)) := rfl

theorem primalEdge_injective (hm : SimplePrimal M) : Function.Injective (primalEdge M) := by
  intro e f he
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  obtain ⟨a, rfl⟩ := M.edge_surjective f
  rcases Sym2.eq_iff.mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [hm.unique_dart ht hh]
  · have heq : d = M.rev a := hm.unique_dart ht (by simpa [RotationSystem.head, M.rev_invol a] using hh)
    rw [heq, M.edge_rev]

private def treeEdges {T : SimpleGraph M.Vertex} (hT : T ≤ primal M) (hm : SimplePrimal M) :
    {e : M.Edge // primalEdge M e ∈ T.edgeSet} ≃ T.edgeSet :=
  Equiv.ofBijective (fun e => ⟨primalEdge M e.val, e.property⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (primalEdge_injective M hm (congrArg Subtype.val h)), ?_⟩
    rintro ⟨e, he⟩
    refine e.inductionOn (fun u v he => ?_) he
    obtain ⟨_, d, rfl, rfl⟩ := hT (show T.Adj u v from he)
    exact ⟨⟨M.edge d, he⟩, rfl⟩)

private theorem dualEdge_surjective (T : SimpleGraph M.Vertex) :
    Function.Surjective (fun e : {e : M.Edge // primalEdge M e ∉ T.edgeSet ∧
      dualEdge M e ∈ (cotree M T).edgeSet} => (⟨dualEdge M e.val, e.property.2⟩ : (cotree M T).edgeSet)) := by
  rintro ⟨e, he⟩
  refine e.inductionOn (fun f g he => ?_) he
  obtain ⟨_, d, rfl, rfl, ht⟩ := show (cotree M T).Adj f g from he
  exact ⟨⟨M.edge d, ht, he⟩, rfl⟩

section Finite

variable [Fintype D]

private theorem nonTree_card {T : SimpleGraph M.Vertex} (hm : SimplePrimal M)
    (hs : M.Sphere) (hT : T ≤ primal M) (ht : T.IsTree) :
    Fintype.card {e : M.Edge // primalEdge M e ∉ T.edgeSet} + 1 = Fintype.card M.Face := by
  have hEuler := hs.2
  rw [RotationSystem.Euler, M.vertexCount_eq, M.edgeCount_eq, M.faceCount_eq] at hEuler
  have hTree := ht.card_edgeFinset
  rw [edgeFinset_card, ← Fintype.card_congr (treeEdges M hT hm)] at hTree
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨d, _⟩ := M.tail_surjective v
  have hface : 0 < Fintype.card M.Face := Fintype.card_pos_iff.mpr ⟨M.face d⟩
  rw [Fintype.card_subtype_compl]
  omega

/-- The complement of a primal spanning tree is a tree in the dual map. Every
non-tree edge induces a distinct dual edge between two distinct faces. -/
theorem cotree_isTree {T : SimpleGraph M.Vertex} (hm : SimplePrimal M)
    (hs : M.Sphere) (hT : T ≤ primal M) (ht : T.IsTree) :
    (cotree M T).IsTree ∧ ∀ e : M.Edge, primalEdge M e ∉ T.edgeSet →
      dualEdge M e ∈ (cotree M T).edgeSet ∧
      ∀ f : M.Edge, primalEdge M f ∉ T.edgeSet → dualEdge M e = dualEdge M f → e = f := by
  let P (e : M.Edge) := primalEdge M e ∉ T.edgeSet
  let Q (e : M.Edge) := dualEdge M e ∈ (cotree M T).edgeSet
  let E := {e : M.Edge // P e}
  let E' := {e : M.Edge // P e ∧ Q e}
  let toDual (e : E') : (cotree M T).edgeSet := ⟨dualEdge M e.val, e.property.2⟩
  have hsurj : Function.Surjective toDual := dualEdge_surjective M T
  have hsurjCard : Fintype.card (cotree M T).edgeSet ≤ Fintype.card E' :=
    Fintype.card_le_of_surjective toDual hsurj
  have hE : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_mono _ _ (fun _ h => h.1)
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨d, _⟩ := M.tail_surjective v
  have : Nonempty M.Face := ⟨M.face d⟩
  have hc : (cotree M T).Connected := ⟨cotree_preconnected M hs.1 hm ht.isAcyclic⟩
  have hlower := hc.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card] at hlower
  have hbound : Fintype.card E + 1 = Fintype.card M.Face := nonTree_card M hm hs hT ht
  have hdualCard : Fintype.card (cotree M T).edgeSet + 1 = Fintype.card M.Face := by omega
  have htree := isTree_iff_connected_and_card.mpr ⟨hc, by simpa only [Nat.card_eq_fintype_card] using hdualCard⟩
  refine ⟨htree, ?_⟩
  have hcard' : Fintype.card E' = Fintype.card E := by omega
  have hq (e : M.Edge) (he : P e) : Q e := by
    by_contra hn
    let j (e : E') : E := ⟨e.val, e.property.1⟩
    have hi : Function.Injective j := fun _ _ h => Subtype.ext
      (congrArg (fun z : E => z.val) h)
    have hlt := Fintype.card_lt_of_injective_of_notMem j hi
      (b := ⟨e, he⟩) (by
        rintro ⟨f, hf⟩
        have hfe : f.val = e := congrArg (fun z : E => z.val) hf
        exact hn (hfe ▸ f.property.2))
    omega
  have hci : Fintype.card E' = Fintype.card (cotree M T).edgeSet := by omega
  have hi : Function.Injective toDual := (Fintype.bijective_iff_surjective_and_card toDual).mpr ⟨hsurj, hci⟩ |>.1
  intro e he
  refine ⟨hq e he, fun f hf hef => ?_⟩
  exact congrArg Subtype.val (hi (a₁ := ⟨e, he, hq e he⟩) (a₂ := ⟨f, hf, hq f hf⟩) (Subtype.ext hef))

end Finite

end

end FiveMinus.Miller
