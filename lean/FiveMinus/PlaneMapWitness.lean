module

public import FiveMinus.Numbering
public import FiveMinus.PlaneMapRetainedFaces
public import FiveMinus.PlaneMapNumberedFillings
public import FiveMinus.StarConnected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! Realize an extracted critical witness as a retained graph in a numbered disc. -/

noncomputable section

namespace FiveMinus

open SimpleGraph Finset
open scoped Classical

universe u

namespace PlaneMap.RotationSystem.Disc

variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem dart_surj_boundary {d : D} (h : M.face d = P.outside) : ∃ i, P.dart i = d := by
  let f (i : Fin P.rimLength) : P.boundaryDarts := ⟨P.dart i, P.mem_boundaryDarts.mpr (P.dart_face i)⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ he => P.dart.injective (congrArg Subtype.val he), by
      rw [Fintype.card_fin, Fintype.card_coe, P.card_boundaryDarts]⟩
  obtain ⟨i, hi⟩ := hf.2 ⟨d, P.mem_boundaryDarts.mpr h⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem dart_finRotate (i : Fin P.rimLength) :
    M.facePerm (P.dart i) = P.dart (finRotate P.rimLength i) := by
  have h1 : 1 < P.rimLength := (by decide : 1 < 3).trans_le P.length
  have := i.neZero
  have hnext : (finRotate P.rimLength i).val = (i.val + 1) % P.rimLength := by
    rw [finRotate_apply, Fin.val_add]
    change (i.val + 1 % P.rimLength) % P.rimLength = _
    rw [Nat.mod_eq_of_lt h1]
  by_cases hp : i.val + 1 < P.rimLength
  · exact P.next_dart i _ ((Nat.mod_eq_of_lt hp).symm.trans hnext.symm)
  · have hlast : i.val + 1 = P.rimLength := by omega
    have hz : (finRotate P.rimLength i).val = 0 := by rw [hnext, hlast, Nat.mod_self]
    change M.facePerm ((M.facePerm ^ i.val) P.first) =
      (M.facePerm ^ (finRotate P.rimLength i).val) P.first
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast, hz, pow_zero]
    rw [← P.card_boundaryDarts]
    exact P.boundary_cycle.pow_card_apply P.first_mem

theorem cycle_adj_finRotate (i : Fin P.rimLength) :
    (cycleGraph P.rimLength).Adj i (finRotate P.rimLength i) := by
  have := i.neZero
  have h1 : 1 < P.rimLength := (by decide : 1 < 3).trans_le P.length
  apply cycleGraph_adj'.mpr
  right
  rw [finRotate_apply, add_comm i 1, add_sub_cancel_right]
  exact Nat.mod_eq_of_lt h1

theorem rim_adj : ∀ ⦃i j⦄, (cycleGraph P.rimLength).Adj i j →
    P.graph.Adj (Sum.inl i) (Sum.inl j) := by
  have next (i : Fin P.rimLength) : P.graph.Adj (Sum.inl i) (Sum.inl (finRotate P.rimLength i)) := by
    have he : M.tail (P.dart i) ≠ M.tail (P.dart (finRotate P.rimLength i)) := by
      apply fun h => (P.cycle_adj_finRotate i).ne (P.boundaryVertex.injective h)
    refine ⟨he, P.dart i, rfl, ?_⟩
    change M.head (P.dart i) = M.tail (P.dart (finRotate P.rimLength i))
    rw [← P.dart_finRotate, M.tail_facePerm]
  intro i j h
  have := i.neZero
  rcases cycleGraph_adj'.mp h with h | h
  · have e : i - j = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt (by have := P.length; omega)).symm)
    have rest : i = finRotate P.rimLength j := by rw [finRotate_apply, ← e, add_comm, sub_add_cancel]
    rw [rest]
    exact (next j).symm
  · have e : j - i = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt (by have := P.length; omega)).symm)
    have rest : j = finRotate P.rimLength i := by rw [finRotate_apply, ← e, add_comm, sub_add_cancel]
    rw [rest]
    exact next i

end PlaneMap.RotationSystem.Disc

namespace PlaneMap.RotationSystem.Disc

variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

/-- The labels of a witness piece occupy its original boundary positions and its
selected interior vertices. -/
def pieceVertices {m : ℕ} {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin m))} (p : Piece s)
    (size : m = P.order) : (Fin P.rimLength ⊕ Fin p.order) ↪ M.Vertex :=
  p.emb.trans ((Function.Embedding.sumMap (Function.Embedding.refl _) (finCongr size).toEmbedding).trans
    P.number.toEmbedding)

theorem pieceVertices_boundary {m : ℕ} {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin m))} (p : Piece s)
    (size : m = P.order) (i : Fin P.rimLength) :
    P.pieceVertices p size (.inl i) = P.boundaryVertex i := rfl

def pieceGraph {m : ℕ} {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin m))} (p : Piece s)
    (size : m = P.order) : SimpleGraph M.Vertex :=
  (components p.edges).map (P.pieceVertices p size)

theorem pieceGraph_le {m : ℕ} {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin m))} (p : Piece s)
    (size : m = P.order)
    (host : components s ≤ P.graph.comap
      (Function.Embedding.sumMap (Function.Embedding.refl _) (finCongr size).toEmbedding)) :
    P.pieceGraph p size ≤ M.underlyingGraph := by
  rintro u v ⟨hne, x, y, hxy, rfl, rfl⟩
  have hm : (components s).Adj (p.emb x) (p.emb y) := by
    refine ⟨p.sub (mem_pairs _ _ _ |>.mpr ⟨s(x,y), hxy.1, rfl⟩), p.emb.injective.ne hxy.ne⟩
  exact host hm

theorem pieceGraph_keeps_rim {m : ℕ} {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin m))} (p : Piece s)
    (size : m = P.order)
    (rim : ∀ ⦃i j⦄, (cycleGraph P.rimLength).Adj i j → (components p.edges).Adj (.inl i) (.inl j))
    (a : D) (h : M.face a = P.outside) :
    a ∈ (Retained.ofGraph (P.pieceGraph p size)).darts := by
  obtain ⟨i, rfl⟩ := P.dart_surj_boundary h
  change (P.pieceGraph p size).Adj (M.tail (P.dart i)) (M.head (P.dart i))
  rw [← M.tail_facePerm, P.dart_finRotate]
  exact SimpleGraph.map_adj_apply' (G := components p.edges)
    (rim (P.cycle_adj_finRotate i))
    ((P.pieceVertices p size).injective.ne (Sum.inl_injective.ne (P.cycle_adj_finRotate i).ne))

end PlaneMap.RotationSystem.Disc

namespace PlaneMap.RotationSystem.Disc

variable {D V W : Type u} [Fintype D] [Fintype V] [Fintype W] {M : RotationSystem D}
variable (P : M.Disc) {G : SimpleGraph V} {o : Outside (cycleGraph P.rimLength) W} {l : ℕ}
variable (d : Decomposition G o l) {s : Finset (Sym2 (Fin P.rimLength ⊕ Fin d.m))}
variable {origin : d.original = ordinary s} {p : Piece s} (w : d.Witness s origin p)

theorem support_mapped_graph {A B : Type*} (Q : SimpleGraph A) (e : A ↪ B)
    (h : ∀ a, ∃ b, Q.Adj a b) : (Q.map e).support = Set.range e := by
  ext x
  rw [SimpleGraph.mem_support]
  constructor
  · rintro ⟨y, hadj⟩
    obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj e Q x y).mp hadj
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hab⟩ := h a
    exact ⟨e b, (SimpleGraph.map_adj e Q _ _).mpr ⟨a, b, hab, rfl, rfl⟩⟩

def graphToSupport {A B : Type*} (Q : SimpleGraph A) (e : A ↪ B)
    (h : ∀ a, ∃ b, Q.Adj a b) : Q ≃g (Q.map e).induce (Q.map e).support := by
  let f (a : A) : (Q.map e).support := ⟨e a, by
    rw [support_mapped_graph Q e h]
    exact Set.mem_range_self a⟩
  let i := Equiv.ofBijective f (by
    refine ⟨fun a b he => e.injective (congrArg Subtype.val he), ?_⟩
    intro b
    have hb : b.val ∈ Set.range e := (Iff.of_eq (congrArg (fun a : Set B => b.val ∈ a)
      (support_mapped_graph Q e h))).mp b.property
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, Subtype.ext ha⟩)
  refine ⟨i, ?_⟩
  intro a b
  change (Q.map e).Adj (e a) (e b) ↔ Q.Adj a b
  exact (SimpleGraph.Embedding.map e Q).map_adj_iff

theorem neighbor_of_preconnected {A : Type*} [Nontrivial A] (Q : SimpleGraph A)
    (h : Q.Preconnected) (a : A) : ∃ b, Q.Adj a b := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨p, _⟩ := (h a b).exists_isPath
  have hp : 0 < p.length := Walk.not_nil_iff_lt_length.mp (fun hn => hb hn.eq.symm)
  exact ⟨p.getVert 1, by simpa only [Walk.getVert_zero] using p.adj_getVert_succ hp⟩

private theorem deleted_transport {A B : Type*} {Q : SimpleGraph A} {K : SimpleGraph B}
    (e : Q ≃g K) (h : ∀ a, (Q.induce {x | x ≠ a}).Preconnected)
    (v : B) : (K.induce {x | x ≠ v}).Preconnected := by
  have hb : Set.BijOn e {x | x ≠ e.symm v} {x | x ≠ v} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx
      exact fun he => hx (e.injective (he.trans (e.apply_symm_apply v).symm))
    · intro y hy
      exact ⟨e.symm y, fun he => hy (e.symm.injective he), e.apply_symm_apply y⟩
  exact (e.induce hb).preconnected_iff.mp (h (e.symm v))

variable (size : d.m = P.order)
variable (host : components s ≤ P.graph.comap
  (Function.Embedding.sumMap (Function.Embedding.refl _) (finCongr size).toEmbedding))

def pieceRetained : M.Retained := Retained.ofGraph (P.pieceGraph p size)

include w in
def pieceToSupport (col : G.Coloring (Fin 5)) :
    components p.edges ≃g (P.pieceGraph p size).induce (P.pieceGraph p size).support := by
  have boundaryLarge : 3 ≤ P.rimLength := P.length
  letI : Nontrivial (Fin P.rimLength ⊕ Fin p.order) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by
      intro h
      have he := congrArg Fin.val (Sum.inl.inj h)
      change (0 : ℕ) = 1 at he
      omega⟩⟩
  let Q := components p.edges
  have h := w.twoConnected_of_colouring d col P.length w.rim
  exact graphToSupport Q (P.pieceVertices p size) (neighbor_of_preconnected Q h.1.preconnected)

include w host in
/-- The supported graph of the numbered piece inherits a rotation from the host. -/
def pieceIso (col : G.Coloring (Fin 5)) :
    components p.edges ≃g (P.pieceRetained (p := p) d size).map.underlyingGraph :=
  (P.pieceToSupport d w size col).trans
    (Retained.ofGraphIso (P.pieceGraph p size) (P.pieceGraph_le p size host)).symm

include w host in
theorem pieceIso_vertexEmbedding (col : G.Coloring (Fin 5))
    (x : Fin P.rimLength ⊕ Fin p.order) :
    (P.pieceRetained (p := p) d size).vertexEmbedding (P.pieceIso d w size host col x) =
      P.pieceVertices p size x := by
  let e := Retained.ofGraphIso (P.pieceGraph p size) (P.pieceGraph_le p size host)
  let f := P.pieceToSupport d w size col
  change (e (e.symm (f x))).val = (f x).val
  exact congrArg Subtype.val (RelIso.apply_symm_apply e (f x))

include w host in
theorem pieceFacial (col : G.Coloring (Fin 5)) (hs : M.SimpleEdges) :
    (P.pieceRetained (p := p) d size).Facial := by
  let T := P.pieceRetained (p := p) d size
  let e := P.pieceIso d w size host col
  have h := w.twoConnected_of_colouring d col P.length w.rim
  have hn : 3 ≤ T.map.vertexCount := by
    rw [T.map.vertexCount_eq, ← Fintype.card_congr e.toEquiv, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    exact P.length.trans (Nat.le_add_right _ _)
  have hd : Nonempty T.Dart := by
    let i : Fin P.rimLength := ⟨0, Nat.zero_lt_of_lt P.length⟩
    exact ⟨⟨P.dart i, P.pieceGraph_keeps_rim p size w.rim _ (P.dart_face i)⟩⟩
  exact T.facial_of_vertex_deletion P.sphere hs hd
    (e.preconnected_iff.mp h.1.preconnected) (deleted_transport e h.2) hn

include w in
theorem piece_order (col : G.Coloring (Fin 5)) (hs : M.SimpleEdges) :
    ((P.pieceFacial d w size host col hs).skeletonDisc P (P.pieceGraph_keeps_rim p size w.rim)).order =
      p.order := by
  let T := P.pieceRetained (p := p) d size
  let hT := P.pieceFacial d w size host col hs
  let Q := hT.skeletonDisc P (P.pieceGraph_keeps_rim p size w.rim)
  have hv : T.map.vertexCount = P.rimLength + p.order := by
    rw [T.map.vertexCount_eq, ← Fintype.card_congr (P.pieceIso d w size host col).toEquiv,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have he : Q.rimLength = P.rimLength := hT.outside_perimeter P (P.pieceGraph_keeps_rim p size w.rim)
  have hk := Q.order_add_rimLength
  change Q.order + Q.rimLength = T.map.vertexCount at hk
  rw [he, hv] at hk
  change Q.order = _
  omega

include w host in
theorem piece_edgeCount (col : G.Coloring (Fin 5)) (hs : M.SimpleEdges) :
    (P.pieceRetained (p := p) d size).map.edgeCount = p.edges.card := by
  let T := P.pieceRetained (p := p) d size
  let e := P.pieceIso d w size host col
  have hdarts := Fintype.card_congr (T.map.dartEquiv (T.simpleEdges hs))
  rw [T.map.card_darts, SimpleGraph.dart_card_eq_twice_card_edges] at hdarts
  have he : (components p.edges).edgeFinset = p.edges := by
    ext x
    induction x using Sym2.ind with
    | mk u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (s(u,v) ∈ p.edges ∧ u ≠ v) ↔ s(u,v) ∈ p.edges
      exact ⟨And.left, fun h => ⟨h, fun eq => d.piece_noDiag (hs := origin) col p u
        (by simpa only [eq] using h)⟩⟩
  rw [← e.card_edgeFinset_eq, he] at hdarts
  change T.map.edgeCount = _
  omega

abbrev HostCycle := Σ k : ℕ, M.Cycle (Fin k) × Fin k

def HostCycle.disc (hM : M.Sphere) (i : HostCycle (M := M)) :=
  i.2.1.leftDisc hM i.2.2

include w in
/-- Realize the numerical area skeleton of a critical witness using actual
inner face fillings indexed by left-oriented host cycles. -/
def pieceAreaSkeleton (col : G.Coloring (Fin 5)) (hs : M.SimpleEdges) (hP : P.Triangulated)
    (i : HostCycle (M := M))
    (ha : (i.disc P.sphere).area = P.area) (hk : (i.disc P.sphere).rimLength = P.rimLength)
    (ho : (i.disc P.sphere).order = P.order)
    (chord : p.order = 0 → 1 ≤ Area.defect P.rimLength p.order p.edges.card)
    (singleton : p.order = 1 → 2 ≤ Area.defect P.rimLength p.order p.edges.card) :
    Area.Skeleton (fun i => (i.disc P.sphere).area) (fun i => (i.disc P.sphere).rimLength)
      (fun i => (i.disc P.sphere).order) i := by
  let A := P.pieceFacial d w size host col hs
  let keeps := P.pieceGraph_keeps_rim p size w.rim
  have order := P.piece_order d w size host col hs
  have edges := P.piece_edgeCount d w size host col hs
  apply A.areaSkeleton P keeps _ _ _ i hP ha hk ho (fun f _ => A.numberedFilling f)
  · exact fun f _ => A.numberedFilling_area P.sphere f
  · exact fun f _ => A.numberedFilling_rimLength P.sphere f
  · exact fun f hf => A.numberedFilling_order P hP keeps (Finset.mem_erase.mp hf).1
  · intro h
    rw [order, edges]
    exact chord (order.symm ▸ h)
  · intro h
    rw [order, edges]
    exact singleton (order.symm ▸ h)

end PlaneMap.RotationSystem.Disc

end FiveMinus
