module

public import FiveMinus.Chart
public import FiveMinus.PlaneMapRealise

@[expose] public section

/-! Numbered disc charts that preserve the prescribed graph and rim numbering. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open SimpleGraph Equiv
open scoped Classical

universe u v

variable {D : Type u} [Fintype D] {M : RotationSystem D}

section Numbered

variable {k m : ℕ} {H : SimpleGraph (Fin k ⊕ Fin m)}

namespace Chart

variable (P : M.Disc)

/-- Use a graph isomorphism as the numbering, with the supplied oriented rim darts. -/
def ofDarts (dart : Fin k ↪ D) (facial : ∀ i, M.face (dart i) = P.outside)
    (cyclic : ∀ i, M.facePerm (dart i) = dart (finRotate k i))
    (num : H ≃g M.underlyingGraph)
    (rim : ∀ i, num (.inl i) = M.tail (dart i)) (length : k = P.rimLength) :
    Chart P k m := by
  have length₃ : 3 ≤ k := by
    rw [length]
    exact P.length
  have order : m = P.order := by
    have hv := Fintype.card_congr num.toEquiv
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← M.vertexCount_eq,
      ← P.order_add_rimLength, ← length] at hv
    omega
  refine
    { front :=
        { sphere := P.sphere
          length := length₃
          dart := dart
          next_dart := ?_
          inj := ?_ }
      facial := facial
      cyclic := cyclic
      num := num.toEquiv
      rim := rim
      length := length
      order := order }
  · intro i j hij
    have := i.neZero
    have hrot : finRotate k i = j := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add]
      change (i.val + 1 % k) % k = j.val
      rw [Nat.mod_eq_of_lt (show 1 < k by omega), hij, Nat.mod_eq_of_lt j.isLt]
    rw [cyclic i, hrot]
  · intro i j h
    exact Sum.inl.inj (num.injective ((rim i).trans (h.trans (rim j).symm)))

theorem ofDarts_graph (dart : Fin k ↪ D) (facial : ∀ i, M.face (dart i) = P.outside)
    (cyclic : ∀ i, M.facePerm (dart i) = dart (finRotate k i))
    (num : H ≃g M.underlyingGraph)
    (rim : ∀ i, num (.inl i) = M.tail (dart i)) (length : k = P.rimLength) :
    (ofDarts P dart facial cyclic num rim length).graph = H := by
  ext a b
  exact num.map_rel_iff

/-- A graph isomorphism that respects the existing order of the rim provides a chart. -/
def ofIso {J : SimpleGraph (Fin P.rimLength ⊕ Fin m)} (num : J ≃g M.underlyingGraph)
    (rim : ∀ i, num (.inl i) = M.tail (P.dart i)) :
    Chart P P.rimLength m :=
  ofDarts P P.dart P.dart_face P.dart_finRotate num rim rfl

@[simp] theorem ofIso_graph (H : SimpleGraph (Fin P.rimLength ⊕ Fin m))
    (num : H ≃g M.underlyingGraph) (rim : ∀ i, num (.inl i) = M.tail (P.dart i)) :
    (ofIso P num rim).graph = H :=
  ofDarts_graph P P.dart P.dart_face P.dart_finRotate num rim rfl

/-- Chart a graph with arbitrary vertex names using a prescribed numbering and map realisation. -/
def ofNumbering {V : Type v} {G : SimpleGraph V}
    (names : Fin P.rimLength ⊕ Fin m ≃ V) (model : G ≃g M.underlyingGraph)
    (rim : ∀ i, model (names (.inl i)) = P.boundaryVertex i) : Chart P P.rimLength m :=
  ofIso P (J := G.comap names) ⟨names.trans model.toEquiv, fun {_ _} => model.map_rel_iff⟩ rim

@[simp] theorem ofNumbering_graph {V : Type v} {G : SimpleGraph V}
    (names : Fin P.rimLength ⊕ Fin m ≃ V) (model : G ≃g M.underlyingGraph)
    (rim : ∀ i, model (names (.inl i)) = P.boundaryVertex i) :
    (ofNumbering P names model rim).graph = G.comap names :=
  ofIso_graph P _ _ _

end Chart

namespace Retained.Facial

variable {S : M.Retained} (A : S.Facial) (P : M.Disc)
    (keeps : ∀ d, M.face d = P.outside → d ∈ S.darts)

/-- The original numbered rim darts, viewed in the retained rotation. -/
def numberedRim : Fin P.rimLength ↪ S.Dart where
  toFun i := ⟨P.dart i, keeps _ (P.dart_face i)⟩
  inj' _ _ h := P.dart.injective (congrArg Subtype.val h)

theorem numberedRim_face (i : Fin P.rimLength) :
    S.map.face (numberedRim P keeps i) = (A.skeletonDisc P keeps).outside :=
  (A.faceOwner_retained P.sphere (numberedRim P keeps i)).symm.trans
    ((A.faceOwner_outside_iff P keeps (M.face (P.dart i))).mpr (P.dart_face i))

theorem numberedRim_cyclic (i : Fin P.rimLength) :
    S.map.facePerm (numberedRim P keeps i) = numberedRim P keeps (finRotate P.rimLength i) := by
  apply Subtype.ext
  have retained : M.facePerm (P.dart i) ∈ S.darts := by
    rw [P.dart_finRotate]
    exact keeps _ (P.dart_face _)
  exact (S.facePerm_val_of_retained (numberedRim P keeps i) retained).trans (P.dart_finRotate i)

variable {J : SimpleGraph (Fin P.rimLength ⊕ Fin m)}
    (num : J ≃g S.map.underlyingGraph)
    (rim : ∀ i, S.vertexEmbedding (num (.inl i)) = P.boundaryVertex i)

/-- Chart a retained disc with the same labels and the same oriented rim as its parent. -/
def numberedChart : Chart (A.skeletonDisc P keeps) P.rimLength m :=
  Chart.ofDarts (A.skeletonDisc P keeps) (numberedRim P keeps) (A.numberedRim_face P keeps)
    (numberedRim_cyclic P keeps) num
    (fun i => S.vertexEmbedding.injective (rim i)) (A.outside_perimeter P keeps).symm

@[simp] theorem numberedChart_graph : (A.numberedChart P keeps num rim).graph = J :=
  Chart.ofDarts_graph _ _ _ _ _ _ _

@[simp] theorem numberedChart_num : (A.numberedChart P keeps num rim).num = num.toEquiv := rfl

@[simp] theorem numberedChart_dart :
    (A.numberedChart P keeps num rim).front.dart = numberedRim P keeps := rfl

end Retained.Facial

end Numbered

namespace Regions

variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (h : M.Sphere) (d : M.Regions)
    (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : ∀ f, M.perimeter f = 3)
    (small : n h d ≤ N) (pos : 0 < m h d)
    (p : Piece (disc h d).graph.edgeFinset) (w : Witness h d simple e hp closed eu tri small pos p)
    (col : G.Coloring (Fin 5))

local notation "P₀" => disc h d
local notation "d₀" => decomposition h d simple e hp closed eu tri small pos
local notation "T₀" => witnessMap h d simple e hp closed eu tri small pos p
local notation "A₀" => witnessFacial h d simple e hp closed eu tri small pos p w col
local notation "K₀" => witnessKeeps h d simple e hp closed eu tri small pos p w
local notation "Q₀" => witnessDisc h d simple e hp closed eu tri small pos p w col

include w in
def witnessGraphIso : components p.edges ≃g (T₀).map.underlyingGraph :=
  (P₀).pieceIso d₀ w rfl (piece_host h d simple e hp closed eu tri small pos) col

include w in
theorem witnessGraphIso_rim (i : Fin (P₀).rimLength) :
    (T₀).vertexEmbedding (witnessGraphIso h d simple e hp closed eu tri small pos p w col (.inl i)) =
      (P₀).boundaryVertex i :=
  ((P₀).pieceIso_vertexEmbedding d₀ w rfl (piece_host h d simple e hp closed eu tri small pos)
    col (.inl i)).trans ((P₀).pieceVertices_boundary p rfl i)

include w in
/-- Keep the exact boundary and interior labels of the extracted witness. -/
def witnessChart : Chart Q₀ (P₀).rimLength p.order :=
  (A₀).numberedChart P₀ K₀ (witnessGraphIso h d simple e hp closed eu tri small pos p w col)
    (witnessGraphIso_rim h d simple e hp closed eu tri small pos p w col)

@[simp] theorem witnessChart_graph :
    (witnessChart h d simple e hp closed eu tri small pos p w col).graph = components p.edges :=
  Retained.Facial.numberedChart_graph _ _ _ _ _

@[simp] theorem witnessChart_num :
    (witnessChart h d simple e hp closed eu tri small pos p w col).num =
      (witnessGraphIso h d simple e hp closed eu tri small pos p w col).toEquiv := rfl

end Regions

end FiveMinus.PlaneMap.RotationSystem
