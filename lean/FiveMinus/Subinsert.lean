module

public import FiveMinus.Subfamily

@[expose] public section

/-! Subgraphs retaining the rim, with an explicit numbering of their
interior vertices. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
variable {k m l : ℕ} {A B : Type*}

theorem Matches.descend {s : Finset (Sym2 A)} {f : A → B} (h : Matches s f)
    {x y : A} (e : (components s).connectedComponentMk x =
      (components s).connectedComponentMk y) : f x = f y :=
  congrArg (ConnectedComponent.lift f fun _ _ p _ => h.walk p) e

theorem componentMatches (s : Finset (Sym2 A)) :
    Matches s (components s).connectedComponentMk :=
  (matches_iff _ _).mpr fun _ _ e => ConnectedComponent.connectedComponentMk_eq_of_adj e

theorem map_link (f : A ↪ B) (s : Finset (Sym2 A)) (x y : A) :
    (components (pairs f s)).connectedComponentMk (f x) =
      (components (pairs f s)).connectedComponentMk (f y) ↔
    (components s).connectedComponentMk x = (components s).connectedComponentMk y := by
  constructor
  · intro he
    let g := Function.extend f (components s).connectedComponentMk
      (fun _ => (components s).connectedComponentMk x)
    have hg : g ∘ f = (components s).connectedComponentMk :=
      funext fun z => f.injective.extend_apply (components s).connectedComponentMk (fun _ => (components s).connectedComponentMk x) z
    have h : Matches (pairs f s) g :=
      (matches_pairs _ _ _).mpr (by rw [hg]; exact componentMatches s)
    exact (congrFun hg x).symm.trans ((h.descend he).trans (congrFun hg y))
  · exact ((matches_pairs _ _ _).mp (componentMatches (pairs f s))).descend

theorem pairs_mono (f : A → B) {s t : Finset (Sym2 A)} (h : s ⊆ t) : pairs f s ⊆ pairs f t := image_mono _ h

theorem pairs_card (f : A ↪ B) (s : Finset (Sym2 A)) : (pairs f s).card = s.card :=
  card_image_of_injective _ (Sym2.map.injective f.injective)

def ordinary (s : Finset (Sym2 (Fin k ⊕ Fin m))) : Insert k (Fin m) := ⟨∅,s⟩

structure Piece (s : Finset (Sym2 (Fin k ⊕ Fin m))) where
  order : ℕ
  inclusion : Fin order ↪ Fin m
  edges : Finset (Sym2 (Fin k ⊕ Fin order))
  sub : pairs (Sum.map id inclusion) edges ⊆ s

namespace Piece
variable {s : Finset (Sym2 (Fin k ⊕ Fin m))} (p : Piece s)
def emb : (Fin k ⊕ Fin p.order) ↪ (Fin k ⊕ Fin m) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) p.inclusion

def fill := (ordinary p.edges).fill

def whole (s : Finset (Sym2 (Fin k ⊕ Fin m))) : Piece s where
  order := m
  inclusion := Function.Embedding.refl _
  edges := s
  sub := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (mem_pairs _ _ _).mp hx
    rw [show (Sum.map (id : Fin k → Fin k) (Function.Embedding.refl (Fin m))) = id by ext z; cases z <;> rfl, Sym2.map_id]; exact hy

theorem noCrossing (h : (ordinary s).fill.NoCrossing) : p.fill.NoCrossing := by
  intro a ha i j u v hij hju huv hi hj
  have sub : pairs p.emb a ⊆ s := by
    apply Subset.trans _ p.sub
    exact pairs_mono p.emb (mem_powerset.mp ha)
  have eq (x y : Fin k) :
      (ordinary s).fill.links (pairs p.emb a) x = (ordinary s).fill.links (pairs p.emb a) y ↔
      p.fill.links a x = p.fill.links a y := by
    simp only [Filling.links, fill, ordinary, Insert.fill, traceMap, Function.comp_apply]
    let : DecidableEq (Fin k ⊕ Fin m) := fun a b => Classical.propDecidable (a = b)
    let : DecidableEq (Fin k ⊕ Fin p.order) := fun a b => Classical.propDecidable (a = b)
    rw [Finset.empty_union, Finset.empty_union]
    exact map_link p.emb a (.inl x) (.inl y)
  exact (eq i j).mp (h _ (mem_powerset.mpr sub) hij hju huv ((eq i u).mpr hi) ((eq j v).mpr hj))

theorem fits (sz : (ordinary s).fill.Fits l) : p.fill.Fits l where
  vertices := (Nat.card_le_card_of_injective _ p.emb.injective).trans sz.vertices
  edges := by
    have h := card_le_card p.sub
    have he := pairs_card p.emb p.edges
    exact he.ge.trans (h.trans sz.edges)

theorem allows {Q : Type*} {f : Fin k ⊕ Fin m → Q} {c : Fin k → Q}
    (h : (ordinary s).fill.Allows c f) : p.fill.Allows c (f ∘ p.emb) := by
  refine ⟨⟨h.1.1, by simp [Matches, fill, ordinary, Insert.fill]⟩, ?_⟩
  exact (avoids_pairs p.emb p.edges f).mp fun e he => h.2 e (p.sub he)

def rank := p.order + p.edges.card

def Proper (a b : Piece s) : Prop :=
  Set.range a.inclusion ⊆ Set.range b.inclusion ∧
    pairs a.emb a.edges ⊆ pairs b.emb b.edges ∧
    (a.order < b.order ∨ a.edges.card < b.edges.card)

theorem decrease {a b : Piece s} (h : Proper a b) : a.rank < b.rank := by
  have hv := Set.ncard_le_ncard h.1
  rw [Set.ncard_range_of_injective a.inclusion.injective,
      Set.ncard_range_of_injective b.inclusion.injective, Nat.card_fin, Nat.card_fin] at hv
  have he := card_le_card h.2.1
  rw [pairs_card, pairs_card] at he
  unfold rank
  rcases h.2.2 with _ | _ <;> omega

def restrict (a : Piece p.edges) : Piece s where
  order := a.order
  inclusion := a.inclusion.trans p.inclusion
  edges := a.edges
  sub := by
    have he : Sum.map (id : Fin k → Fin k) (a.inclusion.trans p.inclusion) = p.emb ∘ a.emb := by
      funext x; cases x <;> rfl
    rw [he]
    intro x hx
    obtain ⟨e, he, rfl⟩ := (mem_pairs _ _ _).mp hx
    exact p.sub ((mem_pairs _ _ _).mpr ⟨e.map a.emb, a.sub ((mem_pairs _ _ _).mpr ⟨e,he,rfl⟩),
      Sym2.map_map e⟩)

theorem restrict_proper (a : Piece p.edges)
    (h : a.order < p.order ∨ a.edges.card < p.edges.card) : Proper (p.restrict a) p := by
  refine ⟨?_, ?_, h⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨a.inclusion x, rfl⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := (mem_pairs _ _ _).mp hx
    refine (mem_pairs _ _ _).mpr ⟨e.map a.emb, a.sub ((mem_pairs _ _ _).mpr ⟨e,he,rfl⟩), ?_⟩
    erw [Sym2.map_map]
    exact congrArg (fun f => e.map f) (show p.emb ∘ a.emb = (p.restrict a).emb by
      funext x; cases x <;> rfl)
end Piece
end FiveMinus
