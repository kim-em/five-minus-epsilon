module

public import FiveMinus.StarGlueForest
public import FiveMinus.StarGluePlan
public import FiveMinus.FrameGlue

@[expose] public section

/-! A frame makes the indicator forests and their first-failure tests admissible. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

universe u v
variable {j l n : ℕ} {K : SimpleGraph (Fin j)} {W : Type v} [Fintype W]

namespace Outside

variable (o : Outside K W)

theorem join_forest_le (i : RimIndex K) (p : Insert j (Fin 0))
    (he : p.eqs ⊆ i.basisInsertion.eqs) (hn : p.neqs ⊆ i.basisInsertion.eqs) :
    o.joined p ≤ (o.G ⊔ i.forest.map o.b).comap (Equiv.sumEmpty W (Fin 0)) := by
  intro x y h
  rcases o.join_le p h with h | h
  · obtain ⟨_, a, b, ha, rfl, rfl⟩ := h
    exact Or.inl ha
  · obtain ⟨ne, a, b, hab, rfl, rfl⟩ := h
    rcases a with a | a
    · rcases b with b | b
      · have hm := hab.1
        simp only [Sym2.ToRel, Finset.mem_coe, mem_union] at hm
        have hz : s(Sum.inl a, Sum.inl b) ∈ i.basisInsertion.eqs := hm.elim (he ·) (hn ·)
        obtain ⟨e, hm', h'⟩ := (mem_pairs _ _ _).mp hz
        have ee : e = s(a,b) := Sym2.map.injective Sum.inl_injective h'
        have ha : i.forest.Adj a b := mem_edgeFinset.mp (ee ▸ hm')
        have hne : o.b a ≠ o.b b := fun e => ne (congrArg Sum.inl e)
        exact Or.inr ⟨hne, a, b, ha, rfl, rfl⟩
      · exact b.elim0
    · exact a.elim0

/-- Every bounded test on a subset of the indicator forest is a replacement on a
framed exterior. -/
def forestReplacement (B : Book.Frame.{u} o.G o.b) (closed : ContractionClosed.{u})
    (hsize : Fintype.card W < n) (hlen : j ≤ l) (i : RimIndex K) (p : Insert j (Fin 0))
    (he : p.eqs ⊆ i.basisInsertion.eqs) (hn : p.neqs ⊆ i.basisInsertion.eqs)
    (hcard : p.neqs.card ≤ 3 * l) : Replacement o l n where
  m := 0
  p := p
  size := by simpa using hsize
  plan := ((B.augment closed i.forest i.chords).comap
    (Equiv.sumEmpty W (Fin 0)).toEmbedding).mono (o.join_forest_le i p he hn)
  nc := i.noCrossing_of_forest p he hn
  fits := ⟨by simpa [Nat.card_eq_fintype_card] using hlen, hcard⟩

end Outside

namespace RimExterior.RestrictionPlan

variable {k a l' : ℕ} {H : SimpleGraph (Fin k)}
variable {V V' W' : Type v} [Fintype V] [Fintype V'] [Fintype W']
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {o : Outside H W} {o' : Outside K W'}
variable {E : RimExterior k K (Fin k ⊕ Fin a)} {d : Decomposition G o l} {d' : Decomposition G' o' l'}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {s' : Finset (Sym2 (Fin j ⊕ Fin d'.m))}
variable {hs : d.original = ordinary s} {p : Piece s} {q : Decomposition.OnRim K s'}

/-- A framed inner exterior makes the indicator and complement fields consequences of
closure under gluing admissible replacements. -/
def ofFramedOrdinaryGluing (C : OrdinaryGluing E H q.val.edges p.edges) (horder : 0 < q.val.order)
    (B : Book.Frame.{u} o'.G o'.b) (closed : ContractionClosed.{u}) (hl : 0 < l')
    (tests : ∀ R : Replacement o' l' (Fintype.card V'),
      (E.compose R.p).projectedVector H ∈ replacementCone o l (Fintype.card V)) :
    E.RestrictionPlan d hs p d' q := by
  have hj : j ≤ l' := by
    have h := d'.fits.vertices
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    omega
  refine ofOrdinaryGluing C horder tests (fun i => ?_) (fun i => ?_)
  · exact tests (o'.forestReplacement B closed d'.smaller hj i i.basisInsertion Subset.rfl
      (empty_subset _) (by simp [RimIndex.basisInsertion]))
  · apply E.complement_mem H i
    intro t ht
    have he := i.complementTests_edges ht
    exact tests (o'.forestReplacement B closed d'.smaller hj i t
      (fun _ h => he (mem_union_left _ h)) (fun _ h => he (mem_union_right _ h))
      ((i.complementTests_card_neqs ht).trans (by omega)))

end RimExterior.RestrictionPlan
end FiveMinus
