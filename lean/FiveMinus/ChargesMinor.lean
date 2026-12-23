module

public import FiveMinus.ChargesRepresentatives
public import FiveMinus.QuotientDrawing

@[expose] public section

/-! The identified graph is a rim-preserving minor. Its only non-singleton
branch set is the path through the deleted centre. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G H : SupportedGraph V) (a v b : V)

def identifiedName (_G : SupportedGraph V) (a v b x : V) : V := if x = v then b else NamedTest.replace a b x

abbrev KeptNames := {x : V // G.identifiedName a v b x ∈ H.live}

def sourceEmbed : G.KeptNames H a v b ↪ V := Function.Embedding.subtype _

def targetName (x : G.KeptNames H a v b) : {y // y ∈ H.live} :=
  ⟨G.identifiedName a v b x.val, x.property⟩

variable {G H a v b}

theorem merged_name_at_center : G.identifiedName a v b v = b := by
  simp [identifiedName]

theorem merged_name_at_removed_end : G.identifiedName a v b a = b := by
  by_cases h : a = v <;> simp [identifiedName, NamedTest.replace, h]

theorem merged_name_at_kept_end : G.identifiedName a v b b = b := by
  by_cases hb : b = v <;> by_cases h : b = a <;> simp [identifiedName, NamedTest.replace, hb, h]

theorem merged_name_at_other {x : V} (ha : x ≠ a) (hv : x ≠ v) :
    G.identifiedName a v b x = x := by
  simp [identifiedName, NamedTest.replace, ha, hv]

theorem merged_name_fiber {x : V} (h : G.identifiedName a v b x = b) :
    x = a ∨ x = v ∨ x = b := by
  by_cases hxa : x = a
  · exact Or.inl hxa
  by_cases hxv : x = v
  · exact Or.inr (Or.inl hxv)
  · exact Or.inr (Or.inr ((merged_name_at_other (G := G) hxa hxv).symm.trans h))

/-- Lifting the quotient graph through the central path preserves a drawing
frame on the retained rim. -/
theorem split_branches (incl : H.Below (G.merge v a b)) (hab : a ≠ b)
    (hva : G.graph.Adj v a) (hvb : G.graph.Adj v b) (hb : b ∈ H.live) :
    Branches (G.graph.comap (G.sourceEmbed H a v b))
      (H.graph.induce (H.live : Set V)) (G.targetName H a v b) := by
  have ha := merge_absent_removed_end incl
  have hv := merge_absent_center incl
  have hvaNe : v ≠ a := fun e => G.graph.irrefl (e ▸ hva)
  constructor
  · intro x
    have hxa : x.val ≠ a := fun e => ha (e ▸ x.property)
    have hxv : x.val ≠ v := fun e => hv (e ▸ x.property)
    have he := merged_name_at_other (G := G) (b := b) hxa hxv
    exact ⟨⟨x.val, he.symm ▸ x.property⟩, Subtype.ext he⟩
  · intro x y hxy
    obtain ⟨i, j, h, hi, hj⟩ := selectedEdge_exists incl hab hxy
    have hiv : i ≠ v := by
      intro e
      have hx := H.supported h.2.1
      exact hv (by simpa [e, NamedTest.replace, hvaNe] using hx)
    have hjv : j ≠ v := by
      intro e
      have hy := H.supported h.2.1.symm
      exact hv (by simpa [e, NamedTest.replace, hvaNe] using hy)
    have hi' : G.identifiedName a v b i = x.val := by simpa [identifiedName, hiv] using hi
    have hj' : G.identifiedName a v b j = y.val := by simpa [identifiedName, hjv] using hj
    exact ⟨⟨i, hi'.symm ▸ x.property⟩, ⟨j, hj'.symm ▸ y.property⟩, h.1,
      Subtype.ext hi', Subtype.ext hj'⟩
  · intro f hf x y he
    have eq := congrArg Subtype.val he
    by_cases h : G.identifiedName a v b x.val = b
    · have hy : G.identifiedName a v b y.val = b := eq.symm.trans h
      let c : G.KeptNames H a v b := ⟨v, (merged_name_at_center (G := G) (a := a) (b := b)).symm ▸ hb⟩
      have hxc : G.targetName H a v b x = G.targetName H a v b c :=
        Subtype.ext (h.trans (merged_name_at_center (G := G)).symm)
      have hyc : G.targetName H a v b y = G.targetName H a v b c := he.symm.trans hxc
      have same (z : G.KeptNames H a v b) (hz : G.identifiedName a v b z.val = b)
          (hc : G.targetName H a v b z = G.targetName H a v b c) : f z = f c := by
        rcases merged_name_fiber hz with hz | hz | hz
        · exact hf z c (show G.graph.Adj z.val v from hz.symm ▸ hva.symm) hc
        · exact congrArg f (Subtype.ext hz)
        · exact hf z c (show G.graph.Adj z.val v from hz.symm ▸ hvb.symm) hc
      exact (same x h hxc).trans (same y hy hyc).symm
    · have hg (z : V) (hz : G.identifiedName a v b z ≠ b) :
          G.identifiedName a v b z = z := by
        apply merged_name_at_other
        · rintro rfl
          exact hz (merged_name_at_removed_end (G := G))
        · rintro rfl
          exact hz (merged_name_at_center (G := G))
      exact congrArg f (Subtype.ext ((hg x.val h).symm.trans (eq.trans
        (hg y.val (fun h' => h (eq.trans h'))))))

end FiveMinus.Discharge.SupportedGraph
