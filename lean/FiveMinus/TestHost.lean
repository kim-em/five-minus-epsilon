module

public import FiveMinus.TestFits
public import FiveMinus.TestRepeat

@[expose] public section

/-! Convert tests supported by a disc drawing to actual replacements. -/
noncomputable section
namespace FiveMinus.NamedTest
open SimpleGraph Finset
open scoped Classical
universe u
variable {k m l n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {b : Fin k → V}
    {W : Type u} [Fintype W] {H : SimpleGraph (Fin k)}

theorem Hosted.net {t : NamedTest V} (h : t.Hosted.{u} b) :
    Drawn.{u} (t.filling b).net (t.filling b).rim := by
  obtain ⟨G,g,e⟩ := h
  have live (x : t.Alive b) : x.val ∈ t.live := by
    rcases mem_union.mp x.property with h|h
    · exact h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact eq ▸ g.rim i
  let p : t.Alive b ↪ ↥t.live :=
    ⟨fun x => ⟨x.val,live x⟩,fun _ _ eq => by
      have he := congrArg (Subtype.val : ↥t.live → V) eq
      exact Subtype.ext he⟩
  apply g.drawn.restrict p (fun _ => rfl)
  intro x y a
  have lift (r : V → V → Prop) (hr : ∀ i j, r i j → t.apart i j ∨ t.equal i j)
      (ha : s(x,y) ∈ t.relationPairs b r) : G.Adj x.val y.val := by
    obtain ⟨⟨i,j⟩,hi,eq⟩ := mem_image.mp ha
    have z := hr _ _ (mem_filter.mp hi).2.2.2
    rcases Sym2.eq_iff.mp (show s(i,j) = s(x,y) from eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e _ (live _) _ (live _) (fun h => a.ne (Subtype.ext h)) z
    · exact (e _ (live _) _ (live _) (fun h => a.ne (Subtype.ext h.symm)) z).symm
  let : DecidableEq (t.Alive b) := fun a c => Classical.propDecidable (a = c)
  rcases mem_union.mp (show s(x,y) ∈ (t.filling b).eqs ∪ (t.filling b).neqs from a.1) with z|z
  · exact lift t.equal (fun _ _ => Or.inr) z
  · exact lift t.apart (fun _ _ => Or.inl) z

theorem Hosted.admit (o : Outside H W) (B : Book.Frame.{u} o.G o.b)
    (inj : Function.Injective o.b) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (hk : 3 ≤ k) (bound : 4 * (k + m) ≤ 3 * l) (size : Fintype.card W + m ≤ n)
    {t : NamedTest (Fin k ⊕ Fin m)} (h : t.Hosted.{u} Sum.inl) (proper : t.live ⊂ univ) :
    t.AdmitsReplacement o l n := by
  apply t.admits_drawn o B inj closed eu hk bound _ h.net
  have rim : univ.image (Sum.inl : Fin k → Fin k ⊕ Fin m) ⊆ t.live := by
    obtain ⟨_,g,_⟩ := h
    rintro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact g.rim i
  have small : Fintype.card t.Interior < m := inducedPiece_order_lt (e := ∅) proper rim
  omega
end FiveMinus.NamedTest
