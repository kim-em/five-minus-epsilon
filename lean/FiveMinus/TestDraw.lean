module

public import FiveMinus.Supported
public import FiveMinus.StarReduction

@[expose] public section

/-! Drawability of named tests under deletion and pivot events. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {b : Fin k → V}
    {s t : Finset V} {v p : V}

theorem Supported.image (h : Supported.{u} G b s) (sub : t ⊆ s) (r : ∀ i, b i ∈ t)
    (π : V → V) (maps : ∀ x ∈ s, π x ∈ t) (fix : ∀ x ∈ t, π x = x)
    (conn : ∀ (f : ↥s → Prop), (∀ x y : ↥s, G.Adj x.val y.val → π x.val = π y.val → f x = f y) →
      ∀ x : ↥s, f x = f ⟨π x.val, sub (maps _ x.property)⟩) :
    Supported.{u} ((G.comap (Subtype.val : ↥s → V)).map (fun i => π i.val)) b t := by
  refine h.collapse sub r π maps fix conn ?_
  rintro x _ y _ ⟨_,a,d,ad,rfl,rfl⟩
  exact ⟨a.val,a.property,d.val,d.property,ad,rfl,rfl⟩

theorem Supported.erase (h : Supported.{u} G b s) (hv : ∀ i, b i ≠ v) :
    Supported.{u} G b (s.erase v) :=
  h.restrict (erase_subset _ _) (fun i => mem_erase.mpr ⟨hv i,h.rim i⟩) (fun _ _ _ _ e => e)

namespace NamedTest
variable {a : NamedTest V}

def Hosted (a : NamedTest V) (b : Fin k → V) : Prop :=
  ∃ G : SimpleGraph V, Supported.{u} G b a.live ∧
    ∀ x ∈ a.live, ∀ y ∈ a.live, x ≠ y → a.apart x y ∨ a.equal x y → G.Adj x y

theorem hosted_graph (h : Supported.{u} G b s) : Hosted.{u} (ofGraph G s) b :=
  ⟨G,h,fun _ _ _ _ _ e => e.resolve_right id⟩

theorem Hosted.drop (h : Hosted.{u} a b) (hv : ∀ i, b i ≠ v) : Hosted.{u} (a.drop v) b := by
  obtain ⟨G,g,e⟩ := h
  exact ⟨G,g.erase hv,fun x hx y hy => e x (mem_erase.mp hx).2 y (mem_erase.mp hy).2⟩

theorem Hosted.pivot (h : Hosted.{u} a b) (hv : ∀ i, b i ≠ v) (live : v ∈ a.live)
    (hp : p ∈ a.neighbors v) (ne : p ≠ v) {E U : Finset V}
    (hE : E ⊆ a.neighbors v) (hU : U ⊆ a.neighbors v) :
    Hosted.{u} ((a.drop v).event p E U) b := by
  obtain ⟨G,g,e⟩ := h
  obtain ⟨pl,ap⟩ := (mem_neighbors _ _ _).mp hp
  let π := replace v p
  have fix (x : V) (hx : x ∈ a.live.erase v) : π x = x :=
    if_neg (mem_erase.mp hx).1
  have maps (x : V) (hx : x ∈ a.live) : π x ∈ a.live.erase v := by
    by_cases h : x = v
    · rw [show π x = p from if_pos h]
      exact mem_erase.mpr ⟨ne,pl⟩
    · rw [show π x = x from if_neg h]
      exact mem_erase.mpr ⟨h,hx⟩
  have pv : π v = p := if_pos rfl
  have hG := g.image (erase_subset v a.live) (fun i => mem_erase.mpr ⟨hv i,g.rim i⟩)
    π maps fix (by
      intro f hf x
      by_cases h : x.val = v
      · apply hf
        · change G.Adj x.val (π x.val)
          rw [h,pv]
          exact e _ live _ pl ne.symm (Or.inl ap)
        · exact (fix _ (maps _ x.property)).symm
      · exact congrArg f (Subtype.ext (show π x.val = x.val from if_neg h).symm))
  refine ⟨_,hG,?_⟩
  intro x hx y hy xy rel
  have lx := (mem_erase.mp hx).2
  have ly := (mem_erase.mp hy).2
  have old (es : a.apart x y ∨ a.equal x y) :
      ((G.comap (Subtype.val : ↥a.live → V)).map (fun i => π i.val)).Adj x y :=
    ⟨xy,⟨x,lx⟩,⟨y,ly⟩,e _ lx _ ly xy es,fix x hx,fix y hy⟩
  have new (xp : x = p) (ny : y ∈ a.neighbors v) :
      ((G.comap (Subtype.val : ↥a.live → V)).map (fun i => π i.val)).Adj x y :=
    ⟨xy,⟨v,live⟩,⟨y,ly⟩,e _ live _ ly (mem_erase.mp hy).1.symm
      (Or.inl ((mem_neighbors _ _ _).mp ny).2),pv.trans xp.symm,fix y hy⟩
  rcases rel with (z|⟨xp,hy'⟩) | (z|⟨xp,hy'⟩)
  · exact old (Or.inl z)
  · exact new xp (hU hy')
  · exact old (Or.inr z)
  · exact new xp (hE hy')
end NamedTest
end FiveMinus
