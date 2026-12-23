module

public import FiveMinus.MinorBoundary
public import FiveMinus.FrameMinor

@[expose] public section

/-! Restrict a drawing to a set of names, and collapse branches while
keeping the names of the surviving vertices. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {V W : Type*} {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {b : Fin k → V} {c : Fin k → W}

structure Drawn (G : SimpleGraph V) (b : Fin k → V) : Prop where
  frame : Nonempty (Book.Frame.{u} G b)
  nc : CrossFree G b

theorem Drawn.restrict (h : Drawn.{u} G b) (p : W ↪ V) (rim : ∀ i, p (c i) = b i)
    (le : H ≤ G.comap p) : Drawn.{u} H c :=
  ⟨⟨h.frame.some.restrict p le rim⟩,h.nc.restrict p rim fun _ _ e => le e⟩

theorem Drawn.contract (h : Drawn.{u} G b) {p : V → W} (S : Branches G H p)
    (rim : ∀ i, p (b i) = c i) : Drawn.{u} H c := by
  rw [show c = p ∘ b from (funext rim).symm]
  exact ⟨⟨h.frame.some.contract S⟩,h.nc.contract S⟩

theorem Drawn.planar (h : Drawn.{u} G b) (closed : ContractionClosed.{u}) : G.IsPlanar :=
  h.frame.some.branches.planar closed ⟨h.frame.some.layout.drawing⟩

variable {s t : Finset V} {J : SimpleGraph V}

structure Supported (G : SimpleGraph V) (b : Fin k → V) (s : Finset V) : Prop where
  rim : ∀ i, b i ∈ s
  drawn : Drawn.{u} (G.comap (Subtype.val : ↥s → V)) (fun i => ⟨b i,rim i⟩)

theorem Drawn.support (h : Drawn.{u} G b) (r : ∀ i, b i ∈ s) : Supported.{u} G b s :=
  ⟨r,h.restrict (Function.Embedding.subtype _) (fun _ => rfl) le_rfl⟩

theorem Supported.restrict (h : Supported.{u} G b s) (sub : t ⊆ s) (r : ∀ i, b i ∈ t)
    (le : ∀ x ∈ t, ∀ y ∈ t, J.Adj x y → G.Adj x y) : Supported.{u} J b t := by
  let p : ↥t ↪ ↥s := ⟨fun x => ⟨x.val,sub x.property⟩,fun _ _ e => by have he := congrArg (Subtype.val : ↥s → V) e; exact Subtype.ext he⟩
  exact ⟨r,h.drawn.restrict p (fun _ => rfl) fun {x y} => le _ x.property _ y.property⟩

theorem Supported.collapse (h : Supported.{u} G b s) (sub : t ⊆ s) (r : ∀ i, b i ∈ t)
    (p : V → V) (maps : ∀ x ∈ s, p x ∈ t) (fix : ∀ x ∈ t, p x = x)
    (conn : ∀ (f : ↥s → Prop), (∀ x y : ↥s, G.Adj x.val y.val → p x.val = p y.val → f x = f y) →
      ∀ x : ↥s, f x = f ⟨p x.val, sub (maps _ x.property)⟩)
    (lift : ∀ x ∈ t, ∀ y ∈ t, J.Adj x y → ∃ a ∈ s, ∃ d ∈ s, G.Adj a d ∧ p a = x ∧ p d = y) :
    Supported.{u} J b t := by
  let q : ↥s → ↥t := fun x => ⟨p x.val,maps _ x.property⟩
  refine ⟨r,h.drawn.contract (p := q) ?_ (fun i => Subtype.ext (fix _ (r i)))⟩
  constructor
  · exact fun x => ⟨⟨x.val,sub x.property⟩,Subtype.ext (fix _ x.property)⟩
  · intro x y e
    obtain ⟨a,ha,d,hd,ad,ax,dy⟩ := lift _ x.property _ y.property e
    exact ⟨⟨a,ha⟩,⟨d,hd⟩,ad,Subtype.ext ax,Subtype.ext dy⟩
  · intro f hf x y e
    have eq := conn f (fun i j a he => hf i j a (Subtype.ext he))
    have he := congrArg (Subtype.val : ↥t → V) e
    exact (eq x).trans ((congrArg f (Subtype.ext he)).trans (eq y).symm)
end FiveMinus
