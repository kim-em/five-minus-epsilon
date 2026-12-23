module

public import FiveMinus.SewLabels
public import FiveMinus.ChordSwitch
public import FiveMinus.StarGlueReplacement
public import FiveMinus.RimCycle

@[expose] public section

/-! Two different facial boundaries on one map model the annulus between
the old and new rims. Darts must be disjoint, vertices may coincide. -/
noncomputable section
namespace FiveMinus
open PlaneMap PlaneMap.RotationSystem SimpleGraph
open scoped Classical
universe u
variable {k j a : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}
    {W : Type u} [Fintype W]

structure Backing (G : SimpleGraph W) (b : Fin k → W) where
  D : Type u
  [finite : Fintype D]
  M : RotationSystem D
  front : M.Front k
  label : M.Vertex → W
  branches : Branches M.underlyingGraph G label
  agree : ∀ i, label (front.boundaryVertex i.rev) = b i

attribute [instance] Backing.finite

def Backing.frame {G : SimpleGraph W} {b : Fin k → W} (T : Backing G b) :
    Book.Frame.{u} G b := by
  have eq : T.label ∘ (T.front.boundaryVertex ∘ Fin.rev) = b := funext T.agree
  exact eq ▸ T.front.frame.mirror.contract T.branches

def PlaneMap.RotationSystem.Cycle.backing {D : Type u} [Fintype D] {M : RotationSystem D}
    {I : Type} [Fintype I] (C : M.Cycle I) (h : M.Sphere) (i : I) :
    Backing (C.outside h i).G (C.outside h i).b where
  D := C.cut.ComponentDarts (C.RSide i)
  M := C.rightSide i
  front := C.oppositeFront h i
  label := id
  branches := ⟨Function.surjective_id,fun {x y} e => ⟨x,y,e,rfl,rfl⟩,
    fun f _ _ _ e => congrArg f e⟩
  agree := by
    intro t
    change C.oppositeBoundary h i t.rev.rev = C.oppositeBoundary h i t
    rw [Fin.rev_rev]

namespace RimExterior
variable (E : RimExterior k K (Fin k ⊕ Fin a))

structure Annulus (E : RimExterior k K (Fin k ⊕ Fin a)) where
  D : Type u
  [finite : Fintype D]
  M : RotationSystem D
  outer : M.Front k
  inner : M.Front j
  dis : ∀ i t, inner.dart i ≠ outer.dart t
  label : M.Vertex → Fin k ⊕ Fin a
  branches : Branches M.underlyingGraph (components E.outside.neqs) label
  outer_eq : ∀ i, label (outer.boundaryVertex i) = .inl i
  inner_eq : ∀ i, label (inner.boundaryVertex i.rev) = E.inner i

attribute [instance] Annulus.finite

namespace Annulus
variable {E} (P : Annulus.{u} E) (o : Outside H W) (Q : Backing o.G o.b)

theorem injective_left : Function.Injective (Sew.l P.outer Q.front) := by
  let p := Q.front.boundaryVertex
  let f := fun i : Fin k => P.outer.boundaryVertex i.rev
  let g := Function.extend p f (fun _ => P.outer.boundaryVertex ⟨0,by have := P.outer.length; omega⟩)
  have eq (i : Fin k) : id (P.outer.boundaryVertex i) = g (p i.rev) := by
    unfold g
    rw [p.injective.extend_apply,show f i.rev = P.outer.boundaryVertex i by simp [f]]
    rfl
  intro x y h
  simpa using congrArg (Sew.label P.outer Q.front id g eq) h

def back (ho : Function.Injective o.b) :
    Backing (o.G.map Sum.inl ⊔ (components E.outside.neqs).map o.joinMap)
      (o.joinMap ∘ E.inner) where
  D := P.D ⊕ Q.D
  M := Sew.map P.outer Q.front
  front := Sew.liftFront P.outer Q.front P.inner P.dis
    ((P.injective_left o Q).comp P.inner.boundaryVertex.injective)
  label := Sew.names P.outer Q.front o P.outer_eq Q.agree
  branches := Sew.branches P.outer Q.front o P.branches Q.branches P.outer_eq Q.agree ho
  agree := by
    intro i
    exact (Sew.names_l P.outer Q.front o P.outer_eq Q.agree
      (P.inner.boundaryVertex i.rev)).trans (congrArg o.joinMap (P.inner_eq i))

include P in
theorem forest (rim : E.outside.rim = Sum.inl) (F : SimpleGraph (Fin j)) (ch : Chords F)
    (finish : ∀ ⦃a b d⦄, a < d → b < d → F.Adj a d → F.Adj b d → a = b)
    (start : ∀ ⦃d a b⦄, d < a → d < b → F.Adj d a → F.Adj d b → a = b) :
    CrossFree (components E.outside.neqs ⊔ F.map E.inner) E.outside.rim := by
  let A : P.M.BoundaryOrder j := ⟨P.inner.dart,P.inner.next_dart⟩
  let B : P.M.BoundaryOrder k := ⟨P.outer.dart,P.outer.next_dart⟩
  let G := F.comap Fin.rev
  have ch' : Chords G := fun _ _ _ _ ab bc cd ac bd =>
    ch (Fin.rev_lt_rev.mpr cd) (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab)
      (SimpleGraph.Adj.symm bd) (SimpleGraph.Adj.symm ac)
  have hc := A.chords_crossFree B P.outer.sphere P.dis G ch'
    (fun _ _ _ ad bd e h => Fin.rev_injective (start (Fin.rev_lt_rev.mpr ad)
      (Fin.rev_lt_rev.mpr bd) (SimpleGraph.Adj.symm e) (SimpleGraph.Adj.symm h)))
    (fun _ _ _ da db e h => Fin.rev_injective (finish (Fin.rev_lt_rev.mpr da)
      (Fin.rev_lt_rev.mpr db) (SimpleGraph.Adj.symm e) (SimpleGraph.Adj.symm h)))
  have h := hc.contract (Book.augmented_branches P.branches G)
  have eo : P.label ∘ (P.M.tail ∘ A.r) = E.inner ∘ Fin.rev := by
    funext i
    change P.label (P.inner.boundaryVertex i) = E.inner i.rev
    simpa only [Fin.rev_rev] using P.inner_eq i.rev
  have eg : G.map (E.inner ∘ Fin.rev) = F.map E.inner := by
    ext x y
    constructor
    · rintro ⟨ne,i,t,e,h,g⟩
      exact ⟨ne,i.rev,t.rev,e,h,g⟩
    · rintro ⟨ne,i,t,e,rfl,rfl⟩
      exact ⟨ne,i.rev,t.rev,by simpa [G] using e,by simp,by simp⟩
  have er : P.label ∘ (P.M.tail ∘ B.r) = E.outside.rim := by
    rw [rim]
    exact funext P.outer_eq
  rwa [eo,eg,er] at h
end Annulus
end RimExterior
end FiveMinus
