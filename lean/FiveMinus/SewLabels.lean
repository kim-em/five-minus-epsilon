module

public import FiveMinus.Sew
public import FiveMinus.FrameMinor
public import FiveMinus.DiscFrame
public import FiveMinus.Mirror
public import FiveMinus.Join

@[expose] public section

/-! The vertices and labels after sewing. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Sew
open SimpleGraph Equiv Equiv.Perm TauCeti
open scoped Classical
universe u v
variable {D : Type u} {E : Type v} [Fintype D] [Fintype E]
    {M : RotationSystem D} {J : RotationSystem E} {k j : ℕ}
    (A : M.Front k) (B : J.Front k)

def l : M.Vertex → (map A B).Vertex :=
  Quotient.lift (fun x => (map A B).tail (.inl x))
    (fun _ _ h => tail_left A B (M.tail_eq_iff.mpr h))

def r : J.Vertex → (map A B).Vertex :=
  Quotient.lift (fun x => (map A B).tail (.inr x))
    (fun _ _ h => tail_right A B (J.tail_eq_iff.mpr h))

theorem lr (i : Fin k) :
    l A B (A.boundaryVertex i) = r A B (B.boundaryVertex i.rev) := matched A B i

theorem cover (v : (map A B).Vertex) :
    (∃ x, l A B x = v) ∨ (∃ y, r A B y = v) := by
  obtain ⟨d,rfl⟩ := (map A B).tail_surjective v
  cases d with
  | inl a => exact Or.inl ⟨M.tail a,rfl⟩
  | inr a => exact Or.inr ⟨J.tail a,rfl⟩

variable {X : Type*} (f : M.Vertex → X) (g : J.Vertex → X)
    (agree : ∀ i, f (A.boundaryVertex i) = g (B.boundaryVertex i.rev))

def raw := Sum.elim (f ∘ M.tail) (g ∘ J.tail)

include agree in
theorem raw_rot (d : D ⊕ E) :
    raw f g ((map A B).rot d) = raw f g d := by
  let P (z : D ⊕ E) := raw f g z = raw f g d
  have h := (done A B).constant P (fun i _ => congrArg (· = raw f g d) (agree i))
    ((base M J).rot d)
  apply h.mpr
  cases d with
  | inl a => exact congrArg f (M.tail_rot a)
  | inr a => exact congrArg g (J.tail_rot a)

def label (agree : ∀ i, f (A.boundaryVertex i) = g (B.boundaryVertex i.rev)) :
    (map A B).Vertex → X :=
  Quotient.lift (raw f g) (fun _ _ h => constant_cycle _ (raw_rot A B f g agree) h)

@[simp] theorem label_l (x : M.Vertex) : label A B f g agree (l A B x) = f x := by
  obtain ⟨a,rfl⟩ := M.tail_surjective x
  rfl

@[simp] theorem label_r (x : J.Vertex) : label A B f g agree (r A B x) = g x := by
  obtain ⟨a,rfl⟩ := J.tail_surjective x
  rfl

theorem l_adj {x y : M.Vertex} (h : M.underlyingGraph.Adj x y)
    (ne : l A B x ≠ l A B y) : (map A B).underlyingGraph.Adj (l A B x) (l A B y) := by
  obtain ⟨_,d,rfl,rfl⟩ := h
  exact ⟨ne,.inl d,rfl,rfl⟩

theorem r_adj {x y : J.Vertex} (h : J.underlyingGraph.Adj x y)
    (ne : r A B x ≠ r A B y) : (map A B).underlyingGraph.Adj (r A B x) (r A B y) := by
  obtain ⟨_,d,rfl,rfl⟩ := h
  exact ⟨ne,.inr d,rfl,rfl⟩

def liftFront (C : M.Front j)
    (dis : ∀ i t, C.dart i ≠ A.dart t)
    (inj : Function.Injective (l A B ∘ C.boundaryVertex)) : (map A B).Front j where
  sphere := sphere A B
  length := C.length
  dart := ⟨Sum.inl ∘ C.dart,Sum.inl_injective.comp C.dart.injective⟩
  inj := inj
  next_dart i t it := by
    change (form M J (done A B).σ).facePerm (.inl (C.dart i)) = .inl (C.dart t)
    rw [face_form,Perm.mul_apply]
    change (done A B).σ (.inl (M.facePerm (C.dart i))) = _
    rw [C.next_dart _ _ it]
    exact (done A B).outside _ (fun s e => dis t s (Sum.inl.inj e)) (by simp [right])

variable {W : Type*} {U : Type} {H : SimpleGraph (Fin k)}
    (o : Outside H W) {G : SimpleGraph (Fin k ⊕ U)}
    {a : M.Vertex → Fin k ⊕ U} {b : J.Vertex → W}
    (ha : Branches M.underlyingGraph G a) (hb : Branches J.underlyingGraph o.G b)
    (ra : ∀ i, a (A.boundaryVertex i) = .inl i)
    (rb : ∀ i, b (B.boundaryVertex i.rev) = o.b i)

def names (ra : ∀ i, a (A.boundaryVertex i) = .inl i)
    (rb : ∀ i, b (B.boundaryVertex i.rev) = o.b i) : (map A B).Vertex → W ⊕ U :=
  label A B (o.joinMap ∘ a) (Sum.inl ∘ b) (fun i => by simp only [Function.comp_apply,ra,rb]; rfl)

@[simp] theorem names_l (x : M.Vertex) :
    names A B o ra rb (l A B x) = o.joinMap (a x) := label_l _ _ _ _ _ _

@[simp] theorem names_r (x : J.Vertex) :
    names A B o ra rb (r A B x) = .inl (b x) := label_r _ _ _ _ _ _

include ha hb in
theorem branches (inj : Function.Injective o.b) :
    Branches (map A B).underlyingGraph (o.G.map Sum.inl ⊔ G.map o.joinMap)
      (names A B o ra rb) where
  onto := by
    rintro (x|x)
    · obtain ⟨y,rfl⟩ := hb.onto x
      exact ⟨r A B y,names_r _ _ _ _ _ _⟩
    · obtain ⟨y,hy⟩ := ha.onto (.inr x)
      exact ⟨l A B y,(names_l _ _ _ _ _ _).trans (congrArg o.joinMap hy)⟩
  lift := by
    rintro x y (⟨ne,i,t,h,rfl,rfl⟩ | ⟨ne,i,t,h,rfl,rfl⟩)
    · obtain ⟨x,y,e,rfl,rfl⟩ := hb.lift h
      refine ⟨r A B x,r A B y,r_adj _ _ e ?_,names_r _ _ _ _ _ _,names_r _ _ _ _ _ _⟩
      intro eq
      apply ne
      simpa using congrArg (names A B o ra rb) eq
    · obtain ⟨x,y,e,rfl,rfl⟩ := ha.lift h
      refine ⟨l A B x,l A B y,l_adj _ _ e ?_,names_l _ _ _ _ _ _,names_l _ _ _ _ _ _⟩
      intro eq
      apply ne
      simpa using congrArg (names A B o ra rb) eq
  connected := by
    intro f hf
    have lhs := ha.connected (f ∘ l A B) (by
      intro x y e h
      by_cases eq : l A B x = l A B y
      · exact congrArg f eq
      exact hf _ _ (l_adj _ _ e eq) (by simp [h]))
    have rhs := hb.connected (f ∘ r A B) (by
      intro x y e h
      by_cases eq : r A B x = r A B y
      · exact congrArg f eq
      exact hf _ _ (r_adj _ _ e eq) (by simp [h]))
    have cross (x : M.Vertex) (y : J.Vertex)
        (e : o.joinMap (a x) = Sum.inl (b y)) : f (l A B x) = f (r A B y) := by
      cases hx : a x with
      | inr z => rw [hx] at e; cases e
      | inl i =>
        rw [hx] at e
        exact (lhs _ _ (hx.trans (ra i).symm)).trans
          ((congrArg f (lr A B i)).trans (rhs _ _ ((rb i).trans (Sum.inl.inj e))))
    intro x y e
    rcases cover A B x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases cover A B y with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;> simp only [names_l,names_r] at e
    · exact lhs _ _ (Sum.map_injective.mpr ⟨inj,Function.injective_id⟩ e)
    · exact cross _ _ e
    · exact (cross _ _ e.symm).symm
    · exact rhs _ _ (Sum.inl.inj e)

end FiveMinus.PlaneMap.RotationSystem.Sew
