module

public import FiveMinus.PlaneMapGraph
public import FiveMinus.QuotientDrawing
public import FiveMinus.BoundaryOrder

@[expose] public section

/-! Boundary connectivity is inherited by minors that preserve the rim.
The colouring by propositions singles out a component. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
variable {A B D : Type*} {k : ℕ} {G : SimpleGraph A} {H : SimpleGraph B}
  {b : Fin k → A} {r : Fin k → B}

def Linked (G : SimpleGraph A) (c : A → Prop) (x y : A) : Prop :=
  ∀ f : A → Prop, (∀ i j, G.Adj i j → c i = c j → f i = f j) → f x = f y

def CrossFree (G : SimpleGraph A) (b : Fin k → A) : Prop :=
  ∀ (c : A → Prop) ⦃i j s t : Fin k⦄, i < j → j < s → s < t →
    Linked G c (b i) (b s) → Linked G c (b j) (b t) → c (b i) = c (b j)

theorem Linked.map {c : A → Prop} {d : B → Prop} {x y : A} (h : Linked G c x y)
    (p : A → B) (eq : ∀ x, d (p x) = c x)
    (adj : ∀ i j, G.Adj i j → H.Adj (p i) (p j)) : Linked H d (p x) (p y) :=
  fun f hf => h (f ∘ p) fun i j e he => hf _ _ (adj _ _ e)
    ((eq i).trans (he.trans (eq j).symm))

theorem CrossFree.restrict (h : CrossFree H r) (p : A ↪ B)
    (rim : ∀ i, p (b i) = r i) (adj : ∀ i j, G.Adj i j → H.Adj (p i) (p j)) :
    CrossFree G b := by
  intro c i j s t ij js st ac bd
  let d := Function.extend p c (fun _ => False)
  have eq (x) : d (p x) = c x := p.injective.extend_apply c (fun _ => False) x
  have h1 := ac.map p eq adj
  have h2 := bd.map p eq adj
  rw [rim,rim] at h1 h2
  rw [← eq,← eq (b j),rim,rim]
  exact h d ij js st h1 h2

theorem Branches.link {p : A → B} (S : Branches G H p)
    {c : B → Prop} {x y : A} (h : Linked H c (p x) (p y)) :
    Linked G (c ∘ p) x y := by
  intro f hf
  choose g hg using S.onto
  have eq (z : A) : f (g (p z)) = f z := S.connected f
    (fun i j e he => hf i j e (congrArg c he)) _ _ (hg _)
  rw [← eq x, ← eq y]
  apply h (f ∘ g)
  intro i j e he
  obtain ⟨u,v,uv,rfl,rfl⟩ := S.lift e
  exact (eq u).trans ((hf u v uv he).trans (eq v).symm)

theorem CrossFree.contract (h : CrossFree G b) {p : A → B} (S : Branches G H p) :
    CrossFree H (p ∘ b) :=
  fun c _ _ _ _ ij js st ac bd => h (c ∘ p) ij js st (S.link ac) (S.link bd)

theorem CrossFree.filling (p : Filling (Fin k) A) (h : CrossFree G p.rim)
    (e : components (p.eqs ∪ p.neqs) ≤ G) : p.NoCrossing := by
  intro t ht i j s u ij js su ac bd
  let z := p.eqs ∪ t
  have sub : components z ≤ G := (components_mono
    (Finset.union_subset_union (by rfl) (mem_powerset.mp ht))).trans e
  let c (a : A) := (components z).connectedComponentMk a = p.links t i
  have same {x y} (eq : (components z).connectedComponentMk x =
      (components z).connectedComponentMk y) : Linked G c x y := by
    intro f hf
    apply Matches.descend _ eq
    apply (matches_iff z f).mpr
    intro a b ab
    apply hf _ _ (sub ab)
    unfold c
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj ab]
  have he := h c ij js su (same ac) (same bd)
  exact (he.mp (show c (p.rim i) from rfl)).symm

theorem PlaneMap.RotationSystem.BoundaryOrder.crossFree [Fintype D]
    {M : PlaneMap.RotationSystem D} (B : M.BoundaryOrder k) (sphere : M.Sphere) :
    CrossFree M.underlyingGraph (M.tail ∘ B.r) := by
  intro c i j s t ij js st ac bd
  letI : DecidableEq M.Vertex := fun a b => Classical.propDecidable (a = b)
  let E := M.underlyingGraph.edgeFinset.filter (fun e => (e.map c).IsDiag)
  let p : Filling (Fin k) M.Vertex := ⟨M.tail ∘ B.r, E, ∅⟩
  have hc : Matches E c := fun _ he => (mem_filter.mp he).2
  have nc : p.NoCrossing := by
    apply B.noncrossing sphere (Function.Embedding.refl _) _ (fun _ => rfl)
    intro x y h _
    have e : s(x,y) ∈ E := (mem_union.mp h).elim id fun hz => (notMem_empty _ hz).elim
    have adj : M.underlyingGraph.Adj x y := mem_edgeFinset.mp (mem_filter.mp e).1
    exact adj.2
  have step {x y} (h : Linked M.underlyingGraph c (p.rim x) (p.rim y)) :
      p.links ∅ x = p.links ∅ y := by
    let z := p.eqs ∪ (∅ : Finset (Sym2 M.Vertex))
    let g := (components z).connectedComponentMk
    have he : (g (p.rim x) = g (p.rim x)) = (g (p.rim y) = g (p.rim x)) := by
      refine h (fun v => g v = g (p.rim x)) ?_
      intro a b ab eq
      have hab : (components z).Adj a b := ⟨mem_union_left _
        (show s(a,b) ∈ E from mem_filter.mpr ⟨mem_edgeFinset.mpr ab,by simpa using eq⟩),ab.ne⟩
      rw [show g a = g b from ConnectedComponent.connectedComponentMk_eq_of_adj hab]
    exact (he.mp rfl).symm
  have he := nc ∅ (mem_powerset.mpr (empty_subset _)) ij js st (step ac) (step bd)
  have hc' : Matches (p.eqs ∪ ∅) c :=
    fun e he => hc e ((mem_union.mp he).elim id fun hz => (notMem_empty _ hz).elim)
  exact hc'.descend he
end FiveMinus
