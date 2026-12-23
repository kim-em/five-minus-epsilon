module

public import FiveMinus.ChargesPinning
public import FiveMinus.ChargesBoundaryNames
public import FiveMinus.StarConnected
public import FiveMinus.ChargesRestoreConnected
public import FiveMinus.Five
public import FiveMinus.Contraction
public import FiveMinus.EulerProof

@[expose] public section

/-! Criticality of the named identified graph gives two-connectedness
on its live names, and this transfers to the restored map's labels. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset SimpleGraph
open scoped Classical

universe u
local instance (priority := 2000) {U : Type*} : DecidableEq U := Classical.decEq U

variable {V : Type*} [Fintype V] {k : ℕ} (r : Fin k → V)
variable {B : SimpleGraph (Fin k)} (f : StrongDual ℝ (RimIndex B → ℝ))
variable {admissible : NamedTest V → Prop} {lower : ∀ {t}, admissible t → 0 ≤ f (t.boundaryVector r B)}
variable {G rim : SupportedGraph V}

private def subgraph (G : SupportedGraph V) (s : Finset V) : SupportedGraph V where
  live := s
  graph := {
    Adj x y := x ∈ s ∧ y ∈ s ∧ G.graph.Adj x y
    symm := ⟨by rintro _ _ ⟨hx, hy, h⟩; exact ⟨hy, hx, h.symm⟩⟩
    loopless := ⟨by rintro _ ⟨_, _, h⟩; exact h.ne rfl⟩ }
  supported := fun h => h.1

theorem minimal_twoConnected (critical : MinimalZero (StarEvaluation.ofBoundary r B f admissible lower) rim G)
    (hr : rim.live = univ.image r) (hk : 3 ≤ k) (inj : Function.Injective r)
    (cycle : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → G.graph.Adj (r i) (r j))
    (colorable : (G.graph.induce (G.live : Set V)).Colorable 5) :
    (G.graph.induce (G.live : Set V)).Connected ∧
      ∀ c : G.live, ((G.graph.induce (G.live : Set V)).induce {x | x ≠ c}).Preconnected := by
  let U := ↥G.live
  let j : U ↪ V := Function.Embedding.subtype _
  let K := G.graph.comap j
  have rim_in (i : Fin k) : r i ∈ rim.live := hr.symm ▸ Finset.mem_image_of_mem r (Finset.mem_univ i)
  let r' : Fin k → U := fun i => ⟨r i, critical.rimBelow.1 (rim_in i)⟩
  let E := StarEvaluation.ofBoundary r' B f (fun _ => False) (fun h => h.elim)
  have crit : E.RootedCritical K univ := by
    constructor
    · exact Finset.subset_univ _
    · change f ((NamedTest.ofGraph K univ).boundaryVector r' B) = 0
      rw [NamedTest.boundaryVector_comap G.graph j univ r']
      have hu : (univ : Finset U).map j = G.live := by ext x; simp [j, U]
      rw [hu]
      exact critical.zero
    · intro s hs hR
      let A := s.map j
      have hA : A ⊆ G.live := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.property
      have hproper : A ≠ G.live := by
        have hlt := Finset.card_lt_card hs
        rw [Finset.card_univ, Fintype.card_coe] at hlt
        intro he
        rw [← he, Finset.card_map] at hlt
        exact (lt_irrefl _) hlt
      have hkeep : rim.live ⊆ A := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hr ▸ hx)
        exact Finset.mem_map.mpr ⟨r' i, hR (Finset.mem_image_of_mem r' (Finset.mem_univ i)), rfl⟩
      have hp := critical.positive (subgraph G A)
        ⟨hkeep, fun {_ _} h => ⟨hkeep (rim.supported h), hkeep (rim.supported h.symm), critical.rimBelow.2 h⟩⟩
        ⟨⟨hA, fun {_ _} h => h.2.2⟩, Or.inl hproper⟩
      change 0 < f ((NamedTest.ofGraph K s).boundaryVector r' B)
      rw [NamedTest.boundaryVector_comap G.graph j s r']
      have eq := (StarEvaluation.ofBoundary r B f admissible lower).congr
        (t := NamedTest.ofGraph (subgraph G A).graph A) (s := NamedTest.ofGraph G.graph A) rfl
        (by
          intro g
          constructor
          · intro h
            exact ⟨fun x hx y hy he => h.1 x hx y hy ⟨hx, hy, he⟩, h.2⟩
          · intro h
            exact ⟨fun x hx y hy he => h.1 x hx y hy he.2.2, h.2⟩)
      change 0 < (StarEvaluation.ofBoundary r B f admissible lower).value
        (NamedTest.ofGraph (subgraph G A).graph A) at hp
      rw [eq] at hp
      exact hp
  exact rootedCritical_twoConnected (b := r') (L := f)
    (admissible := fun _ => False) (hL := fun h => h.elim) hk
    (fun _ _ h => inj (congrArg Subtype.val h)) (fun {_ _} h => cycle h) colorable crit

theorem MinimalZero.degree_ge_five_compatible {V : Type*} [Fintype V] [dec : DecidableEq V]
    {E : @StarEvaluation V dec} {rim G : SupportedGraph V} {x : V}
    (h : MinimalZero E rim G) (r : rim.live = E.rim) (hx : x ∈ G.live)
    (hi : x ∉ E.rim) (rep : E.CanRepeat G.test x) : 5 ≤ (G.test.neighbors x).card := by
  have he : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  exact h.degree_ge_five r hx hi rep

/-- A planar pinning result has two-connected identified graph. -/
theorem PinResult.twoConnected {V : Type*} [Fintype V] [dec : DecidableEq V] {k : ℕ} {B : SimpleGraph (Fin k)}
    {r : Fin k → V} {f : StrongDual ℝ (RimIndex B → ℝ)} {admissible : NamedTest V → Prop}
    {lower : ∀ {t}, admissible t → 0 ≤ f (t.boundaryVector r B)}
    {G rim : SupportedGraph V} {a b v : V}
    (T : PinResult.{u} (@StarEvaluation.ofBoundary k V _ dec r B f admissible lower) r rim G v a b)
    (hr : rim.live = univ.image r) (hk : 3 ≤ k) (inj : Function.Injective r)
    (cycle : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → rim.graph.Adj (r i) (r j))
    (closed : ContractionClosed.{u}) :
    (T.H.graph.induce (T.H.live : Set V)).Connected ∧
      ∀ c : T.H.live, ((T.H.graph.induce (T.H.live : Set V)).induce {x | x ≠ c}).Preconnected := by
  have de : dec = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst dec
  exact minimal_twoConnected r f T.minimal hr hk inj (fun {_ _} h => T.minimal.rimBelow.2 (cycle h))
    (five_colour contractionClosed eulerBound _ (T.drawing.drawn.planar closed))

end FiveMinus.Discharge.SupportedGraph
