module

public import FiveMinus.StarFactor
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic.Abel

@[expose] public section

/-! A rooted critical graph containing a simple rim stays connected after deletion of any vertex. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {k : ℕ} {G : SimpleGraph V} {b : Fin k → V}

/-- The remaining vertices of an embedded rim lie in a single component after deleting any
vertex of the ambient graph. -/
theorem rim_reachable_after_delete (hk : 3 ≤ k) (hb : Function.Injective b)
    (hcycle : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → G.Adj (b i) (b j)) (a : V) :
    ∃ v : {x : V // x ≠ a}, ∀ (i : Fin k) (hi : b i ≠ a),
      (G.induce {x | x ≠ a}).Reachable v ⟨b i, hi⟩ := by
  by_cases h : a ∈ Set.range b
  · obtain ⟨r, rfl⟩ := h
    cases k with
    | zero => omega
    | succ n =>
      have hn : 0 < n := by omega
      have h1 : ((1 : Fin (n+1)) : ℕ) = 1 := by
        simp [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]
      let f : Fin n → {x : V // x ≠ b r} := fun i =>
        ⟨b (r + i.succ), fun h => by
          have hh : r + i.succ = r + 0 := (hb h).trans (add_zero _).symm
          exact (Fin.succ_ne_zero i) (add_left_cancel hh)⟩
      have hs {i j : Fin n} (h : i.val + 1 = j.val) : (i.succ : Fin (n+1)) + 1 = j.succ := by
        apply Fin.ext
        have hlt : i.val + 1 + 1 < n + 1 := by omega
        rw [Fin.val_add, h1, Fin.val_succ, Fin.val_succ, Nat.mod_eq_of_lt hlt]
        omega
      have hadj {i j : Fin n} (h : i.val + 1 = j.val) :
          (cycleGraph (n+1)).Adj (r + i.succ) (r + j.succ) := by
        have he : (r + j.succ) - (r + i.succ) = 1 := by rw [← hs h]; abel
        exact cycleGraph_adj'.mpr (Or.inr (by rw [he, h1]))
      let e : pathGraph n →g G.induce {x | x ≠ b r} :=
        ⟨f, fun {i j} h => (pathGraph_adj.mp h).elim
          (fun h => hcycle (hadj h)) (fun h => (hcycle (hadj h)).symm)⟩
      let z : Fin n := ⟨0, hn⟩
      refine ⟨f z, ?_⟩
      intro j hj
      have hjr : j ≠ r := fun ex => hj (ex ▸ rfl)
      have hnr : j - r ≠ 0 := sub_ne_zero.mpr hjr
      let i := (j-r).pred hnr
      have hre : r + i.succ = j := by rw [show i.succ = j - r from Fin.succ_pred _ _]; abel
      have hi : f i = (⟨b j, hj⟩ : {x : V // x ≠ b r}) := Subtype.ext (congrArg b hre)
      exact hi ▸ (preconnected_pathGraph n z i).map e
  · have hne (i : Fin k) : b i ≠ a := fun e => h ⟨i, e⟩
    let e : cycleGraph k →g G.induce {x | x ≠ a} := ⟨fun i => ⟨b i, hne i⟩, fun {_ _} hadj => hcycle hadj⟩
    let z : Fin k := ⟨0, by omega⟩
    refine ⟨e z, fun i hi => ?_⟩
    have he : e i = (⟨b i, hi⟩ : {x : V // x ≠ a}) := rfl
    exact he ▸ (preconnected_cycleGraph z i).map e

variable [Fintype V] [DecidableEq V] {H : SimpleGraph (Fin k)}
variable {L : StrongDual ℝ (RimIndex H → ℝ)} {admissible : NamedTest V → Prop}
variable {hL : ∀ {t}, admissible t → 0 ≤ L (t.boundaryVector b H)}

/-- A critical graph with a simple rim is connected, and deletion of any vertex preserves
preconnectedness. The statement uses induced vertex deletion to match rotation-map faces. -/
theorem rootedCritical_twoConnected (hk : 3 ≤ k) (hb : Function.Injective b)
    (hcycle : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → G.Adj (b i) (b j))
    (hc : G.Colorable 5)
    (hcrit : (StarEvaluation.ofBoundary b H L admissible hL).RootedCritical G univ) :
    G.Connected ∧ ∀ a, (G.induce {x | x ≠ a}).Preconnected := by
  constructor
  · let i₀ : Fin k := ⟨0, by omega⟩
    let a := b i₀
    apply (connected_iff_exists_forall_reachable G).mpr
    refine ⟨a, fun x => ?_⟩
    by_contra hx
    let A := (univ : Finset V).filter (G.Reachable a)
    have hA : A ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun he =>
        hx ((mem_filter.mp (he.symm ▸ mem_univ x)).2)⟩
    have ha : a ∈ A := mem_filter.mpr ⟨mem_univ a, Reachable.rfl⟩
    let rim : cycleGraph k →g G := ⟨b, fun {_ _} h => hcycle h⟩
    have hR (i : Fin k) : b i ∈ A :=
      mem_filter.mpr ⟨mem_univ _, (preconnected_cycleGraph i₀ i).map rim⟩
    refine no_detached_part b L admissible hL hc hcrit hA ha hR ?_
    intro y hy z hz hyz
    exact (hz (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hyz.reachable⟩)).elim
  · intro a
    obtain ⟨v, hv⟩ := rim_reachable_after_delete hk hb hcycle a
    let G' := G.induce {x | x ≠ a}
    have hall (x : {x : V // x ≠ a}) : G'.Reachable v x := by
      by_contra hx
      let A := (univ : Finset V).filter (fun x => x = a ∨ ∃ hx : x ≠ a, G'.Reachable v ⟨x, hx⟩)
      have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      have hA : A ⊂ univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
        intro he
        have hm : x.val ∈ A := he.symm ▸ mem_univ _
        rcases (mem_filter.mp hm).2 with he | ⟨_, he⟩
        · exact x.property he
        · exact hx he
      have hR (i : Fin k) : b i ∈ A := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_cases he : b i = a
        · exact Or.inl he
        · exact Or.inr ⟨he, hv i he⟩
      refine no_detached_part b L admissible hL hc hcrit hA ha hR ?_
      intro y hy z hz hyz
      rcases (mem_filter.mp hy).2 with he | ⟨hya, hyr⟩
      · exact he
      have hza : z ≠ a := fun e => hz (e.symm ▸ ha)
      have hreach : G'.Reachable v ⟨z, hza⟩ := hyr.trans (show G'.Adj ⟨y, hya⟩ ⟨z, hza⟩ from hyz).reachable
      exact (hz (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hza, hreach⟩⟩)).elim
    exact fun x y => (hall x).symm.trans (hall y)

namespace Decomposition

universe u
variable {W V' : Type u} [Fintype W] [Fintype V'] {G' : SimpleGraph V'}
variable {H' : SimpleGraph (Fin k)} {o : Outside H' W} {l : ℕ}
variable (d : Decomposition G' o l) {s : Finset (Sym2 (Fin k ⊕ Fin d.m))}
variable {hs : d.original = ordinary s} {p : Piece s} (w : d.Witness s hs p)

include w in
/-- Apply two-connectedness to the actual graph of an extracted critical piece. -/
theorem Witness.twoConnected_of_colouring (col : G'.Coloring (Fin 5)) (hk : 3 ≤ k)
    (hcycle : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → (components p.edges).Adj (.inl i) (.inl j)) :
    (components p.edges).Connected ∧ ∀ a, ((components p.edges).induce {x | x ≠ a}).Preconnected := by
  have h := (d.parts col).2.property
  have h' : (ordinary s).fill.Allows (o.boundary (d.parts col).1) (d.parts col).2.val := by
    rw [← hs]
    exact h
  have hc : (components p.edges).Colorable 5 :=
    ⟨Coloring.mk ((d.parts col).2.val ∘ p.emb) fun {x y} hxy => by
      simpa using (p.allows h').2 _ hxy.1⟩
  exact rootedCritical_twoConnected (b := Sum.inl) (L := w.f)
    (admissible := NamedTest.AdmitsReplacement o l (Fintype.card V'))
    (hL := by
      rintro t ⟨R, hR⟩
      rw [← hR]
      exact w.lower R) hk Sum.inl_injective hcycle hc (w.rootedCritical_of_colouring d col)

end Decomposition

end FiveMinus
