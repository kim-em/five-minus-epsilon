module

public import FiveMinus.ChargesShortFacial
public import FiveMinus.InteriorCountsShort

@[expose] public section

/-! Proper short cuts give facial walks in the numbered interior graph. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Disc

open Equiv Finset SimpleGraph
open FiveMinus.Discharge.MapNeighbors
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)

private theorem neighbors_symm {x y : Fin P.order} (h : y ∈ P.neighbors x) :
    x ∈ P.neighbors y :=
  (P.mem_neighbors _ _).mpr ((P.mem_neighbors _ _).mp h).symm

private theorem neighbors_ne {x y : Fin P.order} (h : y ∈ P.neighbors x) : x ≠ y :=
  fun e => ((P.mem_neighbors _ _).mp h).ne (congrArg Sum.inr e)

private theorem chordless_of_named_cycle {n : ℕ} (hs : M.SimpleEdges)
    (C : M.Cycle (Fin n)) (v : Fin n → Fin P.order)
    (tail : ∀ i, M.tail (C.forward i) = P.number (.inr (v i)))
    (chain : ∀ i j, v j ∈ P.neighbors (v i) → j = C.next i ∨ i = C.next j) :
    C.Chordless := by
  apply C.chordless_of_noDiagonal hs
  intro i j h
  have hEdge : v j ∈ P.neighbors (v i) := by
    apply (P.mem_neighbors _ _).mpr
    change M.underlyingGraph.Adj (P.number (.inr (v i))) (P.number (.inr (v j)))
    rwa [← tail, ← tail]
  exact chain i j hEdge

private theorem face_at_named_short_cycle {n : ℕ} (hs : M.SimpleEdges) (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) (v : Fin n → Fin P.order) (vInj : Function.Injective v)
    (hl : 3 ≤ n) (hu : n ≤ 4) (step : ∀ i, v (finRotate n i) ∈ P.neighbors (v i))
    (noTwo : ∀ i : Fin n, finRotate n (finRotate n i) ≠ i)
    (noChord : ∀ i j : Fin n, v j ∈ P.neighbors (v i) → j = finRotate n i ∨ i = finRotate n j)
    (i : Fin n) :
    ∃ a : D, M.tail a = P.number (.inr (v i)) ∧ M.perimeter (M.face a) = n ∧
      M.face a ∈ P.core.intact ∧
      ((M.head a = P.number (.inr (v (finRotate n i))) ∧
        M.head (M.facePerm a) = P.number (.inr (v (finRotate n (finRotate n i))))) ∨
       (M.head a = P.number (.inr (v ((finRotate n).symm i))) ∧
        M.head (M.facePerm a) = P.number (.inr (v ((finRotate n).symm ((finRotate n).symm i)))))) := by
  have edges (i : Fin n) := P.graph_adj ((P.mem_neighbors _ _).mp (step i))
  choose d ht hh using edges
  have inj : Function.Injective (M.tail ∘ d) := by
    intro i j he
    change M.tail (d i) = M.tail (d j) at he
    exact vInj (Sum.inr.inj (P.number.injective ((ht i).symm.trans (he.trans (ht j)))))
  let C := Cycle.ofShortDarts (M := M) hl d inj (fun j => (hh j).trans (ht _).symm) noTwo
  have hb : C.Chordless := chordless_of_named_cycle P hs C v ht noChord
  have hoff (j : Fin n) : M.tail (C.forward j) ∉ P.rim := (ht j).symm ▸ P.number_off (v j)
  rcases ShortCutInduction.facial_of_short_interior P ind len C i
    ((Fintype.card_fin n).trans_le hu) (hoff i) hb with htrace | htrace
  · have hintact : M.face (C.forward i) ∈ P.core.intact := P.core_intact_of_tails (fun a ha => by
      obtain ⟨j, rfl⟩ := htrace.covers i a ha
      exact hoff j)
    refine ⟨C.forward i, ht i, (htrace.perimeter i).trans (Fintype.card_fin _), hintact,
      .inl ⟨hh i, ?_⟩⟩
    rw [htrace.step]
    exact hh (C.next i)
  · have hintact : M.face (C.incoming i) ∈ P.core.intact := P.core_intact_of_tails (fun a ha => by
      obtain ⟨j, rfl⟩ := htrace.covers i a ha
      rw [C.tail_incoming]
      exact hoff j)
    have hbhead (j : Fin n) : M.head (C.incoming j) = P.number (.inr (v (C.next.symm j))) :=
      (congrArg M.tail (M.rev_invol _)).trans (ht (C.next.symm j))
    refine ⟨C.incoming i, (C.tail_incoming i).trans (ht i),
      (htrace.perimeter i).trans (Fintype.card_fin _), hintact, .inr ⟨hbhead i, ?_⟩⟩
    rw [htrace.step]
    exact hbhead (C.next.symm i)

/-- Proper short cuts exclude nonfacial triangles and chordless quadrilaterals
in the numbered interior graph. -/
theorem shortFaces_of_properCuts (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (len : ∀ f, 3 ≤ M.perimeter f) (ind : P.ShortCutInduction) :
    ShortFaces (P.actualIdentification hs noniso) := by
  apply P.actualShortFaces_of_intact hs noniso
  · intro a b c ab ac bc
    let v : Fin 3 → Fin P.order := ![a, b, c]
    have hab := neighbors_ne P ab
    have hac := neighbors_ne P ac
    have hbc := neighbors_ne P bc
    have vinj : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have step (i : Fin 3) : v (finRotate 3 i) ∈ P.neighbors (v i) := by
      fin_cases i
      · exact ab
      · exact bc
      · exact neighbors_symm P ac
    have noChord (i j : Fin 3) (h : v j ∈ P.neighbors (v i)) :
        j = finRotate 3 i ∨ i = finRotate 3 j := by
      have hn := neighbors_ne P h
      fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | decide
    exact face_at_named_short_cycle P hs ind len v vinj (by decide) (by decide) step
      (fun i => by fin_cases i <;> decide) noChord 0
  · intro a b c d hab hac had hbc hbd hcd ab bc cd da ac bd
    let v : Fin 4 → Fin P.order := ![a, b, c, d]
    have vinj : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have step (i : Fin 4) : v (finRotate 4 i) ∈ P.neighbors (v i) := by
      fin_cases i
      · exact ab
      · exact bc
      · exact cd
      · exact da
    have noChord (i j : Fin 4) (h : v j ∈ P.neighbors (v i)) :
        j = finRotate 4 i ∨ i = finRotate 4 j := by
      have hn := neighbors_ne P h
      fin_cases i <;> fin_cases j <;>
        first | exact (hn rfl).elim | exact (ac h).elim | exact (bd h).elim |
          exact (ac (neighbors_symm P h)).elim | exact (bd (neighbors_symm P h)).elim | decide
    obtain ⟨e, htail, hper, hintact, _⟩ := face_at_named_short_cycle P hs ind len v vinj (by decide)
      (by decide) step (fun i => by fin_cases i <;> decide) noChord 0
    exact ⟨e, htail, hper, hintact⟩

end FiveMinus.PlaneMap.RotationSystem.Disc
