module

public import FiveMinus.InteriorCounts

@[expose] public section

/-! Intact short faces supply actual darts of the numbered interior map. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge.MapNeighbors
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem core_intact_of_tails {f : M.Face}
    (inside : ∀ d, M.face d = f → M.tail d ∉ P.rim) : f ∈ P.core.intact :=
  (P.core.mem_intact f).mpr (fun d h =>
    ⟨inside d h,M.tail_facePerm d ▸ inside _ ((M.face_facePerm d).trans h)⟩)

theorem core_perimeter_of_intact (a : P.core.Dart) (h : M.face a.val ∈ P.core.intact) :
    P.core.map.perimeter (P.core.map.face a) = M.perimeter (M.face a.val) := by
  let f : ↥P.core.intact := ⟨M.face a.val,h⟩
  have hf : P.core.intactFace f = P.core.map.face a := (P.core.intactFace_iff f a).mpr rfl
  rw [← hf, P.core.intact_perimeter f]

/-- Facial short cycles of the original map whose vertices lie off the rim
remain facial in the numbered interior map. -/
theorem actualShortFaces_of_intact (hs : M.SimpleEdges) (noniso : P.NoIsolated)
    (triangle : ∀ v x y : Fin P.order, x ∈ P.neighbors v → y ∈ P.neighbors v →
      y ∈ P.neighbors x → ∃ d : D, M.tail d = P.number (.inr v) ∧ M.perimeter (M.face d) = 3 ∧
        M.face d ∈ P.core.intact ∧
        ((M.head d = P.number (.inr x) ∧ M.head (M.facePerm d) = P.number (.inr y)) ∨
         (M.head d = P.number (.inr y) ∧ M.head (M.facePerm d) = P.number (.inr x))))
    (quadrilateral : ∀ a b c d : Fin P.order, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      b ∈ P.neighbors a → c ∈ P.neighbors b → d ∈ P.neighbors c → a ∈ P.neighbors d →
      c ∉ P.neighbors a → d ∉ P.neighbors b →
      ∃ e : D, M.tail e = P.number (.inr a) ∧ M.perimeter (M.face e) = 4 ∧ M.face e ∈ P.core.intact) :
    ShortFaces (P.actualIdentification hs noniso) where
  triangle := by
    intro v x y vx vy xy
    obtain ⟨d,ht,hl,hi,h⟩ := triangle v x y vx vy xy
    let a : P.core.Dart := ⟨d,(P.core.mem_intact _).mp hi d rfl⟩
    have he : (P.core.map.facePerm a).val = M.facePerm d :=
      P.core.facePerm_val_of_retained a ((P.core.mem_intact _).mp hi _ (M.face_facePerm _))
    have name (a' : P.core.Dart) (j : Fin P.order) (h : M.head a'.val = P.number (.inr j)) :
        P.coreIndex (P.core.map.head a') = j :=
      Sum.inr.inj (P.number.injective ((P.coreIndex_head a').trans h))
    refine ⟨a,Sum.inr.inj (P.number.injective ((P.coreIndex_tail a).trans ht)),
      (P.core_perimeter_of_intact a hi).trans hl, ?_⟩
    rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact Or.inl ⟨name a x hx,name _ y ((congrArg M.head he).trans hy)⟩
    · exact Or.inr ⟨name a y hy,name _ x ((congrArg M.head he).trans hx)⟩
  quadrilateral := by
    intro a b c d ab ac ad bc bd cd hab hbc hcd hda hc hd
    obtain ⟨e,ht,hl,hi⟩ := quadrilateral a b c d ab ac ad bc bd cd hab hbc hcd hda hc hd
    let x : P.core.Dart := ⟨e,(P.core.mem_intact _).mp hi e rfl⟩
    exact ⟨x,Sum.inr.inj (P.number.injective ((P.coreIndex_tail x).trans ht)),
      (P.core_perimeter_of_intact x hi).trans hl⟩

end FiveMinus.PlaneMap.RotationSystem.Disc
