module

public import FiveMinus.MillerCrossing
public import FiveMinus.PlaneMapNested
public import FiveMinus.Separator

@[expose] public section

/-! A separator step for the discs in one triangulated rotation system. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap Equiv
open scoped BigOperators Classical
noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D}

private def liftNumbered (hs : M.Sphere) (d : NumberedDisc M) (e : NumberedDisc (d.2.1.leftSide d.2.2)) :
    NumberedDisc M :=
  ⟨e.1, d.2.1.liftLeftCycle hs d.2.2 e.2.1, e.2.2⟩

private theorem liftNumbered_injective (hs : M.Sphere) (d : NumberedDisc M) :
    Function.Injective (liftNumbered hs d) := by
  rintro ⟨k, B, i⟩ ⟨k', B', i'⟩ he
  have e : k = k' := congrArg Sigma.fst he
  subst k'
  have hpair := eq_of_heq (Sigma.mk.inj he).2
  have hi : i = i' := congrArg Prod.snd hpair
  subst i'
  have hC := congrArg Prod.fst hpair
  have hn : B.next = B'.next := congrArg (fun c : M.Cycle (Fin k) => c.next) hC
  have hf : B.forward = B'.forward := by
    apply Function.Embedding.ext
    intro j
    apply (d.2.1.sideDartEmbedding hs (d.2.1.cut.component (d.2.1.leftRim d.2.2))).injective
    exact congrArg (fun c : M.Cycle (Fin k) => c.forward j) hC
  have hB : B = B' := by
    cases B
    cases B'
    cases hn
    cases hf
    rfl
  exact congrArg (fun c => (⟨k, c, i⟩ : NumberedDisc (d.2.1.leftSide d.2.2))) hB

private theorem liftNumbered_area (hs : M.Sphere) (d : NumberedDisc M)
    (e : NumberedDisc (d.2.1.leftSide d.2.2))
    (he : e.2.1.faceComponent (d.2.1.leftOutside d.2.2) = e.2.1.cut.component (e.2.1.rightRim e.2.2)) :
    numberedArea hs (liftNumbered hs d e) =
      numberedArea (d.2.1.leftDisc hs d.2.2).sphere e :=
  d.2.1.liftSideCycle_area hs d.2.2 e.2.1 e.2.2 (fun h =>
    e.2.1.cut_separates (d.2.1.leftDisc hs d.2.2).sphere e.2.2 e.2.2 (h.symm.trans he))

private theorem liftNumbered_rim (hs : M.Sphere) (d : NumberedDisc M)
    (e : NumberedDisc (d.2.1.leftSide d.2.2)) :
    numberedRim hs (liftNumbered hs d e) =
      numberedRim (d.2.1.leftDisc hs d.2.2).sphere e :=
  d.2.1.liftSideCycle_rimLength hs d.2.2 e.2.1 e.2.2

/-- Separator descent's numerical step for left discs in a fixed simple
triangulated sphere. -/
theorem rotationSystem_separatorStep (hs : M.Sphere) (hm : SimplePrimal M)
    (htri : ∀ f, M.perimeter f = 3) (d : NumberedDisc M)
    (hd : 1 < numberedArea hs d) : SeparatorStep (numberedArea hs) (numberedRim hs) d := by
  let P := d.2.1.leftDisc hs d.2.2
  have hS := d.2.1.side_simpleEdges hs ⟨hm.no_loop, hm.unique_dart⟩ (d.2.1.cut.component (d.2.1.leftRim d.2.2))
  have hp := d.2.1.leftDisc_triangulated hs d.2.2 htri
  obtain ⟨s, hs', he⟩ := disc_separator P ⟨hS.noLoop, hS.unique⟩ hp hd
  refine ⟨s, hs', ?_⟩
  rcases he with ⟨e, ho, he₁, he₂, he₃⟩ | ⟨children, ho, hb, ha, hk⟩
  · refine .inl ⟨liftNumbered hs d e, ?_, ?_, ?_⟩
    · rwa [liftNumbered_area hs d e ho]
    · rwa [liftNumbered_area hs d e ho]
    · rwa [liftNumbered_rim]
  · refine .inr ⟨children.image (liftNumbered hs d), ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      rw [liftNumbered_area hs d f (ho f hf)]
      exact hb f hf
    · rw [Finset.sum_image (fun _ _ _ _ h => liftNumbered_injective hs d h)]
      rw [Finset.sum_congr rfl (fun f hf => liftNumbered_area hs d f (ho f hf))]
      exact ha
    · rw [Finset.sum_image (fun _ _ _ _ h => liftNumbered_injective hs d h)]
      simp only [liftNumbered_rim]
      exact hk

end

end FiveMinus.Miller
