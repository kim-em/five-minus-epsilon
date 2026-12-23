module

public import FiveMinus.ChartExterior

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Chart
open SimpleGraph Equiv
open scoped Classical
universe u

private theorem cancel {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    (f : A ⊕ B ≃ A ⊕ X) (h : ∀ a, f (.inl a) = .inl a) :
    ∃ e : B ≃ X, ∀ b, f (.inr b) = .inr (e b) := by
  have ex (b : B) : ∃ x, f (.inr b) = .inr x := by
    cases eq : f (.inr b) with
    | inl a => cases f.injective (eq.trans (h a).symm)
    | inr x => exact ⟨x,rfl⟩
  choose g hg using ex
  have inj : Function.Injective g := by
    intro x y eq
    exact Sum.inr.inj (f.injective ((hg x).trans ((congrArg Sum.inr eq).trans (hg y).symm)))
  have card := Fintype.card_congr f
  rw [Fintype.card_sum,Fintype.card_sum] at card
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,Nat.add_left_cancel card⟩),hg⟩

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
    (B : Chart P k m) {I : Type} [Fintype I] (C : M.Cycle I) (i : I)
    (hout : C.faceComponent P.outside = C.RSide i)

def allNames : (Fin k ⊕ Fin (B.outer C i hout).rest) ⊕ Fin (C.leftDisc P.sphere i).order ≃
    Fin k ⊕ Fin m :=
  (((B.outer C i hout).extend.sumCongr (Equiv.refl _)).trans
    (C.combine P.sphere i)).trans B.num.symm

theorem splitNames : ∃ e : Fin (B.outer C i hout).rest ⊕ Fin (C.leftDisc P.sphere i).order ≃ Fin m,
    gluedLabels (k := k) e = B.allNames C i hout := by
  let f := (Equiv.sumAssoc _ _ _).symm.trans (B.allNames C i hout)
  have h (a : Fin k) : f (.inl a) = .inl a := by
    change B.num.symm (B.front.boundaryVertex a) = _
    rw [← B.rim,B.num.symm_apply_apply]
  obtain ⟨e,he⟩ := cancel f h
  refine ⟨e,?_⟩
  apply Equiv.ext
  rintro ((a|a)|a)
  · exact (h a).symm
  · exact (he (.inl a)).symm
  · exact (he (.inr a)).symm

theorem insideNames (x : Fin (C.Len P.sphere i) ⊕ Fin (C.leftDisc P.sphere i).order) :
    (B.allNames C i hout) ((B.exterior C i hout).joinMap x) =
      B.num.symm (C.combine P.sphere i ((C.outside P.sphere i).joinMap x)) := by
  cases x with
  | inl t =>
    let F := B.outer C i hout
    change B.num.symm (C.combine P.sphere i (.inl (F.extend (F.extend.symm _)))) = _
    rw [F.extend.apply_symm_apply]
    rfl
  | inr => rfl
end FiveMinus.PlaneMap.RotationSystem.Chart
