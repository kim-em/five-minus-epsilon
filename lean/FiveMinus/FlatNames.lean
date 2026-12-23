module

public import FiveMinus.FlatSite

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite
open SimpleGraph Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
  (S : FlatSite P) (B : Chart P k m)

theorem has_interior (i : Fin 10) : ∃ j, B.num (.inr j) = S.core i := by
  obtain ⟨j|j,e⟩ := B.num.surjective (S.core i)
  · exact (S.off i (mem_image.mpr ⟨⟨B.front.dart j,B.facial j⟩,mem_univ _,
      (B.rim j).symm.trans e⟩)).elim
  · exact ⟨j,e⟩

def gone : Fin 10 ↪ Fin m where
  toFun i := (S.has_interior B i).choose
  inj' := by
    intro i j eq
    exact S.core.injective (((S.has_interior B i).choose_spec).symm.trans
      ((congrArg (fun x => B.num (.inr x)) eq).trans (S.has_interior B j).choose_spec))

def count := Fintype.card ↥((Set.range (S.gone B))ᶜ)

def number : Fin (S.count B) ⊕ Fin 10 ≃ Fin m :=
  (Equiv.sumComm _ _).trans (((Equiv.ofInjective _ (S.gone B).injective).sumCongr
    (Fintype.equivFin ↥((Set.range (S.gone B))ᶜ)).symm).trans
      (Equiv.Set.sumCompl (Set.range (S.gone B))))

theorem number_core (i : Fin 10) : B.num (.inr (S.number B (.inr i))) = S.core i :=
  (S.has_interior B i).choose_spec

def keep : Fin (S.count B) ↪ Fin m where
  toFun i := S.number B (.inl i)
  inj' := (S.number B).injective.comp Sum.inl_injective

abbrev toOld := Sum.map (id : Fin k → Fin k) (S.keep B)
def decode : Fin k ⊕ Fin (S.count B) ↪ M.Vertex :=
  ⟨B.num ∘ S.toOld B,B.num.injective.comp
    (Sum.map_injective.mpr ⟨Function.injective_id,(S.keep B).injective⟩)⟩

theorem avoids (x) : S.decode B x ∉ Set.range S.core := by
  rintro ⟨i,e⟩
  rw [← S.number_core B i] at e
  have h : Sum.inr (S.number B (.inr i)) = S.toOld B x := B.num.injective e
  cases x with
  | inl => cases h
  | inr => cases (S.number B).injective (Sum.inr.inj h)

theorem covers {x} (hx : x ∉ Set.range S.core) : ∃ y, S.decode B y = x := by
  obtain ⟨a|a,rfl⟩ := B.num.surjective x
  · exact ⟨.inl a,rfl⟩
  · obtain ⟨b|b,rfl⟩ := (S.number B).surjective a
    · exact ⟨.inr b,rfl⟩
    · exact (hx ⟨b,(S.number_core B b).symm⟩).elim

def keptGraph := B.graph.comap (S.toOld B)

def piece : Piece B.graph.edgeFinset where
  order := S.count B
  inclusion := S.keep B
  edges := (S.keptGraph B).edgeFinset
  sub := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := (mem_pairs _ _ _).mp he
    induction a using Sym2.ind with
    | mk x y => exact mem_edgeFinset.mpr (show B.graph.Adj (S.toOld B x) (S.toOld B y)
        from mem_edgeFinset.mp ha)

end FiveMinus.PlaneMap.RotationSystem.FlatSite
