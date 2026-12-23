module

public import FiveMinus.FlatSite

@[expose] public section

/-! Removing the ten vertices of the flat patch frees at least fourteen edges. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure

open Certificate Finset SimpleGraph

private def internalPairs : Finset (Sym2 (Fin 10)) :=
  (patchEdges.map fun (i, j) => s(i, j)).toFinset

private theorem internalPairs_card : internalPairs.card = 19 := by decide

open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {S : FlatSite P}

/-- The edges on the retained names leave room for a fourteen-edge replacement of the patch. -/
theorem room (X : S.Exposure) {k m a : ℕ} (B : Chart P k m) (e : Fin a ↪ Fin m)
    (off : ∀ i, B.num (.inr (e i)) ∉ Set.range S.core) :
    (B.graph.comap (Sum.map (id : Fin k → Fin k) e)).edgeFinset.card + 14 ≤
      B.graph.edgeFinset.card := by
  let embed := (Function.Embedding.refl (Fin k)).sumMap e
  let label := S.core.trans B.num.symm.toEmbedding
  let kept := (B.graph.comap embed).edgeFinset.map embed.sym2Map
  let inside := internalPairs.map label.sym2Map
  have label_eq (i : Fin 10) : B.num (label i) = S.core i := B.num.apply_symm_apply _
  have away (x : Fin k ⊕ Fin a) : B.num (embed x) ∉ Set.range S.core := by
    cases x with
    | inl i =>
      rintro ⟨j, hj⟩
      apply S.off j
      rw [hj]
      change B.num (.inl i) ∈ P.rim
      rw [B.rim i]
      exact mem_image.mpr ⟨⟨B.front.dart i, B.facial i⟩, mem_univ _, rfl⟩
    | inr i => exact off i
  have hkept : kept ⊆ B.graph.edgeFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    induction x using Sym2.ind with
    | mk s t =>
      change s(embed s, embed t) ∈ B.graph.edgeFinset
      have adj : (B.graph.comap embed).Adj s t := mem_edgeFinset.mp hx
      exact mem_edgeFinset.mpr adj
  have hinside : inside ⊆ B.graph.edgeFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    change s(label i, label j) ∈ B.graph.edgeFinset
    apply mem_edgeFinset.mpr
    change M.underlyingGraph.Adj (B.num (label i)) (B.num (label j))
    rw [label_eq, label_eq]
    exact (X.internal i j).mpr (Or.inl hij)
  have disjoint : Disjoint kept inside := by
    apply Finset.disjoint_left.mpr
    intro z hz hzi
    obtain ⟨x, _, hx⟩ := mem_map.mp hz
    obtain ⟨y, hy, hyz⟩ := mem_map.mp hzi
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    induction x using Sym2.ind with
    | mk s t =>
      have he : s(embed s, embed t) = s(label i, label j) := hx.trans hyz.symm
      rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
      · exact away s ⟨i, (label_eq i).symm.trans (congrArg B.num h).symm⟩
      · exact away s ⟨j, (label_eq j).symm.trans (congrArg B.num h).symm⟩
  have count := card_le_card (union_subset hkept hinside)
  rw [card_union_of_disjoint disjoint] at count
  change ((B.graph.comap embed).edgeFinset.map embed.sym2Map).card +
    (internalPairs.map label.sym2Map).card ≤ B.graph.edgeFinset.card at count
  rw [card_map, card_map, internalPairs_card] at count
  exact (Nat.add_le_add_left (by decide : 14 ≤ 19) _).trans count

end FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
