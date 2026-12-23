module

public import FiveMinus.CertificateExpansion
public import FiveMinus.CertificateData
public import FiveMinus.DiscFrame
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! A rotation system for the certificate's double wheel and its fourteen-terminal rim. -/

namespace FiveMinus.Certificate
open Finset Equiv Equiv.Perm FiveMinus.PlaneMap

namespace FlatPatchMap

set_option maxHeartbeats 0
set_option maxRecDepth 32768

-- The darts are numbered face by face, starting with the outer rim.
private def reverseDart : Fin 110 → Fin 110 :=
  ![14, 17, 23, 26, 32, 38, 41, 47, 50, 56, 59, 65, 71, 74, 0, 79, 18, 1, 16, 20,
    19, 80, 24, 2, 22, 27, 3, 25, 29, 28, 83, 33, 4, 31, 35, 34, 86, 39, 5, 37,
    42, 6, 40, 44, 43, 89, 48, 7, 46, 51, 8, 49, 53, 52, 92, 57, 9, 55, 60, 10,
    58, 62, 61, 95, 66, 11, 64, 68, 67, 98, 72, 12, 70, 75, 13, 73, 77, 76, 101, 15,
    21, 103, 84, 30, 82, 104, 36, 106, 90, 45, 88, 93, 54, 91, 96, 63, 94, 107, 69, 109,
    102, 78, 100, 81, 85, 108, 87, 97, 105, 99]

private def rotateDart : Fin 110 → Fin 110 :=
  ![15, 18, 24, 27, 33, 39, 42, 48, 51, 57, 60, 66, 72, 75, 1, 77, 19, 2, 14, 21,
    17, 81, 25, 3, 20, 28, 4, 23, 30, 26, 84, 34, 5, 29, 36, 32, 87, 40, 6, 35,
    43, 7, 38, 45, 41, 90, 49, 8, 44, 52, 9, 47, 54, 50, 93, 58, 10, 53, 61, 11,
    56, 63, 59, 96, 67, 12, 62, 69, 65, 99, 73, 13, 68, 76, 0, 71, 78, 74, 102, 16,
    22, 101, 85, 31, 80, 105, 37, 104, 91, 46, 86, 94, 55, 89, 97, 64, 92, 108, 70, 107,
    103, 79, 98, 82, 83, 109, 88, 95, 106, 100]

private def unrotateDart : Fin 110 → Fin 110 :=
  ![74, 14, 17, 23, 26, 32, 38, 41, 47, 50, 56, 59, 65, 71, 18, 0, 79, 20, 1, 16,
    24, 19, 80, 27, 2, 22, 29, 3, 25, 33, 28, 83, 35, 4, 31, 39, 34, 86, 42, 5,
    37, 44, 6, 40, 48, 43, 89, 51, 7, 46, 53, 8, 49, 57, 52, 92, 60, 9, 55, 62,
    10, 58, 66, 61, 95, 68, 11, 64, 72, 67, 98, 75, 12, 70, 77, 13, 73, 15, 76, 101,
    84, 21, 103, 104, 30, 82, 90, 36, 106, 93, 45, 88, 96, 54, 91, 107, 63, 94, 102, 69,
    109, 81, 78, 100, 87, 85, 108, 99, 97, 105]

private def vertexLabel : Fin 110 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 0, 14, 2, 1, 14,
    2, 14, 15, 3, 2, 15, 4, 3, 15, 4, 15, 16, 5, 4, 16, 5, 16, 17, 6, 5,
    17, 7, 6, 17, 7, 17, 18, 8, 7, 18, 9, 8, 18, 9, 18, 19, 10, 9, 19, 11,
    10, 19, 11, 19, 20, 12, 11, 20, 12, 20, 21, 13, 12, 21, 0, 13, 21, 0, 21, 14,
    15, 14, 23, 16, 15, 23, 17, 16, 22, 18, 17, 22, 19, 18, 22, 20, 19, 22, 21, 20,
    23, 14, 21, 23, 16, 23, 22, 20, 22, 23]

private def vertexRep : Fin 24 → Fin 110 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 22, 31, 37, 46, 55,
    64, 70, 88, 82]

private def vertexSteps : Fin 110 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 1, 1,
    2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 3, 0, 3, 1, 1, 2, 2, 0, 2, 1,
    1, 3, 1, 2, 2, 3, 0, 2, 1, 1, 3, 1, 2, 2, 3, 0, 2, 1, 1, 3,
    1, 2, 2, 3, 0, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 3, 5,
    5, 3, 0, 5, 4, 1, 5, 3, 0, 5, 4, 1, 5, 4, 2, 5, 4, 3, 5, 3,
    4, 4, 4, 5, 4, 2, 5, 4, 4, 3]

private def faceLabel : Fin 110 → Fin 33 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2,
    3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9,
    9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16,
    16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22,
    23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29,
    29, 30, 30, 30, 31, 31, 31, 32, 32, 32]

private def faceRep : Fin 33 → Fin 110 :=
  ![0, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47, 50, 53, 56, 59, 62, 65, 68,
    71, 74, 77, 80, 83, 86, 89, 92, 95, 98, 101, 104, 107]

private def faceSteps : Fin 110 → ℕ :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 0, 1, 2,
    0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1,
    2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
    1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2,
    0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1,
    2, 0, 1, 2, 0, 1, 2, 0, 1, 2]

private def parentDart : Fin 110 → Fin 110 :=
  ![0, 14, 17, 23, 26, 32, 38, 41, 50, 56, 59, 65, 71, 74, 0, 0, 18, 1, 14, 16,
    17, 19, 24, 2, 2, 27, 3, 23, 25, 26, 84, 33, 4, 4, 35, 32, 87, 39, 5, 5,
    42, 6, 38, 40, 41, 90, 89, 8, 7, 52, 9, 8, 53, 57, 92, 58, 10, 9, 61, 11,
    10, 62, 66, 95, 67, 12, 11, 68, 72, 98, 73, 13, 12, 76, 0, 13, 77, 15, 101, 15,
    21, 101, 103, 30, 80, 82, 36, 104, 106, 93, 88, 94, 96, 91, 97, 64, 63, 107, 102, 109,
    102, 79, 78, 81, 85, 109, 108, 99, 105, 100]

private def depthDart : Fin 110 → ℕ :=
  ![0, 2, 4, 6, 8, 10, 12, 14, 12, 10, 8, 6, 4, 2, 1, 1, 3, 3, 2, 4,
    4, 5, 6, 5, 5, 7, 7, 6, 8, 8, 8, 10, 9, 9, 11, 10, 10, 12, 11, 11,
    13, 13, 12, 14, 14, 13, 15, 13, 15, 14, 11, 13, 13, 12, 13, 11, 9, 11, 10, 7,
    9, 9, 8, 10, 8, 5, 7, 7, 6, 7, 5, 3, 5, 4, 1, 3, 3, 2, 4, 2,
    6, 4, 6, 9, 7, 7, 11, 9, 11, 14, 12, 12, 12, 13, 11, 9, 11, 10, 6, 8,
    6, 3, 5, 5, 8, 8, 10, 9, 9, 7]


private def rotation : Perm (Fin 110) :=
  ⟨rotateDart, unrotateDart, by decide +kernel, by decide +kernel⟩

private def reversal : Perm (Fin 110) :=
  ⟨reverseDart, reverseDart, by decide +kernel, by decide +kernel⟩

@[no_expose] def map : RotationSystem (Fin 110) where
  rot := rotation
  rev := reversal
  rev_invol := by
    change ∀ d : Fin 110, reversal (reversal d) = d
    decide +kernel
  rev_ne := by decide +kernel

private noncomputable def cycleLabels {n : ℕ} (σ : Perm (Fin 110))
    (label : Fin 110 → Fin n) (rep : Fin n → Fin 110) (steps : Fin 110 → ℕ)
    (hinv : ∀ d, label (σ d) = label d) (hrep : ∀ i, label (rep i) = i)
    (hstep : ∀ d, (σ ^ steps d) (rep (label d)) = d) :
    Quotient (SameCycle.setoid σ) ≃ Fin n := by
  let f : Quotient (SameCycle.setoid σ) → Fin n :=
    Quotient.lift label (fun _ _ (e : σ.SameCycle _ _) => e.apply_eq_of_apply_eq hinv)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨a, rfl⟩ := Quotient.mk''_surjective a
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective b
    change label a = label b at h
    have hs (d : Fin 110) : σ.SameCycle (rep (label d)) d :=
      ⟨(steps d : ℤ), by rw [zpow_natCast]; exact hstep d⟩
    have hb := hs b
    rw [← h] at hb
    exact Quotient.sound' ((hs a).symm.trans hb)
  · exact fun i => ⟨Quotient.mk'' (rep i), hrep i⟩

private noncomputable def vertices : map.Vertex ≃ Fin 24 :=
  cycleLabels map.rot vertexLabel vertexRep vertexSteps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private noncomputable def faces : map.Face ≃ Fin 33 :=
  cycleLabels map.facePerm faceLabel faceRep faceSteps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem parent_data : ∀ d : Fin 110, d ≠ 0 → depthDart (parentDart d) < depthDart d ∧
    (parentDart d = map.rev d ∨ parentDart d = map.rot d ∨ map.rot (parentDart d) = d) := by
  decide +kernel

private theorem component_root (d : Fin 110) : map.component d = map.component 0 := by
  suffices h : ∀ n, ∀ d : Fin 110, depthDart d = n → map.component d = map.component 0 from h _ d rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    by_cases h : d = 0
    · rw [h]
    have ⟨hs, hp⟩ := parent_data d h
    have he : map.component (parentDart d) = map.component 0 := ih _ (hs.trans_eq hd) _ rfl
    have hc : map.component (parentDart d) = map.component d := by
      rcases hp with hp | hp | hp
      · rw [hp, map.component_eq_rev]
      · rw [hp, map.component_eq_rot]
      · exact (map.component_eq_rot (parentDart d)).symm.trans (congrArg map.component hp)
    exact hc.symm.trans he

theorem sphere : map.Sphere := by
  refine ⟨fun d e => (component_root d).trans (component_root e).symm, ?_⟩
  have he := map.card_darts
  rw [Fintype.card_fin] at he
  have he' : map.edgeCount = 55 := by omega
  unfold RotationSystem.Euler
  rw [he', map.vertexCount_eq, map.faceCount_eq, Fintype.card_congr vertices,
    Fintype.card_congr faces, Fintype.card_fin, Fintype.card_fin]
  decide

private def rimDart : Fin 14 ↪ Fin 110 := Fin.castLEEmb (by decide)

@[no_expose] def boundary : map.BoundaryOrder 14 where
  r := rimDart
  next := by decide +kernel

private noncomputable def patchVertex : (Fin 14 ⊕ Fin 10) ↪ map.Vertex :=
  finSumFinEquiv.toEmbedding.trans vertices.symm.toEmbedding

private theorem patchVertex_of_label (x : Fin 14 ⊕ Fin 10) (d : Fin 110)
    (h : vertexLabel d = finSumFinEquiv x) : map.tail d = patchVertex x :=
  vertices.injective (h.trans (vertices.apply_symm_apply (finSumFinEquiv x)).symm)

private theorem rim_label : ∀ i : Fin 14, vertexLabel (rimDart i) = finSumFinEquiv
    (.inl i : Fin 14 ⊕ Fin 10) := by
  decide +kernel

private theorem core_edge_dart : ∀ i j : Fin 10, (i, j) ∈ patchEdges →
    ∃ d : Fin 110, vertexLabel d = finSumFinEquiv (.inr i : Fin 14 ⊕ Fin 10) ∧
      vertexLabel (map.rev d) = finSumFinEquiv (.inr j : Fin 14 ⊕ Fin 10) := by
  decide +kernel

private theorem contact_edge_dart : ∀ (i : Fin 10) (j : Fin 14), j ∈ decodeSpokes patchContacts[i.val]! →
    ∃ d : Fin 110, vertexLabel d = finSumFinEquiv (.inr i : Fin 14 ⊕ Fin 10) ∧
      vertexLabel (map.rev d) = finSumFinEquiv (.inl j : Fin 14 ⊕ Fin 10) := by
  decide +kernel

end FlatPatchMap

noncomputable section
open scoped Classical

/-- The certificate's ordinary filling before gluing to the retained exterior. -/
def patchInsertion : Insert 14 (Fin 10) where
  eqs := ∅
  neqs := (patchEdges.map fun (i, j) => s(Sum.inr i, Sum.inr j)).toFinset ∪
    (univ : Finset (Fin 10)).biUnion
      (fun i => ((decodeSpokes patchContacts[i.val]!).toFinset).image
        (fun j => s(Sum.inr i, Sum.inl j)))

open FlatPatchMap in
theorem patchInsertion_noncrossing : patchInsertion.fill.NoCrossing := by
  apply boundary.noncrossing sphere patchVertex
  · exact fun i => (patchVertex_of_label (.inl i) (rimDart i) (rim_label i)).symm
  · intro a b hab _
    simp only [Insert.fill, patchInsertion, empty_union, mem_union, List.mem_toFinset, List.mem_map,
      Prod.exists, mem_biUnion, mem_univ, true_and, mem_image] at hab
    have hex : ∃ x y : (Fin 14 ⊕ Fin 10), s(x,y) = s(a,b) ∧
        ∃ d, vertexLabel d = finSumFinEquiv x ∧ vertexLabel (map.rev d) = finSumFinEquiv y := by
      rcases hab with ⟨i, j, hij, hxy⟩ | ⟨i, j, hij, hxy⟩
      · exact ⟨.inr i, .inr j, hxy, core_edge_dart i j hij⟩
      · exact ⟨.inr i, .inl j, hxy, contact_edge_dart i j hij⟩
    obtain ⟨x, y, he, d, hx, hy⟩ := hex
    have htail := patchVertex_of_label x d hx
    have hhead := patchVertex_of_label y (map.rev d) hy
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨d, htail, hhead⟩
    · refine ⟨map.rev d, hhead, ?_⟩
      change map.tail (map.rev (map.rev d)) = _
      rw [map.rev_invol d]
      exact htail

theorem patchInsertion_fits : patchInsertion.fill.Fits 100 where
  vertices := by simp
  edges := by
    refine (card_le_univ _).trans ?_
    rw [Sym2.card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    decide

end
end FiveMinus.Certificate
