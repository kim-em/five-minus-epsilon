module

public import FiveMinus.ChargesFlat
public import FiveMinus.CertificateExpansion
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! Number the unmarked double wheel in the order used by the flat certificate. -/

noncomputable section
namespace FiveMinus.Discharge
open Finset
open scoped Classical

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F] {C : DiscCounts V O F}

def SixLink.reverse {v : V} (L : SixLink C v) : SixLink C v where
  link := (Equiv.neg (Fin 6)).trans L.link
  induced := by
    intro i j
    change (L.link (-j)).val ∈ C.neighbors (L.link (-i)).val ↔ _
    rw [L.induced]
    fin_cases i <;> fin_cases j <;> decide

namespace DoubleWheel

variable (W : DoubleWheel C) (G : InteriorGraph C)

omit [Fintype O] [Fintype F] in
private theorem right_tip {i : Fin 6} (hi : i = 1 ∨ i = 5) :
    (W.right.link i).val = (W.left.link 1).val ∨ (W.right.link i).val = (W.left.link 5).val := by
  have h := (W.right.induced 0 i).mpr (by simpa using hi)
  rw [W.rightCenter] at h
  have he := mem_inter.mpr ⟨h, (W.right.link i).property⟩
  rwa [W.unique_tips, mem_insert, mem_singleton] at he

/-- Orient the right link so its first common tip follows the last tip in the left link. -/
def aligned (W : DoubleWheel C) : SixLink C W.b :=
  if (W.right.link 1).val = (W.left.link 5).val then W.right else W.right.reverse

omit [Fintype O] [Fintype F] in
private theorem aligned_zero : (W.aligned.link 0).val = W.a := by
  unfold aligned
  split <;> exact W.rightCenter

private theorem aligned_one : (W.aligned.link 1).val = (W.left.link 5).val := by
  unfold aligned
  split
  next h => exact h
  next h =>
    have hl := (W.right_tip (.inl rfl)).resolve_right h
    have hh : (W.right.link 5).val ≠ (W.left.link 1).val := fun he =>
      (by decide : (5 : Fin 6) ≠ 1) (W.right.pair_eq_of_val_eq (he.trans hl.symm))
    exact (W.right_tip (.inr rfl)).resolve_left hh

private theorem aligned_five : (W.aligned.link 5).val = (W.left.link 1).val := by
  unfold aligned
  split
  next h =>
    have hh : (W.right.link 5).val ≠ (W.left.link 5).val := fun he =>
      (by decide : (5 : Fin 6) ≠ 1) (W.right.pair_eq_of_val_eq (he.trans h.symm))
    exact (W.right_tip (.inr rfl)).resolve_right hh
  next h => exact (W.right_tip (.inl rfl)).resolve_right h

/-- The eight cycle labels are followed by the two centres. -/
def certificateName : Fin 10 → V :=
  ![(W.aligned.link 3).val, (W.aligned.link 4).val, (W.left.link 1).val,
    (W.left.link 2).val, (W.left.link 3).val, (W.left.link 4).val, (W.left.link 5).val,
    (W.aligned.link 2).val, W.a, W.b]

omit [Fintype O] [Fintype F] in
theorem name_mem (i : Fin 10) : W.certificateName i ∈ W.vertices := by
  rw [vertices, mem_union]
  fin_cases i
  · exact .inr (mem_insert_of_mem (W.aligned.link 3).property)
  · exact .inr (mem_insert_of_mem (W.aligned.link 4).property)
  · exact .inl (mem_insert_of_mem (W.left.link 1).property)
  · exact .inl (mem_insert_of_mem (W.left.link 2).property)
  · exact .inl (mem_insert_of_mem (W.left.link 3).property)
  · exact .inl (mem_insert_of_mem (W.left.link 4).property)
  · exact .inl (mem_insert_of_mem (W.left.link 5).property)
  · exact .inr (mem_insert_of_mem (W.aligned.link 2).property)
  · exact .inl (mem_insert_self _ _)
  · exact .inr (mem_insert_self _ _)

theorem certificateName_surjective (v : V) (hv : v ∈ W.vertices) :
    ∃ i : Fin 10, W.certificateName i = v := by
  rw [vertices, mem_union] at hv
  rcases hv with ha | hb
  · rcases mem_insert.mp ha with rfl | ha
    · exact ⟨8, rfl⟩
    · obtain ⟨i, hi⟩ := W.left.link.surjective ⟨v, ha⟩
      have hi' := congrArg Subtype.val hi
      fin_cases i
      · exact ⟨9, W.leftCenter.symm.trans hi'⟩
      · exact ⟨2, hi'⟩
      · exact ⟨3, hi'⟩
      · exact ⟨4, hi'⟩
      · exact ⟨5, hi'⟩
      · exact ⟨6, hi'⟩
  · rcases mem_insert.mp hb with rfl | hb
    · exact ⟨9, rfl⟩
    · obtain ⟨i, hi⟩ := W.aligned.link.surjective ⟨v, hb⟩
      have hi' := congrArg Subtype.val hi
      fin_cases i
      · exact ⟨8, W.aligned_zero.symm.trans hi'⟩
      · exact ⟨6, W.aligned_one.symm.trans hi'⟩
      · exact ⟨7, hi'⟩
      · exact ⟨0, hi'⟩
      · exact ⟨1, hi'⟩
      · exact ⟨2, W.aligned_five.symm.trans hi'⟩

/-- Each wheel vertex has one and only one certificate name. -/
def certificateNumber : Fin 10 ≃ W.vertices := by
  let f : Fin 10 → W.vertices := fun i => ⟨W.certificateName i, W.name_mem i⟩
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨i, hi⟩ := W.certificateName_surjective v.val v.property
    exact ⟨i, Subtype.ext hi⟩
  exact Equiv.ofBijective f ⟨(Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs, by rw [Fintype.card_fin, Fintype.card_coe, W.card G]⟩ |>.1, hs⟩

private def leftNames : Fin 6 → Fin 10 := ![9, 2, 3, 4, 5, 6]
private def rightNames : Fin 6 → Fin 10 := ![8, 6, 7, 0, 1, 2]

private theorem left_val (i : Fin 6) : W.certificateName (leftNames i) = (W.left.link i).val := by
  fin_cases i
  · exact W.leftCenter.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem right_val (i : Fin 6) : W.certificateName (rightNames i) = (W.aligned.link i).val := by
  fin_cases i
  · exact W.aligned_zero.symm
  · exact W.aligned_one.symm
  · rfl
  · rfl
  · rfl
  · exact W.aligned_five.symm

include G in
theorem name_injective : Function.Injective W.certificateName :=
  (Subtype.val_injective.comp (W.certificateNumber G).injective)

include G in
private theorem left_near (j : Fin 10) :
    W.certificateName j ∈ C.neighbors W.a ↔ ∃ i, leftNames i = j := by
  constructor
  · intro h
    obtain ⟨i, he⟩ := W.left.link.surjective ⟨W.certificateName j, h⟩
    exact ⟨i, W.name_injective G ((W.left_val i).trans (congrArg Subtype.val he))⟩
  · rintro ⟨i, rfl⟩
    rw [W.left_val]
    exact (W.left.link i).property

include G in
private theorem right_near (j : Fin 10) :
    W.certificateName j ∈ C.neighbors W.b ↔ ∃ i, rightNames i = j := by
  constructor
  · intro h
    obtain ⟨i, he⟩ := W.aligned.link.surjective ⟨W.certificateName j, h⟩
    exact ⟨i, W.name_injective G ((W.right_val i).trans (congrArg Subtype.val he))⟩
  · rintro ⟨i, rfl⟩
    rw [W.right_val]
    exact (W.aligned.link i).property

private def certAdjacent (i j : Fin 10) : Prop :=
  (i,j) ∈ FiveMinus.Certificate.patchEdges ∨ (j,i) ∈ FiveMinus.Certificate.patchEdges

private instance (i j : Fin 10) : Decidable (certAdjacent i j) := inferInstanceAs
  (Decidable ((i,j) ∈ FiveMinus.Certificate.patchEdges ∨ (j,i) ∈ FiveMinus.Certificate.patchEdges))

private theorem certAdjacent_symm (i j : Fin 10) : certAdjacent i j ↔ certAdjacent j i := or_comm

include G in
private theorem exclusive_no_adj {i j : Fin 10}
    (hi : i < 8) (hj : j < 8) (hil : ∃ a, leftNames a = i) (hjr : ∃ b, rightNames b = j)
    (hir : ¬ ∃ a, rightNames a = i) (hjl : ¬ ∃ b, leftNames b = j) :
    W.certificateName j ∉ C.neighbors (W.certificateName i) := by
  apply W.noCross _ ((W.left_near G i).mpr hil) _ ((W.right_near G j).mpr hjr)
  · intro he
    have hh : i = 9 := W.name_injective G he
    omega
  · intro he
    have hh : j = 8 := W.name_injective G he
    omega
  · exact fun h => hir ((W.right_near G i).mp h)
  · exact fun h => hjl ((W.left_near G j).mp h)

private theorem eight_left : ∀ j, certAdjacent 8 j ↔ ∃ i, leftNames i = j := by decide +kernel
private theorem nine_right : ∀ j, certAdjacent 9 j ↔ ∃ i, rightNames i = j := by decide +kernel

private theorem left_edge : ∀ i j, certAdjacent (leftNames i) (leftNames j) ↔ j = i + 1 ∨ j = i + 5 := by
  decide +kernel

private theorem right_edge : ∀ i j, certAdjacent (rightNames i) (rightNames j) ↔ j = i + 1 ∨ j = i + 5 := by
  decide +kernel

private theorem exclusive_cert_no_adj : ∀ i j : Fin 10, i < 8 → j < 8 →
    (∃ a, leftNames a = i) → (∃ b, rightNames b = j) →
    (¬ ∃ a, rightNames a = i) → (¬ ∃ b, leftNames b = j) → ¬ certAdjacent i j := by
  decide +kernel

private theorem certPair_cases : ∀ i j : Fin 10, i < 8 → j < 8 →
    (∃ a b, leftNames a = i ∧ leftNames b = j) ∨
    (∃ a b, rightNames a = i ∧ rightNames b = j) ∨
    ((∃ a, leftNames a = i) ∧ (∃ b, rightNames b = j) ∧
      (¬ ∃ a, rightNames a = i) ∧ (¬ ∃ b, leftNames b = j)) ∨
    ((∃ a, leftNames a = j) ∧ (∃ b, rightNames b = i) ∧
      (¬ ∃ a, rightNames a = j) ∧ (¬ ∃ b, leftNames b = i)) := by
  decide +kernel

include G in
/-- The numbering identifies the induced ten-vertex graph with the patch's nineteen edges. -/
theorem certificate_edges (i j : Fin 10) :
    W.certificateName j ∈ C.neighbors (W.certificateName i) ↔
      (i,j) ∈ FiveMinus.Certificate.patchEdges ∨ (j,i) ∈ FiveMinus.Certificate.patchEdges := by
  change W.certificateName j ∈ C.neighbors (W.certificateName i) ↔ certAdjacent i j
  have center8 (j : Fin 10) : W.certificateName j ∈ C.neighbors (W.certificateName 8) ↔
      certAdjacent 8 j := (W.left_near G j).trans (eight_left j).symm
  have center9 (j : Fin 10) : W.certificateName j ∈ C.neighbors (W.certificateName 9) ↔
      certAdjacent 9 j := (W.right_near G j).trans (nine_right j).symm
  have hsym (x y : V) : x ∈ C.neighbors y ↔ y ∈ C.neighbors x :=
    ⟨G.symmetric y x, G.symmetric x y⟩
  rcases (show i = 8 ∨ i = 9 ∨ i < 8 by omega) with rfl | rfl | hi
  · exact center8 _
  · exact center9 _
  rcases (show j = 8 ∨ j = 9 ∨ j < 8 by omega) with rfl | rfl | hj
  · exact (hsym _ _).trans ((center8 _).trans (certAdjacent_symm _ _))
  · exact (hsym _ _).trans ((center9 _).trans (certAdjacent_symm _ _))
  rcases certPair_cases i j hi hj with ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩ | ⟨hl,hr,hl',hr'⟩ | ⟨hl,hr,hl',hr'⟩
  · rw [W.left_val, W.left_val, W.left.induced, left_edge]
  · rw [W.right_val, W.right_val, W.aligned.induced, right_edge]
  · exact iff_of_false (W.exclusive_no_adj G hi hj hl hr hl' hr')
      (exclusive_cert_no_adj i j hi hj hl hr hl' hr')
  · exact (hsym _ _).trans ((iff_of_false (W.exclusive_no_adj G hj hi hl hr hl' hr')
      (exclusive_cert_no_adj j i hj hi hl hr hl' hr')).trans (certAdjacent_symm _ _))

end DoubleWheel
end FiveMinus.Discharge
