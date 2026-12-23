module

public import FiveMinus.FlatPatchSemantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! The colour count of an equality state factors over its nonempty components. -/

namespace FiveMinus.Certificate
open Finset Polynomial

/-- The labels actually used by at least one vertex. -/
def patchLabelList (code : ℕ) : List (Fin 16) :=
  ((List.finRange 10).map (patchLabel code)).eraseDups

/-- A mask of all rim positions contacted by an internal component. -/
def componentMask (code : ℕ) (c : Fin 16) : ℕ :=
  (List.finRange 10).foldr
    (fun i m => if patchLabel code i = c then patchContacts[i.val]! ||| m else m) 0

def patchComponentMasks (code : ℕ) : List ℕ := (patchLabelList code).map (componentMask code)

def ComponentMasksCorrect (code : ℕ) : Prop :=
  (contactList (contactCode code)).Perm (patchComponentMasks code)

theorem componentMask_spec {code : ℕ} {c : Fin 16} {j : Rim} :
    j ∈ decodeSpokes (componentMask code c) ↔
      ∃ i : Fin 10, patchLabel code i = c ∧ j ∈ decodeSpokes patchContacts[i.val]! := by
  let step (i : Fin 10) (m : ℕ) := if patchLabel code i = c then patchContacts[i.val]! ||| m else m
  have h (xs : List (Fin 10)) :
      j ∈ decodeSpokes (xs.foldr step 0) ↔
        ∃ i ∈ xs, patchLabel code i = c ∧ j ∈ decodeSpokes patchContacts[i.val]! := by
    induction xs with
    | nil => simp [decodeSpokes]
    | cons i xs ih =>
      have hor (a b : ℕ) : j ∈ decodeSpokes (a ||| b) ↔ j ∈ decodeSpokes a ∨ j ∈ decodeSpokes b := by
        simp [decodeSpokes, List.mem_filter, Nat.testBit_or]
      by_cases he : patchLabel code i = c
      · simp only [List.foldr_cons, step, he, ite_true, hor, ih, List.mem_cons]
        constructor
        · rintro (hj | ⟨a, ha, hca, hja⟩)
          · exact ⟨i, .inl rfl, he, hj⟩
          · exact ⟨a, .inr ha, hca, hja⟩
        · rintro ⟨a, rfl | ha, hca, hja⟩
          · exact .inl hja
          · exact .inr ⟨a, ha, hca, hja⟩
      · simp only [List.foldr_cons, step, ite_eq_right he, ih, List.mem_cons]
        constructor
        · rintro ⟨a, ha, hca, hja⟩
          exact ⟨a, .inr ha, hca, hja⟩
        · rintro ⟨a, rfl | ha, hca, hja⟩
          · exact (he hca).elim
          · exact ⟨a, ha, hca, hja⟩
  simpa only [componentMask, List.mem_finRange, true_and] using h (List.finRange 10)

noncomputable section
open scoped Classical

private theorem mem_patchLabelList (code : ℕ) (c : Fin 16) :
    c ∈ patchLabelList code ↔ ∃ i : Fin 10, patchLabel code i = c := by
  simp [patchLabelList, List.mem_map]

private abbrev ActiveLabel (code : ℕ) := (patchLabelList code).toFinset

private def labelOf (code : ℕ) (i : Fin 10) : ActiveLabel code :=
  ⟨patchLabel code i, List.mem_toFinset.mpr ((mem_patchLabelList _ _).mpr ⟨i,rfl⟩)⟩

private theorem label_representative {code : ℕ} (c : ActiveLabel code) :
    ∃ i : Fin 10, patchLabel code i = c.val :=
  (mem_patchLabelList _ _).mp (List.mem_toFinset.mp c.property)

def maskTest (mask : ℕ) : Test := ⟨1, decodeSpokes mask, []⟩

variable {Q : Type*}

private def patchFinalEquiv (p : Rim → Q) (code : ℕ) :
    PatchState p code [] ≃
      (∀ c : ActiveLabel code, {x : Q // x ∉ (maskTest (componentMask code c.val)).allowedColours p}) where
  toFun f c :=
    ⟨f.val (label_representative c).choose, by
      intro h
      obtain ⟨j, hj, hje⟩ := mem_image.mp h
      have hj' : j ∈ decodeSpokes (componentMask code c.val) := List.mem_toFinset.mp hj
      obtain ⟨i, hi, hji⟩ := componentMask_spec.mp hj'
      exact f.property.1.2 i j hji
        ((f.property.1.1 i _ (hi.trans (label_representative c).choose_spec.symm)).trans hje.symm)⟩
  invFun g := ⟨fun i => (g (labelOf code i)).val, by
    refine ⟨⟨?_, ?_⟩, fun _ h => (List.not_mem_nil h).elim⟩
    · intro i j h
      exact congrArg (fun c => (g c).val) (Subtype.ext h)
    · intro i j hj he
      apply (g (labelOf code i)).property
      exact mem_image.mpr ⟨j, List.mem_toFinset.mpr (componentMask_spec.mpr ⟨i,rfl,hj⟩), he.symm⟩⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext i
    exact f.property.1.1 _ _ (label_representative (labelOf code i)).choose_spec
  right_inv := by
    intro g
    funext c
    apply Subtype.ext
    exact congrArg (fun s : ActiveLabel code => (g s).val)
      (Subtype.ext (label_representative c).choose_spec)

private theorem card_mask_colours [Fintype Q] (p : Rim → Q) (m : ℕ) :
    Nat.card {x : Q // x ∉ (maskTest m).allowedColours p} =
      Fintype.card Q - ((maskTest m).allowedColours p).card := by
  let s := (maskTest m).allowedColours p
  let e : {x : Q // x ∉ s} ≃ (sᶜ : Finset Q) :=
    Equiv.subtypeEquivRight (fun _ => mem_compl.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_compl]

theorem patchStateCount_final [Fintype Q] (p : Rim → Q) (code : ℕ) :
    patchStateCount p code [] = ((patchComponentMasks code).map fun m =>
      Fintype.card Q - ((maskTest m).allowedColours p).card).prod := by
  rw [patchStateCount, Nat.card_congr (patchFinalEquiv p code), Nat.card_pi]
  simp_rw [card_mask_colours]
  let f (c : Fin 16) := Fintype.card Q - ((maskTest (componentMask code c)).allowedColours p).card
  change (∏ x : ActiveLabel code, f x.val) = _
  rw [Finset.prod_coe_sort (patchLabelList code).toFinset f]
  unfold patchComponentMasks
  simp only [List.map_map, Function.comp_def]
  exact List.prod_toFinset _ List.nodup_eraseDups

/-- The polynomial for the colour count of one label state on a fixed rim pattern. -/
def patchStatePolynomial (p : Pattern) (code : ℕ) : ℝ[X] :=
  ((patchComponentMasks code).map fun m => X - C (((maskTest m).allowedColours p).card : ℝ)).prod

theorem patchStatePolynomial_eval_nat (p : Pattern) (code q : ℕ) (d : Rim → Fin q)
    (hd : Setoid.ker d = Setoid.ker p) :
    (patchStatePolynomial p code).eval (q : ℝ) = (patchStateCount d code [] : ℝ) := by
  rw [patchStateCount_final, patchStatePolynomial, eval_list_prod, Nat.cast_list_prod]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro m _
  have he : ((maskTest m).allowedColours d).card = ((maskTest m).allowedColours p).card :=
    (maskTest m).allowedColours_card_eq hd
  have hb : ((maskTest m).allowedColours d).card ≤ Fintype.card (Fin q) := card_le_univ _
  rw [Fintype.card_fin, he] at hb
  simp only [eval_sub, eval_X, eval_C, Fintype.card_fin, he, Nat.cast_sub hb]

private theorem componentFactor_cast (p : Pattern) (m : ℕ) :
    (componentFactor p m : ℝ) = 5 - (((maskTest m).allowedColours p).card : ℝ) := by
  have h : distinctNames p (decodeSpokes m) = ((maskTest m).allowedColours p).card := by
    rw [distinctNames_eq_card]
    congr 1
    ext v
    simp only [maskTest, Test.allowedColours, mem_image]
  unfold componentFactor
  change ((5 - (distinctNames p (decodeSpokes m) : ℤ) : ℤ) : ℝ) = _
  simp [h]

theorem patchStatePolynomial_eval_five {p : Pattern} {code : ℕ} (h : ComponentMasksCorrect code) :
    (patchStatePolynomial p code).eval 5 = (contactEval p (contactCode code) : ℝ) := by
  rw [patchStatePolynomial, eval_list_prod, contactEval, Int.cast_list_prod]
  simp only [List.map_map, Function.comp_def, eval_sub, eval_X, eval_C, componentFactor_cast]
  exact (h.map (fun m => (5 : ℝ) - (((maskTest m).allowedColours p).card : ℝ))).prod_eq.symm

end
end FiveMinus.Certificate
