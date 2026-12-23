module

public import FiveMinus.FlatPatchMap
public import FiveMinus.FlatCounts

@[expose] public section

/-! Colour assignments for the signed component states in the patch expansion. -/

noncomputable section
namespace FiveMinus.Certificate
open Finset
open scoped Classical

variable {Q : Type*}

/-- The component label stored at an internal vertex. -/
def patchLabel (code : ℕ) (i : Fin 10) : Fin 16 := Fin.ofNat 16 (code >>> (4 * i.val))

def LabelMatches (code : ℕ) (f : Fin 10 → Q) : Prop :=
  ∀ i j, patchLabel code i = patchLabel code j → f i = f j

def AvoidsContacts (p : Rim → Q) (f : Fin 10 → Q) : Prop :=
  ∀ i : Fin 10, ∀ j ∈ decodeSpokes patchContacts[i.val]!, f i ≠ p j

def AvoidsInternal (es : List Edge) (f : Fin 10 → Q) : Prop :=
  ∀ e ∈ es, f e.1 ≠ f e.2

abbrev PatchState (p : Rim → Q) (code : ℕ) (es : List Edge) :=
  {f : Fin 10 → Q // (LabelMatches code f ∧ AvoidsContacts p f) ∧ AvoidsInternal es f}

def patchStateCount (p : Rim → Q) (code : ℕ) (es : List Edge) := Nat.card (PatchState p code es)

/-- The certificate's edge update replaces the first component label by the second. -/
def LabelUpdate (e : Edge) (code : ℕ) : Prop :=
  ∀ i : Fin 10, patchLabel (mergeLabels e code) i =
    if patchLabel code i = patchLabel code e.1 then patchLabel code e.2 else patchLabel code i

private theorem LabelUpdate.matches {e : Edge} {code : ℕ} (h : LabelUpdate e code) (f : Fin 10 → Q) :
    LabelMatches (mergeLabels e code) f ↔ LabelMatches code f ∧ f e.1 = f e.2 := by
  constructor
  · intro hf
    refine ⟨fun i j hij => hf i j (by rw [h i, h j, hij]), hf _ _ ?_⟩
    rw [h e.1, h e.2]
    by_cases he : patchLabel code e.2 = patchLabel code e.1 <;> simp [he]
  · rintro ⟨hf, he⟩ i j hij
    rw [h i, h j] at hij
    by_cases hi : patchLabel code i = patchLabel code e.1 <;>
      by_cases hj : patchLabel code j = patchLabel code e.1
    · exact hf _ _ (hi.trans hj.symm)
    · simp only [hi, hj, ite_true, ite_false] at hij
      exact (hf _ _ hi).trans (he.trans (hf _ _ hij))
    · simp only [hi, hj, ite_true, ite_false] at hij
      exact (hf _ _ hij).trans (he.symm.trans (hf _ _ hj.symm))
    · exact hf _ _ (by simpa [hi, hj] using hij)

private theorem avoidsInternal_cons (e : Edge) (es : List Edge) (f : Fin 10 → Q) :
    AvoidsInternal (e :: es) f ↔ f e.1 ≠ f e.2 ∧ AvoidsInternal es f := by
  constructor
  · intro h
    exact ⟨h e (.head _), fun a ha => h a (.tail _ ha)⟩
  · rintro ⟨he, ht⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact ht _ hx

private def patchStateSplit (p : Rim → Q) {code : ℕ} {e : Edge} (es : List Edge)
    (h : LabelUpdate e code) :
    PatchState p code es ≃ PatchState p code (e :: es) ⊕ PatchState p (mergeLabels e code) es where
  toFun f :=
    if he : f.val e.1 = f.val e.2 then
      .inr ⟨f.val, ⟨(h.matches f.val).mpr ⟨f.property.1.1, he⟩, f.property.1.2⟩, f.property.2⟩
    else .inl ⟨f.val, f.property.1, (avoidsInternal_cons _ _ _).mpr ⟨he, f.property.2⟩⟩
  invFun
    | .inl f => ⟨f.val, f.property.1, ((avoidsInternal_cons _ _ _).mp f.property.2).2⟩
    | .inr f => ⟨f.val, ⟨((h.matches f.val).mp f.property.1.1).1, f.property.1.2⟩, f.property.2⟩
  left_inv := by
    intro f
    by_cases hf : f.val e.1 = f.val e.2
    · simp only [dite_eq_left hf]
    · simp only [dite_eq_right hf]
  right_inv := by
    intro f
    cases f with
    | inl f =>
      dsimp only
      rw [dite_eq_right (((avoidsInternal_cons _ _ _).mp f.property.2).1)]
    | inr f =>
      dsimp only
      rw [dite_eq_left ((h.matches f.val).mp f.property.1.1).2]

/-- Deletion and equality-contraction on the next internal inequality. -/
theorem patchStateCount_step [Finite Q] (p : Rim → Q) {code : ℕ} {e : Edge} (es : List Edge)
    (h : LabelUpdate e code) :
    (patchStateCount p code (e :: es) : ℤ) =
      (patchStateCount p code es : ℤ) - (patchStateCount p (mergeLabels e code) es : ℤ) := by
  have he := Nat.card_congr (patchStateSplit p es h)
  rw [Nat.card_sum] at he
  change patchStateCount p code es =
    patchStateCount p code (e :: es) + patchStateCount p (mergeLabels e code) es at he
  omega

private theorem singleton_injective : Function.Injective (patchLabel patchSingleton) := by
  change ∀ a b : Fin 10, patchLabel patchSingleton a = patchLabel patchSingleton b → a = b
  decide +kernel

private theorem patch_allows (p : Rim → Q) (f : Rim ⊕ Fin 10 → Q) :
    patchInsertion.fill.Allows p f ↔
      (∀ i, f (Sum.inl i) = p i) ∧
        AvoidsContacts p (f ∘ Sum.inr) ∧ AvoidsInternal patchEdges (f ∘ Sum.inr) := by
  have hed : ∀ e : Sym2 (Rim ⊕ Fin 10), e ∈ patchInsertion.fill.neqs ↔
      (∃ i j, (i,j) ∈ patchEdges ∧ s(Sum.inr i, Sum.inr j) = e) ∨
        ∃ (i : Fin 10) (j : Rim), j ∈ decodeSpokes patchContacts[i.val]! ∧ s(Sum.inr i, Sum.inl j) = e := by
    intro e
    simp only [Insert.fill, patchInsertion, mem_union, List.mem_toFinset, List.mem_map, Prod.exists,
      mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨⟨hr, _⟩, ha⟩
    change ∀ i, f (Sum.inl i) = p i at hr
    refine ⟨hr, ?_, ?_⟩
    · intro i j hj he
      exact ha _ ((hed _).mpr (.inr ⟨i,j,hj,rfl⟩)) (by simpa [hr j] using he)
    · rintro ⟨i,j⟩ h he
      exact ha _ ((hed _).mpr (.inl ⟨i,j,h,rfl⟩)) (by simpa using he)
  · rintro ⟨hr, hc, hi⟩
    refine ⟨⟨hr, by simp [Matches, Insert.fill, patchInsertion]⟩, ?_⟩
    intro e he
    rcases (hed e).mp he with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
    · simpa using hi (i,j) h
    · simpa [hr j] using hc i j h

private def patchInitialEquiv (p : Rim → Q) :
    {f : Rim ⊕ Fin 10 → Q // patchInsertion.fill.Allows p f} ≃
      PatchState p patchSingleton patchEdges where
  toFun f :=
    let h := (patch_allows p f.val).mp f.property
    ⟨f.val ∘ Sum.inr, ⟨fun i j hij => congrArg (f.val ∘ Sum.inr) (singleton_injective hij), h.2.1⟩, h.2.2⟩
  invFun f := ⟨Sum.elim p f.val, (patch_allows p _).mpr ⟨fun _ => rfl, f.property.1.2, f.property.2⟩⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    cases x with
    | inl i => exact (((patch_allows p f.val).mp f.property).1 i).symm
    | inr i => rfl
  right_inv := by intro f; rfl

theorem patchInsertion_count_state (p : Rim → Q) :
    patchInsertion.fill.count p = patchStateCount p patchSingleton patchEdges :=
  Nat.card_congr (patchInitialEquiv p)

/-- The grouped expansion can be read as a signed sum of actual counts at every stage whose
component update has been checked. -/
theorem patchStage_count_step [Finite Q] (p : Rim → Q) (e : Edge) (es : List Edge) (rs : List Row)
    (h : ∀ r ∈ rs, LabelUpdate e r.1) :
    evalRows (fun c => (patchStateCount p c (e :: es) : ℤ)) rs =
      evalRows (fun c => (patchStateCount p c es : ℤ)) (edgeStep e rs) := by
  rw [evalRows_edgeStep]
  unfold evalRows
  congr 1
  apply List.map_congr_left
  intro r hr
  exact congrArg (r.2 * ·) (patchStateCount_step p es (h r hr))

end FiveMinus.Certificate
