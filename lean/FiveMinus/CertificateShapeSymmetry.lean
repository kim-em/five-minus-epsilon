module

public import FiveMinus.CertificateRows

@[expose] public section

/-! Cyclic and reflection invariance of the flat chord arrangements. -/

namespace FiveMinus.Certificate

private def cyclicBetween (a b u : Rim) : Prop :=
  (a < u ∧ u < b) ∨ (u < b ∧ b < a) ∨ (b < a ∧ a < u)

private def alternating (a b u v : Rim) : Prop :=
  (cyclicBetween a b u ∧ cyclicBetween b a v) ∨ (cyclicBetween a b v ∧ cyclicBetween b a u)

private theorem cyclicBetween_rotate (a b u k : Rim) :
    cyclicBetween (a + k) (b + k) (u + k) ↔ cyclicBetween a b u := by
  have ha := a.isLt
  have hb := b.isLt
  have hu := u.isLt
  have hk := k.isLt
  simp only [cyclicBetween, Fin.lt_def, Fin.val_add]
  omega

private theorem cyclicBetween_reflect (a b u k : Rim) :
    cyclicBetween (k - a) (k - b) (k - u) ↔ cyclicBetween b a u := by
  have ha := a.isLt
  have hb := b.isLt
  have hu := u.isLt
  have hk := k.isLt
  simp only [cyclicBetween, Fin.lt_def, Fin.val_sub]
  omega

private theorem alternating_rotate (a b u v k : Rim) :
    alternating (a + k) (b + k) (u + k) (v + k) ↔ alternating a b u v := by
  simp only [alternating, cyclicBetween_rotate]

private theorem alternating_reflect (a b u v k : Rim) :
    alternating (k - a) (k - b) (k - u) (k - v) ↔ alternating a b u v := by
  simp only [alternating, cyclicBetween_reflect]
  tauto

private theorem crosses_iff (c d : Chord) : c.crosses d = true ↔
    alternating c.left c.right d.left d.right := by
  by_cases hc : c.left ≤ c.right <;> by_cases hd : d.left ≤ d.right <;>
    simp only [Chord.crosses, decide_eq_true_eq, alternating, cyclicBetween,
      min_def, max_def, hc, hd, ↓reduceIte, Fin.lt_def] <;>
    simp only [Fin.le_def] at hc hd <;> omega

private theorem separates_iff (c : Chord) (u v : Rim) :
    (c.separates u v = true ∨ c.separates v u = true) ↔ alternating c.left c.right u v := by
  by_cases hc : c.left ≤ c.right <;>
    simp only [Chord.separates, decide_eq_true_eq, alternating, cyclicBetween,
      min_def, max_def, hc, ↓reduceIte, Fin.lt_def] <;>
    simp only [Fin.le_def] at hc <;> omega

theorem Chord.crosses_eq_separates (c d : Chord) :
    c.crosses d = (c.separates d.left d.right || c.separates d.right d.left) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, crosses_iff, separates_iff]

private def imageChord (f : Rim → Rim) (c : Chord) : Chord := ⟨f c.left, f c.right, c.equal⟩

private theorem rotate_injective (k : Rim) : Function.Injective (fun a : Rim => a + k) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have hk := k.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.val_add] at h'
  exact Fin.ext (by omega)

private theorem reflect_injective (k : Rim) : Function.Injective (fun a : Rim => k - a) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have hk := k.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.val_sub] at h'
  exact Fin.ext (by omega)

private theorem image_valid (t : Test) (h : t.valid = true) (f : Rim → Rim)
    (inj : Function.Injective f)
    (alt : ∀ a b u v, alternating (f a) (f b) (f u) (f v) ↔ alternating a b u v) :
    (⟨t.weight, t.spokes.map f, t.chords.map (imageChord f)⟩ : Test).valid = true := by
  simp only [Test.valid, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map,
    List.all_eq_true, Function.comp_apply, Bool.not_eq_true'] at h ⊢
  refine ⟨h.1, ?_⟩
  intro c hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [imageChord, bne_iff_ne, Ne, inj.eq_iff] using (h.2 c hc).1.1
  · intro d hd
    by_cases hd' : (imageChord f c).crosses (imageChord f d) = true
    · have := (crosses_iff c d).2 ((alt _ _ _ _).1 ((crosses_iff _ _).1 hd'))
      simp [(h.2 c hc).1.2 d hd] at this
    · exact Bool.eq_false_iff.mpr hd'
  · intro u hu v hv
    by_cases hv' : (imageChord f c).separates (f u) (f v) = true
    · have h' := (separates_iff c u v).2 ((alt _ _ _ _).1 ((separates_iff _ _ _).1 (Or.inl hv')))
      simp [(h.2 c hc).2 u hu v hv, (h.2 c hc).2 v hv u hu] at h'
    · exact Bool.eq_false_iff.mpr hv'

/-- Each supplied rim symmetry preserves the diagram and spoke constraints. -/
theorem valid_symmetry (t : Test) (h : t.valid = true) {f : Rim → Rim} (mem : f ∈ rimSymmetries) :
    (⟨t.weight, t.spokes.map f, t.chords.map (fun c => ⟨f c.left, f c.right, c.equal⟩)⟩ : Test).valid = true := by
  simp only [rimSymmetries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact image_valid t h id (fun _ _ h => h) (fun _ _ _ _ => Iff.rfl)
  · exact image_valid t h _ (rotate_injective _) (fun _ _ _ _ => alternating_rotate _ _ _ _ _)
  · exact image_valid t h _ (reflect_injective _) (fun _ _ _ _ => alternating_reflect _ _ _ _ _)
  · exact image_valid t h _ (reflect_injective _) (fun _ _ _ _ => alternating_reflect _ _ _ _ _)

end FiveMinus.Certificate
