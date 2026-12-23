module

public import FiveMinus.Miller
public import FiveMinus.MillerCap

@[expose] public section

/-! A triangulated disc capped for the weighted cycle separator theorem. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap
open scoped Classical

noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D}

/-- In the capped sphere, both sides of a short cycle carry at most two
thirds of the old area, up to the rounding of one third of a face. -/
theorem capped_separator (hm : SimplePrimal M) (P : M.Disc) (hP : P.Triangulated)
    (ha : 1 < P.area) :
    ∃ (n : ℕ) (i : Fin n) (C : P.cap.Cycle (Fin n)),
      n ≤ 4 * (Nat.sqrt ((P.area + P.rimLength + 4) / 4) + 1) ∧
      3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i))).card ≤
        2 * P.area + 1 ∧
      3 * (P.capOldFaces.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim i))).card ≤
        2 * P.area + 1 := by
  obtain ⟨d, hd⟩ := M.face_surjective P.outside
  have : Nonempty P.CapDarts := ⟨.inl d⟩
  have ha' : 1 < P.capOldFaces.card := P.capOldFaces_card.symm ▸ ha
  obtain ⟨n, i, C, hn, hl, hr⟩ :=
    exists_short_separator_for_faces P.cap (P.cap_simple hm) P.cap_sphere
      (fun f => (P.cap_triangulated hP f).le) P.capOldFaces ha'
  rw [P.cap_vertexCount_formula hP] at hn
  rw [P.capOldFaces_card] at hl hr
  rw [Nat.div_div_eq_div_mul] at hn
  exact ⟨n, i, C, hn, hl, hr⟩

end

end FiveMinus.Miller
