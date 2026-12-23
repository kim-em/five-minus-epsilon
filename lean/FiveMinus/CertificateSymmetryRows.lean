module

public import FiveMinus.CertificateRimWords

@[expose] public section

/-! Each symmetry maps a listed rim pattern to another listed pattern. -/

namespace FiveMinus.Certificate

/-- Number the four relabelings used in the audit. -/
def rimPermutation (g : Fin 4) : Rim → Rim := match g.val with
  | 0 => id
  | 1 => (· + 7)
  | 2 => (2 - ·)
  | _ => (9 - ·)

/-- Each row's four image indices occupy fifteen bits each. -/
noncomputable def imageIndex (i : ℕ) (g : Fin 4) : ℕ :=
  (getLane certificateWidth rimImageTable i >>> (15 * g.val)) % 32768

/-- Check one input row preserves all four equality patterns. -/
noncomputable def imageCheck (i : ℕ) : Bool :=
  (List.finRange 4).all (fun g =>
    let j := imageIndex i g
    decide (j < rimBatch.length) &&
      (canonicalCode (relabelCode (rimWord i) (rimPermutation g)) == canonicalCode (rimWord j)))

theorem imageCheck_sound {i : ℕ} (hi : i < rimBatch.length) (check : imageCheck i = true) (g : Fin 4) :
    imageIndex i g < rimBatch.length ∧
      SamePattern (rimBatch.pattern certificateWidth i ∘ rimPermutation g)
        (rimBatch.pattern certificateWidth (imageIndex i g)) := by
  unfold imageCheck at check
  have h := List.all_eq_true.mp check g (List.mem_finRange g)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have hp := (canonicalCode_eq _ _).mp h.2
  rw [codePattern_relabel, rimWord_pattern hi, rimWord_pattern h.1] at hp
  exact hp

end FiveMinus.Certificate
