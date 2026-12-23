module

public import FiveMinus.FlatPatchIdentity

@[expose] public section

/-! Executable checks for the semantic invariants of the supplied patch states. -/

namespace FiveMinus.Certificate

def labelUpdateCheck (e : Edge) (r : Row) : Bool :=
  let code := r.1
  let updated := mergeLabels e code
  let source := patchLabel code e.1
  let target := patchLabel code e.2
  (List.finRange 10).all (fun i => decide
    (patchLabel updated i = if patchLabel code i = source then target else patchLabel code i))

theorem labelUpdate_checked {e : Edge} {rs : List Row}
    (h : rs.all (labelUpdateCheck e) = true) {r : Row} (hr : r ∈ rs) : LabelUpdate e r.1 := by
  intro i
  have he := List.all_eq_true.mp (List.all_eq_true.mp h r hr) i (List.mem_finRange i)
  exact of_decide_eq_true he

def contactMaskCheck (r : Row) : Bool :=
  (contactList (contactCode r.1)).isPermTR (patchComponentMasks r.1)

theorem contactMask_checked {rs : List Row} (h : rs.all contactMaskCheck = true)
    {r : Row} (hr : r ∈ rs) : ComponentMasksCorrect r.1 := by
  apply List.isPerm_iff.mp
  rw [List.isPerm_eq_isPermTR]
  exact List.all_eq_true.mp h r hr

end FiveMinus.Certificate
