module

public import FiveMinus.FlatPatchProducts
public import FiveMinus.CertificatePatchTables
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-! Reconcile checked patch tables with actual fixed-rim graph-colouring counts. -/

noncomputable section
namespace FiveMinus.Certificate
open Polynomial
open scoped Classical

private theorem patchEdges_length : patchEdges.length = 19 := rfl

def patchEdgeAt (i : Fin 19) : Edge := patchEdges[i.val]'(by rw [patchEdges_length]; exact i.isLt)

/-- A signed table trace with checked label updates and final contact masks. -/
structure PatchStageTrace where
  stage : Fin 20 → List Row
  start : stage 0 = [(patchSingleton, 1)]
  step : ∀ (i : Fin 19) (f : ℕ → ℤ),
    evalRows f (edgeCases (patchEdgeAt i) (stage i.castSucc)) = evalRows f (stage i.succ)
  label : ∀ (i : Fin 19) (r : Row), r ∈ stage i.castSucc →
    LabelUpdate (patchEdgeAt i) r.1
  masks : ∀ r ∈ stage (Fin.last 19), ComponentMasksCorrect r.1
  contact : ∀ f : ℕ → ℤ, evalRows f (contactStep (stage (Fin.last 19))) = evalRows f patchRows

namespace PatchStageTrace

theorem state_count (P : PatchStageTrace) {Q : Type*} [Finite Q] (p : Rim → Q) :
    (patchInsertion.fill.count p : ℤ) =
      evalRows (fun c => (patchStateCount p c [] : ℤ)) (P.stage (Fin.last 19)) := by
  have h (i : ℕ) (hi : i ≤ 19) : (patchInsertion.fill.count p : ℤ) =
      evalRows (fun c => (patchStateCount p c (patchEdges.drop i) : ℤ)) (P.stage ⟨i, by omega⟩) := by
    induction i with
    | zero =>
      rw [show (⟨0, by omega⟩ : Fin 20) = 0 by rfl, P.start]
      simp [evalRows, patchInsertion_count_state]
    | succ i ih =>
      let j : Fin 19 := ⟨i, by omega⟩
      have hi' : i < patchEdges.length := by rw [patchEdges_length]; omega
      have he := ih (by omega)
      change (patchInsertion.fill.count p : ℤ) =
        evalRows (fun c => (patchStateCount p c (patchEdges.drop i) : ℤ)) (P.stage j.castSucc) at he
      rw [List.drop_eq_getElem_cons hi'] at he
      change (patchInsertion.fill.count p : ℤ) =
        evalRows (fun c => (patchStateCount p c (patchEdgeAt j :: patchEdges.drop (i + 1)) : ℤ))
          (P.stage j.castSucc) at he
      rw [patchStage_count_step p (patchEdgeAt j) _ _ (P.label j), edgeStep, evalRows_groupRows,
        P.step j] at he
      exact he
  have he := h 19 le_rfl
  rw [List.drop_eq_nil_of_le (by rw [patchEdges_length])] at he
  exact he

private def polynomial (P : PatchStageTrace) (p : Pattern) : ℝ[X] :=
  ((P.stage (Fin.last 19)).map (fun r => C (r.2 : ℝ) * patchStatePolynomial p r.1)).sum

private theorem polynomial_eval (P : PatchStageTrace) (p : Pattern) (x : ℝ) :
    (P.polynomial p).eval x =
      ((P.stage (Fin.last 19)).map (fun r => (r.2 : ℝ) * (patchStatePolynomial p r.1).eval x)).sum := by
  unfold polynomial
  simpa only [Polynomial.coe_evalRingHom, List.map_map, Function.comp_def, eval_mul, eval_C] using
    map_list_sum (Polynomial.evalRingHom x)
      ((P.stage (Fin.last 19)).map (fun r => C (r.2 : ℝ) * patchStatePolynomial p r.1))

theorem read_patch (P : PatchStageTrace) {p : Pattern}
    (hp : Respects (SimpleGraph.cycleGraph 14) (Setoid.ker p)) :
    readRim (SimpleGraph.cycleGraph 14) p (patchInsertion.fill.projectedVector (SimpleGraph.cycleGraph 14)) =
      (evalRows (contactEval p) patchRows : ℤ) := by
  rw [patchInsertion.fill.read_projectedVector_of_counts _ patchInsertion_noncrossing patchInsertion_fits
    hp (P.polynomial p)]
  · have hc := P.contact (contactEval p)
    rw [evalRows_contactStep] at hc
    rw [P.polynomial_eval, ← hc]
    simp only [evalRows, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [patchStatePolynomial_eval_five (P.masks r hr)]
  · intro q d hd
    have hcount := congrArg (Int.cast : ℤ → ℝ) (P.state_count d)
    rw [P.polynomial_eval]
    simp only [Int.cast_natCast, evalRows, Int.cast_list_sum, List.map_map, Function.comp_def,
      Int.cast_mul] at hcount
    rw [hcount]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [patchStatePolynomial_eval_nat p r.1 q d hd]

end PatchStageTrace
end FiveMinus.Certificate
