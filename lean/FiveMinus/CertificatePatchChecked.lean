module

public import FiveMinus.CertificatePatchStage00
public import FiveMinus.CertificatePatchStage01
public import FiveMinus.CertificatePatchStage02
public import FiveMinus.CertificatePatchStage03
public import FiveMinus.CertificatePatchStage04
public import FiveMinus.CertificatePatchStage05
public import FiveMinus.CertificatePatchStage06
public import FiveMinus.CertificatePatchStage07
public import FiveMinus.CertificatePatchStage08
public import FiveMinus.CertificatePatchStage09
public import FiveMinus.CertificatePatchStage10
public import FiveMinus.CertificatePatchStage11
public import FiveMinus.CertificatePatchStage12
public import FiveMinus.CertificatePatchStage13
public import FiveMinus.CertificatePatchStage14
public import FiveMinus.CertificatePatchStage15
public import FiveMinus.CertificatePatchStage16
public import FiveMinus.CertificatePatchLate17
public import FiveMinus.CertificatePatchLate18
public import FiveMinus.CertificatePatchLate19

@[expose] public section

/-! The checked signed component expansion. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step0_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (8, 9) patchStage0) = evalRows f patchStage1 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step0)

theorem patchStage_step1_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (0, 1) patchStage1) = evalRows f patchStage2 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step1)

theorem patchStage_step2_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (0, 9) patchStage2) = evalRows f patchStage3 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step2)

theorem patchStage_step3_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (1, 2) patchStage3) = evalRows f patchStage4 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step3)

theorem patchStage_step4_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (1, 9) patchStage4) = evalRows f patchStage5 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step4)

theorem patchStage_step5_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (2, 3) patchStage5) = evalRows f patchStage6 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step5)

theorem patchStage_step6_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (2, 8) patchStage6) = evalRows f patchStage7 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step6)

theorem patchStage_step7_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (2, 9) patchStage7) = evalRows f patchStage8 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step7)

theorem patchStage_step8_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (3, 4) patchStage8) = evalRows f patchStage9 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step8)

theorem patchStage_step9_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (3, 8) patchStage9) = evalRows f patchStage10 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step9)

theorem patchStage_step10_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (4, 5) patchStage10) = evalRows f patchStage11 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step10)

theorem patchStage_step11_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (4, 8) patchStage11) = evalRows f patchStage12 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step11)

theorem patchStage_step12_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (5, 6) patchStage12) = evalRows f patchStage13 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step12)

theorem patchStage_step13_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (5, 8) patchStage13) = evalRows f patchStage14 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step13)

theorem patchStage_step14_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (6, 7) patchStage14) = evalRows f patchStage15 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step14)

theorem patchStage_step15_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (6, 8) patchStage15) = evalRows f patchStage16 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step15)

theorem patchStage_step16_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (6, 9) patchStage16) = evalRows f patchStage17 :=
  (evalRows_groupRows f _).symm.trans (congrArg (evalRows f) patchStage_step16)

private def rawStages (n : ℕ) : List Row :=
  (patchEdges.take n).foldl (fun rows e => edgeCases e rows) [(patchSingleton, 1)]

private theorem rawStage0 (f : ℕ → ℤ) : evalRows f patchStage0 = evalRows f (rawStages 0) := rfl

private theorem rawStage1 (f : ℕ → ℤ) :
    evalRows f patchStage1 = evalRows f (rawStages 1) := calc
  _ = evalRows f (edgeCases (8, 9) patchStage0) := (patchStage_step0_eval f).symm
  _ = evalRows f (edgeCases (8, 9) (rawStages 0)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage0]
  _ = _ := by
    have h : patchEdges.take 1 = patchEdges.take 0 ++ [(8, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage2 (f : ℕ → ℤ) :
    evalRows f patchStage2 = evalRows f (rawStages 2) := calc
  _ = evalRows f (edgeCases (0, 1) patchStage1) := (patchStage_step1_eval f).symm
  _ = evalRows f (edgeCases (0, 1) (rawStages 1)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage1]
  _ = _ := by
    have h : patchEdges.take 2 = patchEdges.take 1 ++ [(0, 1)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage3 (f : ℕ → ℤ) :
    evalRows f patchStage3 = evalRows f (rawStages 3) := calc
  _ = evalRows f (edgeCases (0, 9) patchStage2) := (patchStage_step2_eval f).symm
  _ = evalRows f (edgeCases (0, 9) (rawStages 2)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage2]
  _ = _ := by
    have h : patchEdges.take 3 = patchEdges.take 2 ++ [(0, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage4 (f : ℕ → ℤ) :
    evalRows f patchStage4 = evalRows f (rawStages 4) := calc
  _ = evalRows f (edgeCases (1, 2) patchStage3) := (patchStage_step3_eval f).symm
  _ = evalRows f (edgeCases (1, 2) (rawStages 3)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage3]
  _ = _ := by
    have h : patchEdges.take 4 = patchEdges.take 3 ++ [(1, 2)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage5 (f : ℕ → ℤ) :
    evalRows f patchStage5 = evalRows f (rawStages 5) := calc
  _ = evalRows f (edgeCases (1, 9) patchStage4) := (patchStage_step4_eval f).symm
  _ = evalRows f (edgeCases (1, 9) (rawStages 4)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage4]
  _ = _ := by
    have h : patchEdges.take 5 = patchEdges.take 4 ++ [(1, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage6 (f : ℕ → ℤ) :
    evalRows f patchStage6 = evalRows f (rawStages 6) := calc
  _ = evalRows f (edgeCases (2, 3) patchStage5) := (patchStage_step5_eval f).symm
  _ = evalRows f (edgeCases (2, 3) (rawStages 5)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage5]
  _ = _ := by
    have h : patchEdges.take 6 = patchEdges.take 5 ++ [(2, 3)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage7 (f : ℕ → ℤ) :
    evalRows f patchStage7 = evalRows f (rawStages 7) := calc
  _ = evalRows f (edgeCases (2, 8) patchStage6) := (patchStage_step6_eval f).symm
  _ = evalRows f (edgeCases (2, 8) (rawStages 6)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage6]
  _ = _ := by
    have h : patchEdges.take 7 = patchEdges.take 6 ++ [(2, 8)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage8 (f : ℕ → ℤ) :
    evalRows f patchStage8 = evalRows f (rawStages 8) := calc
  _ = evalRows f (edgeCases (2, 9) patchStage7) := (patchStage_step7_eval f).symm
  _ = evalRows f (edgeCases (2, 9) (rawStages 7)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage7]
  _ = _ := by
    have h : patchEdges.take 8 = patchEdges.take 7 ++ [(2, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage9 (f : ℕ → ℤ) :
    evalRows f patchStage9 = evalRows f (rawStages 9) := calc
  _ = evalRows f (edgeCases (3, 4) patchStage8) := (patchStage_step8_eval f).symm
  _ = evalRows f (edgeCases (3, 4) (rawStages 8)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage8]
  _ = _ := by
    have h : patchEdges.take 9 = patchEdges.take 8 ++ [(3, 4)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage10 (f : ℕ → ℤ) :
    evalRows f patchStage10 = evalRows f (rawStages 10) := calc
  _ = evalRows f (edgeCases (3, 8) patchStage9) := (patchStage_step9_eval f).symm
  _ = evalRows f (edgeCases (3, 8) (rawStages 9)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage9]
  _ = _ := by
    have h : patchEdges.take 10 = patchEdges.take 9 ++ [(3, 8)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage11 (f : ℕ → ℤ) :
    evalRows f patchStage11 = evalRows f (rawStages 11) := calc
  _ = evalRows f (edgeCases (4, 5) patchStage10) := (patchStage_step10_eval f).symm
  _ = evalRows f (edgeCases (4, 5) (rawStages 10)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage10]
  _ = _ := by
    have h : patchEdges.take 11 = patchEdges.take 10 ++ [(4, 5)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage12 (f : ℕ → ℤ) :
    evalRows f patchStage12 = evalRows f (rawStages 12) := calc
  _ = evalRows f (edgeCases (4, 8) patchStage11) := (patchStage_step11_eval f).symm
  _ = evalRows f (edgeCases (4, 8) (rawStages 11)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage11]
  _ = _ := by
    have h : patchEdges.take 12 = patchEdges.take 11 ++ [(4, 8)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage13 (f : ℕ → ℤ) :
    evalRows f patchStage13 = evalRows f (rawStages 13) := calc
  _ = evalRows f (edgeCases (5, 6) patchStage12) := (patchStage_step12_eval f).symm
  _ = evalRows f (edgeCases (5, 6) (rawStages 12)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage12]
  _ = _ := by
    have h : patchEdges.take 13 = patchEdges.take 12 ++ [(5, 6)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage14 (f : ℕ → ℤ) :
    evalRows f patchStage14 = evalRows f (rawStages 14) := calc
  _ = evalRows f (edgeCases (5, 8) patchStage13) := (patchStage_step13_eval f).symm
  _ = evalRows f (edgeCases (5, 8) (rawStages 13)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage13]
  _ = _ := by
    have h : patchEdges.take 14 = patchEdges.take 13 ++ [(5, 8)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage15 (f : ℕ → ℤ) :
    evalRows f patchStage15 = evalRows f (rawStages 15) := calc
  _ = evalRows f (edgeCases (6, 7) patchStage14) := (patchStage_step14_eval f).symm
  _ = evalRows f (edgeCases (6, 7) (rawStages 14)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage14]
  _ = _ := by
    have h : patchEdges.take 15 = patchEdges.take 14 ++ [(6, 7)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage16 (f : ℕ → ℤ) :
    evalRows f patchStage16 = evalRows f (rawStages 16) := calc
  _ = evalRows f (edgeCases (6, 8) patchStage15) := (patchStage_step15_eval f).symm
  _ = evalRows f (edgeCases (6, 8) (rawStages 15)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage15]
  _ = _ := by
    have h : patchEdges.take 16 = patchEdges.take 15 ++ [(6, 8)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage17 (f : ℕ → ℤ) :
    evalRows f patchStage17 = evalRows f (rawStages 17) := calc
  _ = evalRows f (edgeCases (6, 9) patchStage16) := (patchStage_step16_eval f).symm
  _ = evalRows f (edgeCases (6, 9) (rawStages 16)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage16]
  _ = _ := by
    have h : patchEdges.take 17 = patchEdges.take 16 ++ [(6, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage18 (f : ℕ → ℤ) :
    evalRows f patchStage18 = evalRows f (rawStages 18) := calc
  _ = evalRows f (edgeCases (7, 0) patchStage17) := (patchStage_step17_eval f).symm
  _ = evalRows f (edgeCases (7, 0) (rawStages 17)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage17]
  _ = _ := by
    have h : patchEdges.take 18 = patchEdges.take 17 ++ [(7, 0)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rawStage19 (f : ℕ → ℤ) :
    evalRows f patchStage19 = evalRows f (rawStages 19) := calc
  _ = evalRows f (edgeCases (7, 9) patchStage18) := (patchStage_step18_eval f).symm
  _ = evalRows f (edgeCases (7, 9) (rawStages 18)) := by
    rw [evalRows_edgeCases, evalRows_edgeCases, rawStage18]
  _ = _ := by
    have h : patchEdges.take 19 = patchEdges.take 18 ++ [(7, 9)] := rfl
    simp only [rawStages, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem patchRows_eval (p : Pattern) :
    evalRows (contactEval p) patchRows =
      evalRows (fun i => contactEval p (contactCode i)) patchExpansion := by
  rw [← patchStage_contacts_eval]
  have h (f : ℕ → ℤ) (xs : List Row) :
      evalRows f (xs.map (fun r => (contactCode r.1, r.2))) = evalRows (fun i => f (contactCode i)) xs := by
    simp only [evalRows, List.map_map]
    rfl
  rw [h, rawStage19] <;> rfl

end FiveMinus.Certificate
