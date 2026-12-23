module

public import FiveMinus.CertificatePatchLate18Map00
public import FiveMinus.CertificatePatchLate18Map16
public import FiveMinus.CertificatePatchLate18Map32
public import FiveMinus.CertificatePatchLate18Map48
public import FiveMinus.CertificatePatchLate18Bin00
public import FiveMinus.CertificatePatchLate18Bin01
public import FiveMinus.CertificatePatchLate18Bin02
public import FiveMinus.CertificatePatchLate18Bin03
public import FiveMinus.CertificatePatchLate18Bin04
public import FiveMinus.CertificatePatchLate18Bin05
public import FiveMinus.CertificatePatchLate18Bin06
public import FiveMinus.CertificatePatchLate18Bin07
public import FiveMinus.CertificatePatchLate18Bin08
public import FiveMinus.CertificatePatchLate18Bin09
public import FiveMinus.CertificatePatchLate18Bin10
public import FiveMinus.CertificatePatchLate18Bin11
public import FiveMinus.CertificatePatchLate18Bin12
public import FiveMinus.CertificatePatchLate18Bin13
public import FiveMinus.CertificatePatchLate18Bin14
public import FiveMinus.CertificatePatchLate18Bin15
public import FiveMinus.CertificatePatchLate18Bin16
public import FiveMinus.CertificatePatchLate18Bin17
public import FiveMinus.CertificatePatchLate18Bin18
public import FiveMinus.CertificatePatchLate18Bin19
public import FiveMinus.CertificatePatchLate18Bin20
public import FiveMinus.CertificatePatchLate18Bin21
public import FiveMinus.CertificatePatchLate18Bin22
public import FiveMinus.CertificatePatchLate18Bin23
public import FiveMinus.CertificatePatchLate18Bin24
public import FiveMinus.CertificatePatchLate18Bin25
public import FiveMinus.CertificatePatchLate18Bin26
public import FiveMinus.CertificatePatchLate18Bin27
public import FiveMinus.CertificatePatchLate18Bin28
public import FiveMinus.CertificatePatchLate18Bin29
public import FiveMinus.CertificatePatchLate18Bin30
public import FiveMinus.CertificatePatchLate18Bin31
public import FiveMinus.CertificatePatchLate18Bin32
public import FiveMinus.CertificatePatchLate18Result

@[expose] public section

/-! Soundness of a checked patch coefficient transition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem patchLate18Map : patchStage18.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2)) = patchLate18Mapped := by
  simp only [patchStage18, patchLate18Mapped, List.map_append,
    patchLate18MapEq0,
    patchLate18MapEq1,
    patchLate18MapEq2,
    patchLate18MapEq3,
    patchLate18MapEq4,
    patchLate18MapEq5,
    patchLate18MapEq6,
    patchLate18MapEq7,
    patchLate18MapEq8,
    patchLate18MapEq9,
    patchLate18MapEq10,
    patchLate18MapEq11,
    patchLate18MapEq12,
    patchLate18MapEq13,
    patchLate18MapEq14,
    patchLate18MapEq15,
    patchLate18MapEq16,
    patchLate18MapEq17,
    patchLate18MapEq18,
    patchLate18MapEq19,
    patchLate18MapEq20,
    patchLate18MapEq21,
    patchLate18MapEq22,
    patchLate18MapEq23,
    patchLate18MapEq24,
    patchLate18MapEq25,
    patchLate18MapEq26,
    patchLate18MapEq27,
    patchLate18MapEq28,
    patchLate18MapEq29,
    patchLate18MapEq30,
    patchLate18MapEq31,
    patchLate18MapEq32,
    patchLate18MapEq33,
    patchLate18MapEq34,
    patchLate18MapEq35,
    patchLate18MapEq36,
    patchLate18MapEq37,
    patchLate18MapEq38,
    patchLate18MapEq39,
    patchLate18MapEq40,
    patchLate18MapEq41,
    patchLate18MapEq42,
    patchLate18MapEq43,
    patchLate18MapEq44,
    patchLate18MapEq45,
    patchLate18MapEq46,
    patchLate18MapEq47,
    patchLate18MapEq48,
    patchLate18MapEq49,
    patchLate18MapEq50,
    patchLate18MapEq51,
    patchLate18MapEq52,
    patchLate18MapEq53,
    patchLate18MapEq54,
    patchLate18MapEq55,
    patchLate18MapEq56,
    patchLate18MapEq57,
    patchLate18MapEq58,
    patchLate18MapEq59,
    patchLate18MapEq60,
  ]

private theorem patchLate18LLLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLLLIn = evalRows f patchLate18LLLLLLLOut := by
  rw [← patchLate18LLLLLLLChecked, evalRows_groupRows]

private theorem patchLate18LLLLLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLLRIn = evalRows f patchLate18LLLLLLROut := by
  rw [← patchLate18LLLLLLRChecked, evalRows_groupRows]

private theorem patchLate18LLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLLIn = evalRows f patchLate18LLLLLLOut := by
  rw [evalRows_bin f patchLate18LLLLLLChecked, patchLate18LLLLLLOut, evalRows_append, patchLate18LLLLLLLEval, patchLate18LLLLLLREval]

private theorem patchLate18LLLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLRLIn = evalRows f patchLate18LLLLLRLOut := by
  rw [← patchLate18LLLLLRLChecked, evalRows_groupRows]

private theorem patchLate18LLLLLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLRRIn = evalRows f patchLate18LLLLLRROut := by
  rw [← patchLate18LLLLLRRChecked, evalRows_groupRows]

private theorem patchLate18LLLLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLRIn = evalRows f patchLate18LLLLLROut := by
  rw [evalRows_bin f patchLate18LLLLLRChecked, patchLate18LLLLLROut, evalRows_append, patchLate18LLLLLRLEval, patchLate18LLLLLRREval]

private theorem patchLate18LLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLLIn = evalRows f patchLate18LLLLLOut := by
  rw [evalRows_bin f patchLate18LLLLLChecked, patchLate18LLLLLOut, evalRows_append, patchLate18LLLLLLEval, patchLate18LLLLLREval]

private theorem patchLate18LLLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRLLIn = evalRows f patchLate18LLLLRLLOut := by
  rw [← patchLate18LLLLRLLChecked, evalRows_groupRows]

private theorem patchLate18LLLLRLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRLRIn = evalRows f patchLate18LLLLRLROut := by
  rw [← patchLate18LLLLRLRChecked, evalRows_groupRows]

private theorem patchLate18LLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRLIn = evalRows f patchLate18LLLLRLOut := by
  rw [evalRows_bin f patchLate18LLLLRLChecked, patchLate18LLLLRLOut, evalRows_append, patchLate18LLLLRLLEval, patchLate18LLLLRLREval]

private theorem patchLate18LLLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRRLIn = evalRows f patchLate18LLLLRRLOut := by
  rw [← patchLate18LLLLRRLChecked, evalRows_groupRows]

private theorem patchLate18LLLLRRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRRRIn = evalRows f patchLate18LLLLRRROut := by
  rw [← patchLate18LLLLRRRChecked, evalRows_groupRows]

private theorem patchLate18LLLLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRRIn = evalRows f patchLate18LLLLRROut := by
  rw [evalRows_bin f patchLate18LLLLRRChecked, patchLate18LLLLRROut, evalRows_append, patchLate18LLLLRRLEval, patchLate18LLLLRRREval]

private theorem patchLate18LLLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLLRIn = evalRows f patchLate18LLLLROut := by
  rw [evalRows_bin f patchLate18LLLLRChecked, patchLate18LLLLROut, evalRows_append, patchLate18LLLLRLEval, patchLate18LLLLRREval]

private theorem patchLate18LLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLLIn = evalRows f patchLate18LLLLOut := by
  rw [evalRows_bin f patchLate18LLLLChecked, patchLate18LLLLOut, evalRows_append, patchLate18LLLLLEval, patchLate18LLLLREval]

private theorem patchLate18LLLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRLLLIn = evalRows f patchLate18LLLRLLLOut := by
  rw [← patchLate18LLLRLLLChecked, evalRows_groupRows]

private theorem patchLate18LLLRLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRLLRIn = evalRows f patchLate18LLLRLLROut := by
  rw [← patchLate18LLLRLLRChecked, evalRows_groupRows]

private theorem patchLate18LLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRLLIn = evalRows f patchLate18LLLRLLOut := by
  rw [evalRows_bin f patchLate18LLLRLLChecked, patchLate18LLLRLLOut, evalRows_append, patchLate18LLLRLLLEval, patchLate18LLLRLLREval]

private theorem patchLate18LLLRLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRLRIn = evalRows f patchLate18LLLRLROut := by
  rw [← patchLate18LLLRLRChecked, evalRows_groupRows]

private theorem patchLate18LLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRLIn = evalRows f patchLate18LLLRLOut := by
  rw [evalRows_bin f patchLate18LLLRLChecked, patchLate18LLLRLOut, evalRows_append, patchLate18LLLRLLEval, patchLate18LLLRLREval]

private theorem patchLate18LLLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRLLIn = evalRows f patchLate18LLLRRLLOut := by
  rw [← patchLate18LLLRRLLChecked, evalRows_groupRows]

private theorem patchLate18LLLRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRLRLIn = evalRows f patchLate18LLLRRLRLOut := by
  rw [← patchLate18LLLRRLRLChecked, evalRows_groupRows]

private theorem patchLate18LLLRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRLRRIn = evalRows f patchLate18LLLRRLRROut := by
  rw [← patchLate18LLLRRLRRChecked, evalRows_groupRows]

private theorem patchLate18LLLRRLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRLRIn = evalRows f patchLate18LLLRRLROut := by
  rw [evalRows_bin f patchLate18LLLRRLRChecked, patchLate18LLLRRLROut, evalRows_append, patchLate18LLLRRLRLEval, patchLate18LLLRRLRREval]

private theorem patchLate18LLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRLIn = evalRows f patchLate18LLLRRLOut := by
  rw [evalRows_bin f patchLate18LLLRRLChecked, patchLate18LLLRRLOut, evalRows_append, patchLate18LLLRRLLEval, patchLate18LLLRRLREval]

private theorem patchLate18LLLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRRLIn = evalRows f patchLate18LLLRRRLOut := by
  rw [← patchLate18LLLRRRLChecked, evalRows_groupRows]

private theorem patchLate18LLLRRRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRRRIn = evalRows f patchLate18LLLRRRROut := by
  rw [← patchLate18LLLRRRRChecked, evalRows_groupRows]

private theorem patchLate18LLLRRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRRIn = evalRows f patchLate18LLLRRROut := by
  rw [evalRows_bin f patchLate18LLLRRRChecked, patchLate18LLLRRROut, evalRows_append, patchLate18LLLRRRLEval, patchLate18LLLRRRREval]

private theorem patchLate18LLLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRRIn = evalRows f patchLate18LLLRROut := by
  rw [evalRows_bin f patchLate18LLLRRChecked, patchLate18LLLRROut, evalRows_append, patchLate18LLLRRLEval, patchLate18LLLRRREval]

private theorem patchLate18LLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLLRIn = evalRows f patchLate18LLLROut := by
  rw [evalRows_bin f patchLate18LLLRChecked, patchLate18LLLROut, evalRows_append, patchLate18LLLRLEval, patchLate18LLLRREval]

private theorem patchLate18LLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLLIn = evalRows f patchLate18LLLOut := by
  rw [evalRows_bin f patchLate18LLLChecked, patchLate18LLLOut, evalRows_append, patchLate18LLLLEval, patchLate18LLLREval]

private theorem patchLate18LLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRLLLIn = evalRows f patchLate18LLRLLLOut := by
  rw [← patchLate18LLRLLLChecked, evalRows_groupRows]

private theorem patchLate18LLRLLREval (f : ℕ → ℤ) : evalRows f patchLate18LLRLLRIn = evalRows f patchLate18LLRLLROut := by
  rw [← patchLate18LLRLLRChecked, evalRows_groupRows]

private theorem patchLate18LLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRLLIn = evalRows f patchLate18LLRLLOut := by
  rw [evalRows_bin f patchLate18LLRLLChecked, patchLate18LLRLLOut, evalRows_append, patchLate18LLRLLLEval, patchLate18LLRLLREval]

private theorem patchLate18LLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRLRLIn = evalRows f patchLate18LLRLRLOut := by
  rw [← patchLate18LLRLRLChecked, evalRows_groupRows]

private theorem patchLate18LLRLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLRLRRIn = evalRows f patchLate18LLRLRROut := by
  rw [← patchLate18LLRLRRChecked, evalRows_groupRows]

private theorem patchLate18LLRLREval (f : ℕ → ℤ) : evalRows f patchLate18LLRLRIn = evalRows f patchLate18LLRLROut := by
  rw [evalRows_bin f patchLate18LLRLRChecked, patchLate18LLRLROut, evalRows_append, patchLate18LLRLRLEval, patchLate18LLRLRREval]

private theorem patchLate18LLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRLIn = evalRows f patchLate18LLRLOut := by
  rw [evalRows_bin f patchLate18LLRLChecked, patchLate18LLRLOut, evalRows_append, patchLate18LLRLLEval, patchLate18LLRLREval]

private theorem patchLate18LLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRRLLIn = evalRows f patchLate18LLRRLLOut := by
  rw [← patchLate18LLRRLLChecked, evalRows_groupRows]

private theorem patchLate18LLRRLREval (f : ℕ → ℤ) : evalRows f patchLate18LLRRLRIn = evalRows f patchLate18LLRRLROut := by
  rw [← patchLate18LLRRLRChecked, evalRows_groupRows]

private theorem patchLate18LLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRRLIn = evalRows f patchLate18LLRRLOut := by
  rw [evalRows_bin f patchLate18LLRRLChecked, patchLate18LLRRLOut, evalRows_append, patchLate18LLRRLLEval, patchLate18LLRRLREval]

private theorem patchLate18LLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LLRRRLIn = evalRows f patchLate18LLRRRLOut := by
  rw [← patchLate18LLRRRLChecked, evalRows_groupRows]

private theorem patchLate18LLRRRREval (f : ℕ → ℤ) : evalRows f patchLate18LLRRRRIn = evalRows f patchLate18LLRRRROut := by
  rw [← patchLate18LLRRRRChecked, evalRows_groupRows]

private theorem patchLate18LLRRREval (f : ℕ → ℤ) : evalRows f patchLate18LLRRRIn = evalRows f patchLate18LLRRROut := by
  rw [evalRows_bin f patchLate18LLRRRChecked, patchLate18LLRRROut, evalRows_append, patchLate18LLRRRLEval, patchLate18LLRRRREval]

private theorem patchLate18LLRREval (f : ℕ → ℤ) : evalRows f patchLate18LLRRIn = evalRows f patchLate18LLRROut := by
  rw [evalRows_bin f patchLate18LLRRChecked, patchLate18LLRROut, evalRows_append, patchLate18LLRRLEval, patchLate18LLRRREval]

private theorem patchLate18LLREval (f : ℕ → ℤ) : evalRows f patchLate18LLRIn = evalRows f patchLate18LLROut := by
  rw [evalRows_bin f patchLate18LLRChecked, patchLate18LLROut, evalRows_append, patchLate18LLRLEval, patchLate18LLRREval]

private theorem patchLate18LLEval (f : ℕ → ℤ) : evalRows f patchLate18LLIn = evalRows f patchLate18LLOut := by
  rw [evalRows_bin f patchLate18LLChecked, patchLate18LLOut, evalRows_append, patchLate18LLLEval, patchLate18LLREval]

private theorem patchLate18LRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLLLLIn = evalRows f patchLate18LRLLLLOut := by
  rw [← patchLate18LRLLLLChecked, evalRows_groupRows]

private theorem patchLate18LRLLLREval (f : ℕ → ℤ) : evalRows f patchLate18LRLLLRIn = evalRows f patchLate18LRLLLROut := by
  rw [← patchLate18LRLLLRChecked, evalRows_groupRows]

private theorem patchLate18LRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLLLIn = evalRows f patchLate18LRLLLOut := by
  rw [evalRows_bin f patchLate18LRLLLChecked, patchLate18LRLLLOut, evalRows_append, patchLate18LRLLLLEval, patchLate18LRLLLREval]

private theorem patchLate18LRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLLRLIn = evalRows f patchLate18LRLLRLOut := by
  rw [← patchLate18LRLLRLChecked, evalRows_groupRows]

private theorem patchLate18LRLLRREval (f : ℕ → ℤ) : evalRows f patchLate18LRLLRRIn = evalRows f patchLate18LRLLRROut := by
  rw [← patchLate18LRLLRRChecked, evalRows_groupRows]

private theorem patchLate18LRLLREval (f : ℕ → ℤ) : evalRows f patchLate18LRLLRIn = evalRows f patchLate18LRLLROut := by
  rw [evalRows_bin f patchLate18LRLLRChecked, patchLate18LRLLROut, evalRows_append, patchLate18LRLLRLEval, patchLate18LRLLRREval]

private theorem patchLate18LRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLLIn = evalRows f patchLate18LRLLOut := by
  rw [evalRows_bin f patchLate18LRLLChecked, patchLate18LRLLOut, evalRows_append, patchLate18LRLLLEval, patchLate18LRLLREval]

private theorem patchLate18LRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLRLLIn = evalRows f patchLate18LRLRLLOut := by
  rw [← patchLate18LRLRLLChecked, evalRows_groupRows]

private theorem patchLate18LRLRLREval (f : ℕ → ℤ) : evalRows f patchLate18LRLRLRIn = evalRows f patchLate18LRLRLROut := by
  rw [← patchLate18LRLRLRChecked, evalRows_groupRows]

private theorem patchLate18LRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLRLIn = evalRows f patchLate18LRLRLOut := by
  rw [evalRows_bin f patchLate18LRLRLChecked, patchLate18LRLRLOut, evalRows_append, patchLate18LRLRLLEval, patchLate18LRLRLREval]

private theorem patchLate18LRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLRRLIn = evalRows f patchLate18LRLRRLOut := by
  rw [← patchLate18LRLRRLChecked, evalRows_groupRows]

private theorem patchLate18LRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18LRLRRRIn = evalRows f patchLate18LRLRRROut := by
  rw [← patchLate18LRLRRRChecked, evalRows_groupRows]

private theorem patchLate18LRLRREval (f : ℕ → ℤ) : evalRows f patchLate18LRLRRIn = evalRows f patchLate18LRLRROut := by
  rw [evalRows_bin f patchLate18LRLRRChecked, patchLate18LRLRROut, evalRows_append, patchLate18LRLRRLEval, patchLate18LRLRRREval]

private theorem patchLate18LRLREval (f : ℕ → ℤ) : evalRows f patchLate18LRLRIn = evalRows f patchLate18LRLROut := by
  rw [evalRows_bin f patchLate18LRLRChecked, patchLate18LRLROut, evalRows_append, patchLate18LRLRLEval, patchLate18LRLRREval]

private theorem patchLate18LRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRLIn = evalRows f patchLate18LRLOut := by
  rw [evalRows_bin f patchLate18LRLChecked, patchLate18LRLOut, evalRows_append, patchLate18LRLLEval, patchLate18LRLREval]

private theorem patchLate18LRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRLLLIn = evalRows f patchLate18LRRLLLOut := by
  rw [← patchLate18LRRLLLChecked, evalRows_groupRows]

private theorem patchLate18LRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18LRRLLRIn = evalRows f patchLate18LRRLLROut := by
  rw [← patchLate18LRRLLRChecked, evalRows_groupRows]

private theorem patchLate18LRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRLLIn = evalRows f patchLate18LRRLLOut := by
  rw [evalRows_bin f patchLate18LRRLLChecked, patchLate18LRRLLOut, evalRows_append, patchLate18LRRLLLEval, patchLate18LRRLLREval]

private theorem patchLate18LRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRLRLIn = evalRows f patchLate18LRRLRLOut := by
  rw [← patchLate18LRRLRLChecked, evalRows_groupRows]

private theorem patchLate18LRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18LRRLRRIn = evalRows f patchLate18LRRLRROut := by
  rw [← patchLate18LRRLRRChecked, evalRows_groupRows]

private theorem patchLate18LRRLREval (f : ℕ → ℤ) : evalRows f patchLate18LRRLRIn = evalRows f patchLate18LRRLROut := by
  rw [evalRows_bin f patchLate18LRRLRChecked, patchLate18LRRLROut, evalRows_append, patchLate18LRRLRLEval, patchLate18LRRLRREval]

private theorem patchLate18LRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRLIn = evalRows f patchLate18LRRLOut := by
  rw [evalRows_bin f patchLate18LRRLChecked, patchLate18LRRLOut, evalRows_append, patchLate18LRRLLEval, patchLate18LRRLREval]

private theorem patchLate18LRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRRLLIn = evalRows f patchLate18LRRRLLOut := by
  rw [← patchLate18LRRRLLChecked, evalRows_groupRows]

private theorem patchLate18LRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18LRRRLRIn = evalRows f patchLate18LRRRLROut := by
  rw [← patchLate18LRRRLRChecked, evalRows_groupRows]

private theorem patchLate18LRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRRLIn = evalRows f patchLate18LRRRLOut := by
  rw [evalRows_bin f patchLate18LRRRLChecked, patchLate18LRRRLOut, evalRows_append, patchLate18LRRRLLEval, patchLate18LRRRLREval]

private theorem patchLate18LRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18LRRRRLIn = evalRows f patchLate18LRRRRLOut := by
  rw [← patchLate18LRRRRLChecked, evalRows_groupRows]

private theorem patchLate18LRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18LRRRRRIn = evalRows f patchLate18LRRRRROut := by
  rw [← patchLate18LRRRRRChecked, evalRows_groupRows]

private theorem patchLate18LRRRREval (f : ℕ → ℤ) : evalRows f patchLate18LRRRRIn = evalRows f patchLate18LRRRROut := by
  rw [evalRows_bin f patchLate18LRRRRChecked, patchLate18LRRRROut, evalRows_append, patchLate18LRRRRLEval, patchLate18LRRRRREval]

private theorem patchLate18LRRREval (f : ℕ → ℤ) : evalRows f patchLate18LRRRIn = evalRows f patchLate18LRRROut := by
  rw [evalRows_bin f patchLate18LRRRChecked, patchLate18LRRROut, evalRows_append, patchLate18LRRRLEval, patchLate18LRRRREval]

private theorem patchLate18LRREval (f : ℕ → ℤ) : evalRows f patchLate18LRRIn = evalRows f patchLate18LRROut := by
  rw [evalRows_bin f patchLate18LRRChecked, patchLate18LRROut, evalRows_append, patchLate18LRRLEval, patchLate18LRRREval]

private theorem patchLate18LREval (f : ℕ → ℤ) : evalRows f patchLate18LRIn = evalRows f patchLate18LROut := by
  rw [evalRows_bin f patchLate18LRChecked, patchLate18LROut, evalRows_append, patchLate18LRLEval, patchLate18LRREval]

private theorem patchLate18LEval (f : ℕ → ℤ) : evalRows f patchLate18LIn = evalRows f patchLate18LOut := by
  rw [evalRows_bin f patchLate18LChecked, patchLate18LOut, evalRows_append, patchLate18LLEval, patchLate18LREval]

private theorem patchLate18RLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLLLLIn = evalRows f patchLate18RLLLLLOut := by
  rw [← patchLate18RLLLLLChecked, evalRows_groupRows]

private theorem patchLate18RLLLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLLLRIn = evalRows f patchLate18RLLLLROut := by
  rw [← patchLate18RLLLLRChecked, evalRows_groupRows]

private theorem patchLate18RLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLLLIn = evalRows f patchLate18RLLLLOut := by
  rw [evalRows_bin f patchLate18RLLLLChecked, patchLate18RLLLLOut, evalRows_append, patchLate18RLLLLLEval, patchLate18RLLLLREval]

private theorem patchLate18RLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLLRLIn = evalRows f patchLate18RLLLRLOut := by
  rw [← patchLate18RLLLRLChecked, evalRows_groupRows]

private theorem patchLate18RLLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLLLRRIn = evalRows f patchLate18RLLLRROut := by
  rw [← patchLate18RLLLRRChecked, evalRows_groupRows]

private theorem patchLate18RLLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLLRIn = evalRows f patchLate18RLLLROut := by
  rw [evalRows_bin f patchLate18RLLLRChecked, patchLate18RLLLROut, evalRows_append, patchLate18RLLLRLEval, patchLate18RLLLRREval]

private theorem patchLate18RLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLLIn = evalRows f patchLate18RLLLOut := by
  rw [evalRows_bin f patchLate18RLLLChecked, patchLate18RLLLOut, evalRows_append, patchLate18RLLLLEval, patchLate18RLLLREval]

private theorem patchLate18RLLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLLLIn = evalRows f patchLate18RLLRLLLOut := by
  rw [← patchLate18RLLRLLLChecked, evalRows_groupRows]

private theorem patchLate18RLLRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLLRIn = evalRows f patchLate18RLLRLLROut := by
  rw [← patchLate18RLLRLLRChecked, evalRows_groupRows]

private theorem patchLate18RLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLLIn = evalRows f patchLate18RLLRLLOut := by
  rw [evalRows_bin f patchLate18RLLRLLChecked, patchLate18RLLRLLOut, evalRows_append, patchLate18RLLRLLLEval, patchLate18RLLRLLREval]

private theorem patchLate18RLLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLRLIn = evalRows f patchLate18RLLRLRLOut := by
  rw [← patchLate18RLLRLRLChecked, evalRows_groupRows]

private theorem patchLate18RLLRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLRRIn = evalRows f patchLate18RLLRLRROut := by
  rw [← patchLate18RLLRLRRChecked, evalRows_groupRows]

private theorem patchLate18RLLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLRIn = evalRows f patchLate18RLLRLROut := by
  rw [evalRows_bin f patchLate18RLLRLRChecked, patchLate18RLLRLROut, evalRows_append, patchLate18RLLRLRLEval, patchLate18RLLRLRREval]

private theorem patchLate18RLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRLIn = evalRows f patchLate18RLLRLOut := by
  rw [evalRows_bin f patchLate18RLLRLChecked, patchLate18RLLRLOut, evalRows_append, patchLate18RLLRLLEval, patchLate18RLLRLREval]

private theorem patchLate18RLLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRLLIn = evalRows f patchLate18RLLRRLLOut := by
  rw [← patchLate18RLLRRLLChecked, evalRows_groupRows]

private theorem patchLate18RLLRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRLRIn = evalRows f patchLate18RLLRRLROut := by
  rw [← patchLate18RLLRRLRChecked, evalRows_groupRows]

private theorem patchLate18RLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRLIn = evalRows f patchLate18RLLRRLOut := by
  rw [evalRows_bin f patchLate18RLLRRLChecked, patchLate18RLLRRLOut, evalRows_append, patchLate18RLLRRLLEval, patchLate18RLLRRLREval]

private theorem patchLate18RLLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRRLIn = evalRows f patchLate18RLLRRRLOut := by
  rw [← patchLate18RLLRRRLChecked, evalRows_groupRows]

private theorem patchLate18RLLRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRRRIn = evalRows f patchLate18RLLRRRROut := by
  rw [← patchLate18RLLRRRRChecked, evalRows_groupRows]

private theorem patchLate18RLLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRRIn = evalRows f patchLate18RLLRRROut := by
  rw [evalRows_bin f patchLate18RLLRRRChecked, patchLate18RLLRRROut, evalRows_append, patchLate18RLLRRRLEval, patchLate18RLLRRRREval]

private theorem patchLate18RLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRRIn = evalRows f patchLate18RLLRROut := by
  rw [evalRows_bin f patchLate18RLLRRChecked, patchLate18RLLRROut, evalRows_append, patchLate18RLLRRLEval, patchLate18RLLRRREval]

private theorem patchLate18RLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLLRIn = evalRows f patchLate18RLLROut := by
  rw [evalRows_bin f patchLate18RLLRChecked, patchLate18RLLROut, evalRows_append, patchLate18RLLRLEval, patchLate18RLLRREval]

private theorem patchLate18RLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLLIn = evalRows f patchLate18RLLOut := by
  rw [evalRows_bin f patchLate18RLLChecked, patchLate18RLLOut, evalRows_append, patchLate18RLLLEval, patchLate18RLLREval]

private theorem patchLate18RLRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLLLIn = evalRows f patchLate18RLRLLLLOut := by
  rw [← patchLate18RLRLLLLChecked, evalRows_groupRows]

private theorem patchLate18RLRLLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLLRIn = evalRows f patchLate18RLRLLLROut := by
  rw [← patchLate18RLRLLLRChecked, evalRows_groupRows]

private theorem patchLate18RLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLLIn = evalRows f patchLate18RLRLLLOut := by
  rw [evalRows_bin f patchLate18RLRLLLChecked, patchLate18RLRLLLOut, evalRows_append, patchLate18RLRLLLLEval, patchLate18RLRLLLREval]

private theorem patchLate18RLRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLRLIn = evalRows f patchLate18RLRLLRLOut := by
  rw [← patchLate18RLRLLRLChecked, evalRows_groupRows]

private theorem patchLate18RLRLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLRRIn = evalRows f patchLate18RLRLLRROut := by
  rw [← patchLate18RLRLLRRChecked, evalRows_groupRows]

private theorem patchLate18RLRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLRIn = evalRows f patchLate18RLRLLROut := by
  rw [evalRows_bin f patchLate18RLRLLRChecked, patchLate18RLRLLROut, evalRows_append, patchLate18RLRLLRLEval, patchLate18RLRLLRREval]

private theorem patchLate18RLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLLIn = evalRows f patchLate18RLRLLOut := by
  rw [evalRows_bin f patchLate18RLRLLChecked, patchLate18RLRLLOut, evalRows_append, patchLate18RLRLLLEval, patchLate18RLRLLREval]

private theorem patchLate18RLRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRLLIn = evalRows f patchLate18RLRLRLLOut := by
  rw [← patchLate18RLRLRLLChecked, evalRows_groupRows]

private theorem patchLate18RLRLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRLRIn = evalRows f patchLate18RLRLRLROut := by
  rw [← patchLate18RLRLRLRChecked, evalRows_groupRows]

private theorem patchLate18RLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRLIn = evalRows f patchLate18RLRLRLOut := by
  rw [evalRows_bin f patchLate18RLRLRLChecked, patchLate18RLRLRLOut, evalRows_append, patchLate18RLRLRLLEval, patchLate18RLRLRLREval]

private theorem patchLate18RLRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRRLIn = evalRows f patchLate18RLRLRRLOut := by
  rw [← patchLate18RLRLRRLChecked, evalRows_groupRows]

private theorem patchLate18RLRLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRRRLIn = evalRows f patchLate18RLRLRRRLOut := by
  rw [← patchLate18RLRLRRRLChecked, evalRows_groupRows]

private theorem patchLate18RLRLRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRRRRIn = evalRows f patchLate18RLRLRRRROut := by
  rw [← patchLate18RLRLRRRRChecked, evalRows_groupRows]

private theorem patchLate18RLRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRRRIn = evalRows f patchLate18RLRLRRROut := by
  rw [evalRows_bin f patchLate18RLRLRRRChecked, patchLate18RLRLRRROut, evalRows_append, patchLate18RLRLRRRLEval, patchLate18RLRLRRRREval]

private theorem patchLate18RLRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRRIn = evalRows f patchLate18RLRLRROut := by
  rw [evalRows_bin f patchLate18RLRLRRChecked, patchLate18RLRLRROut, evalRows_append, patchLate18RLRLRRLEval, patchLate18RLRLRRREval]

private theorem patchLate18RLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRLRIn = evalRows f patchLate18RLRLROut := by
  rw [evalRows_bin f patchLate18RLRLRChecked, patchLate18RLRLROut, evalRows_append, patchLate18RLRLRLEval, patchLate18RLRLRREval]

private theorem patchLate18RLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRLIn = evalRows f patchLate18RLRLOut := by
  rw [evalRows_bin f patchLate18RLRLChecked, patchLate18RLRLOut, evalRows_append, patchLate18RLRLLEval, patchLate18RLRLREval]

private theorem patchLate18RLRRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLLLIn = evalRows f patchLate18RLRRLLLLOut := by
  rw [← patchLate18RLRRLLLLChecked, evalRows_groupRows]

private theorem patchLate18RLRRLLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLLRIn = evalRows f patchLate18RLRRLLLROut := by
  rw [← patchLate18RLRRLLLRChecked, evalRows_groupRows]

private theorem patchLate18RLRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLLIn = evalRows f patchLate18RLRRLLLOut := by
  rw [evalRows_bin f patchLate18RLRRLLLChecked, patchLate18RLRRLLLOut, evalRows_append, patchLate18RLRRLLLLEval, patchLate18RLRRLLLREval]

private theorem patchLate18RLRRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLRLIn = evalRows f patchLate18RLRRLLRLOut := by
  rw [← patchLate18RLRRLLRLChecked, evalRows_groupRows]

private theorem patchLate18RLRRLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLRRIn = evalRows f patchLate18RLRRLLRROut := by
  rw [← patchLate18RLRRLLRRChecked, evalRows_groupRows]

private theorem patchLate18RLRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLRIn = evalRows f patchLate18RLRRLLROut := by
  rw [evalRows_bin f patchLate18RLRRLLRChecked, patchLate18RLRRLLROut, evalRows_append, patchLate18RLRRLLRLEval, patchLate18RLRRLLRREval]

private theorem patchLate18RLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLLIn = evalRows f patchLate18RLRRLLOut := by
  rw [evalRows_bin f patchLate18RLRRLLChecked, patchLate18RLRRLLOut, evalRows_append, patchLate18RLRRLLLEval, patchLate18RLRRLLREval]

private theorem patchLate18RLRRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRLLIn = evalRows f patchLate18RLRRLRLLOut := by
  rw [← patchLate18RLRRLRLLChecked, evalRows_groupRows]

private theorem patchLate18RLRRLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRLRIn = evalRows f patchLate18RLRRLRLROut := by
  rw [← patchLate18RLRRLRLRChecked, evalRows_groupRows]

private theorem patchLate18RLRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRLIn = evalRows f patchLate18RLRRLRLOut := by
  rw [evalRows_bin f patchLate18RLRRLRLChecked, patchLate18RLRRLRLOut, evalRows_append, patchLate18RLRRLRLLEval, patchLate18RLRRLRLREval]

private theorem patchLate18RLRRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRRLIn = evalRows f patchLate18RLRRLRRLOut := by
  rw [← patchLate18RLRRLRRLChecked, evalRows_groupRows]

private theorem patchLate18RLRRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRRRIn = evalRows f patchLate18RLRRLRRROut := by
  rw [← patchLate18RLRRLRRRChecked, evalRows_groupRows]

private theorem patchLate18RLRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRRIn = evalRows f patchLate18RLRRLRROut := by
  rw [evalRows_bin f patchLate18RLRRLRRChecked, patchLate18RLRRLRROut, evalRows_append, patchLate18RLRRLRRLEval, patchLate18RLRRLRRREval]

private theorem patchLate18RLRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLRIn = evalRows f patchLate18RLRRLROut := by
  rw [evalRows_bin f patchLate18RLRRLRChecked, patchLate18RLRRLROut, evalRows_append, patchLate18RLRRLRLEval, patchLate18RLRRLRREval]

private theorem patchLate18RLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRLIn = evalRows f patchLate18RLRRLOut := by
  rw [evalRows_bin f patchLate18RLRRLChecked, patchLate18RLRRLOut, evalRows_append, patchLate18RLRRLLEval, patchLate18RLRRLREval]

private theorem patchLate18RLRRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLLLIn = evalRows f patchLate18RLRRRLLLOut := by
  rw [← patchLate18RLRRRLLLChecked, evalRows_groupRows]

private theorem patchLate18RLRRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLLRIn = evalRows f patchLate18RLRRRLLROut := by
  rw [← patchLate18RLRRRLLRChecked, evalRows_groupRows]

private theorem patchLate18RLRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLLIn = evalRows f patchLate18RLRRRLLOut := by
  rw [evalRows_bin f patchLate18RLRRRLLChecked, patchLate18RLRRRLLOut, evalRows_append, patchLate18RLRRRLLLEval, patchLate18RLRRRLLREval]

private theorem patchLate18RLRRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLRLIn = evalRows f patchLate18RLRRRLRLOut := by
  rw [← patchLate18RLRRRLRLChecked, evalRows_groupRows]

private theorem patchLate18RLRRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLRRIn = evalRows f patchLate18RLRRRLRROut := by
  rw [← patchLate18RLRRRLRRChecked, evalRows_groupRows]

private theorem patchLate18RLRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLRIn = evalRows f patchLate18RLRRRLROut := by
  rw [evalRows_bin f patchLate18RLRRRLRChecked, patchLate18RLRRRLROut, evalRows_append, patchLate18RLRRRLRLEval, patchLate18RLRRRLRREval]

private theorem patchLate18RLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRLIn = evalRows f patchLate18RLRRRLOut := by
  rw [evalRows_bin f patchLate18RLRRRLChecked, patchLate18RLRRRLOut, evalRows_append, patchLate18RLRRRLLEval, patchLate18RLRRRLREval]

private theorem patchLate18RLRRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRRLLIn = evalRows f patchLate18RLRRRRLLOut := by
  rw [← patchLate18RLRRRRLLChecked, evalRows_groupRows]

private theorem patchLate18RLRRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRRLRIn = evalRows f patchLate18RLRRRRLROut := by
  rw [← patchLate18RLRRRRLRChecked, evalRows_groupRows]

private theorem patchLate18RLRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRRLIn = evalRows f patchLate18RLRRRRLOut := by
  rw [evalRows_bin f patchLate18RLRRRRLChecked, patchLate18RLRRRRLOut, evalRows_append, patchLate18RLRRRRLLEval, patchLate18RLRRRRLREval]

private theorem patchLate18RLRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRRRIn = evalRows f patchLate18RLRRRRROut := by
  rw [← patchLate18RLRRRRRChecked, evalRows_groupRows]

private theorem patchLate18RLRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRRIn = evalRows f patchLate18RLRRRROut := by
  rw [evalRows_bin f patchLate18RLRRRRChecked, patchLate18RLRRRROut, evalRows_append, patchLate18RLRRRRLEval, patchLate18RLRRRRREval]

private theorem patchLate18RLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRRIn = evalRows f patchLate18RLRRROut := by
  rw [evalRows_bin f patchLate18RLRRRChecked, patchLate18RLRRROut, evalRows_append, patchLate18RLRRRLEval, patchLate18RLRRRREval]

private theorem patchLate18RLRREval (f : ℕ → ℤ) : evalRows f patchLate18RLRRIn = evalRows f patchLate18RLRROut := by
  rw [evalRows_bin f patchLate18RLRRChecked, patchLate18RLRROut, evalRows_append, patchLate18RLRRLEval, patchLate18RLRRREval]

private theorem patchLate18RLREval (f : ℕ → ℤ) : evalRows f patchLate18RLRIn = evalRows f patchLate18RLROut := by
  rw [evalRows_bin f patchLate18RLRChecked, patchLate18RLROut, evalRows_append, patchLate18RLRLEval, patchLate18RLRREval]

private theorem patchLate18RLEval (f : ℕ → ℤ) : evalRows f patchLate18RLIn = evalRows f patchLate18RLOut := by
  rw [evalRows_bin f patchLate18RLChecked, patchLate18RLOut, evalRows_append, patchLate18RLLEval, patchLate18RLREval]

private theorem patchLate18RRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLLLLIn = evalRows f patchLate18RRLLLLOut := by
  rw [← patchLate18RRLLLLChecked, evalRows_groupRows]

private theorem patchLate18RRLLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRLLLRIn = evalRows f patchLate18RRLLLROut := by
  rw [← patchLate18RRLLLRChecked, evalRows_groupRows]

private theorem patchLate18RRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLLLIn = evalRows f patchLate18RRLLLOut := by
  rw [evalRows_bin f patchLate18RRLLLChecked, patchLate18RRLLLOut, evalRows_append, patchLate18RRLLLLEval, patchLate18RRLLLREval]

private theorem patchLate18RRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLLRLIn = evalRows f patchLate18RRLLRLOut := by
  rw [← patchLate18RRLLRLChecked, evalRows_groupRows]

private theorem patchLate18RRLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRLLRRIn = evalRows f patchLate18RRLLRROut := by
  rw [← patchLate18RRLLRRChecked, evalRows_groupRows]

private theorem patchLate18RRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRLLRIn = evalRows f patchLate18RRLLROut := by
  rw [evalRows_bin f patchLate18RRLLRChecked, patchLate18RRLLROut, evalRows_append, patchLate18RRLLRLEval, patchLate18RRLLRREval]

private theorem patchLate18RRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLLIn = evalRows f patchLate18RRLLOut := by
  rw [evalRows_bin f patchLate18RRLLChecked, patchLate18RRLLOut, evalRows_append, patchLate18RRLLLEval, patchLate18RRLLREval]

private theorem patchLate18RRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLRLLIn = evalRows f patchLate18RRLRLLOut := by
  rw [← patchLate18RRLRLLChecked, evalRows_groupRows]

private theorem patchLate18RRLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRLRLRIn = evalRows f patchLate18RRLRLROut := by
  rw [← patchLate18RRLRLRChecked, evalRows_groupRows]

private theorem patchLate18RRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLRLIn = evalRows f patchLate18RRLRLOut := by
  rw [evalRows_bin f patchLate18RRLRLChecked, patchLate18RRLRLOut, evalRows_append, patchLate18RRLRLLEval, patchLate18RRLRLREval]

private theorem patchLate18RRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLRRLIn = evalRows f patchLate18RRLRRLOut := by
  rw [← patchLate18RRLRRLChecked, evalRows_groupRows]

private theorem patchLate18RRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRLRRRIn = evalRows f patchLate18RRLRRROut := by
  rw [← patchLate18RRLRRRChecked, evalRows_groupRows]

private theorem patchLate18RRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRLRRIn = evalRows f patchLate18RRLRROut := by
  rw [evalRows_bin f patchLate18RRLRRChecked, patchLate18RRLRROut, evalRows_append, patchLate18RRLRRLEval, patchLate18RRLRRREval]

private theorem patchLate18RRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRLRIn = evalRows f patchLate18RRLROut := by
  rw [evalRows_bin f patchLate18RRLRChecked, patchLate18RRLROut, evalRows_append, patchLate18RRLRLEval, patchLate18RRLRREval]

private theorem patchLate18RRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRLIn = evalRows f patchLate18RRLOut := by
  rw [evalRows_bin f patchLate18RRLChecked, patchLate18RRLOut, evalRows_append, patchLate18RRLLEval, patchLate18RRLREval]

private theorem patchLate18RRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRLLLIn = evalRows f patchLate18RRRLLLOut := by
  rw [← patchLate18RRRLLLChecked, evalRows_groupRows]

private theorem patchLate18RRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRLLRIn = evalRows f patchLate18RRRLLROut := by
  rw [← patchLate18RRRLLRChecked, evalRows_groupRows]

private theorem patchLate18RRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRLLIn = evalRows f patchLate18RRRLLOut := by
  rw [evalRows_bin f patchLate18RRRLLChecked, patchLate18RRRLLOut, evalRows_append, patchLate18RRRLLLEval, patchLate18RRRLLREval]

private theorem patchLate18RRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRLRLIn = evalRows f patchLate18RRRLRLOut := by
  rw [← patchLate18RRRLRLChecked, evalRows_groupRows]

private theorem patchLate18RRRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRLRRLIn = evalRows f patchLate18RRRLRRLOut := by
  rw [← patchLate18RRRLRRLChecked, evalRows_groupRows]

private theorem patchLate18RRRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRLRRRIn = evalRows f patchLate18RRRLRRROut := by
  rw [← patchLate18RRRLRRRChecked, evalRows_groupRows]

private theorem patchLate18RRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRLRRIn = evalRows f patchLate18RRRLRROut := by
  rw [evalRows_bin f patchLate18RRRLRRChecked, patchLate18RRRLRROut, evalRows_append, patchLate18RRRLRRLEval, patchLate18RRRLRRREval]

private theorem patchLate18RRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRLRIn = evalRows f patchLate18RRRLROut := by
  rw [evalRows_bin f patchLate18RRRLRChecked, patchLate18RRRLROut, evalRows_append, patchLate18RRRLRLEval, patchLate18RRRLRREval]

private theorem patchLate18RRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRLIn = evalRows f patchLate18RRRLOut := by
  rw [evalRows_bin f patchLate18RRRLChecked, patchLate18RRRLOut, evalRows_append, patchLate18RRRLLEval, patchLate18RRRLREval]

private theorem patchLate18RRRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLLLIn = evalRows f patchLate18RRRRLLLOut := by
  rw [← patchLate18RRRRLLLChecked, evalRows_groupRows]

private theorem patchLate18RRRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLLRIn = evalRows f patchLate18RRRRLLROut := by
  rw [← patchLate18RRRRLLRChecked, evalRows_groupRows]

private theorem patchLate18RRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLLIn = evalRows f patchLate18RRRRLLOut := by
  rw [evalRows_bin f patchLate18RRRRLLChecked, patchLate18RRRRLLOut, evalRows_append, patchLate18RRRRLLLEval, patchLate18RRRRLLREval]

private theorem patchLate18RRRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLRLIn = evalRows f patchLate18RRRRLRLOut := by
  rw [← patchLate18RRRRLRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLRRIn = evalRows f patchLate18RRRRLRROut := by
  rw [← patchLate18RRRRLRRChecked, evalRows_groupRows]

private theorem patchLate18RRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLRIn = evalRows f patchLate18RRRRLROut := by
  rw [evalRows_bin f patchLate18RRRRLRChecked, patchLate18RRRRLROut, evalRows_append, patchLate18RRRRLRLEval, patchLate18RRRRLRREval]

private theorem patchLate18RRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRLIn = evalRows f patchLate18RRRRLOut := by
  rw [evalRows_bin f patchLate18RRRRLChecked, patchLate18RRRRLOut, evalRows_append, patchLate18RRRRLLEval, patchLate18RRRRLREval]

private theorem patchLate18RRRRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLLLIn = evalRows f patchLate18RRRRRLLLOut := by
  rw [← patchLate18RRRRRLLLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLLRLIn = evalRows f patchLate18RRRRRLLRLOut := by
  rw [← patchLate18RRRRRLLRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLLRRIn = evalRows f patchLate18RRRRRLLRROut := by
  rw [← patchLate18RRRRRLLRRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLLRIn = evalRows f patchLate18RRRRRLLROut := by
  rw [evalRows_bin f patchLate18RRRRRLLRChecked, patchLate18RRRRRLLROut, evalRows_append, patchLate18RRRRRLLRLEval, patchLate18RRRRRLLRREval]

private theorem patchLate18RRRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLLIn = evalRows f patchLate18RRRRRLLOut := by
  rw [evalRows_bin f patchLate18RRRRRLLChecked, patchLate18RRRRRLLOut, evalRows_append, patchLate18RRRRRLLLEval, patchLate18RRRRRLLREval]

private theorem patchLate18RRRRRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRLLIn = evalRows f patchLate18RRRRRLRLLOut := by
  rw [← patchLate18RRRRRLRLLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRLRIn = evalRows f patchLate18RRRRRLRLROut := by
  rw [← patchLate18RRRRRLRLRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRLIn = evalRows f patchLate18RRRRRLRLOut := by
  rw [evalRows_bin f patchLate18RRRRRLRLChecked, patchLate18RRRRRLRLOut, evalRows_append, patchLate18RRRRRLRLLEval, patchLate18RRRRRLRLREval]

private theorem patchLate18RRRRRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRRLIn = evalRows f patchLate18RRRRRLRRLOut := by
  rw [← patchLate18RRRRRLRRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRRRIn = evalRows f patchLate18RRRRRLRRROut := by
  rw [← patchLate18RRRRRLRRRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRRIn = evalRows f patchLate18RRRRRLRROut := by
  rw [evalRows_bin f patchLate18RRRRRLRRChecked, patchLate18RRRRRLRROut, evalRows_append, patchLate18RRRRRLRRLEval, patchLate18RRRRRLRRREval]

private theorem patchLate18RRRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLRIn = evalRows f patchLate18RRRRRLROut := by
  rw [evalRows_bin f patchLate18RRRRRLRChecked, patchLate18RRRRRLROut, evalRows_append, patchLate18RRRRRLRLEval, patchLate18RRRRRLRREval]

private theorem patchLate18RRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRLIn = evalRows f patchLate18RRRRRLOut := by
  rw [evalRows_bin f patchLate18RRRRRLChecked, patchLate18RRRRRLOut, evalRows_append, patchLate18RRRRRLLEval, patchLate18RRRRRLREval]

private theorem patchLate18RRRRRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLLLIn = evalRows f patchLate18RRRRRRLLLOut := by
  rw [← patchLate18RRRRRRLLLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRLLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLLRIn = evalRows f patchLate18RRRRRRLLROut := by
  rw [← patchLate18RRRRRRLLRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLLIn = evalRows f patchLate18RRRRRRLLOut := by
  rw [evalRows_bin f patchLate18RRRRRRLLChecked, patchLate18RRRRRRLLOut, evalRows_append, patchLate18RRRRRRLLLEval, patchLate18RRRRRRLLREval]

private theorem patchLate18RRRRRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLRLIn = evalRows f patchLate18RRRRRRLRLOut := by
  rw [← patchLate18RRRRRRLRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRLRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLRRIn = evalRows f patchLate18RRRRRRLRROut := by
  rw [← patchLate18RRRRRRLRRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLRIn = evalRows f patchLate18RRRRRRLROut := by
  rw [evalRows_bin f patchLate18RRRRRRLRChecked, patchLate18RRRRRRLROut, evalRows_append, patchLate18RRRRRRLRLEval, patchLate18RRRRRRLRREval]

private theorem patchLate18RRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRLIn = evalRows f patchLate18RRRRRRLOut := by
  rw [evalRows_bin f patchLate18RRRRRRLChecked, patchLate18RRRRRRLOut, evalRows_append, patchLate18RRRRRRLLEval, patchLate18RRRRRRLREval]

private theorem patchLate18RRRRRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRLLIn = evalRows f patchLate18RRRRRRRLLOut := by
  rw [← patchLate18RRRRRRRLLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRRLREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRLRIn = evalRows f patchLate18RRRRRRRLROut := by
  rw [← patchLate18RRRRRRRLRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRLIn = evalRows f patchLate18RRRRRRRLOut := by
  rw [evalRows_bin f patchLate18RRRRRRRLChecked, patchLate18RRRRRRRLOut, evalRows_append, patchLate18RRRRRRRLLEval, patchLate18RRRRRRRLREval]

private theorem patchLate18RRRRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRRLIn = evalRows f patchLate18RRRRRRRRLOut := by
  rw [← patchLate18RRRRRRRRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRRRLIn = evalRows f patchLate18RRRRRRRRRLOut := by
  rw [← patchLate18RRRRRRRRRLChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRRRRIn = evalRows f patchLate18RRRRRRRRRROut := by
  rw [← patchLate18RRRRRRRRRRChecked, evalRows_groupRows]

private theorem patchLate18RRRRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRRRIn = evalRows f patchLate18RRRRRRRRROut := by
  rw [evalRows_bin f patchLate18RRRRRRRRRChecked, patchLate18RRRRRRRRROut, evalRows_append, patchLate18RRRRRRRRRLEval, patchLate18RRRRRRRRRREval]

private theorem patchLate18RRRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRRIn = evalRows f patchLate18RRRRRRRROut := by
  rw [evalRows_bin f patchLate18RRRRRRRRChecked, patchLate18RRRRRRRROut, evalRows_append, patchLate18RRRRRRRRLEval, patchLate18RRRRRRRRREval]

private theorem patchLate18RRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRRIn = evalRows f patchLate18RRRRRRROut := by
  rw [evalRows_bin f patchLate18RRRRRRRChecked, patchLate18RRRRRRROut, evalRows_append, patchLate18RRRRRRRLEval, patchLate18RRRRRRRREval]

private theorem patchLate18RRRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRRIn = evalRows f patchLate18RRRRRROut := by
  rw [evalRows_bin f patchLate18RRRRRRChecked, patchLate18RRRRRROut, evalRows_append, patchLate18RRRRRRLEval, patchLate18RRRRRRREval]

private theorem patchLate18RRRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRRIn = evalRows f patchLate18RRRRROut := by
  rw [evalRows_bin f patchLate18RRRRRChecked, patchLate18RRRRROut, evalRows_append, patchLate18RRRRRLEval, patchLate18RRRRRREval]

private theorem patchLate18RRRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRRIn = evalRows f patchLate18RRRROut := by
  rw [evalRows_bin f patchLate18RRRRChecked, patchLate18RRRROut, evalRows_append, patchLate18RRRRLEval, patchLate18RRRRREval]

private theorem patchLate18RRREval (f : ℕ → ℤ) : evalRows f patchLate18RRRIn = evalRows f patchLate18RRROut := by
  rw [evalRows_bin f patchLate18RRRChecked, patchLate18RRROut, evalRows_append, patchLate18RRRLEval, patchLate18RRRREval]

private theorem patchLate18RREval (f : ℕ → ℤ) : evalRows f patchLate18RRIn = evalRows f patchLate18RROut := by
  rw [evalRows_bin f patchLate18RRChecked, patchLate18RROut, evalRows_append, patchLate18RRLEval, patchLate18RRREval]

private theorem patchLate18REval (f : ℕ → ℤ) : evalRows f patchLate18RIn = evalRows f patchLate18ROut := by
  rw [evalRows_bin f patchLate18RChecked, patchLate18ROut, evalRows_append, patchLate18RLEval, patchLate18RREval]

private theorem patchLate18Eval (f : ℕ → ℤ) : evalRows f patchLate18In = evalRows f patchLate18Out := by
  rw [evalRows_bin f patchLate18Checked, patchLate18Out, evalRows_append, patchLate18LEval, patchLate18REval]

theorem patchStage_step18_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (7, 9) patchStage18) = evalRows f patchStage19 := by
  rw [edgeCases, patchLate18Map, ← patchLate18Target]
  exact patchLate18Eval f

end FiveMinus.Certificate
