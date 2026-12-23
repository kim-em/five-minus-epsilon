module

public import FiveMinus.CertificatePatchLate17Map00
public import FiveMinus.CertificatePatchLate17Map16
public import FiveMinus.CertificatePatchLate17Map32
public import FiveMinus.CertificatePatchLate17Bin00
public import FiveMinus.CertificatePatchLate17Bin01
public import FiveMinus.CertificatePatchLate17Bin02
public import FiveMinus.CertificatePatchLate17Bin03
public import FiveMinus.CertificatePatchLate17Bin04
public import FiveMinus.CertificatePatchLate17Bin05
public import FiveMinus.CertificatePatchLate17Bin06
public import FiveMinus.CertificatePatchLate17Bin07
public import FiveMinus.CertificatePatchLate17Bin08
public import FiveMinus.CertificatePatchLate17Bin09
public import FiveMinus.CertificatePatchLate17Bin10
public import FiveMinus.CertificatePatchLate17Bin11
public import FiveMinus.CertificatePatchLate17Bin12
public import FiveMinus.CertificatePatchLate17Bin13
public import FiveMinus.CertificatePatchLate17Bin14
public import FiveMinus.CertificatePatchLate17Bin15
public import FiveMinus.CertificatePatchLate17Bin16
public import FiveMinus.CertificatePatchLate17Bin17
public import FiveMinus.CertificatePatchLate17Result

@[expose] public section

/-! Soundness of a checked patch coefficient transition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem patchLate17Map : patchStage17.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2)) = patchLate17Mapped := by
  simp only [patchStage17, patchLate17Mapped, List.map_append,
    patchLate17MapEq0,
    patchLate17MapEq1,
    patchLate17MapEq2,
    patchLate17MapEq3,
    patchLate17MapEq4,
    patchLate17MapEq5,
    patchLate17MapEq6,
    patchLate17MapEq7,
    patchLate17MapEq8,
    patchLate17MapEq9,
    patchLate17MapEq10,
    patchLate17MapEq11,
    patchLate17MapEq12,
    patchLate17MapEq13,
    patchLate17MapEq14,
    patchLate17MapEq15,
    patchLate17MapEq16,
    patchLate17MapEq17,
    patchLate17MapEq18,
    patchLate17MapEq19,
    patchLate17MapEq20,
    patchLate17MapEq21,
    patchLate17MapEq22,
    patchLate17MapEq23,
    patchLate17MapEq24,
    patchLate17MapEq25,
    patchLate17MapEq26,
    patchLate17MapEq27,
    patchLate17MapEq28,
    patchLate17MapEq29,
    patchLate17MapEq30,
    patchLate17MapEq31,
    patchLate17MapEq32,
    patchLate17MapEq33,
    patchLate17MapEq34,
    patchLate17MapEq35,
  ]

private theorem patchLate17LLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLLLLIn = evalRows f patchLate17LLLLLLOut := by
  rw [← patchLate17LLLLLLChecked, evalRows_groupRows]

private theorem patchLate17LLLLLREval (f : ℕ → ℤ) : evalRows f patchLate17LLLLLRIn = evalRows f patchLate17LLLLLROut := by
  rw [← patchLate17LLLLLRChecked, evalRows_groupRows]

private theorem patchLate17LLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLLLIn = evalRows f patchLate17LLLLLOut := by
  rw [evalRows_bin f patchLate17LLLLLChecked, patchLate17LLLLLOut, evalRows_append, patchLate17LLLLLLEval, patchLate17LLLLLREval]

private theorem patchLate17LLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLLRLIn = evalRows f patchLate17LLLLRLOut := by
  rw [← patchLate17LLLLRLChecked, evalRows_groupRows]

private theorem patchLate17LLLLRREval (f : ℕ → ℤ) : evalRows f patchLate17LLLLRRIn = evalRows f patchLate17LLLLRROut := by
  rw [← patchLate17LLLLRRChecked, evalRows_groupRows]

private theorem patchLate17LLLLREval (f : ℕ → ℤ) : evalRows f patchLate17LLLLRIn = evalRows f patchLate17LLLLROut := by
  rw [evalRows_bin f patchLate17LLLLRChecked, patchLate17LLLLROut, evalRows_append, patchLate17LLLLRLEval, patchLate17LLLLRREval]

private theorem patchLate17LLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLLIn = evalRows f patchLate17LLLLOut := by
  rw [evalRows_bin f patchLate17LLLLChecked, patchLate17LLLLOut, evalRows_append, patchLate17LLLLLEval, patchLate17LLLLREval]

private theorem patchLate17LLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLRLLIn = evalRows f patchLate17LLLRLLOut := by
  rw [← patchLate17LLLRLLChecked, evalRows_groupRows]

private theorem patchLate17LLLRLREval (f : ℕ → ℤ) : evalRows f patchLate17LLLRLRIn = evalRows f patchLate17LLLRLROut := by
  rw [← patchLate17LLLRLRChecked, evalRows_groupRows]

private theorem patchLate17LLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLRLIn = evalRows f patchLate17LLLRLOut := by
  rw [evalRows_bin f patchLate17LLLRLChecked, patchLate17LLLRLOut, evalRows_append, patchLate17LLLRLLEval, patchLate17LLLRLREval]

private theorem patchLate17LLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLRRLIn = evalRows f patchLate17LLLRRLOut := by
  rw [← patchLate17LLLRRLChecked, evalRows_groupRows]

private theorem patchLate17LLLRRREval (f : ℕ → ℤ) : evalRows f patchLate17LLLRRRIn = evalRows f patchLate17LLLRRROut := by
  rw [← patchLate17LLLRRRChecked, evalRows_groupRows]

private theorem patchLate17LLLRREval (f : ℕ → ℤ) : evalRows f patchLate17LLLRRIn = evalRows f patchLate17LLLRROut := by
  rw [evalRows_bin f patchLate17LLLRRChecked, patchLate17LLLRROut, evalRows_append, patchLate17LLLRRLEval, patchLate17LLLRRREval]

private theorem patchLate17LLLREval (f : ℕ → ℤ) : evalRows f patchLate17LLLRIn = evalRows f patchLate17LLLROut := by
  rw [evalRows_bin f patchLate17LLLRChecked, patchLate17LLLROut, evalRows_append, patchLate17LLLRLEval, patchLate17LLLRREval]

private theorem patchLate17LLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLLIn = evalRows f patchLate17LLLOut := by
  rw [evalRows_bin f patchLate17LLLChecked, patchLate17LLLOut, evalRows_append, patchLate17LLLLEval, patchLate17LLLREval]

private theorem patchLate17LLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRLLLIn = evalRows f patchLate17LLRLLLOut := by
  rw [← patchLate17LLRLLLChecked, evalRows_groupRows]

private theorem patchLate17LLRLLREval (f : ℕ → ℤ) : evalRows f patchLate17LLRLLRIn = evalRows f patchLate17LLRLLROut := by
  rw [← patchLate17LLRLLRChecked, evalRows_groupRows]

private theorem patchLate17LLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRLLIn = evalRows f patchLate17LLRLLOut := by
  rw [evalRows_bin f patchLate17LLRLLChecked, patchLate17LLRLLOut, evalRows_append, patchLate17LLRLLLEval, patchLate17LLRLLREval]

private theorem patchLate17LLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRLRLIn = evalRows f patchLate17LLRLRLOut := by
  rw [← patchLate17LLRLRLChecked, evalRows_groupRows]

private theorem patchLate17LLRLRREval (f : ℕ → ℤ) : evalRows f patchLate17LLRLRRIn = evalRows f patchLate17LLRLRROut := by
  rw [← patchLate17LLRLRRChecked, evalRows_groupRows]

private theorem patchLate17LLRLREval (f : ℕ → ℤ) : evalRows f patchLate17LLRLRIn = evalRows f patchLate17LLRLROut := by
  rw [evalRows_bin f patchLate17LLRLRChecked, patchLate17LLRLROut, evalRows_append, patchLate17LLRLRLEval, patchLate17LLRLRREval]

private theorem patchLate17LLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRLIn = evalRows f patchLate17LLRLOut := by
  rw [evalRows_bin f patchLate17LLRLChecked, patchLate17LLRLOut, evalRows_append, patchLate17LLRLLEval, patchLate17LLRLREval]

private theorem patchLate17LLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRRLLIn = evalRows f patchLate17LLRRLLOut := by
  rw [← patchLate17LLRRLLChecked, evalRows_groupRows]

private theorem patchLate17LLRRLREval (f : ℕ → ℤ) : evalRows f patchLate17LLRRLRIn = evalRows f patchLate17LLRRLROut := by
  rw [← patchLate17LLRRLRChecked, evalRows_groupRows]

private theorem patchLate17LLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRRLIn = evalRows f patchLate17LLRRLOut := by
  rw [evalRows_bin f patchLate17LLRRLChecked, patchLate17LLRRLOut, evalRows_append, patchLate17LLRRLLEval, patchLate17LLRRLREval]

private theorem patchLate17LLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LLRRRLIn = evalRows f patchLate17LLRRRLOut := by
  rw [← patchLate17LLRRRLChecked, evalRows_groupRows]

private theorem patchLate17LLRRRREval (f : ℕ → ℤ) : evalRows f patchLate17LLRRRRIn = evalRows f patchLate17LLRRRROut := by
  rw [← patchLate17LLRRRRChecked, evalRows_groupRows]

private theorem patchLate17LLRRREval (f : ℕ → ℤ) : evalRows f patchLate17LLRRRIn = evalRows f patchLate17LLRRROut := by
  rw [evalRows_bin f patchLate17LLRRRChecked, patchLate17LLRRROut, evalRows_append, patchLate17LLRRRLEval, patchLate17LLRRRREval]

private theorem patchLate17LLRREval (f : ℕ → ℤ) : evalRows f patchLate17LLRRIn = evalRows f patchLate17LLRROut := by
  rw [evalRows_bin f patchLate17LLRRChecked, patchLate17LLRROut, evalRows_append, patchLate17LLRRLEval, patchLate17LLRRREval]

private theorem patchLate17LLREval (f : ℕ → ℤ) : evalRows f patchLate17LLRIn = evalRows f patchLate17LLROut := by
  rw [evalRows_bin f patchLate17LLRChecked, patchLate17LLROut, evalRows_append, patchLate17LLRLEval, patchLate17LLRREval]

private theorem patchLate17LLEval (f : ℕ → ℤ) : evalRows f patchLate17LLIn = evalRows f patchLate17LLOut := by
  rw [evalRows_bin f patchLate17LLChecked, patchLate17LLOut, evalRows_append, patchLate17LLLEval, patchLate17LLREval]

private theorem patchLate17LRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLLLLIn = evalRows f patchLate17LRLLLLOut := by
  rw [← patchLate17LRLLLLChecked, evalRows_groupRows]

private theorem patchLate17LRLLLREval (f : ℕ → ℤ) : evalRows f patchLate17LRLLLRIn = evalRows f patchLate17LRLLLROut := by
  rw [← patchLate17LRLLLRChecked, evalRows_groupRows]

private theorem patchLate17LRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLLLIn = evalRows f patchLate17LRLLLOut := by
  rw [evalRows_bin f patchLate17LRLLLChecked, patchLate17LRLLLOut, evalRows_append, patchLate17LRLLLLEval, patchLate17LRLLLREval]

private theorem patchLate17LRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLLRLIn = evalRows f patchLate17LRLLRLOut := by
  rw [← patchLate17LRLLRLChecked, evalRows_groupRows]

private theorem patchLate17LRLLRREval (f : ℕ → ℤ) : evalRows f patchLate17LRLLRRIn = evalRows f patchLate17LRLLRROut := by
  rw [← patchLate17LRLLRRChecked, evalRows_groupRows]

private theorem patchLate17LRLLREval (f : ℕ → ℤ) : evalRows f patchLate17LRLLRIn = evalRows f patchLate17LRLLROut := by
  rw [evalRows_bin f patchLate17LRLLRChecked, patchLate17LRLLROut, evalRows_append, patchLate17LRLLRLEval, patchLate17LRLLRREval]

private theorem patchLate17LRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLLIn = evalRows f patchLate17LRLLOut := by
  rw [evalRows_bin f patchLate17LRLLChecked, patchLate17LRLLOut, evalRows_append, patchLate17LRLLLEval, patchLate17LRLLREval]

private theorem patchLate17LRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLRLLIn = evalRows f patchLate17LRLRLLOut := by
  rw [← patchLate17LRLRLLChecked, evalRows_groupRows]

private theorem patchLate17LRLRLREval (f : ℕ → ℤ) : evalRows f patchLate17LRLRLRIn = evalRows f patchLate17LRLRLROut := by
  rw [← patchLate17LRLRLRChecked, evalRows_groupRows]

private theorem patchLate17LRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLRLIn = evalRows f patchLate17LRLRLOut := by
  rw [evalRows_bin f patchLate17LRLRLChecked, patchLate17LRLRLOut, evalRows_append, patchLate17LRLRLLEval, patchLate17LRLRLREval]

private theorem patchLate17LRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLRRLIn = evalRows f patchLate17LRLRRLOut := by
  rw [← patchLate17LRLRRLChecked, evalRows_groupRows]

private theorem patchLate17LRLRRREval (f : ℕ → ℤ) : evalRows f patchLate17LRLRRRIn = evalRows f patchLate17LRLRRROut := by
  rw [← patchLate17LRLRRRChecked, evalRows_groupRows]

private theorem patchLate17LRLRREval (f : ℕ → ℤ) : evalRows f patchLate17LRLRRIn = evalRows f patchLate17LRLRROut := by
  rw [evalRows_bin f patchLate17LRLRRChecked, patchLate17LRLRROut, evalRows_append, patchLate17LRLRRLEval, patchLate17LRLRRREval]

private theorem patchLate17LRLREval (f : ℕ → ℤ) : evalRows f patchLate17LRLRIn = evalRows f patchLate17LRLROut := by
  rw [evalRows_bin f patchLate17LRLRChecked, patchLate17LRLROut, evalRows_append, patchLate17LRLRLEval, patchLate17LRLRREval]

private theorem patchLate17LRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRLIn = evalRows f patchLate17LRLOut := by
  rw [evalRows_bin f patchLate17LRLChecked, patchLate17LRLOut, evalRows_append, patchLate17LRLLEval, patchLate17LRLREval]

private theorem patchLate17LRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRLLLIn = evalRows f patchLate17LRRLLLOut := by
  rw [← patchLate17LRRLLLChecked, evalRows_groupRows]

private theorem patchLate17LRRLLREval (f : ℕ → ℤ) : evalRows f patchLate17LRRLLRIn = evalRows f patchLate17LRRLLROut := by
  rw [← patchLate17LRRLLRChecked, evalRows_groupRows]

private theorem patchLate17LRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRLLIn = evalRows f patchLate17LRRLLOut := by
  rw [evalRows_bin f patchLate17LRRLLChecked, patchLate17LRRLLOut, evalRows_append, patchLate17LRRLLLEval, patchLate17LRRLLREval]

private theorem patchLate17LRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRLRLIn = evalRows f patchLate17LRRLRLOut := by
  rw [← patchLate17LRRLRLChecked, evalRows_groupRows]

private theorem patchLate17LRRLRREval (f : ℕ → ℤ) : evalRows f patchLate17LRRLRRIn = evalRows f patchLate17LRRLRROut := by
  rw [← patchLate17LRRLRRChecked, evalRows_groupRows]

private theorem patchLate17LRRLREval (f : ℕ → ℤ) : evalRows f patchLate17LRRLRIn = evalRows f patchLate17LRRLROut := by
  rw [evalRows_bin f patchLate17LRRLRChecked, patchLate17LRRLROut, evalRows_append, patchLate17LRRLRLEval, patchLate17LRRLRREval]

private theorem patchLate17LRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRLIn = evalRows f patchLate17LRRLOut := by
  rw [evalRows_bin f patchLate17LRRLChecked, patchLate17LRRLOut, evalRows_append, patchLate17LRRLLEval, patchLate17LRRLREval]

private theorem patchLate17LRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRRLLIn = evalRows f patchLate17LRRRLLOut := by
  rw [← patchLate17LRRRLLChecked, evalRows_groupRows]

private theorem patchLate17LRRRLREval (f : ℕ → ℤ) : evalRows f patchLate17LRRRLRIn = evalRows f patchLate17LRRRLROut := by
  rw [← patchLate17LRRRLRChecked, evalRows_groupRows]

private theorem patchLate17LRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRRLIn = evalRows f patchLate17LRRRLOut := by
  rw [evalRows_bin f patchLate17LRRRLChecked, patchLate17LRRRLOut, evalRows_append, patchLate17LRRRLLEval, patchLate17LRRRLREval]

private theorem patchLate17LRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17LRRRRLIn = evalRows f patchLate17LRRRRLOut := by
  rw [← patchLate17LRRRRLChecked, evalRows_groupRows]

private theorem patchLate17LRRRRREval (f : ℕ → ℤ) : evalRows f patchLate17LRRRRRIn = evalRows f patchLate17LRRRRROut := by
  rw [← patchLate17LRRRRRChecked, evalRows_groupRows]

private theorem patchLate17LRRRREval (f : ℕ → ℤ) : evalRows f patchLate17LRRRRIn = evalRows f patchLate17LRRRROut := by
  rw [evalRows_bin f patchLate17LRRRRChecked, patchLate17LRRRROut, evalRows_append, patchLate17LRRRRLEval, patchLate17LRRRRREval]

private theorem patchLate17LRRREval (f : ℕ → ℤ) : evalRows f patchLate17LRRRIn = evalRows f patchLate17LRRROut := by
  rw [evalRows_bin f patchLate17LRRRChecked, patchLate17LRRROut, evalRows_append, patchLate17LRRRLEval, patchLate17LRRRREval]

private theorem patchLate17LRREval (f : ℕ → ℤ) : evalRows f patchLate17LRRIn = evalRows f patchLate17LRROut := by
  rw [evalRows_bin f patchLate17LRRChecked, patchLate17LRROut, evalRows_append, patchLate17LRRLEval, patchLate17LRRREval]

private theorem patchLate17LREval (f : ℕ → ℤ) : evalRows f patchLate17LRIn = evalRows f patchLate17LROut := by
  rw [evalRows_bin f patchLate17LRChecked, patchLate17LROut, evalRows_append, patchLate17LRLEval, patchLate17LRREval]

private theorem patchLate17LEval (f : ℕ → ℤ) : evalRows f patchLate17LIn = evalRows f patchLate17LOut := by
  rw [evalRows_bin f patchLate17LChecked, patchLate17LOut, evalRows_append, patchLate17LLEval, patchLate17LREval]

private theorem patchLate17RLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLLLLIn = evalRows f patchLate17RLLLLLOut := by
  rw [← patchLate17RLLLLLChecked, evalRows_groupRows]

private theorem patchLate17RLLLLREval (f : ℕ → ℤ) : evalRows f patchLate17RLLLLRIn = evalRows f patchLate17RLLLLROut := by
  rw [← patchLate17RLLLLRChecked, evalRows_groupRows]

private theorem patchLate17RLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLLLIn = evalRows f patchLate17RLLLLOut := by
  rw [evalRows_bin f patchLate17RLLLLChecked, patchLate17RLLLLOut, evalRows_append, patchLate17RLLLLLEval, patchLate17RLLLLREval]

private theorem patchLate17RLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLLRLIn = evalRows f patchLate17RLLLRLOut := by
  rw [← patchLate17RLLLRLChecked, evalRows_groupRows]

private theorem patchLate17RLLLRREval (f : ℕ → ℤ) : evalRows f patchLate17RLLLRRIn = evalRows f patchLate17RLLLRROut := by
  rw [← patchLate17RLLLRRChecked, evalRows_groupRows]

private theorem patchLate17RLLLREval (f : ℕ → ℤ) : evalRows f patchLate17RLLLRIn = evalRows f patchLate17RLLLROut := by
  rw [evalRows_bin f patchLate17RLLLRChecked, patchLate17RLLLROut, evalRows_append, patchLate17RLLLRLEval, patchLate17RLLLRREval]

private theorem patchLate17RLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLLIn = evalRows f patchLate17RLLLOut := by
  rw [evalRows_bin f patchLate17RLLLChecked, patchLate17RLLLOut, evalRows_append, patchLate17RLLLLEval, patchLate17RLLLREval]

private theorem patchLate17RLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLRLLIn = evalRows f patchLate17RLLRLLOut := by
  rw [← patchLate17RLLRLLChecked, evalRows_groupRows]

private theorem patchLate17RLLRLREval (f : ℕ → ℤ) : evalRows f patchLate17RLLRLRIn = evalRows f patchLate17RLLRLROut := by
  rw [← patchLate17RLLRLRChecked, evalRows_groupRows]

private theorem patchLate17RLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLRLIn = evalRows f patchLate17RLLRLOut := by
  rw [evalRows_bin f patchLate17RLLRLChecked, patchLate17RLLRLOut, evalRows_append, patchLate17RLLRLLEval, patchLate17RLLRLREval]

private theorem patchLate17RLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLRRLIn = evalRows f patchLate17RLLRRLOut := by
  rw [← patchLate17RLLRRLChecked, evalRows_groupRows]

private theorem patchLate17RLLRRREval (f : ℕ → ℤ) : evalRows f patchLate17RLLRRRIn = evalRows f patchLate17RLLRRROut := by
  rw [← patchLate17RLLRRRChecked, evalRows_groupRows]

private theorem patchLate17RLLRREval (f : ℕ → ℤ) : evalRows f patchLate17RLLRRIn = evalRows f patchLate17RLLRROut := by
  rw [evalRows_bin f patchLate17RLLRRChecked, patchLate17RLLRROut, evalRows_append, patchLate17RLLRRLEval, patchLate17RLLRRREval]

private theorem patchLate17RLLREval (f : ℕ → ℤ) : evalRows f patchLate17RLLRIn = evalRows f patchLate17RLLROut := by
  rw [evalRows_bin f patchLate17RLLRChecked, patchLate17RLLROut, evalRows_append, patchLate17RLLRLEval, patchLate17RLLRREval]

private theorem patchLate17RLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLLIn = evalRows f patchLate17RLLOut := by
  rw [evalRows_bin f patchLate17RLLChecked, patchLate17RLLOut, evalRows_append, patchLate17RLLLEval, patchLate17RLLREval]

private theorem patchLate17RLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRLLLIn = evalRows f patchLate17RLRLLLOut := by
  rw [← patchLate17RLRLLLChecked, evalRows_groupRows]

private theorem patchLate17RLRLLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRLLRIn = evalRows f patchLate17RLRLLROut := by
  rw [← patchLate17RLRLLRChecked, evalRows_groupRows]

private theorem patchLate17RLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRLLIn = evalRows f patchLate17RLRLLOut := by
  rw [evalRows_bin f patchLate17RLRLLChecked, patchLate17RLRLLOut, evalRows_append, patchLate17RLRLLLEval, patchLate17RLRLLREval]

private theorem patchLate17RLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRLRLIn = evalRows f patchLate17RLRLRLOut := by
  rw [← patchLate17RLRLRLChecked, evalRows_groupRows]

private theorem patchLate17RLRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRLRRLIn = evalRows f patchLate17RLRLRRLOut := by
  rw [← patchLate17RLRLRRLChecked, evalRows_groupRows]

private theorem patchLate17RLRLRRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRLRRRIn = evalRows f patchLate17RLRLRRROut := by
  rw [← patchLate17RLRLRRRChecked, evalRows_groupRows]

private theorem patchLate17RLRLRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRLRRIn = evalRows f patchLate17RLRLRROut := by
  rw [evalRows_bin f patchLate17RLRLRRChecked, patchLate17RLRLRROut, evalRows_append, patchLate17RLRLRRLEval, patchLate17RLRLRRREval]

private theorem patchLate17RLRLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRLRIn = evalRows f patchLate17RLRLROut := by
  rw [evalRows_bin f patchLate17RLRLRChecked, patchLate17RLRLROut, evalRows_append, patchLate17RLRLRLEval, patchLate17RLRLRREval]

private theorem patchLate17RLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRLIn = evalRows f patchLate17RLRLOut := by
  rw [evalRows_bin f patchLate17RLRLChecked, patchLate17RLRLOut, evalRows_append, patchLate17RLRLLEval, patchLate17RLRLREval]

private theorem patchLate17RLRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLLLIn = evalRows f patchLate17RLRRLLLOut := by
  rw [← patchLate17RLRRLLLChecked, evalRows_groupRows]

private theorem patchLate17RLRRLLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLLRIn = evalRows f patchLate17RLRRLLROut := by
  rw [← patchLate17RLRRLLRChecked, evalRows_groupRows]

private theorem patchLate17RLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLLIn = evalRows f patchLate17RLRRLLOut := by
  rw [evalRows_bin f patchLate17RLRRLLChecked, patchLate17RLRRLLOut, evalRows_append, patchLate17RLRRLLLEval, patchLate17RLRRLLREval]

private theorem patchLate17RLRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLRLIn = evalRows f patchLate17RLRRLRLOut := by
  rw [← patchLate17RLRRLRLChecked, evalRows_groupRows]

private theorem patchLate17RLRRLRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLRRIn = evalRows f patchLate17RLRRLRROut := by
  rw [← patchLate17RLRRLRRChecked, evalRows_groupRows]

private theorem patchLate17RLRRLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLRIn = evalRows f patchLate17RLRRLROut := by
  rw [evalRows_bin f patchLate17RLRRLRChecked, patchLate17RLRRLROut, evalRows_append, patchLate17RLRRLRLEval, patchLate17RLRRLRREval]

private theorem patchLate17RLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRLIn = evalRows f patchLate17RLRRLOut := by
  rw [evalRows_bin f patchLate17RLRRLChecked, patchLate17RLRRLOut, evalRows_append, patchLate17RLRRLLEval, patchLate17RLRRLREval]

private theorem patchLate17RLRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRLLIn = evalRows f patchLate17RLRRRLLOut := by
  rw [← patchLate17RLRRRLLChecked, evalRows_groupRows]

private theorem patchLate17RLRRRLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRLRIn = evalRows f patchLate17RLRRRLROut := by
  rw [← patchLate17RLRRRLRChecked, evalRows_groupRows]

private theorem patchLate17RLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRLIn = evalRows f patchLate17RLRRRLOut := by
  rw [evalRows_bin f patchLate17RLRRRLChecked, patchLate17RLRRRLOut, evalRows_append, patchLate17RLRRRLLEval, patchLate17RLRRRLREval]

private theorem patchLate17RLRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRRLIn = evalRows f patchLate17RLRRRRLOut := by
  rw [← patchLate17RLRRRRLChecked, evalRows_groupRows]

private theorem patchLate17RLRRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRRRIn = evalRows f patchLate17RLRRRRROut := by
  rw [← patchLate17RLRRRRRChecked, evalRows_groupRows]

private theorem patchLate17RLRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRRIn = evalRows f patchLate17RLRRRROut := by
  rw [evalRows_bin f patchLate17RLRRRRChecked, patchLate17RLRRRROut, evalRows_append, patchLate17RLRRRRLEval, patchLate17RLRRRRREval]

private theorem patchLate17RLRRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRRIn = evalRows f patchLate17RLRRROut := by
  rw [evalRows_bin f patchLate17RLRRRChecked, patchLate17RLRRROut, evalRows_append, patchLate17RLRRRLEval, patchLate17RLRRRREval]

private theorem patchLate17RLRREval (f : ℕ → ℤ) : evalRows f patchLate17RLRRIn = evalRows f patchLate17RLRROut := by
  rw [evalRows_bin f patchLate17RLRRChecked, patchLate17RLRROut, evalRows_append, patchLate17RLRRLEval, patchLate17RLRRREval]

private theorem patchLate17RLREval (f : ℕ → ℤ) : evalRows f patchLate17RLRIn = evalRows f patchLate17RLROut := by
  rw [evalRows_bin f patchLate17RLRChecked, patchLate17RLROut, evalRows_append, patchLate17RLRLEval, patchLate17RLRREval]

private theorem patchLate17RLEval (f : ℕ → ℤ) : evalRows f patchLate17RLIn = evalRows f patchLate17RLOut := by
  rw [evalRows_bin f patchLate17RLChecked, patchLate17RLOut, evalRows_append, patchLate17RLLEval, patchLate17RLREval]

private theorem patchLate17RRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLLLLIn = evalRows f patchLate17RRLLLLOut := by
  rw [← patchLate17RRLLLLChecked, evalRows_groupRows]

private theorem patchLate17RRLLLREval (f : ℕ → ℤ) : evalRows f patchLate17RRLLLRIn = evalRows f patchLate17RRLLLROut := by
  rw [← patchLate17RRLLLRChecked, evalRows_groupRows]

private theorem patchLate17RRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLLLIn = evalRows f patchLate17RRLLLOut := by
  rw [evalRows_bin f patchLate17RRLLLChecked, patchLate17RRLLLOut, evalRows_append, patchLate17RRLLLLEval, patchLate17RRLLLREval]

private theorem patchLate17RRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLLRLIn = evalRows f patchLate17RRLLRLOut := by
  rw [← patchLate17RRLLRLChecked, evalRows_groupRows]

private theorem patchLate17RRLLRREval (f : ℕ → ℤ) : evalRows f patchLate17RRLLRRIn = evalRows f patchLate17RRLLRROut := by
  rw [← patchLate17RRLLRRChecked, evalRows_groupRows]

private theorem patchLate17RRLLREval (f : ℕ → ℤ) : evalRows f patchLate17RRLLRIn = evalRows f patchLate17RRLLROut := by
  rw [evalRows_bin f patchLate17RRLLRChecked, patchLate17RRLLROut, evalRows_append, patchLate17RRLLRLEval, patchLate17RRLLRREval]

private theorem patchLate17RRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLLIn = evalRows f patchLate17RRLLOut := by
  rw [evalRows_bin f patchLate17RRLLChecked, patchLate17RRLLOut, evalRows_append, patchLate17RRLLLEval, patchLate17RRLLREval]

private theorem patchLate17RRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLRLLIn = evalRows f patchLate17RRLRLLOut := by
  rw [← patchLate17RRLRLLChecked, evalRows_groupRows]

private theorem patchLate17RRLRLREval (f : ℕ → ℤ) : evalRows f patchLate17RRLRLRIn = evalRows f patchLate17RRLRLROut := by
  rw [← patchLate17RRLRLRChecked, evalRows_groupRows]

private theorem patchLate17RRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLRLIn = evalRows f patchLate17RRLRLOut := by
  rw [evalRows_bin f patchLate17RRLRLChecked, patchLate17RRLRLOut, evalRows_append, patchLate17RRLRLLEval, patchLate17RRLRLREval]

private theorem patchLate17RRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLRRLIn = evalRows f patchLate17RRLRRLOut := by
  rw [← patchLate17RRLRRLChecked, evalRows_groupRows]

private theorem patchLate17RRLRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRLRRRIn = evalRows f patchLate17RRLRRROut := by
  rw [← patchLate17RRLRRRChecked, evalRows_groupRows]

private theorem patchLate17RRLRREval (f : ℕ → ℤ) : evalRows f patchLate17RRLRRIn = evalRows f patchLate17RRLRROut := by
  rw [evalRows_bin f patchLate17RRLRRChecked, patchLate17RRLRROut, evalRows_append, patchLate17RRLRRLEval, patchLate17RRLRRREval]

private theorem patchLate17RRLREval (f : ℕ → ℤ) : evalRows f patchLate17RRLRIn = evalRows f patchLate17RRLROut := by
  rw [evalRows_bin f patchLate17RRLRChecked, patchLate17RRLROut, evalRows_append, patchLate17RRLRLEval, patchLate17RRLRREval]

private theorem patchLate17RRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRLIn = evalRows f patchLate17RRLOut := by
  rw [evalRows_bin f patchLate17RRLChecked, patchLate17RRLOut, evalRows_append, patchLate17RRLLEval, patchLate17RRLREval]

private theorem patchLate17RRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRLLLIn = evalRows f patchLate17RRRLLLOut := by
  rw [← patchLate17RRRLLLChecked, evalRows_groupRows]

private theorem patchLate17RRRLLREval (f : ℕ → ℤ) : evalRows f patchLate17RRRLLRIn = evalRows f patchLate17RRRLLROut := by
  rw [← patchLate17RRRLLRChecked, evalRows_groupRows]

private theorem patchLate17RRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRLLIn = evalRows f patchLate17RRRLLOut := by
  rw [evalRows_bin f patchLate17RRRLLChecked, patchLate17RRRLLOut, evalRows_append, patchLate17RRRLLLEval, patchLate17RRRLLREval]

private theorem patchLate17RRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRLRLIn = evalRows f patchLate17RRRLRLOut := by
  rw [← patchLate17RRRLRLChecked, evalRows_groupRows]

private theorem patchLate17RRRLRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRLRRIn = evalRows f patchLate17RRRLRROut := by
  rw [← patchLate17RRRLRRChecked, evalRows_groupRows]

private theorem patchLate17RRRLREval (f : ℕ → ℤ) : evalRows f patchLate17RRRLRIn = evalRows f patchLate17RRRLROut := by
  rw [evalRows_bin f patchLate17RRRLRChecked, patchLate17RRRLROut, evalRows_append, patchLate17RRRLRLEval, patchLate17RRRLRREval]

private theorem patchLate17RRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRLIn = evalRows f patchLate17RRRLOut := by
  rw [evalRows_bin f patchLate17RRRLChecked, patchLate17RRRLOut, evalRows_append, patchLate17RRRLLEval, patchLate17RRRLREval]

private theorem patchLate17RRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRLLIn = evalRows f patchLate17RRRRLLOut := by
  rw [← patchLate17RRRRLLChecked, evalRows_groupRows]

private theorem patchLate17RRRRLREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRLRIn = evalRows f patchLate17RRRRLROut := by
  rw [← patchLate17RRRRLRChecked, evalRows_groupRows]

private theorem patchLate17RRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRLIn = evalRows f patchLate17RRRRLOut := by
  rw [evalRows_bin f patchLate17RRRRLChecked, patchLate17RRRRLOut, evalRows_append, patchLate17RRRRLLEval, patchLate17RRRRLREval]

private theorem patchLate17RRRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRLLIn = evalRows f patchLate17RRRRRLLOut := by
  rw [← patchLate17RRRRRLLChecked, evalRows_groupRows]

private theorem patchLate17RRRRRLREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRLRIn = evalRows f patchLate17RRRRRLROut := by
  rw [← patchLate17RRRRRLRChecked, evalRows_groupRows]

private theorem patchLate17RRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRLIn = evalRows f patchLate17RRRRRLOut := by
  rw [evalRows_bin f patchLate17RRRRRLChecked, patchLate17RRRRRLOut, evalRows_append, patchLate17RRRRRLLEval, patchLate17RRRRRLREval]

private theorem patchLate17RRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRRLIn = evalRows f patchLate17RRRRRRLOut := by
  rw [← patchLate17RRRRRRLChecked, evalRows_groupRows]

private theorem patchLate17RRRRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRRRLIn = evalRows f patchLate17RRRRRRRLOut := by
  rw [← patchLate17RRRRRRRLChecked, evalRows_groupRows]

private theorem patchLate17RRRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRRRRIn = evalRows f patchLate17RRRRRRRROut := by
  rw [← patchLate17RRRRRRRRChecked, evalRows_groupRows]

private theorem patchLate17RRRRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRRRIn = evalRows f patchLate17RRRRRRROut := by
  rw [evalRows_bin f patchLate17RRRRRRRChecked, patchLate17RRRRRRROut, evalRows_append, patchLate17RRRRRRRLEval, patchLate17RRRRRRRREval]

private theorem patchLate17RRRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRRIn = evalRows f patchLate17RRRRRROut := by
  rw [evalRows_bin f patchLate17RRRRRRChecked, patchLate17RRRRRROut, evalRows_append, patchLate17RRRRRRLEval, patchLate17RRRRRRREval]

private theorem patchLate17RRRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRRIn = evalRows f patchLate17RRRRROut := by
  rw [evalRows_bin f patchLate17RRRRRChecked, patchLate17RRRRROut, evalRows_append, patchLate17RRRRRLEval, patchLate17RRRRRREval]

private theorem patchLate17RRRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRRIn = evalRows f patchLate17RRRROut := by
  rw [evalRows_bin f patchLate17RRRRChecked, patchLate17RRRROut, evalRows_append, patchLate17RRRRLEval, patchLate17RRRRREval]

private theorem patchLate17RRREval (f : ℕ → ℤ) : evalRows f patchLate17RRRIn = evalRows f patchLate17RRROut := by
  rw [evalRows_bin f patchLate17RRRChecked, patchLate17RRROut, evalRows_append, patchLate17RRRLEval, patchLate17RRRREval]

private theorem patchLate17RREval (f : ℕ → ℤ) : evalRows f patchLate17RRIn = evalRows f patchLate17RROut := by
  rw [evalRows_bin f patchLate17RRChecked, patchLate17RROut, evalRows_append, patchLate17RRLEval, patchLate17RRREval]

private theorem patchLate17REval (f : ℕ → ℤ) : evalRows f patchLate17RIn = evalRows f patchLate17ROut := by
  rw [evalRows_bin f patchLate17RChecked, patchLate17ROut, evalRows_append, patchLate17RLEval, patchLate17RREval]

private theorem patchLate17Eval (f : ℕ → ℤ) : evalRows f patchLate17In = evalRows f patchLate17Out := by
  rw [evalRows_bin f patchLate17Checked, patchLate17Out, evalRows_append, patchLate17LEval, patchLate17REval]

theorem patchStage_step17_eval (f : ℕ → ℤ) :
    evalRows f (edgeCases (7, 0) patchStage17) = evalRows f patchStage18 := by
  rw [edgeCases, patchLate17Map, ← patchLate17Target]
  exact patchLate17Eval f

end FiveMinus.Certificate
