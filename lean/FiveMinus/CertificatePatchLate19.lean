module

public import FiveMinus.CertificatePatchLate19Map00
public import FiveMinus.CertificatePatchLate19Map16
public import FiveMinus.CertificatePatchLate19Map32
public import FiveMinus.CertificatePatchLate19Map48
public import FiveMinus.CertificatePatchLate19Bin00
public import FiveMinus.CertificatePatchLate19Bin01
public import FiveMinus.CertificatePatchLate19Bin02
public import FiveMinus.CertificatePatchLate19Bin03
public import FiveMinus.CertificatePatchLate19Bin04
public import FiveMinus.CertificatePatchLate19Bin05
public import FiveMinus.CertificatePatchLate19Bin06
public import FiveMinus.CertificatePatchLate19Bin07
public import FiveMinus.CertificatePatchLate19Bin08
public import FiveMinus.CertificatePatchLate19Bin09
public import FiveMinus.CertificatePatchLate19Bin10
public import FiveMinus.CertificatePatchLate19Bin11
public import FiveMinus.CertificatePatchLate19Bin12
public import FiveMinus.CertificatePatchLate19Bin13
public import FiveMinus.CertificatePatchLate19Bin14
public import FiveMinus.CertificatePatchLate19Bin15
public import FiveMinus.CertificatePatchLate19Bin16
public import FiveMinus.CertificatePatchLate19Result

@[expose] public section

/-! Soundness of a checked patch coefficient transition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem patchLate19Map : patchStage19.map (fun r : Row => (contactCode r.1, r.2)) = patchLate19Mapped := by
  simp only [patchStage19, patchLate19Mapped, List.map_append,
    patchLate19MapEq0,
    patchLate19MapEq1,
    patchLate19MapEq2,
    patchLate19MapEq3,
    patchLate19MapEq4,
    patchLate19MapEq5,
    patchLate19MapEq6,
    patchLate19MapEq7,
    patchLate19MapEq8,
    patchLate19MapEq9,
    patchLate19MapEq10,
    patchLate19MapEq11,
    patchLate19MapEq12,
    patchLate19MapEq13,
    patchLate19MapEq14,
    patchLate19MapEq15,
    patchLate19MapEq16,
    patchLate19MapEq17,
    patchLate19MapEq18,
    patchLate19MapEq19,
    patchLate19MapEq20,
    patchLate19MapEq21,
    patchLate19MapEq22,
    patchLate19MapEq23,
    patchLate19MapEq24,
    patchLate19MapEq25,
    patchLate19MapEq26,
    patchLate19MapEq27,
    patchLate19MapEq28,
    patchLate19MapEq29,
    patchLate19MapEq30,
    patchLate19MapEq31,
    patchLate19MapEq32,
    patchLate19MapEq33,
    patchLate19MapEq34,
    patchLate19MapEq35,
    patchLate19MapEq36,
    patchLate19MapEq37,
    patchLate19MapEq38,
    patchLate19MapEq39,
    patchLate19MapEq40,
    patchLate19MapEq41,
    patchLate19MapEq42,
    patchLate19MapEq43,
    patchLate19MapEq44,
    patchLate19MapEq45,
    patchLate19MapEq46,
    patchLate19MapEq47,
    patchLate19MapEq48,
    patchLate19MapEq49,
    patchLate19MapEq50,
    patchLate19MapEq51,
    patchLate19MapEq52,
    patchLate19MapEq53,
    patchLate19MapEq54,
    patchLate19MapEq55,
    patchLate19MapEq56,
    patchLate19MapEq57,
    patchLate19MapEq58,
    patchLate19MapEq59,
    patchLate19MapEq60,
    patchLate19MapEq61,
    patchLate19MapEq62,
    patchLate19MapEq63,
  ]

private theorem patchLate19LLLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLLLIn = evalRows f patchLate19LLLLLLLOut := by
  rw [← patchLate19LLLLLLLChecked, evalRows_groupRows]

private theorem patchLate19LLLLLLREval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLLRIn = evalRows f patchLate19LLLLLLROut := by
  rw [← patchLate19LLLLLLRChecked, evalRows_groupRows]

private theorem patchLate19LLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLLIn = evalRows f patchLate19LLLLLLOut := by
  rw [evalRows_bin f patchLate19LLLLLLChecked, patchLate19LLLLLLOut, evalRows_append, patchLate19LLLLLLLEval, patchLate19LLLLLLREval]

private theorem patchLate19LLLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLRLIn = evalRows f patchLate19LLLLLRLOut := by
  rw [← patchLate19LLLLLRLChecked, evalRows_groupRows]

private theorem patchLate19LLLLLRREval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLRRIn = evalRows f patchLate19LLLLLRROut := by
  rw [← patchLate19LLLLLRRChecked, evalRows_groupRows]

private theorem patchLate19LLLLLREval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLRIn = evalRows f patchLate19LLLLLROut := by
  rw [evalRows_bin f patchLate19LLLLLRChecked, patchLate19LLLLLROut, evalRows_append, patchLate19LLLLLRLEval, patchLate19LLLLLRREval]

private theorem patchLate19LLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLLIn = evalRows f patchLate19LLLLLOut := by
  rw [evalRows_bin f patchLate19LLLLLChecked, patchLate19LLLLLOut, evalRows_append, patchLate19LLLLLLEval, patchLate19LLLLLREval]

private theorem patchLate19LLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLRLIn = evalRows f patchLate19LLLLRLOut := by
  rw [← patchLate19LLLLRLChecked, evalRows_groupRows]

private theorem patchLate19LLLLRREval (f : ℕ → ℤ) : evalRows f patchLate19LLLLRRIn = evalRows f patchLate19LLLLRROut := by
  rw [← patchLate19LLLLRRChecked, evalRows_groupRows]

private theorem patchLate19LLLLREval (f : ℕ → ℤ) : evalRows f patchLate19LLLLRIn = evalRows f patchLate19LLLLROut := by
  rw [evalRows_bin f patchLate19LLLLRChecked, patchLate19LLLLROut, evalRows_append, patchLate19LLLLRLEval, patchLate19LLLLRREval]

private theorem patchLate19LLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLLIn = evalRows f patchLate19LLLLOut := by
  rw [evalRows_bin f patchLate19LLLLChecked, patchLate19LLLLOut, evalRows_append, patchLate19LLLLLEval, patchLate19LLLLREval]

private theorem patchLate19LLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLRLLIn = evalRows f patchLate19LLLRLLOut := by
  rw [← patchLate19LLLRLLChecked, evalRows_groupRows]

private theorem patchLate19LLLRLREval (f : ℕ → ℤ) : evalRows f patchLate19LLLRLRIn = evalRows f patchLate19LLLRLROut := by
  rw [← patchLate19LLLRLRChecked, evalRows_groupRows]

private theorem patchLate19LLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLRLIn = evalRows f patchLate19LLLRLOut := by
  rw [evalRows_bin f patchLate19LLLRLChecked, patchLate19LLLRLOut, evalRows_append, patchLate19LLLRLLEval, patchLate19LLLRLREval]

private theorem patchLate19LLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLRRLIn = evalRows f patchLate19LLLRRLOut := by
  rw [← patchLate19LLLRRLChecked, evalRows_groupRows]

private theorem patchLate19LLLRRREval (f : ℕ → ℤ) : evalRows f patchLate19LLLRRRIn = evalRows f patchLate19LLLRRROut := by
  rw [← patchLate19LLLRRRChecked, evalRows_groupRows]

private theorem patchLate19LLLRREval (f : ℕ → ℤ) : evalRows f patchLate19LLLRRIn = evalRows f patchLate19LLLRROut := by
  rw [evalRows_bin f patchLate19LLLRRChecked, patchLate19LLLRROut, evalRows_append, patchLate19LLLRRLEval, patchLate19LLLRRREval]

private theorem patchLate19LLLREval (f : ℕ → ℤ) : evalRows f patchLate19LLLRIn = evalRows f patchLate19LLLROut := by
  rw [evalRows_bin f patchLate19LLLRChecked, patchLate19LLLROut, evalRows_append, patchLate19LLLRLEval, patchLate19LLLRREval]

private theorem patchLate19LLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLLIn = evalRows f patchLate19LLLOut := by
  rw [evalRows_bin f patchLate19LLLChecked, patchLate19LLLOut, evalRows_append, patchLate19LLLLEval, patchLate19LLLREval]

private theorem patchLate19LLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRLLLIn = evalRows f patchLate19LLRLLLOut := by
  rw [← patchLate19LLRLLLChecked, evalRows_groupRows]

private theorem patchLate19LLRLLREval (f : ℕ → ℤ) : evalRows f patchLate19LLRLLRIn = evalRows f patchLate19LLRLLROut := by
  rw [← patchLate19LLRLLRChecked, evalRows_groupRows]

private theorem patchLate19LLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRLLIn = evalRows f patchLate19LLRLLOut := by
  rw [evalRows_bin f patchLate19LLRLLChecked, patchLate19LLRLLOut, evalRows_append, patchLate19LLRLLLEval, patchLate19LLRLLREval]

private theorem patchLate19LLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRLRLIn = evalRows f patchLate19LLRLRLOut := by
  rw [← patchLate19LLRLRLChecked, evalRows_groupRows]

private theorem patchLate19LLRLRREval (f : ℕ → ℤ) : evalRows f patchLate19LLRLRRIn = evalRows f patchLate19LLRLRROut := by
  rw [← patchLate19LLRLRRChecked, evalRows_groupRows]

private theorem patchLate19LLRLREval (f : ℕ → ℤ) : evalRows f patchLate19LLRLRIn = evalRows f patchLate19LLRLROut := by
  rw [evalRows_bin f patchLate19LLRLRChecked, patchLate19LLRLROut, evalRows_append, patchLate19LLRLRLEval, patchLate19LLRLRREval]

private theorem patchLate19LLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRLIn = evalRows f patchLate19LLRLOut := by
  rw [evalRows_bin f patchLate19LLRLChecked, patchLate19LLRLOut, evalRows_append, patchLate19LLRLLEval, patchLate19LLRLREval]

private theorem patchLate19LLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRRLLIn = evalRows f patchLate19LLRRLLOut := by
  rw [← patchLate19LLRRLLChecked, evalRows_groupRows]

private theorem patchLate19LLRRLREval (f : ℕ → ℤ) : evalRows f patchLate19LLRRLRIn = evalRows f patchLate19LLRRLROut := by
  rw [← patchLate19LLRRLRChecked, evalRows_groupRows]

private theorem patchLate19LLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRRLIn = evalRows f patchLate19LLRRLOut := by
  rw [evalRows_bin f patchLate19LLRRLChecked, patchLate19LLRRLOut, evalRows_append, patchLate19LLRRLLEval, patchLate19LLRRLREval]

private theorem patchLate19LLRRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LLRRRLIn = evalRows f patchLate19LLRRRLOut := by
  rw [← patchLate19LLRRRLChecked, evalRows_groupRows]

private theorem patchLate19LLRRRREval (f : ℕ → ℤ) : evalRows f patchLate19LLRRRRIn = evalRows f patchLate19LLRRRROut := by
  rw [← patchLate19LLRRRRChecked, evalRows_groupRows]

private theorem patchLate19LLRRREval (f : ℕ → ℤ) : evalRows f patchLate19LLRRRIn = evalRows f patchLate19LLRRROut := by
  rw [evalRows_bin f patchLate19LLRRRChecked, patchLate19LLRRROut, evalRows_append, patchLate19LLRRRLEval, patchLate19LLRRRREval]

private theorem patchLate19LLRREval (f : ℕ → ℤ) : evalRows f patchLate19LLRRIn = evalRows f patchLate19LLRROut := by
  rw [evalRows_bin f patchLate19LLRRChecked, patchLate19LLRROut, evalRows_append, patchLate19LLRRLEval, patchLate19LLRRREval]

private theorem patchLate19LLREval (f : ℕ → ℤ) : evalRows f patchLate19LLRIn = evalRows f patchLate19LLROut := by
  rw [evalRows_bin f patchLate19LLRChecked, patchLate19LLROut, evalRows_append, patchLate19LLRLEval, patchLate19LLRREval]

private theorem patchLate19LLEval (f : ℕ → ℤ) : evalRows f patchLate19LLIn = evalRows f patchLate19LLOut := by
  rw [evalRows_bin f patchLate19LLChecked, patchLate19LLOut, evalRows_append, patchLate19LLLEval, patchLate19LLREval]

private theorem patchLate19LRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLLLLIn = evalRows f patchLate19LRLLLLOut := by
  rw [← patchLate19LRLLLLChecked, evalRows_groupRows]

private theorem patchLate19LRLLLREval (f : ℕ → ℤ) : evalRows f patchLate19LRLLLRIn = evalRows f patchLate19LRLLLROut := by
  rw [← patchLate19LRLLLRChecked, evalRows_groupRows]

private theorem patchLate19LRLLLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLLLIn = evalRows f patchLate19LRLLLOut := by
  rw [evalRows_bin f patchLate19LRLLLChecked, patchLate19LRLLLOut, evalRows_append, patchLate19LRLLLLEval, patchLate19LRLLLREval]

private theorem patchLate19LRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLLRLIn = evalRows f patchLate19LRLLRLOut := by
  rw [← patchLate19LRLLRLChecked, evalRows_groupRows]

private theorem patchLate19LRLLRREval (f : ℕ → ℤ) : evalRows f patchLate19LRLLRRIn = evalRows f patchLate19LRLLRROut := by
  rw [← patchLate19LRLLRRChecked, evalRows_groupRows]

private theorem patchLate19LRLLREval (f : ℕ → ℤ) : evalRows f patchLate19LRLLRIn = evalRows f patchLate19LRLLROut := by
  rw [evalRows_bin f patchLate19LRLLRChecked, patchLate19LRLLROut, evalRows_append, patchLate19LRLLRLEval, patchLate19LRLLRREval]

private theorem patchLate19LRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLLIn = evalRows f patchLate19LRLLOut := by
  rw [evalRows_bin f patchLate19LRLLChecked, patchLate19LRLLOut, evalRows_append, patchLate19LRLLLEval, patchLate19LRLLREval]

private theorem patchLate19LRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLRLLIn = evalRows f patchLate19LRLRLLOut := by
  rw [← patchLate19LRLRLLChecked, evalRows_groupRows]

private theorem patchLate19LRLRLREval (f : ℕ → ℤ) : evalRows f patchLate19LRLRLRIn = evalRows f patchLate19LRLRLROut := by
  rw [← patchLate19LRLRLRChecked, evalRows_groupRows]

private theorem patchLate19LRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLRLIn = evalRows f patchLate19LRLRLOut := by
  rw [evalRows_bin f patchLate19LRLRLChecked, patchLate19LRLRLOut, evalRows_append, patchLate19LRLRLLEval, patchLate19LRLRLREval]

private theorem patchLate19LRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLRRLIn = evalRows f patchLate19LRLRRLOut := by
  rw [← patchLate19LRLRRLChecked, evalRows_groupRows]

private theorem patchLate19LRLRRREval (f : ℕ → ℤ) : evalRows f patchLate19LRLRRRIn = evalRows f patchLate19LRLRRROut := by
  rw [← patchLate19LRLRRRChecked, evalRows_groupRows]

private theorem patchLate19LRLRREval (f : ℕ → ℤ) : evalRows f patchLate19LRLRRIn = evalRows f patchLate19LRLRROut := by
  rw [evalRows_bin f patchLate19LRLRRChecked, patchLate19LRLRROut, evalRows_append, patchLate19LRLRRLEval, patchLate19LRLRRREval]

private theorem patchLate19LRLREval (f : ℕ → ℤ) : evalRows f patchLate19LRLRIn = evalRows f patchLate19LRLROut := by
  rw [evalRows_bin f patchLate19LRLRChecked, patchLate19LRLROut, evalRows_append, patchLate19LRLRLEval, patchLate19LRLRREval]

private theorem patchLate19LRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRLIn = evalRows f patchLate19LRLOut := by
  rw [evalRows_bin f patchLate19LRLChecked, patchLate19LRLOut, evalRows_append, patchLate19LRLLEval, patchLate19LRLREval]

private theorem patchLate19LRRLLEval (f : ℕ → ℤ) : evalRows f patchLate19LRRLLIn = evalRows f patchLate19LRRLLOut := by
  rw [← patchLate19LRRLLChecked, evalRows_groupRows]

private theorem patchLate19LRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRRLRLIn = evalRows f patchLate19LRRLRLOut := by
  rw [← patchLate19LRRLRLChecked, evalRows_groupRows]

private theorem patchLate19LRRLRREval (f : ℕ → ℤ) : evalRows f patchLate19LRRLRRIn = evalRows f patchLate19LRRLRROut := by
  rw [← patchLate19LRRLRRChecked, evalRows_groupRows]

private theorem patchLate19LRRLREval (f : ℕ → ℤ) : evalRows f patchLate19LRRLRIn = evalRows f patchLate19LRRLROut := by
  rw [evalRows_bin f patchLate19LRRLRChecked, patchLate19LRRLROut, evalRows_append, patchLate19LRRLRLEval, patchLate19LRRLRREval]

private theorem patchLate19LRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRRLIn = evalRows f patchLate19LRRLOut := by
  rw [evalRows_bin f patchLate19LRRLChecked, patchLate19LRRLOut, evalRows_append, patchLate19LRRLLEval, patchLate19LRRLREval]

private theorem patchLate19LRRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRRRLIn = evalRows f patchLate19LRRRLOut := by
  rw [← patchLate19LRRRLChecked, evalRows_groupRows]

private theorem patchLate19LRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate19LRRRRLIn = evalRows f patchLate19LRRRRLOut := by
  rw [← patchLate19LRRRRLChecked, evalRows_groupRows]

private theorem patchLate19LRRRRREval (f : ℕ → ℤ) : evalRows f patchLate19LRRRRRIn = evalRows f patchLate19LRRRRROut := by
  rw [← patchLate19LRRRRRChecked, evalRows_groupRows]

private theorem patchLate19LRRRREval (f : ℕ → ℤ) : evalRows f patchLate19LRRRRIn = evalRows f patchLate19LRRRROut := by
  rw [evalRows_bin f patchLate19LRRRRChecked, patchLate19LRRRROut, evalRows_append, patchLate19LRRRRLEval, patchLate19LRRRRREval]

private theorem patchLate19LRRREval (f : ℕ → ℤ) : evalRows f patchLate19LRRRIn = evalRows f patchLate19LRRROut := by
  rw [evalRows_bin f patchLate19LRRRChecked, patchLate19LRRROut, evalRows_append, patchLate19LRRRLEval, patchLate19LRRRREval]

private theorem patchLate19LRREval (f : ℕ → ℤ) : evalRows f patchLate19LRRIn = evalRows f patchLate19LRROut := by
  rw [evalRows_bin f patchLate19LRRChecked, patchLate19LRROut, evalRows_append, patchLate19LRRLEval, patchLate19LRRREval]

private theorem patchLate19LREval (f : ℕ → ℤ) : evalRows f patchLate19LRIn = evalRows f patchLate19LROut := by
  rw [evalRows_bin f patchLate19LRChecked, patchLate19LROut, evalRows_append, patchLate19LRLEval, patchLate19LRREval]

private theorem patchLate19LEval (f : ℕ → ℤ) : evalRows f patchLate19LIn = evalRows f patchLate19LOut := by
  rw [evalRows_bin f patchLate19LChecked, patchLate19LOut, evalRows_append, patchLate19LLEval, patchLate19LREval]

private theorem patchLate19RLLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLLLLIn = evalRows f patchLate19RLLLLLOut := by
  rw [← patchLate19RLLLLLChecked, evalRows_groupRows]

private theorem patchLate19RLLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLLLRLIn = evalRows f patchLate19RLLLLRLOut := by
  rw [← patchLate19RLLLLRLChecked, evalRows_groupRows]

private theorem patchLate19RLLLLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLLLLRRIn = evalRows f patchLate19RLLLLRROut := by
  rw [← patchLate19RLLLLRRChecked, evalRows_groupRows]

private theorem patchLate19RLLLLREval (f : ℕ → ℤ) : evalRows f patchLate19RLLLLRIn = evalRows f patchLate19RLLLLROut := by
  rw [evalRows_bin f patchLate19RLLLLRChecked, patchLate19RLLLLROut, evalRows_append, patchLate19RLLLLRLEval, patchLate19RLLLLRREval]

private theorem patchLate19RLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLLLIn = evalRows f patchLate19RLLLLOut := by
  rw [evalRows_bin f patchLate19RLLLLChecked, patchLate19RLLLLOut, evalRows_append, patchLate19RLLLLLEval, patchLate19RLLLLREval]

private theorem patchLate19RLLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLLRLIn = evalRows f patchLate19RLLLRLOut := by
  rw [← patchLate19RLLLRLChecked, evalRows_groupRows]

private theorem patchLate19RLLLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLLLRRIn = evalRows f patchLate19RLLLRROut := by
  rw [← patchLate19RLLLRRChecked, evalRows_groupRows]

private theorem patchLate19RLLLREval (f : ℕ → ℤ) : evalRows f patchLate19RLLLRIn = evalRows f patchLate19RLLLROut := by
  rw [evalRows_bin f patchLate19RLLLRChecked, patchLate19RLLLROut, evalRows_append, patchLate19RLLLRLEval, patchLate19RLLLRREval]

private theorem patchLate19RLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLLIn = evalRows f patchLate19RLLLOut := by
  rw [evalRows_bin f patchLate19RLLLChecked, patchLate19RLLLOut, evalRows_append, patchLate19RLLLLEval, patchLate19RLLLREval]

private theorem patchLate19RLLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLRLLIn = evalRows f patchLate19RLLRLLOut := by
  rw [← patchLate19RLLRLLChecked, evalRows_groupRows]

private theorem patchLate19RLLRLREval (f : ℕ → ℤ) : evalRows f patchLate19RLLRLRIn = evalRows f patchLate19RLLRLROut := by
  rw [← patchLate19RLLRLRChecked, evalRows_groupRows]

private theorem patchLate19RLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLRLIn = evalRows f patchLate19RLLRLOut := by
  rw [evalRows_bin f patchLate19RLLRLChecked, patchLate19RLLRLOut, evalRows_append, patchLate19RLLRLLEval, patchLate19RLLRLREval]

private theorem patchLate19RLLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLRRLIn = evalRows f patchLate19RLLRRLOut := by
  rw [← patchLate19RLLRRLChecked, evalRows_groupRows]

private theorem patchLate19RLLRRREval (f : ℕ → ℤ) : evalRows f patchLate19RLLRRRIn = evalRows f patchLate19RLLRRROut := by
  rw [← patchLate19RLLRRRChecked, evalRows_groupRows]

private theorem patchLate19RLLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLLRRIn = evalRows f patchLate19RLLRROut := by
  rw [evalRows_bin f patchLate19RLLRRChecked, patchLate19RLLRROut, evalRows_append, patchLate19RLLRRLEval, patchLate19RLLRRREval]

private theorem patchLate19RLLREval (f : ℕ → ℤ) : evalRows f patchLate19RLLRIn = evalRows f patchLate19RLLROut := by
  rw [evalRows_bin f patchLate19RLLRChecked, patchLate19RLLROut, evalRows_append, patchLate19RLLRLEval, patchLate19RLLRREval]

private theorem patchLate19RLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLLIn = evalRows f patchLate19RLLOut := by
  rw [evalRows_bin f patchLate19RLLChecked, patchLate19RLLOut, evalRows_append, patchLate19RLLLEval, patchLate19RLLREval]

private theorem patchLate19RLRLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRLLLIn = evalRows f patchLate19RLRLLLOut := by
  rw [← patchLate19RLRLLLChecked, evalRows_groupRows]

private theorem patchLate19RLRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRLLRLIn = evalRows f patchLate19RLRLLRLOut := by
  rw [← patchLate19RLRLLRLChecked, evalRows_groupRows]

private theorem patchLate19RLRLLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLRLLRRIn = evalRows f patchLate19RLRLLRROut := by
  rw [← patchLate19RLRLLRRChecked, evalRows_groupRows]

private theorem patchLate19RLRLLREval (f : ℕ → ℤ) : evalRows f patchLate19RLRLLRIn = evalRows f patchLate19RLRLLROut := by
  rw [evalRows_bin f patchLate19RLRLLRChecked, patchLate19RLRLLROut, evalRows_append, patchLate19RLRLLRLEval, patchLate19RLRLLRREval]

private theorem patchLate19RLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRLLIn = evalRows f patchLate19RLRLLOut := by
  rw [evalRows_bin f patchLate19RLRLLChecked, patchLate19RLRLLOut, evalRows_append, patchLate19RLRLLLEval, patchLate19RLRLLREval]

private theorem patchLate19RLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRLRLIn = evalRows f patchLate19RLRLRLOut := by
  rw [← patchLate19RLRLRLChecked, evalRows_groupRows]

private theorem patchLate19RLRLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLRLRRIn = evalRows f patchLate19RLRLRROut := by
  rw [← patchLate19RLRLRRChecked, evalRows_groupRows]

private theorem patchLate19RLRLREval (f : ℕ → ℤ) : evalRows f patchLate19RLRLRIn = evalRows f patchLate19RLRLROut := by
  rw [evalRows_bin f patchLate19RLRLRChecked, patchLate19RLRLROut, evalRows_append, patchLate19RLRLRLEval, patchLate19RLRLRREval]

private theorem patchLate19RLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRLIn = evalRows f patchLate19RLRLOut := by
  rw [evalRows_bin f patchLate19RLRLChecked, patchLate19RLRLOut, evalRows_append, patchLate19RLRLLEval, patchLate19RLRLREval]

private theorem patchLate19RLRRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRRLLIn = evalRows f patchLate19RLRRLLOut := by
  rw [← patchLate19RLRRLLChecked, evalRows_groupRows]

private theorem patchLate19RLRRLREval (f : ℕ → ℤ) : evalRows f patchLate19RLRRLRIn = evalRows f patchLate19RLRRLROut := by
  rw [← patchLate19RLRRLRChecked, evalRows_groupRows]

private theorem patchLate19RLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RLRRLIn = evalRows f patchLate19RLRRLOut := by
  rw [evalRows_bin f patchLate19RLRRLChecked, patchLate19RLRRLOut, evalRows_append, patchLate19RLRRLLEval, patchLate19RLRRLREval]

private theorem patchLate19RLRRREval (f : ℕ → ℤ) : evalRows f patchLate19RLRRRIn = evalRows f patchLate19RLRRROut := by
  rw [← patchLate19RLRRRChecked, evalRows_groupRows]

private theorem patchLate19RLRREval (f : ℕ → ℤ) : evalRows f patchLate19RLRRIn = evalRows f patchLate19RLRROut := by
  rw [evalRows_bin f patchLate19RLRRChecked, patchLate19RLRROut, evalRows_append, patchLate19RLRRLEval, patchLate19RLRRREval]

private theorem patchLate19RLREval (f : ℕ → ℤ) : evalRows f patchLate19RLRIn = evalRows f patchLate19RLROut := by
  rw [evalRows_bin f patchLate19RLRChecked, patchLate19RLROut, evalRows_append, patchLate19RLRLEval, patchLate19RLRREval]

private theorem patchLate19RLEval (f : ℕ → ℤ) : evalRows f patchLate19RLIn = evalRows f patchLate19RLOut := by
  rw [evalRows_bin f patchLate19RLChecked, patchLate19RLOut, evalRows_append, patchLate19RLLEval, patchLate19RLREval]

private theorem patchLate19RRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLLLLIn = evalRows f patchLate19RRLLLLOut := by
  rw [← patchLate19RRLLLLChecked, evalRows_groupRows]

private theorem patchLate19RRLLLREval (f : ℕ → ℤ) : evalRows f patchLate19RRLLLRIn = evalRows f patchLate19RRLLLROut := by
  rw [← patchLate19RRLLLRChecked, evalRows_groupRows]

private theorem patchLate19RRLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLLLIn = evalRows f patchLate19RRLLLOut := by
  rw [evalRows_bin f patchLate19RRLLLChecked, patchLate19RRLLLOut, evalRows_append, patchLate19RRLLLLEval, patchLate19RRLLLREval]

private theorem patchLate19RRLLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLLRLIn = evalRows f patchLate19RRLLRLOut := by
  rw [← patchLate19RRLLRLChecked, evalRows_groupRows]

private theorem patchLate19RRLLRREval (f : ℕ → ℤ) : evalRows f patchLate19RRLLRRIn = evalRows f patchLate19RRLLRROut := by
  rw [← patchLate19RRLLRRChecked, evalRows_groupRows]

private theorem patchLate19RRLLREval (f : ℕ → ℤ) : evalRows f patchLate19RRLLRIn = evalRows f patchLate19RRLLROut := by
  rw [evalRows_bin f patchLate19RRLLRChecked, patchLate19RRLLROut, evalRows_append, patchLate19RRLLRLEval, patchLate19RRLLRREval]

private theorem patchLate19RRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLLIn = evalRows f patchLate19RRLLOut := by
  rw [evalRows_bin f patchLate19RRLLChecked, patchLate19RRLLOut, evalRows_append, patchLate19RRLLLEval, patchLate19RRLLREval]

private theorem patchLate19RRLRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLRLLIn = evalRows f patchLate19RRLRLLOut := by
  rw [← patchLate19RRLRLLChecked, evalRows_groupRows]

private theorem patchLate19RRLRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLRLRLIn = evalRows f patchLate19RRLRLRLOut := by
  rw [← patchLate19RRLRLRLChecked, evalRows_groupRows]

private theorem patchLate19RRLRLRREval (f : ℕ → ℤ) : evalRows f patchLate19RRLRLRRIn = evalRows f patchLate19RRLRLRROut := by
  rw [← patchLate19RRLRLRRChecked, evalRows_groupRows]

private theorem patchLate19RRLRLREval (f : ℕ → ℤ) : evalRows f patchLate19RRLRLRIn = evalRows f patchLate19RRLRLROut := by
  rw [evalRows_bin f patchLate19RRLRLRChecked, patchLate19RRLRLROut, evalRows_append, patchLate19RRLRLRLEval, patchLate19RRLRLRREval]

private theorem patchLate19RRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLRLIn = evalRows f patchLate19RRLRLOut := by
  rw [evalRows_bin f patchLate19RRLRLChecked, patchLate19RRLRLOut, evalRows_append, patchLate19RRLRLLEval, patchLate19RRLRLREval]

private theorem patchLate19RRLRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLRRLIn = evalRows f patchLate19RRLRRLOut := by
  rw [← patchLate19RRLRRLChecked, evalRows_groupRows]

private theorem patchLate19RRLRRREval (f : ℕ → ℤ) : evalRows f patchLate19RRLRRRIn = evalRows f patchLate19RRLRRROut := by
  rw [← patchLate19RRLRRRChecked, evalRows_groupRows]

private theorem patchLate19RRLRREval (f : ℕ → ℤ) : evalRows f patchLate19RRLRRIn = evalRows f patchLate19RRLRROut := by
  rw [evalRows_bin f patchLate19RRLRRChecked, patchLate19RRLRROut, evalRows_append, patchLate19RRLRRLEval, patchLate19RRLRRREval]

private theorem patchLate19RRLREval (f : ℕ → ℤ) : evalRows f patchLate19RRLRIn = evalRows f patchLate19RRLROut := by
  rw [evalRows_bin f patchLate19RRLRChecked, patchLate19RRLROut, evalRows_append, patchLate19RRLRLEval, patchLate19RRLRREval]

private theorem patchLate19RRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRLIn = evalRows f patchLate19RRLOut := by
  rw [evalRows_bin f patchLate19RRLChecked, patchLate19RRLOut, evalRows_append, patchLate19RRLLEval, patchLate19RRLREval]

private theorem patchLate19RRRLLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRLLLLIn = evalRows f patchLate19RRRLLLLOut := by
  rw [← patchLate19RRRLLLLChecked, evalRows_groupRows]

private theorem patchLate19RRRLLLREval (f : ℕ → ℤ) : evalRows f patchLate19RRRLLLRIn = evalRows f patchLate19RRRLLLROut := by
  rw [← patchLate19RRRLLLRChecked, evalRows_groupRows]

private theorem patchLate19RRRLLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRLLLIn = evalRows f patchLate19RRRLLLOut := by
  rw [evalRows_bin f patchLate19RRRLLLChecked, patchLate19RRRLLLOut, evalRows_append, patchLate19RRRLLLLEval, patchLate19RRRLLLREval]

private theorem patchLate19RRRLLREval (f : ℕ → ℤ) : evalRows f patchLate19RRRLLRIn = evalRows f patchLate19RRRLLROut := by
  rw [← patchLate19RRRLLRChecked, evalRows_groupRows]

private theorem patchLate19RRRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRLLIn = evalRows f patchLate19RRRLLOut := by
  rw [evalRows_bin f patchLate19RRRLLChecked, patchLate19RRRLLOut, evalRows_append, patchLate19RRRLLLEval, patchLate19RRRLLREval]

private theorem patchLate19RRRLREval (f : ℕ → ℤ) : evalRows f patchLate19RRRLRIn = evalRows f patchLate19RRRLROut := by
  rw [← patchLate19RRRLRChecked, evalRows_groupRows]

private theorem patchLate19RRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRLIn = evalRows f patchLate19RRRLOut := by
  rw [evalRows_bin f patchLate19RRRLChecked, patchLate19RRRLOut, evalRows_append, patchLate19RRRLLEval, patchLate19RRRLREval]

private theorem patchLate19RRRRLLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRRLLIn = evalRows f patchLate19RRRRLLOut := by
  rw [← patchLate19RRRRLLChecked, evalRows_groupRows]

private theorem patchLate19RRRRLRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRRLRLIn = evalRows f patchLate19RRRRLRLOut := by
  rw [← patchLate19RRRRLRLChecked, evalRows_groupRows]

private theorem patchLate19RRRRLRREval (f : ℕ → ℤ) : evalRows f patchLate19RRRRLRRIn = evalRows f patchLate19RRRRLRROut := by
  rw [← patchLate19RRRRLRRChecked, evalRows_groupRows]

private theorem patchLate19RRRRLREval (f : ℕ → ℤ) : evalRows f patchLate19RRRRLRIn = evalRows f patchLate19RRRRLROut := by
  rw [evalRows_bin f patchLate19RRRRLRChecked, patchLate19RRRRLROut, evalRows_append, patchLate19RRRRLRLEval, patchLate19RRRRLRREval]

private theorem patchLate19RRRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRRLIn = evalRows f patchLate19RRRRLOut := by
  rw [evalRows_bin f patchLate19RRRRLChecked, patchLate19RRRRLOut, evalRows_append, patchLate19RRRRLLEval, patchLate19RRRRLREval]

private theorem patchLate19RRRRRLEval (f : ℕ → ℤ) : evalRows f patchLate19RRRRRLIn = evalRows f patchLate19RRRRRLOut := by
  rw [← patchLate19RRRRRLChecked, evalRows_groupRows]

private theorem patchLate19RRRRRREval (f : ℕ → ℤ) : evalRows f patchLate19RRRRRRIn = evalRows f patchLate19RRRRRROut := by
  rw [← patchLate19RRRRRRChecked, evalRows_groupRows]

private theorem patchLate19RRRRREval (f : ℕ → ℤ) : evalRows f patchLate19RRRRRIn = evalRows f patchLate19RRRRROut := by
  rw [evalRows_bin f patchLate19RRRRRChecked, patchLate19RRRRROut, evalRows_append, patchLate19RRRRRLEval, patchLate19RRRRRREval]

private theorem patchLate19RRRREval (f : ℕ → ℤ) : evalRows f patchLate19RRRRIn = evalRows f patchLate19RRRROut := by
  rw [evalRows_bin f patchLate19RRRRChecked, patchLate19RRRROut, evalRows_append, patchLate19RRRRLEval, patchLate19RRRRREval]

private theorem patchLate19RRREval (f : ℕ → ℤ) : evalRows f patchLate19RRRIn = evalRows f patchLate19RRROut := by
  rw [evalRows_bin f patchLate19RRRChecked, patchLate19RRROut, evalRows_append, patchLate19RRRLEval, patchLate19RRRREval]

private theorem patchLate19RREval (f : ℕ → ℤ) : evalRows f patchLate19RRIn = evalRows f patchLate19RROut := by
  rw [evalRows_bin f patchLate19RRChecked, patchLate19RROut, evalRows_append, patchLate19RRLEval, patchLate19RRREval]

private theorem patchLate19REval (f : ℕ → ℤ) : evalRows f patchLate19RIn = evalRows f patchLate19ROut := by
  rw [evalRows_bin f patchLate19RChecked, patchLate19ROut, evalRows_append, patchLate19RLEval, patchLate19RREval]

private theorem patchLate19Eval (f : ℕ → ℤ) : evalRows f patchLate19In = evalRows f patchLate19Out := by
  rw [evalRows_bin f patchLate19Checked, patchLate19Out, evalRows_append, patchLate19LEval, patchLate19REval]

theorem patchStage_contacts_eval (f : ℕ → ℤ) :
    evalRows f (patchStage19.map (fun r : Row => (contactCode r.1, r.2))) = evalRows f patchRows := by
  rw [patchLate19Map, ← patchLate19Target]
  exact patchLate19Eval f

end FiveMinus.Certificate
