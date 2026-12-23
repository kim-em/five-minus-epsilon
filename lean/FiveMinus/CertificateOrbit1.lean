module

public import FiveMinus.CertificateOrbitNetwork
public import FiveMinus.CertificateOrbitStages

@[expose] public section

/-! A checked packed permutation for a rim symmetry. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option shiftLeft.threshold 4000000

theorem orbitSwaps1_valid : (orbitSwaps1.all (fun s => s.valid certificateWidth 32768)) = true :=
  by decide +kernel

theorem orbitSwaps1_units :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.units certificateWidth) =
      rimBatch.units certificateWidth := by decide +kernel

private theorem orbitPair0_1 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 1) =
      rimBatch.equalMask certificateWidth 7 8 := by decide +kernel

private theorem orbitPair0_2 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 2) =
      rimBatch.equalMask certificateWidth 7 9 := by decide +kernel

private theorem orbitPair0_3 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 3) =
      rimBatch.equalMask certificateWidth 7 10 := by decide +kernel

private theorem orbitPair0_4 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 4) =
      rimBatch.equalMask certificateWidth 7 11 := by decide +kernel

private theorem orbitPair0_5 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 5) =
      rimBatch.equalMask certificateWidth 7 12 := by decide +kernel

private theorem orbitPair0_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 6) =
      rimBatch.equalMask certificateWidth 7 13 := by decide +kernel

private theorem orbitPair0_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 7) =
      rimBatch.equalMask certificateWidth 7 0 := by decide +kernel

private theorem orbitPair0_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 8) =
      rimBatch.equalMask certificateWidth 7 1 := by decide +kernel

private theorem orbitPair0_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 9) =
      rimBatch.equalMask certificateWidth 7 2 := by decide +kernel

private theorem orbitPair0_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 10) =
      rimBatch.equalMask certificateWidth 7 3 := by decide +kernel

private theorem orbitPair0_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 11) =
      rimBatch.equalMask certificateWidth 7 4 := by decide +kernel

private theorem orbitPair0_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 12) =
      rimBatch.equalMask certificateWidth 7 5 := by decide +kernel

private theorem orbitPair0_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 0 13) =
      rimBatch.equalMask certificateWidth 7 6 := by decide +kernel

private theorem orbitPair1_2 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 2) =
      rimBatch.equalMask certificateWidth 8 9 := by decide +kernel

private theorem orbitPair1_3 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 3) =
      rimBatch.equalMask certificateWidth 8 10 := by decide +kernel

private theorem orbitPair1_4 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 4) =
      rimBatch.equalMask certificateWidth 8 11 := by decide +kernel

private theorem orbitPair1_5 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 5) =
      rimBatch.equalMask certificateWidth 8 12 := by decide +kernel

private theorem orbitPair1_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 6) =
      rimBatch.equalMask certificateWidth 8 13 := by decide +kernel

private theorem orbitPair1_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 7) =
      rimBatch.equalMask certificateWidth 8 0 := by decide +kernel

private theorem orbitPair1_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 8) =
      rimBatch.equalMask certificateWidth 8 1 := by decide +kernel

private theorem orbitPair1_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 9) =
      rimBatch.equalMask certificateWidth 8 2 := by decide +kernel

private theorem orbitPair1_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 10) =
      rimBatch.equalMask certificateWidth 8 3 := by decide +kernel

private theorem orbitPair1_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 11) =
      rimBatch.equalMask certificateWidth 8 4 := by decide +kernel

private theorem orbitPair1_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 12) =
      rimBatch.equalMask certificateWidth 8 5 := by decide +kernel

private theorem orbitPair1_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 1 13) =
      rimBatch.equalMask certificateWidth 8 6 := by decide +kernel

private theorem orbitPair2_3 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 3) =
      rimBatch.equalMask certificateWidth 9 10 := by decide +kernel

private theorem orbitPair2_4 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 4) =
      rimBatch.equalMask certificateWidth 9 11 := by decide +kernel

private theorem orbitPair2_5 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 5) =
      rimBatch.equalMask certificateWidth 9 12 := by decide +kernel

private theorem orbitPair2_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 6) =
      rimBatch.equalMask certificateWidth 9 13 := by decide +kernel

private theorem orbitPair2_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 7) =
      rimBatch.equalMask certificateWidth 9 0 := by decide +kernel

private theorem orbitPair2_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 8) =
      rimBatch.equalMask certificateWidth 9 1 := by decide +kernel

private theorem orbitPair2_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 9) =
      rimBatch.equalMask certificateWidth 9 2 := by decide +kernel

private theorem orbitPair2_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 10) =
      rimBatch.equalMask certificateWidth 9 3 := by decide +kernel

private theorem orbitPair2_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 11) =
      rimBatch.equalMask certificateWidth 9 4 := by decide +kernel

private theorem orbitPair2_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 12) =
      rimBatch.equalMask certificateWidth 9 5 := by decide +kernel

private theorem orbitPair2_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 2 13) =
      rimBatch.equalMask certificateWidth 9 6 := by decide +kernel

private theorem orbitPair3_4 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 4) =
      rimBatch.equalMask certificateWidth 10 11 := by decide +kernel

private theorem orbitPair3_5 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 5) =
      rimBatch.equalMask certificateWidth 10 12 := by decide +kernel

private theorem orbitPair3_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 6) =
      rimBatch.equalMask certificateWidth 10 13 := by decide +kernel

private theorem orbitPair3_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 7) =
      rimBatch.equalMask certificateWidth 10 0 := by decide +kernel

private theorem orbitPair3_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 8) =
      rimBatch.equalMask certificateWidth 10 1 := by decide +kernel

private theorem orbitPair3_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 9) =
      rimBatch.equalMask certificateWidth 10 2 := by decide +kernel

private theorem orbitPair3_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 10) =
      rimBatch.equalMask certificateWidth 10 3 := by decide +kernel

private theorem orbitPair3_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 11) =
      rimBatch.equalMask certificateWidth 10 4 := by decide +kernel

private theorem orbitPair3_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 12) =
      rimBatch.equalMask certificateWidth 10 5 := by decide +kernel

private theorem orbitPair3_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 3 13) =
      rimBatch.equalMask certificateWidth 10 6 := by decide +kernel

private theorem orbitPair4_5 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 5) =
      rimBatch.equalMask certificateWidth 11 12 := by decide +kernel

private theorem orbitPair4_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 6) =
      rimBatch.equalMask certificateWidth 11 13 := by decide +kernel

private theorem orbitPair4_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 7) =
      rimBatch.equalMask certificateWidth 11 0 := by decide +kernel

private theorem orbitPair4_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 8) =
      rimBatch.equalMask certificateWidth 11 1 := by decide +kernel

private theorem orbitPair4_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 9) =
      rimBatch.equalMask certificateWidth 11 2 := by decide +kernel

private theorem orbitPair4_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 10) =
      rimBatch.equalMask certificateWidth 11 3 := by decide +kernel

private theorem orbitPair4_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 11) =
      rimBatch.equalMask certificateWidth 11 4 := by decide +kernel

private theorem orbitPair4_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 12) =
      rimBatch.equalMask certificateWidth 11 5 := by decide +kernel

private theorem orbitPair4_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 4 13) =
      rimBatch.equalMask certificateWidth 11 6 := by decide +kernel

private theorem orbitPair5_6 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 6) =
      rimBatch.equalMask certificateWidth 12 13 := by decide +kernel

private theorem orbitPair5_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 7) =
      rimBatch.equalMask certificateWidth 12 0 := by decide +kernel

private theorem orbitPair5_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 8) =
      rimBatch.equalMask certificateWidth 12 1 := by decide +kernel

private theorem orbitPair5_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 9) =
      rimBatch.equalMask certificateWidth 12 2 := by decide +kernel

private theorem orbitPair5_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 10) =
      rimBatch.equalMask certificateWidth 12 3 := by decide +kernel

private theorem orbitPair5_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 11) =
      rimBatch.equalMask certificateWidth 12 4 := by decide +kernel

private theorem orbitPair5_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 12) =
      rimBatch.equalMask certificateWidth 12 5 := by decide +kernel

private theorem orbitPair5_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 5 13) =
      rimBatch.equalMask certificateWidth 12 6 := by decide +kernel

private theorem orbitPair6_7 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 7) =
      rimBatch.equalMask certificateWidth 13 0 := by decide +kernel

private theorem orbitPair6_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 8) =
      rimBatch.equalMask certificateWidth 13 1 := by decide +kernel

private theorem orbitPair6_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 9) =
      rimBatch.equalMask certificateWidth 13 2 := by decide +kernel

private theorem orbitPair6_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 10) =
      rimBatch.equalMask certificateWidth 13 3 := by decide +kernel

private theorem orbitPair6_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 11) =
      rimBatch.equalMask certificateWidth 13 4 := by decide +kernel

private theorem orbitPair6_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 12) =
      rimBatch.equalMask certificateWidth 13 5 := by decide +kernel

private theorem orbitPair6_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 6 13) =
      rimBatch.equalMask certificateWidth 13 6 := by decide +kernel

private theorem orbitPair7_8 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 8) =
      rimBatch.equalMask certificateWidth 0 1 := by decide +kernel

private theorem orbitPair7_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 9) =
      rimBatch.equalMask certificateWidth 0 2 := by decide +kernel

private theorem orbitPair7_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 10) =
      rimBatch.equalMask certificateWidth 0 3 := by decide +kernel

private theorem orbitPair7_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 11) =
      rimBatch.equalMask certificateWidth 0 4 := by decide +kernel

private theorem orbitPair7_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 12) =
      rimBatch.equalMask certificateWidth 0 5 := by decide +kernel

private theorem orbitPair7_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 7 13) =
      rimBatch.equalMask certificateWidth 0 6 := by decide +kernel

private theorem orbitPair8_9 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 8 9) =
      rimBatch.equalMask certificateWidth 1 2 := by decide +kernel

private theorem orbitPair8_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 8 10) =
      rimBatch.equalMask certificateWidth 1 3 := by decide +kernel

private theorem orbitPair8_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 8 11) =
      rimBatch.equalMask certificateWidth 1 4 := by decide +kernel

private theorem orbitPair8_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 8 12) =
      rimBatch.equalMask certificateWidth 1 5 := by decide +kernel

private theorem orbitPair8_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 8 13) =
      rimBatch.equalMask certificateWidth 1 6 := by decide +kernel

private theorem orbitPair9_10 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 9 10) =
      rimBatch.equalMask certificateWidth 2 3 := by decide +kernel

private theorem orbitPair9_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 9 11) =
      rimBatch.equalMask certificateWidth 2 4 := by decide +kernel

private theorem orbitPair9_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 9 12) =
      rimBatch.equalMask certificateWidth 2 5 := by decide +kernel

private theorem orbitPair9_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 9 13) =
      rimBatch.equalMask certificateWidth 2 6 := by decide +kernel

private theorem orbitPair10_11 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 10 11) =
      rimBatch.equalMask certificateWidth 3 4 := by decide +kernel

private theorem orbitPair10_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 10 12) =
      rimBatch.equalMask certificateWidth 3 5 := by decide +kernel

private theorem orbitPair10_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 10 13) =
      rimBatch.equalMask certificateWidth 3 6 := by decide +kernel

private theorem orbitPair11_12 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 11 12) =
      rimBatch.equalMask certificateWidth 4 5 := by decide +kernel

private theorem orbitPair11_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 11 13) =
      rimBatch.equalMask certificateWidth 4 6 := by decide +kernel

private theorem orbitPair12_13 :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth 12 13) =
      rimBatch.equalMask certificateWidth 5 6 := by decide +kernel

theorem orbitSwaps1_masks (u v : Rim) :
    applyLaneSwaps certificateWidth 32768 orbitSwaps1 (rimBatch.equalMask certificateWidth u v) =
      rimBatch.equalMask certificateWidth (rimPermutation 1 u) (rimPermutation 1 v) := by
  fin_cases u <;> fin_cases v
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair0_1
  · exact orbitPair0_2
  · exact orbitPair0_3
  · exact orbitPair0_4
  · exact orbitPair0_5
  · exact orbitPair0_6
  · exact orbitPair0_7
  · exact orbitPair0_8
  · exact orbitPair0_9
  · exact orbitPair0_10
  · exact orbitPair0_11
  · exact orbitPair0_12
  · exact orbitPair0_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 1 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 1) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (1 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 1) (rimPermutation 1 0)]
    exact orbitPair0_1
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair1_2
  · exact orbitPair1_3
  · exact orbitPair1_4
  · exact orbitPair1_5
  · exact orbitPair1_6
  · exact orbitPair1_7
  · exact orbitPair1_8
  · exact orbitPair1_9
  · exact orbitPair1_10
  · exact orbitPair1_11
  · exact orbitPair1_12
  · exact orbitPair1_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 2 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 2) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (2 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 2) (rimPermutation 1 0)]
    exact orbitPair0_2
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 2 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 2) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (2 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 2) (rimPermutation 1 1)]
    exact orbitPair1_2
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair2_3
  · exact orbitPair2_4
  · exact orbitPair2_5
  · exact orbitPair2_6
  · exact orbitPair2_7
  · exact orbitPair2_8
  · exact orbitPair2_9
  · exact orbitPair2_10
  · exact orbitPair2_11
  · exact orbitPair2_12
  · exact orbitPair2_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 3 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 3) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (3 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 3) (rimPermutation 1 0)]
    exact orbitPair0_3
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 3 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 3) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (3 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 3) (rimPermutation 1 1)]
    exact orbitPair1_3
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 3 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 3) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (3 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 3) (rimPermutation 1 2)]
    exact orbitPair2_3
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair3_4
  · exact orbitPair3_5
  · exact orbitPair3_6
  · exact orbitPair3_7
  · exact orbitPair3_8
  · exact orbitPair3_9
  · exact orbitPair3_10
  · exact orbitPair3_11
  · exact orbitPair3_12
  · exact orbitPair3_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 4 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 4) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (4 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 4) (rimPermutation 1 0)]
    exact orbitPair0_4
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 4 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 4) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (4 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 4) (rimPermutation 1 1)]
    exact orbitPair1_4
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 4 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 4) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (4 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 4) (rimPermutation 1 2)]
    exact orbitPair2_4
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 4 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 4) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (4 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 4) (rimPermutation 1 3)]
    exact orbitPair3_4
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair4_5
  · exact orbitPair4_6
  · exact orbitPair4_7
  · exact orbitPair4_8
  · exact orbitPair4_9
  · exact orbitPair4_10
  · exact orbitPair4_11
  · exact orbitPair4_12
  · exact orbitPair4_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 5 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 5) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (5 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 5) (rimPermutation 1 0)]
    exact orbitPair0_5
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 5 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 5) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (5 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 5) (rimPermutation 1 1)]
    exact orbitPair1_5
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 5 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 5) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (5 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 5) (rimPermutation 1 2)]
    exact orbitPair2_5
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 5 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 5) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (5 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 5) (rimPermutation 1 3)]
    exact orbitPair3_5
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 5 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 5) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (5 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 5) (rimPermutation 1 4)]
    exact orbitPair4_5
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair5_6
  · exact orbitPair5_7
  · exact orbitPair5_8
  · exact orbitPair5_9
  · exact orbitPair5_10
  · exact orbitPair5_11
  · exact orbitPair5_12
  · exact orbitPair5_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 0)]
    exact orbitPair0_6
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 1)]
    exact orbitPair1_6
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 2)]
    exact orbitPair2_6
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 3)]
    exact orbitPair3_6
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 4)]
    exact orbitPair4_6
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 6 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 6) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (6 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 6) (rimPermutation 1 5)]
    exact orbitPair5_6
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair6_7
  · exact orbitPair6_8
  · exact orbitPair6_9
  · exact orbitPair6_10
  · exact orbitPair6_11
  · exact orbitPair6_12
  · exact orbitPair6_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 0)]
    exact orbitPair0_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 1)]
    exact orbitPair1_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 2)]
    exact orbitPair2_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 3)]
    exact orbitPair3_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 4)]
    exact orbitPair4_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 5)]
    exact orbitPair5_7
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 7 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 7) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (7 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 7) (rimPermutation 1 6)]
    exact orbitPair6_7
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair7_8
  · exact orbitPair7_9
  · exact orbitPair7_10
  · exact orbitPair7_11
  · exact orbitPair7_12
  · exact orbitPair7_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 0)]
    exact orbitPair0_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 1)]
    exact orbitPair1_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 2)]
    exact orbitPair2_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 3)]
    exact orbitPair3_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 4)]
    exact orbitPair4_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 5)]
    exact orbitPair5_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 6)]
    exact orbitPair6_8
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 8 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 8) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (8 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 8) (rimPermutation 1 7)]
    exact orbitPair7_8
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair8_9
  · exact orbitPair8_10
  · exact orbitPair8_11
  · exact orbitPair8_12
  · exact orbitPair8_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 0)]
    exact orbitPair0_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 1)]
    exact orbitPair1_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 2)]
    exact orbitPair2_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 3)]
    exact orbitPair3_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 4)]
    exact orbitPair4_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 5)]
    exact orbitPair5_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 6)]
    exact orbitPair6_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 7)]
    exact orbitPair7_9
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 9 8) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 9) (rimPermutation 1 8)
    rw [rimBatch.equalMask_comm certificateWidth (9 : Rim) (8 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 9) (rimPermutation 1 8)]
    exact orbitPair8_9
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair9_10
  · exact orbitPair9_11
  · exact orbitPair9_12
  · exact orbitPair9_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 0)]
    exact orbitPair0_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 1)]
    exact orbitPair1_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 2)]
    exact orbitPair2_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 3)]
    exact orbitPair3_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 4)]
    exact orbitPair4_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 5)]
    exact orbitPair5_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 6)]
    exact orbitPair6_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 7)]
    exact orbitPair7_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 8) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 8)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (8 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 8)]
    exact orbitPair8_10
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 10 9) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 10) (rimPermutation 1 9)
    rw [rimBatch.equalMask_comm certificateWidth (10 : Rim) (9 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 10) (rimPermutation 1 9)]
    exact orbitPair9_10
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair10_11
  · exact orbitPair10_12
  · exact orbitPair10_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 0)]
    exact orbitPair0_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 1)]
    exact orbitPair1_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 2)]
    exact orbitPair2_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 3)]
    exact orbitPair3_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 4)]
    exact orbitPair4_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 5)]
    exact orbitPair5_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 6)]
    exact orbitPair6_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 7)]
    exact orbitPair7_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 8) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 8)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (8 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 8)]
    exact orbitPair8_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 9) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 9)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (9 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 9)]
    exact orbitPair9_11
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 11 10) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 11) (rimPermutation 1 10)
    rw [rimBatch.equalMask_comm certificateWidth (11 : Rim) (10 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 11) (rimPermutation 1 10)]
    exact orbitPair10_11
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair11_12
  · exact orbitPair11_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 0)]
    exact orbitPair0_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 1)]
    exact orbitPair1_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 2)]
    exact orbitPair2_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 3)]
    exact orbitPair3_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 4)]
    exact orbitPair4_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 5)]
    exact orbitPair5_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 6)]
    exact orbitPair6_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 7)]
    exact orbitPair7_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 8) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 8)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (8 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 8)]
    exact orbitPair8_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 9) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 9)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (9 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 9)]
    exact orbitPair9_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 10) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 10)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (10 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 10)]
    exact orbitPair10_12
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 12 11) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 12) (rimPermutation 1 11)
    rw [rimBatch.equalMask_comm certificateWidth (12 : Rim) (11 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 12) (rimPermutation 1 11)]
    exact orbitPair11_12
  · simp only [Batch.equalMask_self, orbitSwaps1_units]
  · exact orbitPair12_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 0) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 0)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (0 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 0)]
    exact orbitPair0_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 1) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 1)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (1 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 1)]
    exact orbitPair1_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 2) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 2)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (2 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 2)]
    exact orbitPair2_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 3) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 3)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (3 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 3)]
    exact orbitPair3_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 4) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 4)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (4 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 4)]
    exact orbitPair4_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 5) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 5)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (5 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 5)]
    exact orbitPair5_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 6) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 6)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (6 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 6)]
    exact orbitPair6_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 7) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 7)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (7 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 7)]
    exact orbitPair7_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 8) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 8)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (8 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 8)]
    exact orbitPair8_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 9) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 9)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (9 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 9)]
    exact orbitPair9_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 10) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 10)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (10 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 10)]
    exact orbitPair10_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 11) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 11)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (11 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 11)]
    exact orbitPair11_13
  · change applyLaneSwaps certificateWidth 32768 orbitSwaps1
      (rimBatch.equalMask certificateWidth 13 12) =
        rimBatch.equalMask certificateWidth (rimPermutation 1 13) (rimPermutation 1 12)
    rw [rimBatch.equalMask_comm certificateWidth (13 : Rim) (12 : Rim),
      rimBatch.equalMask_comm certificateWidth (rimPermutation 1 13) (rimPermutation 1 12)]
    exact orbitPair12_13
  · simp only [Batch.equalMask_self, orbitSwaps1_units]

end FiveMinus.Certificate
