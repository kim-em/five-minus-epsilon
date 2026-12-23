module

public import FiveMinus.CertificateChords

@[expose] public section

/-! Named equality masks for the 196 ordered endpoint pairs. -/

namespace FiveMinus.Certificate

structure MatchTable where
  units : ℕ
  eq0_0 : ℕ
  eq0_1 : ℕ
  eq0_2 : ℕ
  eq0_3 : ℕ
  eq0_4 : ℕ
  eq0_5 : ℕ
  eq0_6 : ℕ
  eq0_7 : ℕ
  eq0_8 : ℕ
  eq0_9 : ℕ
  eq0_10 : ℕ
  eq0_11 : ℕ
  eq0_12 : ℕ
  eq0_13 : ℕ
  eq1_0 : ℕ
  eq1_1 : ℕ
  eq1_2 : ℕ
  eq1_3 : ℕ
  eq1_4 : ℕ
  eq1_5 : ℕ
  eq1_6 : ℕ
  eq1_7 : ℕ
  eq1_8 : ℕ
  eq1_9 : ℕ
  eq1_10 : ℕ
  eq1_11 : ℕ
  eq1_12 : ℕ
  eq1_13 : ℕ
  eq2_0 : ℕ
  eq2_1 : ℕ
  eq2_2 : ℕ
  eq2_3 : ℕ
  eq2_4 : ℕ
  eq2_5 : ℕ
  eq2_6 : ℕ
  eq2_7 : ℕ
  eq2_8 : ℕ
  eq2_9 : ℕ
  eq2_10 : ℕ
  eq2_11 : ℕ
  eq2_12 : ℕ
  eq2_13 : ℕ
  eq3_0 : ℕ
  eq3_1 : ℕ
  eq3_2 : ℕ
  eq3_3 : ℕ
  eq3_4 : ℕ
  eq3_5 : ℕ
  eq3_6 : ℕ
  eq3_7 : ℕ
  eq3_8 : ℕ
  eq3_9 : ℕ
  eq3_10 : ℕ
  eq3_11 : ℕ
  eq3_12 : ℕ
  eq3_13 : ℕ
  eq4_0 : ℕ
  eq4_1 : ℕ
  eq4_2 : ℕ
  eq4_3 : ℕ
  eq4_4 : ℕ
  eq4_5 : ℕ
  eq4_6 : ℕ
  eq4_7 : ℕ
  eq4_8 : ℕ
  eq4_9 : ℕ
  eq4_10 : ℕ
  eq4_11 : ℕ
  eq4_12 : ℕ
  eq4_13 : ℕ
  eq5_0 : ℕ
  eq5_1 : ℕ
  eq5_2 : ℕ
  eq5_3 : ℕ
  eq5_4 : ℕ
  eq5_5 : ℕ
  eq5_6 : ℕ
  eq5_7 : ℕ
  eq5_8 : ℕ
  eq5_9 : ℕ
  eq5_10 : ℕ
  eq5_11 : ℕ
  eq5_12 : ℕ
  eq5_13 : ℕ
  eq6_0 : ℕ
  eq6_1 : ℕ
  eq6_2 : ℕ
  eq6_3 : ℕ
  eq6_4 : ℕ
  eq6_5 : ℕ
  eq6_6 : ℕ
  eq6_7 : ℕ
  eq6_8 : ℕ
  eq6_9 : ℕ
  eq6_10 : ℕ
  eq6_11 : ℕ
  eq6_12 : ℕ
  eq6_13 : ℕ
  eq7_0 : ℕ
  eq7_1 : ℕ
  eq7_2 : ℕ
  eq7_3 : ℕ
  eq7_4 : ℕ
  eq7_5 : ℕ
  eq7_6 : ℕ
  eq7_7 : ℕ
  eq7_8 : ℕ
  eq7_9 : ℕ
  eq7_10 : ℕ
  eq7_11 : ℕ
  eq7_12 : ℕ
  eq7_13 : ℕ
  eq8_0 : ℕ
  eq8_1 : ℕ
  eq8_2 : ℕ
  eq8_3 : ℕ
  eq8_4 : ℕ
  eq8_5 : ℕ
  eq8_6 : ℕ
  eq8_7 : ℕ
  eq8_8 : ℕ
  eq8_9 : ℕ
  eq8_10 : ℕ
  eq8_11 : ℕ
  eq8_12 : ℕ
  eq8_13 : ℕ
  eq9_0 : ℕ
  eq9_1 : ℕ
  eq9_2 : ℕ
  eq9_3 : ℕ
  eq9_4 : ℕ
  eq9_5 : ℕ
  eq9_6 : ℕ
  eq9_7 : ℕ
  eq9_8 : ℕ
  eq9_9 : ℕ
  eq9_10 : ℕ
  eq9_11 : ℕ
  eq9_12 : ℕ
  eq9_13 : ℕ
  eq10_0 : ℕ
  eq10_1 : ℕ
  eq10_2 : ℕ
  eq10_3 : ℕ
  eq10_4 : ℕ
  eq10_5 : ℕ
  eq10_6 : ℕ
  eq10_7 : ℕ
  eq10_8 : ℕ
  eq10_9 : ℕ
  eq10_10 : ℕ
  eq10_11 : ℕ
  eq10_12 : ℕ
  eq10_13 : ℕ
  eq11_0 : ℕ
  eq11_1 : ℕ
  eq11_2 : ℕ
  eq11_3 : ℕ
  eq11_4 : ℕ
  eq11_5 : ℕ
  eq11_6 : ℕ
  eq11_7 : ℕ
  eq11_8 : ℕ
  eq11_9 : ℕ
  eq11_10 : ℕ
  eq11_11 : ℕ
  eq11_12 : ℕ
  eq11_13 : ℕ
  eq12_0 : ℕ
  eq12_1 : ℕ
  eq12_2 : ℕ
  eq12_3 : ℕ
  eq12_4 : ℕ
  eq12_5 : ℕ
  eq12_6 : ℕ
  eq12_7 : ℕ
  eq12_8 : ℕ
  eq12_9 : ℕ
  eq12_10 : ℕ
  eq12_11 : ℕ
  eq12_12 : ℕ
  eq12_13 : ℕ
  eq13_0 : ℕ
  eq13_1 : ℕ
  eq13_2 : ℕ
  eq13_3 : ℕ
  eq13_4 : ℕ
  eq13_5 : ℕ
  eq13_6 : ℕ
  eq13_7 : ℕ
  eq13_8 : ℕ
  eq13_9 : ℕ
  eq13_10 : ℕ
  eq13_11 : ℕ
  eq13_12 : ℕ
  eq13_13 : ℕ

def MatchTable.lookup (m : MatchTable) (i j : Rim) : ℕ := match i.val, j.val with
  | 0, 0 => m.eq0_0
  | 0, 1 => m.eq0_1
  | 0, 2 => m.eq0_2
  | 0, 3 => m.eq0_3
  | 0, 4 => m.eq0_4
  | 0, 5 => m.eq0_5
  | 0, 6 => m.eq0_6
  | 0, 7 => m.eq0_7
  | 0, 8 => m.eq0_8
  | 0, 9 => m.eq0_9
  | 0, 10 => m.eq0_10
  | 0, 11 => m.eq0_11
  | 0, 12 => m.eq0_12
  | 0, 13 => m.eq0_13
  | 1, 0 => m.eq1_0
  | 1, 1 => m.eq1_1
  | 1, 2 => m.eq1_2
  | 1, 3 => m.eq1_3
  | 1, 4 => m.eq1_4
  | 1, 5 => m.eq1_5
  | 1, 6 => m.eq1_6
  | 1, 7 => m.eq1_7
  | 1, 8 => m.eq1_8
  | 1, 9 => m.eq1_9
  | 1, 10 => m.eq1_10
  | 1, 11 => m.eq1_11
  | 1, 12 => m.eq1_12
  | 1, 13 => m.eq1_13
  | 2, 0 => m.eq2_0
  | 2, 1 => m.eq2_1
  | 2, 2 => m.eq2_2
  | 2, 3 => m.eq2_3
  | 2, 4 => m.eq2_4
  | 2, 5 => m.eq2_5
  | 2, 6 => m.eq2_6
  | 2, 7 => m.eq2_7
  | 2, 8 => m.eq2_8
  | 2, 9 => m.eq2_9
  | 2, 10 => m.eq2_10
  | 2, 11 => m.eq2_11
  | 2, 12 => m.eq2_12
  | 2, 13 => m.eq2_13
  | 3, 0 => m.eq3_0
  | 3, 1 => m.eq3_1
  | 3, 2 => m.eq3_2
  | 3, 3 => m.eq3_3
  | 3, 4 => m.eq3_4
  | 3, 5 => m.eq3_5
  | 3, 6 => m.eq3_6
  | 3, 7 => m.eq3_7
  | 3, 8 => m.eq3_8
  | 3, 9 => m.eq3_9
  | 3, 10 => m.eq3_10
  | 3, 11 => m.eq3_11
  | 3, 12 => m.eq3_12
  | 3, 13 => m.eq3_13
  | 4, 0 => m.eq4_0
  | 4, 1 => m.eq4_1
  | 4, 2 => m.eq4_2
  | 4, 3 => m.eq4_3
  | 4, 4 => m.eq4_4
  | 4, 5 => m.eq4_5
  | 4, 6 => m.eq4_6
  | 4, 7 => m.eq4_7
  | 4, 8 => m.eq4_8
  | 4, 9 => m.eq4_9
  | 4, 10 => m.eq4_10
  | 4, 11 => m.eq4_11
  | 4, 12 => m.eq4_12
  | 4, 13 => m.eq4_13
  | 5, 0 => m.eq5_0
  | 5, 1 => m.eq5_1
  | 5, 2 => m.eq5_2
  | 5, 3 => m.eq5_3
  | 5, 4 => m.eq5_4
  | 5, 5 => m.eq5_5
  | 5, 6 => m.eq5_6
  | 5, 7 => m.eq5_7
  | 5, 8 => m.eq5_8
  | 5, 9 => m.eq5_9
  | 5, 10 => m.eq5_10
  | 5, 11 => m.eq5_11
  | 5, 12 => m.eq5_12
  | 5, 13 => m.eq5_13
  | 6, 0 => m.eq6_0
  | 6, 1 => m.eq6_1
  | 6, 2 => m.eq6_2
  | 6, 3 => m.eq6_3
  | 6, 4 => m.eq6_4
  | 6, 5 => m.eq6_5
  | 6, 6 => m.eq6_6
  | 6, 7 => m.eq6_7
  | 6, 8 => m.eq6_8
  | 6, 9 => m.eq6_9
  | 6, 10 => m.eq6_10
  | 6, 11 => m.eq6_11
  | 6, 12 => m.eq6_12
  | 6, 13 => m.eq6_13
  | 7, 0 => m.eq7_0
  | 7, 1 => m.eq7_1
  | 7, 2 => m.eq7_2
  | 7, 3 => m.eq7_3
  | 7, 4 => m.eq7_4
  | 7, 5 => m.eq7_5
  | 7, 6 => m.eq7_6
  | 7, 7 => m.eq7_7
  | 7, 8 => m.eq7_8
  | 7, 9 => m.eq7_9
  | 7, 10 => m.eq7_10
  | 7, 11 => m.eq7_11
  | 7, 12 => m.eq7_12
  | 7, 13 => m.eq7_13
  | 8, 0 => m.eq8_0
  | 8, 1 => m.eq8_1
  | 8, 2 => m.eq8_2
  | 8, 3 => m.eq8_3
  | 8, 4 => m.eq8_4
  | 8, 5 => m.eq8_5
  | 8, 6 => m.eq8_6
  | 8, 7 => m.eq8_7
  | 8, 8 => m.eq8_8
  | 8, 9 => m.eq8_9
  | 8, 10 => m.eq8_10
  | 8, 11 => m.eq8_11
  | 8, 12 => m.eq8_12
  | 8, 13 => m.eq8_13
  | 9, 0 => m.eq9_0
  | 9, 1 => m.eq9_1
  | 9, 2 => m.eq9_2
  | 9, 3 => m.eq9_3
  | 9, 4 => m.eq9_4
  | 9, 5 => m.eq9_5
  | 9, 6 => m.eq9_6
  | 9, 7 => m.eq9_7
  | 9, 8 => m.eq9_8
  | 9, 9 => m.eq9_9
  | 9, 10 => m.eq9_10
  | 9, 11 => m.eq9_11
  | 9, 12 => m.eq9_12
  | 9, 13 => m.eq9_13
  | 10, 0 => m.eq10_0
  | 10, 1 => m.eq10_1
  | 10, 2 => m.eq10_2
  | 10, 3 => m.eq10_3
  | 10, 4 => m.eq10_4
  | 10, 5 => m.eq10_5
  | 10, 6 => m.eq10_6
  | 10, 7 => m.eq10_7
  | 10, 8 => m.eq10_8
  | 10, 9 => m.eq10_9
  | 10, 10 => m.eq10_10
  | 10, 11 => m.eq10_11
  | 10, 12 => m.eq10_12
  | 10, 13 => m.eq10_13
  | 11, 0 => m.eq11_0
  | 11, 1 => m.eq11_1
  | 11, 2 => m.eq11_2
  | 11, 3 => m.eq11_3
  | 11, 4 => m.eq11_4
  | 11, 5 => m.eq11_5
  | 11, 6 => m.eq11_6
  | 11, 7 => m.eq11_7
  | 11, 8 => m.eq11_8
  | 11, 9 => m.eq11_9
  | 11, 10 => m.eq11_10
  | 11, 11 => m.eq11_11
  | 11, 12 => m.eq11_12
  | 11, 13 => m.eq11_13
  | 12, 0 => m.eq12_0
  | 12, 1 => m.eq12_1
  | 12, 2 => m.eq12_2
  | 12, 3 => m.eq12_3
  | 12, 4 => m.eq12_4
  | 12, 5 => m.eq12_5
  | 12, 6 => m.eq12_6
  | 12, 7 => m.eq12_7
  | 12, 8 => m.eq12_8
  | 12, 9 => m.eq12_9
  | 12, 10 => m.eq12_10
  | 12, 11 => m.eq12_11
  | 12, 12 => m.eq12_12
  | 12, 13 => m.eq12_13
  | 13, 0 => m.eq13_0
  | 13, 1 => m.eq13_1
  | 13, 2 => m.eq13_2
  | 13, 3 => m.eq13_3
  | 13, 4 => m.eq13_4
  | 13, 5 => m.eq13_5
  | 13, 6 => m.eq13_6
  | 13, 7 => m.eq13_7
  | 13, 8 => m.eq13_8
  | 13, 9 => m.eq13_9
  | 13, 10 => m.eq13_10
  | 13, 11 => m.eq13_11
  | 13, 12 => m.eq13_12
  | 13, 13 => m.eq13_13
  | _, _ => 0

def Batch.matchTable (b : Batch) (width : ℕ) : MatchTable where
  units := b.units width
  eq0_0 := b.equalMask width 0 0
  eq0_1 := b.equalMask width 0 1
  eq0_2 := b.equalMask width 0 2
  eq0_3 := b.equalMask width 0 3
  eq0_4 := b.equalMask width 0 4
  eq0_5 := b.equalMask width 0 5
  eq0_6 := b.equalMask width 0 6
  eq0_7 := b.equalMask width 0 7
  eq0_8 := b.equalMask width 0 8
  eq0_9 := b.equalMask width 0 9
  eq0_10 := b.equalMask width 0 10
  eq0_11 := b.equalMask width 0 11
  eq0_12 := b.equalMask width 0 12
  eq0_13 := b.equalMask width 0 13
  eq1_0 := b.equalMask width 1 0
  eq1_1 := b.equalMask width 1 1
  eq1_2 := b.equalMask width 1 2
  eq1_3 := b.equalMask width 1 3
  eq1_4 := b.equalMask width 1 4
  eq1_5 := b.equalMask width 1 5
  eq1_6 := b.equalMask width 1 6
  eq1_7 := b.equalMask width 1 7
  eq1_8 := b.equalMask width 1 8
  eq1_9 := b.equalMask width 1 9
  eq1_10 := b.equalMask width 1 10
  eq1_11 := b.equalMask width 1 11
  eq1_12 := b.equalMask width 1 12
  eq1_13 := b.equalMask width 1 13
  eq2_0 := b.equalMask width 2 0
  eq2_1 := b.equalMask width 2 1
  eq2_2 := b.equalMask width 2 2
  eq2_3 := b.equalMask width 2 3
  eq2_4 := b.equalMask width 2 4
  eq2_5 := b.equalMask width 2 5
  eq2_6 := b.equalMask width 2 6
  eq2_7 := b.equalMask width 2 7
  eq2_8 := b.equalMask width 2 8
  eq2_9 := b.equalMask width 2 9
  eq2_10 := b.equalMask width 2 10
  eq2_11 := b.equalMask width 2 11
  eq2_12 := b.equalMask width 2 12
  eq2_13 := b.equalMask width 2 13
  eq3_0 := b.equalMask width 3 0
  eq3_1 := b.equalMask width 3 1
  eq3_2 := b.equalMask width 3 2
  eq3_3 := b.equalMask width 3 3
  eq3_4 := b.equalMask width 3 4
  eq3_5 := b.equalMask width 3 5
  eq3_6 := b.equalMask width 3 6
  eq3_7 := b.equalMask width 3 7
  eq3_8 := b.equalMask width 3 8
  eq3_9 := b.equalMask width 3 9
  eq3_10 := b.equalMask width 3 10
  eq3_11 := b.equalMask width 3 11
  eq3_12 := b.equalMask width 3 12
  eq3_13 := b.equalMask width 3 13
  eq4_0 := b.equalMask width 4 0
  eq4_1 := b.equalMask width 4 1
  eq4_2 := b.equalMask width 4 2
  eq4_3 := b.equalMask width 4 3
  eq4_4 := b.equalMask width 4 4
  eq4_5 := b.equalMask width 4 5
  eq4_6 := b.equalMask width 4 6
  eq4_7 := b.equalMask width 4 7
  eq4_8 := b.equalMask width 4 8
  eq4_9 := b.equalMask width 4 9
  eq4_10 := b.equalMask width 4 10
  eq4_11 := b.equalMask width 4 11
  eq4_12 := b.equalMask width 4 12
  eq4_13 := b.equalMask width 4 13
  eq5_0 := b.equalMask width 5 0
  eq5_1 := b.equalMask width 5 1
  eq5_2 := b.equalMask width 5 2
  eq5_3 := b.equalMask width 5 3
  eq5_4 := b.equalMask width 5 4
  eq5_5 := b.equalMask width 5 5
  eq5_6 := b.equalMask width 5 6
  eq5_7 := b.equalMask width 5 7
  eq5_8 := b.equalMask width 5 8
  eq5_9 := b.equalMask width 5 9
  eq5_10 := b.equalMask width 5 10
  eq5_11 := b.equalMask width 5 11
  eq5_12 := b.equalMask width 5 12
  eq5_13 := b.equalMask width 5 13
  eq6_0 := b.equalMask width 6 0
  eq6_1 := b.equalMask width 6 1
  eq6_2 := b.equalMask width 6 2
  eq6_3 := b.equalMask width 6 3
  eq6_4 := b.equalMask width 6 4
  eq6_5 := b.equalMask width 6 5
  eq6_6 := b.equalMask width 6 6
  eq6_7 := b.equalMask width 6 7
  eq6_8 := b.equalMask width 6 8
  eq6_9 := b.equalMask width 6 9
  eq6_10 := b.equalMask width 6 10
  eq6_11 := b.equalMask width 6 11
  eq6_12 := b.equalMask width 6 12
  eq6_13 := b.equalMask width 6 13
  eq7_0 := b.equalMask width 7 0
  eq7_1 := b.equalMask width 7 1
  eq7_2 := b.equalMask width 7 2
  eq7_3 := b.equalMask width 7 3
  eq7_4 := b.equalMask width 7 4
  eq7_5 := b.equalMask width 7 5
  eq7_6 := b.equalMask width 7 6
  eq7_7 := b.equalMask width 7 7
  eq7_8 := b.equalMask width 7 8
  eq7_9 := b.equalMask width 7 9
  eq7_10 := b.equalMask width 7 10
  eq7_11 := b.equalMask width 7 11
  eq7_12 := b.equalMask width 7 12
  eq7_13 := b.equalMask width 7 13
  eq8_0 := b.equalMask width 8 0
  eq8_1 := b.equalMask width 8 1
  eq8_2 := b.equalMask width 8 2
  eq8_3 := b.equalMask width 8 3
  eq8_4 := b.equalMask width 8 4
  eq8_5 := b.equalMask width 8 5
  eq8_6 := b.equalMask width 8 6
  eq8_7 := b.equalMask width 8 7
  eq8_8 := b.equalMask width 8 8
  eq8_9 := b.equalMask width 8 9
  eq8_10 := b.equalMask width 8 10
  eq8_11 := b.equalMask width 8 11
  eq8_12 := b.equalMask width 8 12
  eq8_13 := b.equalMask width 8 13
  eq9_0 := b.equalMask width 9 0
  eq9_1 := b.equalMask width 9 1
  eq9_2 := b.equalMask width 9 2
  eq9_3 := b.equalMask width 9 3
  eq9_4 := b.equalMask width 9 4
  eq9_5 := b.equalMask width 9 5
  eq9_6 := b.equalMask width 9 6
  eq9_7 := b.equalMask width 9 7
  eq9_8 := b.equalMask width 9 8
  eq9_9 := b.equalMask width 9 9
  eq9_10 := b.equalMask width 9 10
  eq9_11 := b.equalMask width 9 11
  eq9_12 := b.equalMask width 9 12
  eq9_13 := b.equalMask width 9 13
  eq10_0 := b.equalMask width 10 0
  eq10_1 := b.equalMask width 10 1
  eq10_2 := b.equalMask width 10 2
  eq10_3 := b.equalMask width 10 3
  eq10_4 := b.equalMask width 10 4
  eq10_5 := b.equalMask width 10 5
  eq10_6 := b.equalMask width 10 6
  eq10_7 := b.equalMask width 10 7
  eq10_8 := b.equalMask width 10 8
  eq10_9 := b.equalMask width 10 9
  eq10_10 := b.equalMask width 10 10
  eq10_11 := b.equalMask width 10 11
  eq10_12 := b.equalMask width 10 12
  eq10_13 := b.equalMask width 10 13
  eq11_0 := b.equalMask width 11 0
  eq11_1 := b.equalMask width 11 1
  eq11_2 := b.equalMask width 11 2
  eq11_3 := b.equalMask width 11 3
  eq11_4 := b.equalMask width 11 4
  eq11_5 := b.equalMask width 11 5
  eq11_6 := b.equalMask width 11 6
  eq11_7 := b.equalMask width 11 7
  eq11_8 := b.equalMask width 11 8
  eq11_9 := b.equalMask width 11 9
  eq11_10 := b.equalMask width 11 10
  eq11_11 := b.equalMask width 11 11
  eq11_12 := b.equalMask width 11 12
  eq11_13 := b.equalMask width 11 13
  eq12_0 := b.equalMask width 12 0
  eq12_1 := b.equalMask width 12 1
  eq12_2 := b.equalMask width 12 2
  eq12_3 := b.equalMask width 12 3
  eq12_4 := b.equalMask width 12 4
  eq12_5 := b.equalMask width 12 5
  eq12_6 := b.equalMask width 12 6
  eq12_7 := b.equalMask width 12 7
  eq12_8 := b.equalMask width 12 8
  eq12_9 := b.equalMask width 12 9
  eq12_10 := b.equalMask width 12 10
  eq12_11 := b.equalMask width 12 11
  eq12_12 := b.equalMask width 12 12
  eq12_13 := b.equalMask width 12 13
  eq13_0 := b.equalMask width 13 0
  eq13_1 := b.equalMask width 13 1
  eq13_2 := b.equalMask width 13 2
  eq13_3 := b.equalMask width 13 3
  eq13_4 := b.equalMask width 13 4
  eq13_5 := b.equalMask width 13 5
  eq13_6 := b.equalMask width 13 6
  eq13_7 := b.equalMask width 13 7
  eq13_8 := b.equalMask width 13 8
  eq13_9 := b.equalMask width 13 9
  eq13_10 := b.equalMask width 13 10
  eq13_11 := b.equalMask width 13 11
  eq13_12 := b.equalMask width 13 12
  eq13_13 := b.equalMask width 13 13

theorem Batch.lookup_eq (b : Batch) (width : ℕ) (i j : Rim) :
    (b.matchTable width).lookup i j = b.equalMask width i j := by
  fin_cases i <;> fin_cases j <;> rfl

end FiveMinus.Certificate
