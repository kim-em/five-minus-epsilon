module

public import FiveMinus.CertificateTestShapes000
public import FiveMinus.CertificateTestShapes008
public import FiveMinus.CertificateTestShapes016
public import FiveMinus.CertificateTestShapes024
public import FiveMinus.CertificateTestShapes032
public import FiveMinus.CertificateTestShapes040
public import FiveMinus.CertificateTestShapes048
public import FiveMinus.CertificateTestShapes056
public import FiveMinus.CertificateTestShapes064
public import FiveMinus.CertificateTestShapes072
public import FiveMinus.CertificateTestShapes080
public import FiveMinus.CertificateTestShapes088
public import FiveMinus.CertificateTestShapes096
public import FiveMinus.CertificateTestShapes104
public import FiveMinus.CertificateTestShapes112
public import FiveMinus.CertificateTestShapes120
public import FiveMinus.CertificateTestShapes128
public import FiveMinus.CertificateTestShapes136
public import FiveMinus.CertificateTestShapes144
public import FiveMinus.CertificateTestShapes152
public import FiveMinus.CertificateTestShapes160
public import FiveMinus.CertificateTestShapes168
public import FiveMinus.CertificateTestShapes176
public import FiveMinus.CertificateTestShapes184
public import FiveMinus.CertificateTestShapes192

@[expose] public section

/-! The supplied flat tests are valid chord diagrams. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem flatTestGroups_valid : flatCodeGroups.all validTestGroup = true := by
  simp only [flatCodeGroups, List.all_cons, List.all_nil, Bool.true_and,
    validTestGroup0_check, validTestGroup1_check, validTestGroup2_check, validTestGroup3_check, validTestGroup4_check,
    validTestGroup5_check, validTestGroup6_check, validTestGroup7_check, validTestGroup8_check, validTestGroup9_check,
    validTestGroup10_check, validTestGroup11_check, validTestGroup12_check, validTestGroup13_check, validTestGroup14_check,
    validTestGroup15_check, validTestGroup16_check, validTestGroup17_check, validTestGroup18_check, validTestGroup19_check,
    validTestGroup20_check, validTestGroup21_check, validTestGroup22_check, validTestGroup23_check, validTestGroup24_check,
    validTestGroup25_check, validTestGroup26_check, validTestGroup27_check, validTestGroup28_check, validTestGroup29_check,
    validTestGroup30_check, validTestGroup31_check, validTestGroup32_check, validTestGroup33_check, validTestGroup34_check,
    validTestGroup35_check, validTestGroup36_check, validTestGroup37_check, validTestGroup38_check, validTestGroup39_check,
    validTestGroup40_check, validTestGroup41_check, validTestGroup42_check, validTestGroup43_check, validTestGroup44_check,
    validTestGroup45_check, validTestGroup46_check, validTestGroup47_check, validTestGroup48_check, validTestGroup49_check,
    validTestGroup50_check, validTestGroup51_check, validTestGroup52_check, validTestGroup53_check, validTestGroup54_check,
    validTestGroup55_check, validTestGroup56_check, validTestGroup57_check, validTestGroup58_check, validTestGroup59_check,
    validTestGroup60_check, validTestGroup61_check, validTestGroup62_check, validTestGroup63_check, validTestGroup64_check,
    validTestGroup65_check, validTestGroup66_check, validTestGroup67_check, validTestGroup68_check, validTestGroup69_check,
    validTestGroup70_check, validTestGroup71_check, validTestGroup72_check, validTestGroup73_check, validTestGroup74_check,
    validTestGroup75_check, validTestGroup76_check, validTestGroup77_check, validTestGroup78_check, validTestGroup79_check,
    validTestGroup80_check, validTestGroup81_check, validTestGroup82_check, validTestGroup83_check, validTestGroup84_check,
    validTestGroup85_check, validTestGroup86_check, validTestGroup87_check, validTestGroup88_check, validTestGroup89_check,
    validTestGroup90_check, validTestGroup91_check, validTestGroup92_check, validTestGroup93_check, validTestGroup94_check,
    validTestGroup95_check, validTestGroup96_check, validTestGroup97_check, validTestGroup98_check, validTestGroup99_check,
    validTestGroup100_check, validTestGroup101_check, validTestGroup102_check, validTestGroup103_check, validTestGroup104_check,
    validTestGroup105_check, validTestGroup106_check, validTestGroup107_check, validTestGroup108_check, validTestGroup109_check,
    validTestGroup110_check, validTestGroup111_check, validTestGroup112_check, validTestGroup113_check, validTestGroup114_check,
    validTestGroup115_check, validTestGroup116_check, validTestGroup117_check, validTestGroup118_check, validTestGroup119_check,
    validTestGroup120_check, validTestGroup121_check, validTestGroup122_check, validTestGroup123_check, validTestGroup124_check,
    validTestGroup125_check, validTestGroup126_check, validTestGroup127_check, validTestGroup128_check, validTestGroup129_check,
    validTestGroup130_check, validTestGroup131_check, validTestGroup132_check, validTestGroup133_check, validTestGroup134_check,
    validTestGroup135_check, validTestGroup136_check, validTestGroup137_check, validTestGroup138_check, validTestGroup139_check,
    validTestGroup140_check, validTestGroup141_check, validTestGroup142_check, validTestGroup143_check, validTestGroup144_check,
    validTestGroup145_check, validTestGroup146_check, validTestGroup147_check, validTestGroup148_check, validTestGroup149_check,
    validTestGroup150_check, validTestGroup151_check, validTestGroup152_check, validTestGroup153_check, validTestGroup154_check,
    validTestGroup155_check, validTestGroup156_check, validTestGroup157_check, validTestGroup158_check, validTestGroup159_check,
    validTestGroup160_check, validTestGroup161_check, validTestGroup162_check, validTestGroup163_check, validTestGroup164_check,
    validTestGroup165_check, validTestGroup166_check, validTestGroup167_check, validTestGroup168_check, validTestGroup169_check,
    validTestGroup170_check, validTestGroup171_check, validTestGroup172_check, validTestGroup173_check, validTestGroup174_check,
    validTestGroup175_check, validTestGroup176_check, validTestGroup177_check, validTestGroup178_check, validTestGroup179_check,
    validTestGroup180_check, validTestGroup181_check, validTestGroup182_check, validTestGroup183_check, validTestGroup184_check,
    validTestGroup185_check, validTestGroup186_check, validTestGroup187_check, validTestGroup188_check, validTestGroup189_check,
    validTestGroup190_check, validTestGroup191_check, validTestGroup192_check, validTestGroup193_check, validTestGroup194_check,
    validTestGroup195_check, validTestGroup196_check, validTestGroup197_check, validTestGroup198_check,
    ]

theorem flatTest_valid {codes : List ℕ} (hg : codes ∈ flatCodeGroups)
    {c : ℕ} (hc : c ∈ codes) : (decodeTest c).valid = true :=
  List.all_eq_true.mp (List.all_eq_true.mp flatTestGroups_valid codes hg) c hc

end FiveMinus.Certificate
