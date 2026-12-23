module

public import FiveMinus.CertificateCompiledSoundness000
public import FiveMinus.CertificateCompiledSoundness010
public import FiveMinus.CertificateCompiledSoundness020
public import FiveMinus.CertificateCompiledSoundness030
public import FiveMinus.CertificateCompiledSoundness040
public import FiveMinus.CertificateCompiledSoundness050
public import FiveMinus.CertificateCompiledSoundness060
public import FiveMinus.CertificateCompiledSoundness070
public import FiveMinus.CertificateCompiledSoundness080
public import FiveMinus.CertificateCompiledSoundness090
public import FiveMinus.CertificateCompiledSoundness100
public import FiveMinus.CertificateCompiledSoundness110
public import FiveMinus.CertificateCompiledSoundness120
public import FiveMinus.CertificateCompiledSoundness130
public import FiveMinus.CertificateCompiledSoundness140
public import FiveMinus.CertificateCompiledSoundness150
public import FiveMinus.CertificateCompiledSoundness160
public import FiveMinus.CertificateCompiledSoundness170
public import FiveMinus.CertificateCompiledSoundness180
public import FiveMinus.CertificateCompiledSoundness190

@[expose] public section

/-! The programs sum exactly the terms in the supplied certificate. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledTotal_eq (m : MatchTable) :
    compiledTotal m =
      (flatCodeGroups.map (fun g => (g.map (fun c => m.testValue (decodeTest c))).sum)).sum := by
  apply congrArg List.sum
  exact
    congrArg₂ List.cons (compiledGroup0_eq m) (
    congrArg₂ List.cons (compiledGroup1_eq m) (
    congrArg₂ List.cons (compiledGroup2_eq m) (
    congrArg₂ List.cons (compiledGroup3_eq m) (
    congrArg₂ List.cons (compiledGroup4_eq m) (
    congrArg₂ List.cons (compiledGroup5_eq m) (
    congrArg₂ List.cons (compiledGroup6_eq m) (
    congrArg₂ List.cons (compiledGroup7_eq m) (
    congrArg₂ List.cons (compiledGroup8_eq m) (
    congrArg₂ List.cons (compiledGroup9_eq m) (
    congrArg₂ List.cons (compiledGroup10_eq m) (
    congrArg₂ List.cons (compiledGroup11_eq m) (
    congrArg₂ List.cons (compiledGroup12_eq m) (
    congrArg₂ List.cons (compiledGroup13_eq m) (
    congrArg₂ List.cons (compiledGroup14_eq m) (
    congrArg₂ List.cons (compiledGroup15_eq m) (
    congrArg₂ List.cons (compiledGroup16_eq m) (
    congrArg₂ List.cons (compiledGroup17_eq m) (
    congrArg₂ List.cons (compiledGroup18_eq m) (
    congrArg₂ List.cons (compiledGroup19_eq m) (
    congrArg₂ List.cons (compiledGroup20_eq m) (
    congrArg₂ List.cons (compiledGroup21_eq m) (
    congrArg₂ List.cons (compiledGroup22_eq m) (
    congrArg₂ List.cons (compiledGroup23_eq m) (
    congrArg₂ List.cons (compiledGroup24_eq m) (
    congrArg₂ List.cons (compiledGroup25_eq m) (
    congrArg₂ List.cons (compiledGroup26_eq m) (
    congrArg₂ List.cons (compiledGroup27_eq m) (
    congrArg₂ List.cons (compiledGroup28_eq m) (
    congrArg₂ List.cons (compiledGroup29_eq m) (
    congrArg₂ List.cons (compiledGroup30_eq m) (
    congrArg₂ List.cons (compiledGroup31_eq m) (
    congrArg₂ List.cons (compiledGroup32_eq m) (
    congrArg₂ List.cons (compiledGroup33_eq m) (
    congrArg₂ List.cons (compiledGroup34_eq m) (
    congrArg₂ List.cons (compiledGroup35_eq m) (
    congrArg₂ List.cons (compiledGroup36_eq m) (
    congrArg₂ List.cons (compiledGroup37_eq m) (
    congrArg₂ List.cons (compiledGroup38_eq m) (
    congrArg₂ List.cons (compiledGroup39_eq m) (
    congrArg₂ List.cons (compiledGroup40_eq m) (
    congrArg₂ List.cons (compiledGroup41_eq m) (
    congrArg₂ List.cons (compiledGroup42_eq m) (
    congrArg₂ List.cons (compiledGroup43_eq m) (
    congrArg₂ List.cons (compiledGroup44_eq m) (
    congrArg₂ List.cons (compiledGroup45_eq m) (
    congrArg₂ List.cons (compiledGroup46_eq m) (
    congrArg₂ List.cons (compiledGroup47_eq m) (
    congrArg₂ List.cons (compiledGroup48_eq m) (
    congrArg₂ List.cons (compiledGroup49_eq m) (
    congrArg₂ List.cons (compiledGroup50_eq m) (
    congrArg₂ List.cons (compiledGroup51_eq m) (
    congrArg₂ List.cons (compiledGroup52_eq m) (
    congrArg₂ List.cons (compiledGroup53_eq m) (
    congrArg₂ List.cons (compiledGroup54_eq m) (
    congrArg₂ List.cons (compiledGroup55_eq m) (
    congrArg₂ List.cons (compiledGroup56_eq m) (
    congrArg₂ List.cons (compiledGroup57_eq m) (
    congrArg₂ List.cons (compiledGroup58_eq m) (
    congrArg₂ List.cons (compiledGroup59_eq m) (
    congrArg₂ List.cons (compiledGroup60_eq m) (
    congrArg₂ List.cons (compiledGroup61_eq m) (
    congrArg₂ List.cons (compiledGroup62_eq m) (
    congrArg₂ List.cons (compiledGroup63_eq m) (
    congrArg₂ List.cons (compiledGroup64_eq m) (
    congrArg₂ List.cons (compiledGroup65_eq m) (
    congrArg₂ List.cons (compiledGroup66_eq m) (
    congrArg₂ List.cons (compiledGroup67_eq m) (
    congrArg₂ List.cons (compiledGroup68_eq m) (
    congrArg₂ List.cons (compiledGroup69_eq m) (
    congrArg₂ List.cons (compiledGroup70_eq m) (
    congrArg₂ List.cons (compiledGroup71_eq m) (
    congrArg₂ List.cons (compiledGroup72_eq m) (
    congrArg₂ List.cons (compiledGroup73_eq m) (
    congrArg₂ List.cons (compiledGroup74_eq m) (
    congrArg₂ List.cons (compiledGroup75_eq m) (
    congrArg₂ List.cons (compiledGroup76_eq m) (
    congrArg₂ List.cons (compiledGroup77_eq m) (
    congrArg₂ List.cons (compiledGroup78_eq m) (
    congrArg₂ List.cons (compiledGroup79_eq m) (
    congrArg₂ List.cons (compiledGroup80_eq m) (
    congrArg₂ List.cons (compiledGroup81_eq m) (
    congrArg₂ List.cons (compiledGroup82_eq m) (
    congrArg₂ List.cons (compiledGroup83_eq m) (
    congrArg₂ List.cons (compiledGroup84_eq m) (
    congrArg₂ List.cons (compiledGroup85_eq m) (
    congrArg₂ List.cons (compiledGroup86_eq m) (
    congrArg₂ List.cons (compiledGroup87_eq m) (
    congrArg₂ List.cons (compiledGroup88_eq m) (
    congrArg₂ List.cons (compiledGroup89_eq m) (
    congrArg₂ List.cons (compiledGroup90_eq m) (
    congrArg₂ List.cons (compiledGroup91_eq m) (
    congrArg₂ List.cons (compiledGroup92_eq m) (
    congrArg₂ List.cons (compiledGroup93_eq m) (
    congrArg₂ List.cons (compiledGroup94_eq m) (
    congrArg₂ List.cons (compiledGroup95_eq m) (
    congrArg₂ List.cons (compiledGroup96_eq m) (
    congrArg₂ List.cons (compiledGroup97_eq m) (
    congrArg₂ List.cons (compiledGroup98_eq m) (
    congrArg₂ List.cons (compiledGroup99_eq m) (
    congrArg₂ List.cons (compiledGroup100_eq m) (
    congrArg₂ List.cons (compiledGroup101_eq m) (
    congrArg₂ List.cons (compiledGroup102_eq m) (
    congrArg₂ List.cons (compiledGroup103_eq m) (
    congrArg₂ List.cons (compiledGroup104_eq m) (
    congrArg₂ List.cons (compiledGroup105_eq m) (
    congrArg₂ List.cons (compiledGroup106_eq m) (
    congrArg₂ List.cons (compiledGroup107_eq m) (
    congrArg₂ List.cons (compiledGroup108_eq m) (
    congrArg₂ List.cons (compiledGroup109_eq m) (
    congrArg₂ List.cons (compiledGroup110_eq m) (
    congrArg₂ List.cons (compiledGroup111_eq m) (
    congrArg₂ List.cons (compiledGroup112_eq m) (
    congrArg₂ List.cons (compiledGroup113_eq m) (
    congrArg₂ List.cons (compiledGroup114_eq m) (
    congrArg₂ List.cons (compiledGroup115_eq m) (
    congrArg₂ List.cons (compiledGroup116_eq m) (
    congrArg₂ List.cons (compiledGroup117_eq m) (
    congrArg₂ List.cons (compiledGroup118_eq m) (
    congrArg₂ List.cons (compiledGroup119_eq m) (
    congrArg₂ List.cons (compiledGroup120_eq m) (
    congrArg₂ List.cons (compiledGroup121_eq m) (
    congrArg₂ List.cons (compiledGroup122_eq m) (
    congrArg₂ List.cons (compiledGroup123_eq m) (
    congrArg₂ List.cons (compiledGroup124_eq m) (
    congrArg₂ List.cons (compiledGroup125_eq m) (
    congrArg₂ List.cons (compiledGroup126_eq m) (
    congrArg₂ List.cons (compiledGroup127_eq m) (
    congrArg₂ List.cons (compiledGroup128_eq m) (
    congrArg₂ List.cons (compiledGroup129_eq m) (
    congrArg₂ List.cons (compiledGroup130_eq m) (
    congrArg₂ List.cons (compiledGroup131_eq m) (
    congrArg₂ List.cons (compiledGroup132_eq m) (
    congrArg₂ List.cons (compiledGroup133_eq m) (
    congrArg₂ List.cons (compiledGroup134_eq m) (
    congrArg₂ List.cons (compiledGroup135_eq m) (
    congrArg₂ List.cons (compiledGroup136_eq m) (
    congrArg₂ List.cons (compiledGroup137_eq m) (
    congrArg₂ List.cons (compiledGroup138_eq m) (
    congrArg₂ List.cons (compiledGroup139_eq m) (
    congrArg₂ List.cons (compiledGroup140_eq m) (
    congrArg₂ List.cons (compiledGroup141_eq m) (
    congrArg₂ List.cons (compiledGroup142_eq m) (
    congrArg₂ List.cons (compiledGroup143_eq m) (
    congrArg₂ List.cons (compiledGroup144_eq m) (
    congrArg₂ List.cons (compiledGroup145_eq m) (
    congrArg₂ List.cons (compiledGroup146_eq m) (
    congrArg₂ List.cons (compiledGroup147_eq m) (
    congrArg₂ List.cons (compiledGroup148_eq m) (
    congrArg₂ List.cons (compiledGroup149_eq m) (
    congrArg₂ List.cons (compiledGroup150_eq m) (
    congrArg₂ List.cons (compiledGroup151_eq m) (
    congrArg₂ List.cons (compiledGroup152_eq m) (
    congrArg₂ List.cons (compiledGroup153_eq m) (
    congrArg₂ List.cons (compiledGroup154_eq m) (
    congrArg₂ List.cons (compiledGroup155_eq m) (
    congrArg₂ List.cons (compiledGroup156_eq m) (
    congrArg₂ List.cons (compiledGroup157_eq m) (
    congrArg₂ List.cons (compiledGroup158_eq m) (
    congrArg₂ List.cons (compiledGroup159_eq m) (
    congrArg₂ List.cons (compiledGroup160_eq m) (
    congrArg₂ List.cons (compiledGroup161_eq m) (
    congrArg₂ List.cons (compiledGroup162_eq m) (
    congrArg₂ List.cons (compiledGroup163_eq m) (
    congrArg₂ List.cons (compiledGroup164_eq m) (
    congrArg₂ List.cons (compiledGroup165_eq m) (
    congrArg₂ List.cons (compiledGroup166_eq m) (
    congrArg₂ List.cons (compiledGroup167_eq m) (
    congrArg₂ List.cons (compiledGroup168_eq m) (
    congrArg₂ List.cons (compiledGroup169_eq m) (
    congrArg₂ List.cons (compiledGroup170_eq m) (
    congrArg₂ List.cons (compiledGroup171_eq m) (
    congrArg₂ List.cons (compiledGroup172_eq m) (
    congrArg₂ List.cons (compiledGroup173_eq m) (
    congrArg₂ List.cons (compiledGroup174_eq m) (
    congrArg₂ List.cons (compiledGroup175_eq m) (
    congrArg₂ List.cons (compiledGroup176_eq m) (
    congrArg₂ List.cons (compiledGroup177_eq m) (
    congrArg₂ List.cons (compiledGroup178_eq m) (
    congrArg₂ List.cons (compiledGroup179_eq m) (
    congrArg₂ List.cons (compiledGroup180_eq m) (
    congrArg₂ List.cons (compiledGroup181_eq m) (
    congrArg₂ List.cons (compiledGroup182_eq m) (
    congrArg₂ List.cons (compiledGroup183_eq m) (
    congrArg₂ List.cons (compiledGroup184_eq m) (
    congrArg₂ List.cons (compiledGroup185_eq m) (
    congrArg₂ List.cons (compiledGroup186_eq m) (
    congrArg₂ List.cons (compiledGroup187_eq m) (
    congrArg₂ List.cons (compiledGroup188_eq m) (
    congrArg₂ List.cons (compiledGroup189_eq m) (
    congrArg₂ List.cons (compiledGroup190_eq m) (
    congrArg₂ List.cons (compiledGroup191_eq m) (
    congrArg₂ List.cons (compiledGroup192_eq m) (
    congrArg₂ List.cons (compiledGroup193_eq m) (
    congrArg₂ List.cons (compiledGroup194_eq m) (
    congrArg₂ List.cons (compiledGroup195_eq m) (
    congrArg₂ List.cons (compiledGroup196_eq m) (
    congrArg₂ List.cons (compiledGroup197_eq m) (
    congrArg₂ List.cons (compiledGroup198_eq m) (
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end FiveMinus.Certificate
