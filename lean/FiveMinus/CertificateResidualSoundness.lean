module

public import FiveMinus.CertificateResidualSoundness000
public import FiveMinus.CertificateResidualSoundness008
public import FiveMinus.CertificateResidualSoundness016
public import FiveMinus.CertificateResidualSoundness024
public import FiveMinus.CertificateResidualSoundness032
public import FiveMinus.CertificateResidualSoundness040
public import FiveMinus.CertificateResidualSoundness048
public import FiveMinus.CertificateResidualSoundness056
public import FiveMinus.CertificateResidualSoundness064
public import FiveMinus.CertificateResidualSoundness072
public import FiveMinus.CertificateResidualSoundness080
public import FiveMinus.CertificateResidualSoundness088
public import FiveMinus.CertificateResidualSoundness096
public import FiveMinus.CertificateResidualSoundness104
public import FiveMinus.CertificateResidualSoundness112
public import FiveMinus.CertificateResidualSoundness120
public import FiveMinus.CertificateResidualSoundness128
public import FiveMinus.CertificateResidualSoundness136
public import FiveMinus.CertificateResidualSoundness144
public import FiveMinus.CertificateResidualSoundness152
public import FiveMinus.CertificateResidualSoundness160
public import FiveMinus.CertificateResidualSoundness168
public import FiveMinus.CertificateResidualSoundness176
public import FiveMinus.CertificateResidualSoundness184
public import FiveMinus.CertificateResidualSoundness192
public import FiveMinus.CertificateResidualSoundness200
public import FiveMinus.CertificateResidualSoundness208
public import FiveMinus.CertificateResidualSoundness216
public import FiveMinus.CertificateResidualSoundness224
public import FiveMinus.CertificateResidualSoundness232

@[expose] public section

/-! The compiled programs evaluate the supplied signed equality indicators. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualPrograms_eq (m : MatchTable) :
    residualPrograms m = residualGroups.map (fun g => (g.map m.codeResidual).sum) := by
  exact
    congrArg₂ List.cons (residualProgram0_eq m) (
    congrArg₂ List.cons (residualProgram1_eq m) (
    congrArg₂ List.cons (residualProgram2_eq m) (
    congrArg₂ List.cons (residualProgram3_eq m) (
    congrArg₂ List.cons (residualProgram4_eq m) (
    congrArg₂ List.cons (residualProgram5_eq m) (
    congrArg₂ List.cons (residualProgram6_eq m) (
    congrArg₂ List.cons (residualProgram7_eq m) (
    congrArg₂ List.cons (residualProgram8_eq m) (
    congrArg₂ List.cons (residualProgram9_eq m) (
    congrArg₂ List.cons (residualProgram10_eq m) (
    congrArg₂ List.cons (residualProgram11_eq m) (
    congrArg₂ List.cons (residualProgram12_eq m) (
    congrArg₂ List.cons (residualProgram13_eq m) (
    congrArg₂ List.cons (residualProgram14_eq m) (
    congrArg₂ List.cons (residualProgram15_eq m) (
    congrArg₂ List.cons (residualProgram16_eq m) (
    congrArg₂ List.cons (residualProgram17_eq m) (
    congrArg₂ List.cons (residualProgram18_eq m) (
    congrArg₂ List.cons (residualProgram19_eq m) (
    congrArg₂ List.cons (residualProgram20_eq m) (
    congrArg₂ List.cons (residualProgram21_eq m) (
    congrArg₂ List.cons (residualProgram22_eq m) (
    congrArg₂ List.cons (residualProgram23_eq m) (
    congrArg₂ List.cons (residualProgram24_eq m) (
    congrArg₂ List.cons (residualProgram25_eq m) (
    congrArg₂ List.cons (residualProgram26_eq m) (
    congrArg₂ List.cons (residualProgram27_eq m) (
    congrArg₂ List.cons (residualProgram28_eq m) (
    congrArg₂ List.cons (residualProgram29_eq m) (
    congrArg₂ List.cons (residualProgram30_eq m) (
    congrArg₂ List.cons (residualProgram31_eq m) (
    congrArg₂ List.cons (residualProgram32_eq m) (
    congrArg₂ List.cons (residualProgram33_eq m) (
    congrArg₂ List.cons (residualProgram34_eq m) (
    congrArg₂ List.cons (residualProgram35_eq m) (
    congrArg₂ List.cons (residualProgram36_eq m) (
    congrArg₂ List.cons (residualProgram37_eq m) (
    congrArg₂ List.cons (residualProgram38_eq m) (
    congrArg₂ List.cons (residualProgram39_eq m) (
    congrArg₂ List.cons (residualProgram40_eq m) (
    congrArg₂ List.cons (residualProgram41_eq m) (
    congrArg₂ List.cons (residualProgram42_eq m) (
    congrArg₂ List.cons (residualProgram43_eq m) (
    congrArg₂ List.cons (residualProgram44_eq m) (
    congrArg₂ List.cons (residualProgram45_eq m) (
    congrArg₂ List.cons (residualProgram46_eq m) (
    congrArg₂ List.cons (residualProgram47_eq m) (
    congrArg₂ List.cons (residualProgram48_eq m) (
    congrArg₂ List.cons (residualProgram49_eq m) (
    congrArg₂ List.cons (residualProgram50_eq m) (
    congrArg₂ List.cons (residualProgram51_eq m) (
    congrArg₂ List.cons (residualProgram52_eq m) (
    congrArg₂ List.cons (residualProgram53_eq m) (
    congrArg₂ List.cons (residualProgram54_eq m) (
    congrArg₂ List.cons (residualProgram55_eq m) (
    congrArg₂ List.cons (residualProgram56_eq m) (
    congrArg₂ List.cons (residualProgram57_eq m) (
    congrArg₂ List.cons (residualProgram58_eq m) (
    congrArg₂ List.cons (residualProgram59_eq m) (
    congrArg₂ List.cons (residualProgram60_eq m) (
    congrArg₂ List.cons (residualProgram61_eq m) (
    congrArg₂ List.cons (residualProgram62_eq m) (
    congrArg₂ List.cons (residualProgram63_eq m) (
    congrArg₂ List.cons (residualProgram64_eq m) (
    congrArg₂ List.cons (residualProgram65_eq m) (
    congrArg₂ List.cons (residualProgram66_eq m) (
    congrArg₂ List.cons (residualProgram67_eq m) (
    congrArg₂ List.cons (residualProgram68_eq m) (
    congrArg₂ List.cons (residualProgram69_eq m) (
    congrArg₂ List.cons (residualProgram70_eq m) (
    congrArg₂ List.cons (residualProgram71_eq m) (
    congrArg₂ List.cons (residualProgram72_eq m) (
    congrArg₂ List.cons (residualProgram73_eq m) (
    congrArg₂ List.cons (residualProgram74_eq m) (
    congrArg₂ List.cons (residualProgram75_eq m) (
    congrArg₂ List.cons (residualProgram76_eq m) (
    congrArg₂ List.cons (residualProgram77_eq m) (
    congrArg₂ List.cons (residualProgram78_eq m) (
    congrArg₂ List.cons (residualProgram79_eq m) (
    congrArg₂ List.cons (residualProgram80_eq m) (
    congrArg₂ List.cons (residualProgram81_eq m) (
    congrArg₂ List.cons (residualProgram82_eq m) (
    congrArg₂ List.cons (residualProgram83_eq m) (
    congrArg₂ List.cons (residualProgram84_eq m) (
    congrArg₂ List.cons (residualProgram85_eq m) (
    congrArg₂ List.cons (residualProgram86_eq m) (
    congrArg₂ List.cons (residualProgram87_eq m) (
    congrArg₂ List.cons (residualProgram88_eq m) (
    congrArg₂ List.cons (residualProgram89_eq m) (
    congrArg₂ List.cons (residualProgram90_eq m) (
    congrArg₂ List.cons (residualProgram91_eq m) (
    congrArg₂ List.cons (residualProgram92_eq m) (
    congrArg₂ List.cons (residualProgram93_eq m) (
    congrArg₂ List.cons (residualProgram94_eq m) (
    congrArg₂ List.cons (residualProgram95_eq m) (
    congrArg₂ List.cons (residualProgram96_eq m) (
    congrArg₂ List.cons (residualProgram97_eq m) (
    congrArg₂ List.cons (residualProgram98_eq m) (
    congrArg₂ List.cons (residualProgram99_eq m) (
    congrArg₂ List.cons (residualProgram100_eq m) (
    congrArg₂ List.cons (residualProgram101_eq m) (
    congrArg₂ List.cons (residualProgram102_eq m) (
    congrArg₂ List.cons (residualProgram103_eq m) (
    congrArg₂ List.cons (residualProgram104_eq m) (
    congrArg₂ List.cons (residualProgram105_eq m) (
    congrArg₂ List.cons (residualProgram106_eq m) (
    congrArg₂ List.cons (residualProgram107_eq m) (
    congrArg₂ List.cons (residualProgram108_eq m) (
    congrArg₂ List.cons (residualProgram109_eq m) (
    congrArg₂ List.cons (residualProgram110_eq m) (
    congrArg₂ List.cons (residualProgram111_eq m) (
    congrArg₂ List.cons (residualProgram112_eq m) (
    congrArg₂ List.cons (residualProgram113_eq m) (
    congrArg₂ List.cons (residualProgram114_eq m) (
    congrArg₂ List.cons (residualProgram115_eq m) (
    congrArg₂ List.cons (residualProgram116_eq m) (
    congrArg₂ List.cons (residualProgram117_eq m) (
    congrArg₂ List.cons (residualProgram118_eq m) (
    congrArg₂ List.cons (residualProgram119_eq m) (
    congrArg₂ List.cons (residualProgram120_eq m) (
    congrArg₂ List.cons (residualProgram121_eq m) (
    congrArg₂ List.cons (residualProgram122_eq m) (
    congrArg₂ List.cons (residualProgram123_eq m) (
    congrArg₂ List.cons (residualProgram124_eq m) (
    congrArg₂ List.cons (residualProgram125_eq m) (
    congrArg₂ List.cons (residualProgram126_eq m) (
    congrArg₂ List.cons (residualProgram127_eq m) (
    congrArg₂ List.cons (residualProgram128_eq m) (
    congrArg₂ List.cons (residualProgram129_eq m) (
    congrArg₂ List.cons (residualProgram130_eq m) (
    congrArg₂ List.cons (residualProgram131_eq m) (
    congrArg₂ List.cons (residualProgram132_eq m) (
    congrArg₂ List.cons (residualProgram133_eq m) (
    congrArg₂ List.cons (residualProgram134_eq m) (
    congrArg₂ List.cons (residualProgram135_eq m) (
    congrArg₂ List.cons (residualProgram136_eq m) (
    congrArg₂ List.cons (residualProgram137_eq m) (
    congrArg₂ List.cons (residualProgram138_eq m) (
    congrArg₂ List.cons (residualProgram139_eq m) (
    congrArg₂ List.cons (residualProgram140_eq m) (
    congrArg₂ List.cons (residualProgram141_eq m) (
    congrArg₂ List.cons (residualProgram142_eq m) (
    congrArg₂ List.cons (residualProgram143_eq m) (
    congrArg₂ List.cons (residualProgram144_eq m) (
    congrArg₂ List.cons (residualProgram145_eq m) (
    congrArg₂ List.cons (residualProgram146_eq m) (
    congrArg₂ List.cons (residualProgram147_eq m) (
    congrArg₂ List.cons (residualProgram148_eq m) (
    congrArg₂ List.cons (residualProgram149_eq m) (
    congrArg₂ List.cons (residualProgram150_eq m) (
    congrArg₂ List.cons (residualProgram151_eq m) (
    congrArg₂ List.cons (residualProgram152_eq m) (
    congrArg₂ List.cons (residualProgram153_eq m) (
    congrArg₂ List.cons (residualProgram154_eq m) (
    congrArg₂ List.cons (residualProgram155_eq m) (
    congrArg₂ List.cons (residualProgram156_eq m) (
    congrArg₂ List.cons (residualProgram157_eq m) (
    congrArg₂ List.cons (residualProgram158_eq m) (
    congrArg₂ List.cons (residualProgram159_eq m) (
    congrArg₂ List.cons (residualProgram160_eq m) (
    congrArg₂ List.cons (residualProgram161_eq m) (
    congrArg₂ List.cons (residualProgram162_eq m) (
    congrArg₂ List.cons (residualProgram163_eq m) (
    congrArg₂ List.cons (residualProgram164_eq m) (
    congrArg₂ List.cons (residualProgram165_eq m) (
    congrArg₂ List.cons (residualProgram166_eq m) (
    congrArg₂ List.cons (residualProgram167_eq m) (
    congrArg₂ List.cons (residualProgram168_eq m) (
    congrArg₂ List.cons (residualProgram169_eq m) (
    congrArg₂ List.cons (residualProgram170_eq m) (
    congrArg₂ List.cons (residualProgram171_eq m) (
    congrArg₂ List.cons (residualProgram172_eq m) (
    congrArg₂ List.cons (residualProgram173_eq m) (
    congrArg₂ List.cons (residualProgram174_eq m) (
    congrArg₂ List.cons (residualProgram175_eq m) (
    congrArg₂ List.cons (residualProgram176_eq m) (
    congrArg₂ List.cons (residualProgram177_eq m) (
    congrArg₂ List.cons (residualProgram178_eq m) (
    congrArg₂ List.cons (residualProgram179_eq m) (
    congrArg₂ List.cons (residualProgram180_eq m) (
    congrArg₂ List.cons (residualProgram181_eq m) (
    congrArg₂ List.cons (residualProgram182_eq m) (
    congrArg₂ List.cons (residualProgram183_eq m) (
    congrArg₂ List.cons (residualProgram184_eq m) (
    congrArg₂ List.cons (residualProgram185_eq m) (
    congrArg₂ List.cons (residualProgram186_eq m) (
    congrArg₂ List.cons (residualProgram187_eq m) (
    congrArg₂ List.cons (residualProgram188_eq m) (
    congrArg₂ List.cons (residualProgram189_eq m) (
    congrArg₂ List.cons (residualProgram190_eq m) (
    congrArg₂ List.cons (residualProgram191_eq m) (
    congrArg₂ List.cons (residualProgram192_eq m) (
    congrArg₂ List.cons (residualProgram193_eq m) (
    congrArg₂ List.cons (residualProgram194_eq m) (
    congrArg₂ List.cons (residualProgram195_eq m) (
    congrArg₂ List.cons (residualProgram196_eq m) (
    congrArg₂ List.cons (residualProgram197_eq m) (
    congrArg₂ List.cons (residualProgram198_eq m) (
    congrArg₂ List.cons (residualProgram199_eq m) (
    congrArg₂ List.cons (residualProgram200_eq m) (
    congrArg₂ List.cons (residualProgram201_eq m) (
    congrArg₂ List.cons (residualProgram202_eq m) (
    congrArg₂ List.cons (residualProgram203_eq m) (
    congrArg₂ List.cons (residualProgram204_eq m) (
    congrArg₂ List.cons (residualProgram205_eq m) (
    congrArg₂ List.cons (residualProgram206_eq m) (
    congrArg₂ List.cons (residualProgram207_eq m) (
    congrArg₂ List.cons (residualProgram208_eq m) (
    congrArg₂ List.cons (residualProgram209_eq m) (
    congrArg₂ List.cons (residualProgram210_eq m) (
    congrArg₂ List.cons (residualProgram211_eq m) (
    congrArg₂ List.cons (residualProgram212_eq m) (
    congrArg₂ List.cons (residualProgram213_eq m) (
    congrArg₂ List.cons (residualProgram214_eq m) (
    congrArg₂ List.cons (residualProgram215_eq m) (
    congrArg₂ List.cons (residualProgram216_eq m) (
    congrArg₂ List.cons (residualProgram217_eq m) (
    congrArg₂ List.cons (residualProgram218_eq m) (
    congrArg₂ List.cons (residualProgram219_eq m) (
    congrArg₂ List.cons (residualProgram220_eq m) (
    congrArg₂ List.cons (residualProgram221_eq m) (
    congrArg₂ List.cons (residualProgram222_eq m) (
    congrArg₂ List.cons (residualProgram223_eq m) (
    congrArg₂ List.cons (residualProgram224_eq m) (
    congrArg₂ List.cons (residualProgram225_eq m) (
    congrArg₂ List.cons (residualProgram226_eq m) (
    congrArg₂ List.cons (residualProgram227_eq m) (
    congrArg₂ List.cons (residualProgram228_eq m) (
    congrArg₂ List.cons (residualProgram229_eq m) (
    congrArg₂ List.cons (residualProgram230_eq m) (
    congrArg₂ List.cons (residualProgram231_eq m) (
    congrArg₂ List.cons (residualProgram232_eq m) (
    congrArg₂ List.cons (residualProgram233_eq m) (
    congrArg₂ List.cons (residualProgram234_eq m) (
    congrArg₂ List.cons (residualProgram235_eq m) (
    congrArg₂ List.cons (residualProgram236_eq m) (
    congrArg₂ List.cons (residualProgram237_eq m) (
    congrArg₂ List.cons (residualProgram238_eq m) (
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end FiveMinus.Certificate
