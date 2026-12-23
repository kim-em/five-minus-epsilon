module

public import FiveMinus.CertificateEnumStage00
public import FiveMinus.CertificateEnumStage01
public import FiveMinus.CertificateEnumStage02
public import FiveMinus.CertificateEnumStage03
public import FiveMinus.CertificateEnumStage04
public import FiveMinus.CertificateEnumStage05
public import FiveMinus.CertificateEnumStage06
public import FiveMinus.CertificateEnumStage07
public import FiveMinus.CertificateEnumStage08
public import FiveMinus.CertificateEnumStage09
public import FiveMinus.CertificateEnumStage10
public import FiveMinus.CertificateEnumStage11
public import FiveMinus.CertificateEnumStage12
public import FiveMinus.CertificateEnumStage13
public import FiveMinus.CertificateEnumLookup000
public import FiveMinus.CertificateEnumLookup010
public import FiveMinus.CertificateEnumLookup020
public import FiveMinus.CertificateEnumLookup030
public import FiveMinus.CertificateEnumLookup040
public import FiveMinus.CertificateEnumLookup050
public import FiveMinus.CertificateEnumLookup060
public import FiveMinus.CertificateEnumLookup070
public import FiveMinus.CertificateEnumLookup080
public import FiveMinus.CertificateEnumLookup090
public import FiveMinus.CertificateEnumLookup100
public import FiveMinus.CertificateEnumLookup110
public import FiveMinus.CertificateEnumLookup120
public import FiveMinus.CertificateEnumLookup130
public import FiveMinus.CertificateEnumLookup140
public import FiveMinus.CertificateEnumLookup150
public import FiveMinus.CertificateEnumLookup160
public import FiveMinus.CertificateEnumLookup170
public import FiveMinus.CertificateEnumLookup180
public import FiveMinus.CertificateEnumLookup190
public import FiveMinus.CertificateEnumLookup200
public import FiveMinus.CertificateEnumLookup210
public import FiveMinus.CertificateEnumLookup220
public import FiveMinus.CertificateEnumLookup230
public import FiveMinus.CertificateEnumLookup240
public import FiveMinus.CertificateEnumLookup250
public import FiveMinus.CertificateEnumLookup260
public import FiveMinus.CertificateEnumLookup270
public import FiveMinus.CertificateEnumLookup280
public import FiveMinus.CertificateEnumLookup290
public import FiveMinus.CertificateEnumLookup300
public import FiveMinus.CertificateEnumLookup310

@[expose] public section

/-! Every proper noncrossing equality partition occurs in the checked rim basis. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumEq0 : enumeratedPrefixes 0 = enumStage0.flatten := rfl

private theorem enumEq1 : enumeratedPrefixes 1 = enumStage1.flatten := by
  rw [enumeratedPrefixes, enumEq0, enumStep0]

private theorem enumEq2 : enumeratedPrefixes 2 = enumStage2.flatten := by
  rw [enumeratedPrefixes, enumEq1, enumStep1]

private theorem enumEq3 : enumeratedPrefixes 3 = enumStage3.flatten := by
  rw [enumeratedPrefixes, enumEq2, enumStep2]

private theorem enumEq4 : enumeratedPrefixes 4 = enumStage4.flatten := by
  rw [enumeratedPrefixes, enumEq3, enumStep3]

private theorem enumEq5 : enumeratedPrefixes 5 = enumStage5.flatten := by
  rw [enumeratedPrefixes, enumEq4, enumStep4]

private theorem enumEq6 : enumeratedPrefixes 6 = enumStage6.flatten := by
  rw [enumeratedPrefixes, enumEq5, enumStep5]

private theorem enumEq7 : enumeratedPrefixes 7 = enumStage7.flatten := by
  rw [enumeratedPrefixes, enumEq6, enumStep6]

private theorem enumEq8 : enumeratedPrefixes 8 = enumStage8.flatten := by
  rw [enumeratedPrefixes, enumEq7, enumStep7]

private theorem enumEq9 : enumeratedPrefixes 9 = enumStage9.flatten := by
  rw [enumeratedPrefixes, enumEq8, enumStep8]

private theorem enumEq10 : enumeratedPrefixes 10 = enumStage10.flatten := by
  rw [enumeratedPrefixes, enumEq9, enumStep9]

private theorem enumEq11 : enumeratedPrefixes 11 = enumStage11.flatten := by
  rw [enumeratedPrefixes, enumEq10, enumStep10]

private theorem enumEq12 : enumeratedPrefixes 12 = enumStage12.flatten := by
  rw [enumeratedPrefixes, enumEq11, enumStep11]

private theorem enumEq13 : enumeratedPrefixes 13 = enumStage13.flatten := by
  rw [enumeratedPrefixes, enumEq12, enumStep12]

private theorem enumEq14 : enumeratedPrefixes 14 = enumStage14.flatten := by
  rw [enumeratedPrefixes, enumEq13, enumStep13]

def enumIndexGroups : List (List ℕ) := [
  enumIndices0, enumIndices1, enumIndices2, enumIndices3, enumIndices4,
  enumIndices5, enumIndices6, enumIndices7, enumIndices8, enumIndices9,
  enumIndices10, enumIndices11, enumIndices12, enumIndices13, enumIndices14,
  enumIndices15, enumIndices16, enumIndices17, enumIndices18, enumIndices19,
  enumIndices20, enumIndices21, enumIndices22, enumIndices23, enumIndices24,
  enumIndices25, enumIndices26, enumIndices27, enumIndices28, enumIndices29,
  enumIndices30, enumIndices31, enumIndices32, enumIndices33, enumIndices34,
  enumIndices35, enumIndices36, enumIndices37, enumIndices38, enumIndices39,
  enumIndices40, enumIndices41, enumIndices42, enumIndices43, enumIndices44,
  enumIndices45, enumIndices46, enumIndices47, enumIndices48, enumIndices49,
  enumIndices50, enumIndices51, enumIndices52, enumIndices53, enumIndices54,
  enumIndices55, enumIndices56, enumIndices57, enumIndices58, enumIndices59,
  enumIndices60, enumIndices61, enumIndices62, enumIndices63, enumIndices64,
  enumIndices65, enumIndices66, enumIndices67, enumIndices68, enumIndices69,
  enumIndices70, enumIndices71, enumIndices72, enumIndices73, enumIndices74,
  enumIndices75, enumIndices76, enumIndices77, enumIndices78, enumIndices79,
  enumIndices80, enumIndices81, enumIndices82, enumIndices83, enumIndices84,
  enumIndices85, enumIndices86, enumIndices87, enumIndices88, enumIndices89,
  enumIndices90, enumIndices91, enumIndices92, enumIndices93, enumIndices94,
  enumIndices95, enumIndices96, enumIndices97, enumIndices98, enumIndices99,
  enumIndices100, enumIndices101, enumIndices102, enumIndices103, enumIndices104,
  enumIndices105, enumIndices106, enumIndices107, enumIndices108, enumIndices109,
  enumIndices110, enumIndices111, enumIndices112, enumIndices113, enumIndices114,
  enumIndices115, enumIndices116, enumIndices117, enumIndices118, enumIndices119,
  enumIndices120, enumIndices121, enumIndices122, enumIndices123, enumIndices124,
  enumIndices125, enumIndices126, enumIndices127, enumIndices128, enumIndices129,
  enumIndices130, enumIndices131, enumIndices132, enumIndices133, enumIndices134,
  enumIndices135, enumIndices136, enumIndices137, enumIndices138, enumIndices139,
  enumIndices140, enumIndices141, enumIndices142, enumIndices143, enumIndices144,
  enumIndices145, enumIndices146, enumIndices147, enumIndices148, enumIndices149,
  enumIndices150, enumIndices151, enumIndices152, enumIndices153, enumIndices154,
  enumIndices155, enumIndices156, enumIndices157, enumIndices158, enumIndices159,
  enumIndices160, enumIndices161, enumIndices162, enumIndices163, enumIndices164,
  enumIndices165, enumIndices166, enumIndices167, enumIndices168, enumIndices169,
  enumIndices170, enumIndices171, enumIndices172, enumIndices173, enumIndices174,
  enumIndices175, enumIndices176, enumIndices177, enumIndices178, enumIndices179,
  enumIndices180, enumIndices181, enumIndices182, enumIndices183, enumIndices184,
  enumIndices185, enumIndices186, enumIndices187, enumIndices188, enumIndices189,
  enumIndices190, enumIndices191, enumIndices192, enumIndices193, enumIndices194,
  enumIndices195, enumIndices196, enumIndices197, enumIndices198, enumIndices199,
  enumIndices200, enumIndices201, enumIndices202, enumIndices203, enumIndices204,
  enumIndices205, enumIndices206, enumIndices207, enumIndices208, enumIndices209,
  enumIndices210, enumIndices211, enumIndices212, enumIndices213, enumIndices214,
  enumIndices215, enumIndices216, enumIndices217, enumIndices218, enumIndices219,
  enumIndices220, enumIndices221, enumIndices222, enumIndices223, enumIndices224,
  enumIndices225, enumIndices226, enumIndices227, enumIndices228, enumIndices229,
  enumIndices230, enumIndices231, enumIndices232, enumIndices233, enumIndices234,
  enumIndices235, enumIndices236, enumIndices237, enumIndices238, enumIndices239,
  enumIndices240, enumIndices241, enumIndices242, enumIndices243, enumIndices244,
  enumIndices245, enumIndices246, enumIndices247, enumIndices248, enumIndices249,
  enumIndices250, enumIndices251, enumIndices252, enumIndices253, enumIndices254,
  enumIndices255, enumIndices256, enumIndices257, enumIndices258, enumIndices259,
  enumIndices260, enumIndices261, enumIndices262, enumIndices263, enumIndices264,
  enumIndices265, enumIndices266, enumIndices267, enumIndices268, enumIndices269,
  enumIndices270, enumIndices271, enumIndices272, enumIndices273, enumIndices274,
  enumIndices275, enumIndices276, enumIndices277, enumIndices278, enumIndices279,
  enumIndices280, enumIndices281, enumIndices282, enumIndices283, enumIndices284,
  enumIndices285, enumIndices286, enumIndices287, enumIndices288, enumIndices289,
  enumIndices290, enumIndices291, enumIndices292, enumIndices293, enumIndices294,
  enumIndices295, enumIndices296, enumIndices297, enumIndices298, enumIndices299,
  enumIndices300, enumIndices301, enumIndices302, enumIndices303, enumIndices304,
  enumIndices305, enumIndices306, enumIndices307, enumIndices308, enumIndices309,
  enumIndices310, enumIndices311, enumIndices312, enumIndices313, enumIndices314,
  enumIndices315, enumIndices316, enumIndices317, enumIndices318]

private theorem enumLookup_checked : lookupAllOK enumStage14 enumIndexGroups = true := by
  simp only [lookupAllOK, enumStage14, enumIndexGroups, List.length_cons, List.length_nil,
    decide_true, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.true_and,
    enumLookup0, enumLookup1, enumLookup2, enumLookup3, enumLookup4, enumLookup5, enumLookup6,
    enumLookup7, enumLookup8, enumLookup9, enumLookup10, enumLookup11, enumLookup12, enumLookup13,
    enumLookup14, enumLookup15, enumLookup16, enumLookup17, enumLookup18, enumLookup19, enumLookup20,
    enumLookup21, enumLookup22, enumLookup23, enumLookup24, enumLookup25, enumLookup26, enumLookup27,
    enumLookup28, enumLookup29, enumLookup30, enumLookup31, enumLookup32, enumLookup33, enumLookup34,
    enumLookup35, enumLookup36, enumLookup37, enumLookup38, enumLookup39, enumLookup40, enumLookup41,
    enumLookup42, enumLookup43, enumLookup44, enumLookup45, enumLookup46, enumLookup47, enumLookup48,
    enumLookup49, enumLookup50, enumLookup51, enumLookup52, enumLookup53, enumLookup54, enumLookup55,
    enumLookup56, enumLookup57, enumLookup58, enumLookup59, enumLookup60, enumLookup61, enumLookup62,
    enumLookup63, enumLookup64, enumLookup65, enumLookup66, enumLookup67, enumLookup68, enumLookup69,
    enumLookup70, enumLookup71, enumLookup72, enumLookup73, enumLookup74, enumLookup75, enumLookup76,
    enumLookup77, enumLookup78, enumLookup79, enumLookup80, enumLookup81, enumLookup82, enumLookup83,
    enumLookup84, enumLookup85, enumLookup86, enumLookup87, enumLookup88, enumLookup89, enumLookup90,
    enumLookup91, enumLookup92, enumLookup93, enumLookup94, enumLookup95, enumLookup96, enumLookup97,
    enumLookup98, enumLookup99, enumLookup100, enumLookup101, enumLookup102, enumLookup103, enumLookup104,
    enumLookup105, enumLookup106, enumLookup107, enumLookup108, enumLookup109, enumLookup110, enumLookup111,
    enumLookup112, enumLookup113, enumLookup114, enumLookup115, enumLookup116, enumLookup117, enumLookup118,
    enumLookup119, enumLookup120, enumLookup121, enumLookup122, enumLookup123, enumLookup124, enumLookup125,
    enumLookup126, enumLookup127, enumLookup128, enumLookup129, enumLookup130, enumLookup131, enumLookup132,
    enumLookup133, enumLookup134, enumLookup135, enumLookup136, enumLookup137, enumLookup138, enumLookup139,
    enumLookup140, enumLookup141, enumLookup142, enumLookup143, enumLookup144, enumLookup145, enumLookup146,
    enumLookup147, enumLookup148, enumLookup149, enumLookup150, enumLookup151, enumLookup152, enumLookup153,
    enumLookup154, enumLookup155, enumLookup156, enumLookup157, enumLookup158, enumLookup159, enumLookup160,
    enumLookup161, enumLookup162, enumLookup163, enumLookup164, enumLookup165, enumLookup166, enumLookup167,
    enumLookup168, enumLookup169, enumLookup170, enumLookup171, enumLookup172, enumLookup173, enumLookup174,
    enumLookup175, enumLookup176, enumLookup177, enumLookup178, enumLookup179, enumLookup180, enumLookup181,
    enumLookup182, enumLookup183, enumLookup184, enumLookup185, enumLookup186, enumLookup187, enumLookup188,
    enumLookup189, enumLookup190, enumLookup191, enumLookup192, enumLookup193, enumLookup194, enumLookup195,
    enumLookup196, enumLookup197, enumLookup198, enumLookup199, enumLookup200, enumLookup201, enumLookup202,
    enumLookup203, enumLookup204, enumLookup205, enumLookup206, enumLookup207, enumLookup208, enumLookup209,
    enumLookup210, enumLookup211, enumLookup212, enumLookup213, enumLookup214, enumLookup215, enumLookup216,
    enumLookup217, enumLookup218, enumLookup219, enumLookup220, enumLookup221, enumLookup222, enumLookup223,
    enumLookup224, enumLookup225, enumLookup226, enumLookup227, enumLookup228, enumLookup229, enumLookup230,
    enumLookup231, enumLookup232, enumLookup233, enumLookup234, enumLookup235, enumLookup236, enumLookup237,
    enumLookup238, enumLookup239, enumLookup240, enumLookup241, enumLookup242, enumLookup243, enumLookup244,
    enumLookup245, enumLookup246, enumLookup247, enumLookup248, enumLookup249, enumLookup250, enumLookup251,
    enumLookup252, enumLookup253, enumLookup254, enumLookup255, enumLookup256, enumLookup257, enumLookup258,
    enumLookup259, enumLookup260, enumLookup261, enumLookup262, enumLookup263, enumLookup264, enumLookup265,
    enumLookup266, enumLookup267, enumLookup268, enumLookup269, enumLookup270, enumLookup271, enumLookup272,
    enumLookup273, enumLookup274, enumLookup275, enumLookup276, enumLookup277, enumLookup278, enumLookup279,
    enumLookup280, enumLookup281, enumLookup282, enumLookup283, enumLookup284, enumLookup285, enumLookup286,
    enumLookup287, enumLookup288, enumLookup289, enumLookup290, enumLookup291, enumLookup292, enumLookup293,
    enumLookup294, enumLookup295, enumLookup296, enumLookup297, enumLookup298, enumLookup299, enumLookup300,
    enumLookup301, enumLookup302, enumLookup303, enumLookup304, enumLookup305, enumLookup306, enumLookup307,
    enumLookup308, enumLookup309, enumLookup310, enumLookup311, enumLookup312, enumLookup313, enumLookup314,
    enumLookup315, enumLookup316, enumLookup317, enumLookup318,
    ]

theorem rimBatch_covers (p : NoncrossingPartition 14) (proper : ProperRim p) :
    ∃ i < rimBatch.length, ∀ a b, rimBatch.pattern certificateWidth i a =
      rimBatch.pattern certificateWidth i b ↔ p.val.r a b :=
  rimBatch_covers_of_lookup enumEq14 enumLookup_checked p proper

end FiveMinus.Certificate
