module

public import FiveMinus.CertificateTests

@[expose] public section

/-! Exact total of the nonnegative weight numerators. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def codeWeightMass (ts : List ℕ) : ℕ := (ts.map (fun c => c % 2 ^ 52)).sum

private theorem weightMass0 : codeWeightMass flatCodes0 = 3137611733483 := by decide +kernel

private theorem weightMass1 : codeWeightMass flatCodes1 = 3841721476864 := by decide +kernel

private theorem weightMass2 : codeWeightMass flatCodes2 = 2638164908396 := by decide +kernel

private theorem weightMass3 : codeWeightMass flatCodes3 = 3208515541045 := by decide +kernel

private theorem weightMass4 : codeWeightMass flatCodes4 = 3684211604034 := by decide +kernel

private theorem weightMass5 : codeWeightMass flatCodes5 = 3882185512808 := by decide +kernel

private theorem weightMass6 : codeWeightMass flatCodes6 = 3800394249936 := by decide +kernel

private theorem weightMass7 : codeWeightMass flatCodes7 = 5182571647892 := by decide +kernel

private theorem weightMass8 : codeWeightMass flatCodes8 = 4780380220522 := by decide +kernel

private theorem weightMass9 : codeWeightMass flatCodes9 = 4411826750077 := by decide +kernel

private theorem weightMass10 : codeWeightMass flatCodes10 = 2853809638064 := by decide +kernel

private theorem weightMass11 : codeWeightMass flatCodes11 = 5767481947811 := by decide +kernel

private theorem weightMass12 : codeWeightMass flatCodes12 = 10331207883524 := by decide +kernel

private theorem weightMass13 : codeWeightMass flatCodes13 = 5323267424817 := by decide +kernel

private theorem weightMass14 : codeWeightMass flatCodes14 = 2973638158538 := by decide +kernel

private theorem weightMass15 : codeWeightMass flatCodes15 = 2072120113294 := by decide +kernel

private theorem weightMass16 : codeWeightMass flatCodes16 = 3505039166892 := by decide +kernel

private theorem weightMass17 : codeWeightMass flatCodes17 = 3288965760193 := by decide +kernel

private theorem weightMass18 : codeWeightMass flatCodes18 = 2544162832334 := by decide +kernel

private theorem weightMass19 : codeWeightMass flatCodes19 = 1615831044297 := by decide +kernel

private theorem weightMass20 : codeWeightMass flatCodes20 = 1541271131801 := by decide +kernel

private theorem weightMass21 : codeWeightMass flatCodes21 = 1630365893886 := by decide +kernel

private theorem weightMass22 : codeWeightMass flatCodes22 = 1654301070693 := by decide +kernel

private theorem weightMass23 : codeWeightMass flatCodes23 = 2216447801164 := by decide +kernel

private theorem weightMass24 : codeWeightMass flatCodes24 = 3123072727036 := by decide +kernel

private theorem weightMass25 : codeWeightMass flatCodes25 = 2229004568038 := by decide +kernel

private theorem weightMass26 : codeWeightMass flatCodes26 = 1691814718281 := by decide +kernel

private theorem weightMass27 : codeWeightMass flatCodes27 = 5628924698261 := by decide +kernel

private theorem weightMass28 : codeWeightMass flatCodes28 = 5439732627016 := by decide +kernel

private theorem weightMass29 : codeWeightMass flatCodes29 = 3247229992756 := by decide +kernel

private theorem weightMass30 : codeWeightMass flatCodes30 = 5053510303058 := by decide +kernel

private theorem weightMass31 : codeWeightMass flatCodes31 = 4516874363297 := by decide +kernel

private theorem weightMass32 : codeWeightMass flatCodes32 = 3704228598690 := by decide +kernel

private theorem weightMass33 : codeWeightMass flatCodes33 = 6727443492096 := by decide +kernel

private theorem weightMass34 : codeWeightMass flatCodes34 = 5903285790739 := by decide +kernel

private theorem weightMass35 : codeWeightMass flatCodes35 = 12378773264790 := by decide +kernel

private theorem weightMass36 : codeWeightMass flatCodes36 = 8631624342522 := by decide +kernel

private theorem weightMass37 : codeWeightMass flatCodes37 = 4120886821019 := by decide +kernel

private theorem weightMass38 : codeWeightMass flatCodes38 = 3993348170210 := by decide +kernel

private theorem weightMass39 : codeWeightMass flatCodes39 = 2339730573271 := by decide +kernel

private theorem weightMass40 : codeWeightMass flatCodes40 = 3143267553252 := by decide +kernel

private theorem weightMass41 : codeWeightMass flatCodes41 = 4604551248434 := by decide +kernel

private theorem weightMass42 : codeWeightMass flatCodes42 = 4406636960177 := by decide +kernel

private theorem weightMass43 : codeWeightMass flatCodes43 = 3447665675629 := by decide +kernel

private theorem weightMass44 : codeWeightMass flatCodes44 = 3894519102841 := by decide +kernel

private theorem weightMass45 : codeWeightMass flatCodes45 = 9116237306816 := by decide +kernel

private theorem weightMass46 : codeWeightMass flatCodes46 = 7177696020380 := by decide +kernel

private theorem weightMass47 : codeWeightMass flatCodes47 = 7224535625241 := by decide +kernel

private theorem weightMass48 : codeWeightMass flatCodes48 = 3475879679130 := by decide +kernel

private theorem weightMass49 : codeWeightMass flatCodes49 = 2917424703885 := by decide +kernel

private theorem weightMass50 : codeWeightMass flatCodes50 = 5253417085975 := by decide +kernel

private theorem weightMass51 : codeWeightMass flatCodes51 = 3194959564181 := by decide +kernel

private theorem weightMass52 : codeWeightMass flatCodes52 = 3265129812313 := by decide +kernel

private theorem weightMass53 : codeWeightMass flatCodes53 = 3154452422090 := by decide +kernel

private theorem weightMass54 : codeWeightMass flatCodes54 = 9403355452224 := by decide +kernel

private theorem weightMass55 : codeWeightMass flatCodes55 = 12834425145057 := by decide +kernel

private theorem weightMass56 : codeWeightMass flatCodes56 = 9436478356918 := by decide +kernel

private theorem weightMass57 : codeWeightMass flatCodes57 = 11007194213117 := by decide +kernel

private theorem weightMass58 : codeWeightMass flatCodes58 = 5650396448912 := by decide +kernel

private theorem weightMass59 : codeWeightMass flatCodes59 = 6632581264297 := by decide +kernel

private theorem weightMass60 : codeWeightMass flatCodes60 = 2102611516254 := by decide +kernel

private theorem weightMass61 : codeWeightMass flatCodes61 = 6370859032090 := by decide +kernel

private theorem weightMass62 : codeWeightMass flatCodes62 = 16264334158990 := by decide +kernel

private theorem weightMass63 : codeWeightMass flatCodes63 = 11209192914090 := by decide +kernel

private theorem weightMass64 : codeWeightMass flatCodes64 = 9730141788050 := by decide +kernel

private theorem weightMass65 : codeWeightMass flatCodes65 = 8747075902026 := by decide +kernel

private theorem weightMass66 : codeWeightMass flatCodes66 = 9969649268036 := by decide +kernel

private theorem weightMass67 : codeWeightMass flatCodes67 = 10976443893488 := by decide +kernel

private theorem weightMass68 : codeWeightMass flatCodes68 = 6245718094512 := by decide +kernel

private theorem weightMass69 : codeWeightMass flatCodes69 = 5917407702682 := by decide +kernel

private theorem weightMass70 : codeWeightMass flatCodes70 = 8217810834946 := by decide +kernel

private theorem weightMass71 : codeWeightMass flatCodes71 = 9527751821192 := by decide +kernel

private theorem weightMass72 : codeWeightMass flatCodes72 = 12350533340030 := by decide +kernel

private theorem weightMass73 : codeWeightMass flatCodes73 = 14205445239999 := by decide +kernel

private theorem weightMass74 : codeWeightMass flatCodes74 = 11791046119626 := by decide +kernel

private theorem weightMass75 : codeWeightMass flatCodes75 = 11071930590764 := by decide +kernel

private theorem weightMass76 : codeWeightMass flatCodes76 = 10755815351682 := by decide +kernel

private theorem weightMass77 : codeWeightMass flatCodes77 = 4822247458590 := by decide +kernel

private theorem weightMass78 : codeWeightMass flatCodes78 = 4804192771192 := by decide +kernel

private theorem weightMass79 : codeWeightMass flatCodes79 = 10441451054218 := by decide +kernel

private theorem weightMass80 : codeWeightMass flatCodes80 = 8664287304052 := by decide +kernel

private theorem weightMass81 : codeWeightMass flatCodes81 = 10391651170800 := by decide +kernel

private theorem weightMass82 : codeWeightMass flatCodes82 = 8428985065660 := by decide +kernel

private theorem weightMass83 : codeWeightMass flatCodes83 = 11121957667387 := by decide +kernel

private theorem weightMass84 : codeWeightMass flatCodes84 = 9625393373194 := by decide +kernel

private theorem weightMass85 : codeWeightMass flatCodes85 = 9861545332119 := by decide +kernel

private theorem weightMass86 : codeWeightMass flatCodes86 = 9144437935720 := by decide +kernel

private theorem weightMass87 : codeWeightMass flatCodes87 = 5060575095772 := by decide +kernel

private theorem weightMass88 : codeWeightMass flatCodes88 = 7331422422046 := by decide +kernel

private theorem weightMass89 : codeWeightMass flatCodes89 = 9825324705666 := by decide +kernel

private theorem weightMass90 : codeWeightMass flatCodes90 = 6179055793475 := by decide +kernel

private theorem weightMass91 : codeWeightMass flatCodes91 = 7496522278402 := by decide +kernel

private theorem weightMass92 : codeWeightMass flatCodes92 = 12343784413532 := by decide +kernel

private theorem weightMass93 : codeWeightMass flatCodes93 = 7598644046741 := by decide +kernel

private theorem weightMass94 : codeWeightMass flatCodes94 = 17125938037794 := by decide +kernel

private theorem weightMass95 : codeWeightMass flatCodes95 = 19608959952002 := by decide +kernel

private theorem weightMass96 : codeWeightMass flatCodes96 = 12179950106403 := by decide +kernel

private theorem weightMass97 : codeWeightMass flatCodes97 = 9571126259974 := by decide +kernel

private theorem weightMass98 : codeWeightMass flatCodes98 = 12065376052912 := by decide +kernel

private theorem weightMass99 : codeWeightMass flatCodes99 = 7120123093845 := by decide +kernel

private theorem weightMass100 : codeWeightMass flatCodes100 = 10363541009240 := by decide +kernel

private theorem weightMass101 : codeWeightMass flatCodes101 = 12979466968468 := by decide +kernel

private theorem weightMass102 : codeWeightMass flatCodes102 = 10672926610855 := by decide +kernel

private theorem weightMass103 : codeWeightMass flatCodes103 = 19082982283240 := by decide +kernel

private theorem weightMass104 : codeWeightMass flatCodes104 = 19295085696075 := by decide +kernel

private theorem weightMass105 : codeWeightMass flatCodes105 = 25612899584542 := by decide +kernel

private theorem weightMass106 : codeWeightMass flatCodes106 = 20014021138103 := by decide +kernel

private theorem weightMass107 : codeWeightMass flatCodes107 = 20127701399699 := by decide +kernel

private theorem weightMass108 : codeWeightMass flatCodes108 = 17084069114286 := by decide +kernel

private theorem weightMass109 : codeWeightMass flatCodes109 = 20753485755415 := by decide +kernel

private theorem weightMass110 : codeWeightMass flatCodes110 = 20520968726124 := by decide +kernel

private theorem weightMass111 : codeWeightMass flatCodes111 = 9561471482194 := by decide +kernel

private theorem weightMass112 : codeWeightMass flatCodes112 = 20415734814714 := by decide +kernel

private theorem weightMass113 : codeWeightMass flatCodes113 = 19284491367040 := by decide +kernel

private theorem weightMass114 : codeWeightMass flatCodes114 = 11613795642520 := by decide +kernel

private theorem weightMass115 : codeWeightMass flatCodes115 = 11491561170662 := by decide +kernel

private theorem weightMass116 : codeWeightMass flatCodes116 = 34724759681246 := by decide +kernel

private theorem weightMass117 : codeWeightMass flatCodes117 = 17766320097421 := by decide +kernel

private theorem weightMass118 : codeWeightMass flatCodes118 = 9414873476103 := by decide +kernel

private theorem weightMass119 : codeWeightMass flatCodes119 = 15583779634871 := by decide +kernel

private theorem weightMass120 : codeWeightMass flatCodes120 = 15218469177979 := by decide +kernel

private theorem weightMass121 : codeWeightMass flatCodes121 = 17655059738989 := by decide +kernel

private theorem weightMass122 : codeWeightMass flatCodes122 = 27770686352858 := by decide +kernel

private theorem weightMass123 : codeWeightMass flatCodes123 = 13534676144832 := by decide +kernel

private theorem weightMass124 : codeWeightMass flatCodes124 = 23749895443633 := by decide +kernel

private theorem weightMass125 : codeWeightMass flatCodes125 = 12237186180246 := by decide +kernel

private theorem weightMass126 : codeWeightMass flatCodes126 = 15308183816037 := by decide +kernel

private theorem weightMass127 : codeWeightMass flatCodes127 = 21722711352874 := by decide +kernel

private theorem weightMass128 : codeWeightMass flatCodes128 = 19428427030542 := by decide +kernel

private theorem weightMass129 : codeWeightMass flatCodes129 = 26370913854597 := by decide +kernel

private theorem weightMass130 : codeWeightMass flatCodes130 = 21671267104459 := by decide +kernel

private theorem weightMass131 : codeWeightMass flatCodes131 = 18640834148887 := by decide +kernel

private theorem weightMass132 : codeWeightMass flatCodes132 = 11115494111376 := by decide +kernel

private theorem weightMass133 : codeWeightMass flatCodes133 = 12785500675356 := by decide +kernel

private theorem weightMass134 : codeWeightMass flatCodes134 = 18313793006788 := by decide +kernel

private theorem weightMass135 : codeWeightMass flatCodes135 = 15363494629976 := by decide +kernel

private theorem weightMass136 : codeWeightMass flatCodes136 = 10772137763994 := by decide +kernel

private theorem weightMass137 : codeWeightMass flatCodes137 = 20307377208265 := by decide +kernel

private theorem weightMass138 : codeWeightMass flatCodes138 = 16114529624645 := by decide +kernel

private theorem weightMass139 : codeWeightMass flatCodes139 = 14886559587662 := by decide +kernel

private theorem weightMass140 : codeWeightMass flatCodes140 = 28706839622786 := by decide +kernel

private theorem weightMass141 : codeWeightMass flatCodes141 = 46481999495491 := by decide +kernel

private theorem weightMass142 : codeWeightMass flatCodes142 = 26925072801521 := by decide +kernel

private theorem weightMass143 : codeWeightMass flatCodes143 = 19243026041644 := by decide +kernel

private theorem weightMass144 : codeWeightMass flatCodes144 = 29409067840796 := by decide +kernel

private theorem weightMass145 : codeWeightMass flatCodes145 = 27062040065886 := by decide +kernel

private theorem weightMass146 : codeWeightMass flatCodes146 = 8101236625602 := by decide +kernel

private theorem weightMass147 : codeWeightMass flatCodes147 = 17023744399074 := by decide +kernel

private theorem weightMass148 : codeWeightMass flatCodes148 = 10385143143985 := by decide +kernel

private theorem weightMass149 : codeWeightMass flatCodes149 = 19383465362488 := by decide +kernel

private theorem weightMass150 : codeWeightMass flatCodes150 = 19262628640835 := by decide +kernel

private theorem weightMass151 : codeWeightMass flatCodes151 = 28534644094582 := by decide +kernel

private theorem weightMass152 : codeWeightMass flatCodes152 = 23932729665991 := by decide +kernel

private theorem weightMass153 : codeWeightMass flatCodes153 = 27857912523592 := by decide +kernel

private theorem weightMass154 : codeWeightMass flatCodes154 = 30497231073797 := by decide +kernel

private theorem weightMass155 : codeWeightMass flatCodes155 = 30997114061223 := by decide +kernel

private theorem weightMass156 : codeWeightMass flatCodes156 = 28105941074535 := by decide +kernel

private theorem weightMass157 : codeWeightMass flatCodes157 = 22057018931191 := by decide +kernel

private theorem weightMass158 : codeWeightMass flatCodes158 = 8702609148790 := by decide +kernel

private theorem weightMass159 : codeWeightMass flatCodes159 = 21420959901194 := by decide +kernel

private theorem weightMass160 : codeWeightMass flatCodes160 = 67213522906590 := by decide +kernel

private theorem weightMass161 : codeWeightMass flatCodes161 = 72308223160577 := by decide +kernel

private theorem weightMass162 : codeWeightMass flatCodes162 = 68337322873083 := by decide +kernel

private theorem weightMass163 : codeWeightMass flatCodes163 = 83068188330604 := by decide +kernel

private theorem weightMass164 : codeWeightMass flatCodes164 = 47657736843196 := by decide +kernel

private theorem weightMass165 : codeWeightMass flatCodes165 = 47744646385583 := by decide +kernel

private theorem weightMass166 : codeWeightMass flatCodes166 = 30908158750791 := by decide +kernel

private theorem weightMass167 : codeWeightMass flatCodes167 = 28153590187938 := by decide +kernel

private theorem weightMass168 : codeWeightMass flatCodes168 = 25506794224317 := by decide +kernel

private theorem weightMass169 : codeWeightMass flatCodes169 = 30994798933951 := by decide +kernel

private theorem weightMass170 : codeWeightMass flatCodes170 = 23942294035017 := by decide +kernel

private theorem weightMass171 : codeWeightMass flatCodes171 = 41345381074264 := by decide +kernel

private theorem weightMass172 : codeWeightMass flatCodes172 = 44809267193727 := by decide +kernel

private theorem weightMass173 : codeWeightMass flatCodes173 = 28052442008013 := by decide +kernel

private theorem weightMass174 : codeWeightMass flatCodes174 = 48941627311899 := by decide +kernel

private theorem weightMass175 : codeWeightMass flatCodes175 = 33676409522844 := by decide +kernel

private theorem weightMass176 : codeWeightMass flatCodes176 = 30684473533945 := by decide +kernel

private theorem weightMass177 : codeWeightMass flatCodes177 = 31926075658495 := by decide +kernel

private theorem weightMass178 : codeWeightMass flatCodes178 = 33386815251696 := by decide +kernel

private theorem weightMass179 : codeWeightMass flatCodes179 = 32534626547647 := by decide +kernel

private theorem weightMass180 : codeWeightMass flatCodes180 = 28662543179570 := by decide +kernel

private theorem weightMass181 : codeWeightMass flatCodes181 = 28165028391371 := by decide +kernel

private theorem weightMass182 : codeWeightMass flatCodes182 = 26856213621569 := by decide +kernel

private theorem weightMass183 : codeWeightMass flatCodes183 = 28384085294886 := by decide +kernel

private theorem weightMass184 : codeWeightMass flatCodes184 = 54410336120637 := by decide +kernel

private theorem weightMass185 : codeWeightMass flatCodes185 = 34724431355440 := by decide +kernel

private theorem weightMass186 : codeWeightMass flatCodes186 = 55104214688718 := by decide +kernel

private theorem weightMass187 : codeWeightMass flatCodes187 = 48372184068124 := by decide +kernel

private theorem weightMass188 : codeWeightMass flatCodes188 = 31040568218600 := by decide +kernel

private theorem weightMass189 : codeWeightMass flatCodes189 = 35419613727664 := by decide +kernel

private theorem weightMass190 : codeWeightMass flatCodes190 = 52213103125961 := by decide +kernel

private theorem weightMass191 : codeWeightMass flatCodes191 = 144789831540259 := by decide +kernel

private theorem weightMass192 : codeWeightMass flatCodes192 = 107521792248036 := by decide +kernel

private theorem weightMass193 : codeWeightMass flatCodes193 = 41598413185345 := by decide +kernel

private theorem weightMass194 : codeWeightMass flatCodes194 = 68879603854494 := by decide +kernel

private theorem weightMass195 : codeWeightMass flatCodes195 = 43834907556158 := by decide +kernel

private theorem weightMass196 : codeWeightMass flatCodes196 = 33752601617309 := by decide +kernel

private theorem weightMass197 : codeWeightMass flatCodes197 = 77550274109537 := by decide +kernel

private theorem weightMass198 : codeWeightMass flatCodes198 = 38427309340633 := by decide +kernel

theorem totalWeightMass : (flatCodeGroups.map codeWeightMass).sum = 3674443508264571 := by
  simp only [flatCodeGroups, List.map_cons, List.map_nil,
    weightMass0, weightMass1, weightMass2, weightMass3, weightMass4, weightMass5,
    weightMass6, weightMass7, weightMass8, weightMass9, weightMass10, weightMass11,
    weightMass12, weightMass13, weightMass14, weightMass15, weightMass16, weightMass17,
    weightMass18, weightMass19, weightMass20, weightMass21, weightMass22, weightMass23,
    weightMass24, weightMass25, weightMass26, weightMass27, weightMass28, weightMass29,
    weightMass30, weightMass31, weightMass32, weightMass33, weightMass34, weightMass35,
    weightMass36, weightMass37, weightMass38, weightMass39, weightMass40, weightMass41,
    weightMass42, weightMass43, weightMass44, weightMass45, weightMass46, weightMass47,
    weightMass48, weightMass49, weightMass50, weightMass51, weightMass52, weightMass53,
    weightMass54, weightMass55, weightMass56, weightMass57, weightMass58, weightMass59,
    weightMass60, weightMass61, weightMass62, weightMass63, weightMass64, weightMass65,
    weightMass66, weightMass67, weightMass68, weightMass69, weightMass70, weightMass71,
    weightMass72, weightMass73, weightMass74, weightMass75, weightMass76, weightMass77,
    weightMass78, weightMass79, weightMass80, weightMass81, weightMass82, weightMass83,
    weightMass84, weightMass85, weightMass86, weightMass87, weightMass88, weightMass89,
    weightMass90, weightMass91, weightMass92, weightMass93, weightMass94, weightMass95,
    weightMass96, weightMass97, weightMass98, weightMass99, weightMass100, weightMass101,
    weightMass102, weightMass103, weightMass104, weightMass105, weightMass106, weightMass107,
    weightMass108, weightMass109, weightMass110, weightMass111, weightMass112, weightMass113,
    weightMass114, weightMass115, weightMass116, weightMass117, weightMass118, weightMass119,
    weightMass120, weightMass121, weightMass122, weightMass123, weightMass124, weightMass125,
    weightMass126, weightMass127, weightMass128, weightMass129, weightMass130, weightMass131,
    weightMass132, weightMass133, weightMass134, weightMass135, weightMass136, weightMass137,
    weightMass138, weightMass139, weightMass140, weightMass141, weightMass142, weightMass143,
    weightMass144, weightMass145, weightMass146, weightMass147, weightMass148, weightMass149,
    weightMass150, weightMass151, weightMass152, weightMass153, weightMass154, weightMass155,
    weightMass156, weightMass157, weightMass158, weightMass159, weightMass160, weightMass161,
    weightMass162, weightMass163, weightMass164, weightMass165, weightMass166, weightMass167,
    weightMass168, weightMass169, weightMass170, weightMass171, weightMass172, weightMass173,
    weightMass174, weightMass175, weightMass176, weightMass177, weightMass178, weightMass179,
    weightMass180, weightMass181, weightMass182, weightMass183, weightMass184, weightMass185,
    weightMass186, weightMass187, weightMass188, weightMass189, weightMass190, weightMass191,
    weightMass192, weightMass193, weightMass194, weightMass195, weightMass196, weightMass197,
    weightMass198,
    List.sum_cons, List.sum_nil]
  decide +kernel

end FiveMinus.Certificate
