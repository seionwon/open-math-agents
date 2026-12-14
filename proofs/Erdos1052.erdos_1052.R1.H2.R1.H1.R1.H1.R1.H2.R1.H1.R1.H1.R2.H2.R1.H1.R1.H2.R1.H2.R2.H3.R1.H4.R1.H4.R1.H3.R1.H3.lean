import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

/-! Exclude the six H3 windows via chunked FastSharp. -/

namespace PublicH3SixWindows

open scoped BigOperators

open private H4FourCases.leafTable from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.publishedCount from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.step from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.Leads from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.Matches from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.MatchesPrefix from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Refuted (s : State) : Prop := H4FourCases.Leads (fun _ => False) s

private theorem reduce_refuted {n1 d1 n2 d2 : ℕ} {tops : List ℕ} {H sp : ℕ}
    (hd2 : 0 < d2) (heq : n1 * d2 = n2 * d1)
    (h : Refuted (n2, d2, tops, H, sp)) : Refuted (n1, d1, tops, H, sp) := by
  intro p hp h400 hp3 far T allowed balance hm
  apply h p hp h400 hp3 far T allowed balance
  refine ⟨hd2, ?_, hm.2.2⟩
  rw [← hm.2.1]
  have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have hd2q : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2.ne'
  rw [div_eq_div_iff hd2q hd1q]
  exact_mod_cast heq.symm

private abbrev s0 : State := (28201821519970069387545673728, 17606329233413346404796846877, [143743, 131071, 16381, 15583, 1031, 383, 127, 73], 143743, 6)
private abbrev s1 : State := (1680959553716782891008, 1049441769941735570767, [18541, 15583, 8191, 1123, 1031, 383], 18541, 6)
private abbrev s2 : State := (840479776858391445504, 524749185541763145277, [15583, 8191, 1123, 1031, 383, 127, 73], 15583, 6)
private abbrev f2 : List State := [(259414257838694043470853166967291904, 161951696209248033011098962420156361, [143743, 131071, 16381, 15583, 1031, 383, 127, 73], 143743, 6), (15584176022508294182535168, 9729374649129830476580857, [18541, 15583, 8191, 1123, 1031, 383], 18541, 6)]
private abbrev s3 : State := (801543976648704, 500978746130801, [1031, 487, 383, 281, 127, 73], 1031, 6)
private abbrev f3 : List State := [(115017136023740294142885888, 71810351793833661141721619, [15583, 8191, 1123, 1031, 383, 127, 73], 15583, 6)]
private abbrev s4 : State := (573767527668661893464064, 358201057189485185309527, [131071, 15583, 5503, 3061, 1123, 127, 73], 131071, 5)
private abbrev s5 : State := (136796838681378816, 85407919144317793, [5503, 3061, 1123, 487, 127, 73], 5503, 5)
private abbrev f5 : List State := [(279424785974638342116999168, 174443914851279285245739649, [131071, 15583, 5503, 3061, 1123, 127, 73], 131071, 5)]
private abbrev s6 : State := (293768974166354889453600768, 183398742779257766875445521, [524287, 131071, 12241, 1123, 487, 127, 73, 43], 524287, 5)
private abbrev s7 : State := (547187354725515264, 341607659938210693, [143743, 12241, 487, 127, 73, 43], 143743, 5)
private abbrev s8 : State := (4274901208793088, 2668828409805073, [12241, 1123, 487, 127, 73, 43], 12241, 5)
private abbrev f8 : List State := [(293768974166354889453600768, 183398742779257766875445521, [524287, 131071, 12241, 1123, 487, 127, 73, 43], 524287, 5), (614491399356753641472, 383625402110610608239, [143743, 12241, 487, 127, 73, 43], 143743, 5)]
private abbrev s9 : State := (2188749418902061056, 1366450480860232741, [100447, 15583, 6121, 1123, 127], 100447, 5)
private abbrev s10 : State := (68398419340689408, 42702002642391217, [15583, 6121, 1123, 127, 73, 43], 15583, 5)
private abbrev f10 : List State := [(6870484425933569654784, 4289288059420270573999, [100447, 15583, 6121, 1123, 127], 100447, 5)]
private abbrev s11 : State := (1120639702477855260672, 699628509413723381773, [9343, 8191, 3061, 1123, 487, 127, 43], 9343, 5)
private abbrev s12 : State := (73442243541588722363400192, 45849670228293865761199447, [131071, 16381, 15583, 3061, 1123, 127, 73, 43], 131071, 5)
private abbrev s13 : State := (560319851238927630336, 349807892121780300457, [16381, 15583, 3061, 1123, 127, 73, 43], 16381, 5)
private abbrev f13 : List State := [(73442243541588722363400192, 45849670228293865761199447, [131071, 16381, 15583, 3061, 1123, 127, 73, 43], 131071, 5)]
private abbrev s14 : State := (2350151793330839115628806144, 1467194283509564553220964047, [262111, 131071, 18541, 15583, 3061, 1123, 43], 262111, 5)
private abbrev s15 : State := (73442243541588722363400192, 45849996284882524027732207, [131071, 18541, 15583, 8191, 3061, 1123, 43], 131071, 5)
private abbrev f15 : List State := [(19250093339172903196115551125504, 12017788376226843255432916508977, [262111, 131071, 18541, 15583, 3061, 1123, 43], 262111, 5)]
private abbrev s16 : State := (2241279404955710521344, 1399261263404791431223, [25111, 15583, 8191, 3061, 1123, 127], 25111, 5)
private abbrev s17 : State := (616078191710919489127397757812736, 384615071822061292484479885665349, [1048573, 143743, 131071, 18541, 16381, 3061, 487, 43], 1048573, 5)
private abbrev s18 : State := (17509995351216488448, 10932198130225695073, [16381, 3061, 1123, 487, 127, 73, 43], 16381, 5)
private abbrev f18 : List State := [(3362879162985355453515755086958646956975456256, 2099431578982803215831878161947030632238770279, [1048573, 143743, 131071, 18541, 16381, 3061, 487, 43], 1048573, 5)]
private abbrev s19 : State := (8754997675608244224, 5466432750422969803, [8191, 3061, 1123, 487, 127, 73, 43], 8191, 5)
private abbrev f19 : List State := [(81806698280883434029056, 51072881187201806869429, [9343, 8191, 3061, 1123, 487, 127, 43], 9343, 5), (2235125412029553379180019712, 1395389628407947688788080769, [16381, 15583, 3061, 1123, 127, 73, 43], 16381, 5), (331590040418671624930137508675584, 207011678676330043687158276764239, [131071, 18541, 15583, 8191, 3061, 1123, 43], 131071, 5), (3426228137399959984004923392, 2139040898538060827370581539, [25111, 15583, 8191, 3061, 1123, 127], 25111, 5), (143424371921814256877568, 89545634884678668342943, [16381, 3061, 1123, 487, 127, 73, 43], 16381, 5)]
private abbrev s20 : State := (1068725302198272, 667370620244533, [3061, 1123, 487, 127, 73, 43], 3061, 5)
private abbrev f20 : List State := [(5882264063299289088, 3672540523205665099, [5503, 3061, 1123, 487, 127, 73], 5503, 5), (80096177785307846934528, 50004185909731983460813, [12241, 1123, 487, 127, 73, 43], 12241, 5), (101962002500101085331456, 63656174253031083920419, [15583, 6121, 1123, 127, 73, 43], 15583, 5), (8754997675608244224, 5466432750422969803, [8191, 3061, 1123, 487, 127, 73, 43], 8191, 5)]
private abbrev s21 : State := (57757330472898702105693539794944, 36057660465898646796099142654679, [131071, 9343, 8191, 6143, 5503, 1531, 1123, 487, 127], 131071, 6)
private abbrev s22 : State := (57757330472898702105693539794944, 36057738288590591675393666671837, [131071, 24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 131071, 6)
private abbrev s23 : State := (440653461249532334180401152, 275100810160833377905056547, [24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 24571, 6)
private abbrev f23 : List State := [(57757330472898702105693539794944, 36057738288590591675393666671837, [131071, 24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 131071, 6)]
private abbrev s24 : State := (110163365312383083545100288, 68778001579829857981798151, [15583, 8191, 6143, 5503, 1531, 1123, 127, 73], 15583, 6)
private abbrev f24 : List State := [(2706934212455877128870204276736, 1689944276817999440470762368221, [24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 24571, 6)]
private abbrev s25 : State := (6885210332023942721568768, 4298638536115353300951149, [16381, 6143, 5503, 1531, 1123, 487, 127, 73], 16381, 6)
private abbrev s26 : State := (420239888429195722752, 262416124541563598129, [6143, 5503, 1531, 1123, 487, 127, 73], 6143, 6)
private abbrev f26 : List State := [(4216285124521605253715628405030912, 2632209214010601216115237413791567, [131071, 9343, 8191, 6143, 5503, 1531, 1123, 487, 127], 131071, 6), (53649558907130561686463840256, 33494886769377140837135699537, [15583, 8191, 6143, 5503, 1531, 1123, 127, 73], 15583, 6), (56396757829608114832369778688, 35210148249320858888090861459, [16381, 6143, 5503, 1531, 1123, 487, 127, 73], 16381, 6)]
private abbrev s27 : State := (410390516044136448, 256269424231029557, [6737, 5503, 1531, 487, 127, 73], 6737, 6)
private abbrev s28 : State := (68398419340689408, 42717910555357903, [5503, 1531, 1123, 487, 127, 73], 5503, 5)
private abbrev f28 : List State := [(420239888429195722752, 262416124541563598129, [6143, 5503, 1531, 1123, 487, 127, 73], 6143, 6), (460868549517565231104, 287790563411446192511, [6737, 5503, 1531, 487, 127, 73], 6737, 6)]
private abbrev s29 : State := (6566248256706183168, 4100343806858512307, [6277, 6143, 1531, 1123, 487, 127], 6277, 6)
private abbrev s30 : State := (3283124128353091584, 2050498519950433349, [6143, 1531, 1123, 487, 127, 73, 43], 6143, 6)
private abbrev f30 : List State := [(20611453277800708964352, 12870979209728870131673, [6277, 6143, 1531, 1123, 487, 127], 6277, 6)]
private abbrev s31 : State := (133590662774784, 83503086427199, [1123, 487, 383, 127, 73, 43], 1123, 5)
private abbrev f31 : List State := [(626671661625907347456, 391328112704647548809, [3061, 1123, 487, 127, 73, 43], 3061, 5), (1126453568121813860352, 703521268936189304507, [5503, 1531, 1123, 487, 127, 73], 5503, 5), (1257436541159234076672, 785340933141015972667, [6143, 1531, 1123, 487, 127, 73, 43], 6143, 6)]
private abbrev s32 : State := (6723838214867131564032, 4198066311675346166359, [9343, 8191, 6121, 1523, 487, 281, 43], 9343, 6)
private abbrev s33 : State := (6412351813189632, 4004505363279439, [6121, 1523, 487, 281, 73, 43], 6121, 6)
private abbrev f33 : List State := [(490840189685300604174336, 306458840752300270144207, [9343, 8191, 6121, 1523, 487, 281, 43], 9343, 6)]
private abbrev s34 : State := (400771988324352, 250567808223497, [1523, 487, 383, 281, 73, 43], 1523, 6)
private abbrev f34 : List State := [(11509451737421414343376896, 7187637633373080977810567, [6121, 1523, 487, 281, 73, 43], 6121, 6)]
private abbrev s35 : State := (33397665693696, 20894360895853, [487, 383, 281, 127, 73, 43], 487, 5)
private abbrev f35 : List State := [(34466390995894272, 21542086083624443, [1031, 487, 383, 281, 127, 73], 1031, 6), (37538976239714304, 23464367286042919, [1123, 487, 383, 127, 73, 43], 1123, 5), (50898042517192704, 31822111644384119, [1523, 487, 383, 281, 73, 43], 1523, 6)]
private abbrev s36 : State := (26895352859468526256128, 16791175461412046146057, [15607, 8191, 4111, 2251, 1531, 127, 73], 15607, 6)
private abbrev s37 : State := (3361919107433565782016, 2099031417006144808801, [8191, 4111, 2251, 1951, 1531, 127, 73], 8191, 6)
private abbrev f37 : List State := [(52472833428823094725705728, 32759583325214902030957207, [15607, 8191, 4111, 2251, 1531, 127, 73], 15607, 6)]
private abbrev s38 : State := (25649407252758528, 16020189888409457, [2251, 1951, 1531, 257, 127, 73], 2251, 6)
private abbrev f38 : List State := [(864013210610426405978112, 539451074170579215861857, [8191, 4111, 2251, 1951, 1531, 127, 73], 8191, 6)]
private abbrev s39 : State := (26895352859468526256128, 16792360359841369291267, [9007, 8191, 4111, 3061, 1951, 127, 73], 9007, 6)
private abbrev s40 : State := (205195258022068224, 128145409043426633, [4111, 3061, 1951, 563, 127, 73], 4111, 6)
private abbrev f40 : List State := [(15142083659880780282200064, 9454098882590690910983321, [9007, 8191, 4111, 3061, 1951, 127, 73], 9007, 6)]
private abbrev s41 : State := (3442605166011971360784384, 2149226029355468671471103, [15607, 9343, 9007, 8191, 6121, 257, 127], 15607, 6)
private abbrev s42 : State := (860651291502992840196096, 537311105541804994217861, [18013, 9343, 8191, 6121, 1951, 257, 127], 18013, 6)
private abbrev s43 : State := (430325645751496420098048, 268670467307779802527079, [9343, 9007, 8191, 6121, 1951, 257, 127], 9343, 6)
private abbrev f43 : List State := [(6716522678889356124890333184, 4193139983272519378040121953, [15607, 9343, 9007, 8191, 6121, 257, 127], 15607, 6), (7751886182567456511646236672, 4839561127615037582920274027, [18013, 9343, 8191, 6121, 1951, 257, 127], 18013, 6)]
private abbrev s44 : State := (13447676429734263128064, 8395698742707396103691, [18013, 12241, 8191, 1951, 257, 127, 73], 18013, 6)
private abbrev s45 : State := (6723838214867131564032, 4198082416896991989449, [12241, 9007, 8191, 1951, 257, 127, 73], 12241, 6)
private abbrev f45 : List State := [(121123221602616507994472448, 75620058575565516705944837, [18013, 12241, 8191, 1951, 257, 127, 73], 18013, 6)]
private abbrev s46 : State := (3361919107433565782016, 2099212684733803444769, [9007, 8191, 6121, 1951, 257, 127, 73], 9007, 6)
private abbrev f46 : List State := [(31413772139859238667157504, 19612944113467925584476767, [9343, 9007, 8191, 6121, 1951, 257, 127], 9343, 6), (41156613713201712303439872, 25696462473826487967417329, [12241, 9007, 8191, 1951, 257, 127, 73], 12241, 6)]
private abbrev s47 : State := (210119944214597861376, 131215359332200659421, [8191, 6121, 1951, 563, 257, 127, 73], 8191, 6)
private abbrev f47 : List State := [(1892760457485097535275008, 1181856741505131339404947, [9007, 8191, 6121, 1951, 257, 127, 73], 9007, 6)]
private abbrev s48 : State := (6412351813189632, 4006826702432041, [1951, 1531, 563, 257, 127, 73], 1951, 6)
private abbrev f48 : List State := [(14440616283303051264, 9019366907174524291, [2251, 1951, 1531, 257, 127, 73], 2251, 6), (80737562588169117892608, 50420989660089947006611, [4111, 3061, 1951, 563, 127, 73], 4111, 6), (984704215487793486171734016, 614926479036191180504639611, [8191, 6121, 1951, 563, 257, 127, 73], 8191, 6)]
private abbrev s49 : State := (105059972107298930688, 65588935226939497999, [6091, 6007, 5503, 383, 191, 73, 61], 6091, 6)
private abbrev s50 : State := (26264993026824732672, 16399925849717428247, [6007, 5503, 1523, 383, 191, 73, 61], 6007, 6)
private abbrev f50 : List State := [(160006337519416271437824, 99891948350628855452477, [6091, 6007, 5503, 383, 191, 73, 61], 6091, 6)]
private abbrev s51 : State := (231029321891594808422774159179776, 144231536454895026755719360816057, [194911, 131071, 31231, 8191, 5503, 751, 383, 191, 73], 194911, 6)
private abbrev s52 : State := (3283124128353091584, 2050331998191741071, [5503, 1523, 751, 383, 191, 73, 61], 5503, 6)
private abbrev f52 : List State := [(19725009763145374236672, 12316344313137788613497, [6007, 5503, 1523, 383, 191, 73, 61], 6007, 6), (130733064405513224677713916143307742773248, 81616612948860165277152054883153227881861, [194911, 131071, 31231, 8191, 5503, 751, 383, 191, 73], 194911, 6)]
private abbrev s53 : State := (28878665236449351052846769897472, 18028848423749766909165605819233, [499711, 149503, 131071, 48991, 2063, 751, 191, 127], 499711, 6)
private abbrev s54 : State := (3525227689996258673443209216, 2200791565222169977165005283, [149503, 131071, 48991, 2063, 751, 191, 127, 61], 149503, 6)
private abbrev f54 : List State := [(1761598579423410414223652963745792, 1099759753848735781459101954973213, [499711, 149503, 131071, 48991, 2063, 751, 191, 127], 499711, 6)]
private abbrev s55 : State := (410390516044136448, 256214756506491463, [2063, 1531, 751, 191, 127, 73, 61], 2063, 6)
private abbrev f55 : List State := [(393990022317051858120033391607808, 245967067703925383157892485443929, [149503, 131071, 48991, 2063, 751, 191, 127, 61], 149503, 6)]
private abbrev s56 : State := (12824703626379264, 8006807958279623, [6121, 761, 191, 73, 61, 47, 43], 6121, 6)
private abbrev s57 : State := (102597629011034112, 64073998751518867, [6091, 751, 383, 191, 73, 61, 43], 6091, 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block0 : H4FourCases.publishedCount H4FourCases.leafTable [] s0 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block1 : H4FourCases.publishedCount H4FourCases.leafTable [] s1 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block2 : H4FourCases.publishedCount H4FourCases.leafTable f2 s2 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block3 : H4FourCases.publishedCount H4FourCases.leafTable f3 s3 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block4 : H4FourCases.publishedCount H4FourCases.leafTable [] s4 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5 : H4FourCases.publishedCount H4FourCases.leafTable f5 s5 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6 : H4FourCases.publishedCount H4FourCases.leafTable [] s6 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block7 : H4FourCases.publishedCount H4FourCases.leafTable [] s7 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block8 : H4FourCases.publishedCount H4FourCases.leafTable f8 s8 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block9 : H4FourCases.publishedCount H4FourCases.leafTable [] s9 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10 : H4FourCases.publishedCount H4FourCases.leafTable f10 s10 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11 : H4FourCases.publishedCount H4FourCases.leafTable [] s11 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block12 : H4FourCases.publishedCount H4FourCases.leafTable [] s12 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block13 : H4FourCases.publishedCount H4FourCases.leafTable f13 s13 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block14 : H4FourCases.publishedCount H4FourCases.leafTable [] s14 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block15 : H4FourCases.publishedCount H4FourCases.leafTable f15 s15 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block16 : H4FourCases.publishedCount H4FourCases.leafTable [] s16 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block17 : H4FourCases.publishedCount H4FourCases.leafTable [] s17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block18 : H4FourCases.publishedCount H4FourCases.leafTable f18 s18 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block19 : H4FourCases.publishedCount H4FourCases.leafTable f19 s19 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block20 : H4FourCases.publishedCount H4FourCases.leafTable f20 s20 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block21 : H4FourCases.publishedCount H4FourCases.leafTable [] s21 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block22 : H4FourCases.publishedCount H4FourCases.leafTable [] s22 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block23 : H4FourCases.publishedCount H4FourCases.leafTable f23 s23 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block24 : H4FourCases.publishedCount H4FourCases.leafTable f24 s24 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block25 : H4FourCases.publishedCount H4FourCases.leafTable [] s25 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block26 : H4FourCases.publishedCount H4FourCases.leafTable f26 s26 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block27 : H4FourCases.publishedCount H4FourCases.leafTable [] s27 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block28 : H4FourCases.publishedCount H4FourCases.leafTable f28 s28 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block29 : H4FourCases.publishedCount H4FourCases.leafTable [] s29 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block30 : H4FourCases.publishedCount H4FourCases.leafTable f30 s30 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block31 : H4FourCases.publishedCount H4FourCases.leafTable f31 s31 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block32 : H4FourCases.publishedCount H4FourCases.leafTable [] s32 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block33 : H4FourCases.publishedCount H4FourCases.leafTable f33 s33 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block34 : H4FourCases.publishedCount H4FourCases.leafTable f34 s34 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block35 : H4FourCases.publishedCount H4FourCases.leafTable f35 s35 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block36 : H4FourCases.publishedCount H4FourCases.leafTable [] s36 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block37 : H4FourCases.publishedCount H4FourCases.leafTable f37 s37 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block38 : H4FourCases.publishedCount H4FourCases.leafTable f38 s38 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block39 : H4FourCases.publishedCount H4FourCases.leafTable [] s39 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block40 : H4FourCases.publishedCount H4FourCases.leafTable f40 s40 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block41 : H4FourCases.publishedCount H4FourCases.leafTable [] s41 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block42 : H4FourCases.publishedCount H4FourCases.leafTable [] s42 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block43 : H4FourCases.publishedCount H4FourCases.leafTable f43 s43 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block44 : H4FourCases.publishedCount H4FourCases.leafTable [] s44 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block45 : H4FourCases.publishedCount H4FourCases.leafTable f45 s45 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block46 : H4FourCases.publishedCount H4FourCases.leafTable f46 s46 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block47 : H4FourCases.publishedCount H4FourCases.leafTable f47 s47 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block48 : H4FourCases.publishedCount H4FourCases.leafTable f48 s48 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block49 : H4FourCases.publishedCount H4FourCases.leafTable [] s49 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block50 : H4FourCases.publishedCount H4FourCases.leafTable f50 s50 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block51 : H4FourCases.publishedCount H4FourCases.leafTable [] s51 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block52 : H4FourCases.publishedCount H4FourCases.leafTable f52 s52 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block53 : H4FourCases.publishedCount H4FourCases.leafTable [] s53 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block54 : H4FourCases.publishedCount H4FourCases.leafTable f54 s54 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block55 : H4FourCases.publishedCount H4FourCases.leafTable f55 s55 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block56 : H4FourCases.publishedCount H4FourCases.leafTable [] s56 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block57 : H4FourCases.publishedCount H4FourCases.leafTable [] s57 ≠ 0 := by
  decide +kernel

private theorem ref0 : Refuted s0 := by
  refine H4FourCases.step s0 [] block0 ?_
  intro child hc; cases hc

private theorem ref1 : Refuted s1 := by
  refine H4FourCases.step s1 [] block1 ?_
  intro child hc; cases hc

private theorem ref2 : Refuted s2 := by
  refine H4FourCases.step s2 f2 block2 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref0
  · exact reduce_refuted (by decide) (by decide) ref1

private theorem ref3 : Refuted s3 := by
  refine H4FourCases.step s3 f3 block3 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref2

private theorem ref4 : Refuted s4 := by
  refine H4FourCases.step s4 [] block4 ?_
  intro child hc; cases hc

private theorem ref5 : Refuted s5 := by
  refine H4FourCases.step s5 f5 block5 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref4

private theorem ref6 : Refuted s6 := by
  refine H4FourCases.step s6 [] block6 ?_
  intro child hc; cases hc

private theorem ref7 : Refuted s7 := by
  refine H4FourCases.step s7 [] block7 ?_
  intro child hc; cases hc

private theorem ref8 : Refuted s8 := by
  refine H4FourCases.step s8 f8 block8 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ref6
  · exact reduce_refuted (by decide) (by decide) ref7

private theorem ref9 : Refuted s9 := by
  refine H4FourCases.step s9 [] block9 ?_
  intro child hc; cases hc

private theorem ref10 : Refuted s10 := by
  refine H4FourCases.step s10 f10 block10 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref9

private theorem ref11 : Refuted s11 := by
  refine H4FourCases.step s11 [] block11 ?_
  intro child hc; cases hc

private theorem ref12 : Refuted s12 := by
  refine H4FourCases.step s12 [] block12 ?_
  intro child hc; cases hc

private theorem ref13 : Refuted s13 := by
  refine H4FourCases.step s13 f13 block13 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact ref12

private theorem ref14 : Refuted s14 := by
  refine H4FourCases.step s14 [] block14 ?_
  intro child hc; cases hc

private theorem ref15 : Refuted s15 := by
  refine H4FourCases.step s15 f15 block15 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref14

private theorem ref16 : Refuted s16 := by
  refine H4FourCases.step s16 [] block16 ?_
  intro child hc; cases hc

private theorem ref17 : Refuted s17 := by
  refine H4FourCases.step s17 [] block17 ?_
  intro child hc; cases hc

private theorem ref18 : Refuted s18 := by
  refine H4FourCases.step s18 f18 block18 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref17

private theorem ref19 : Refuted s19 := by
  refine H4FourCases.step s19 f19 block19 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref11
  · exact reduce_refuted (by decide) (by decide) ref13
  · exact reduce_refuted (by decide) (by decide) ref15
  · exact reduce_refuted (by decide) (by decide) ref16
  · exact reduce_refuted (by decide) (by decide) ref18

private theorem ref20 : Refuted s20 := by
  refine H4FourCases.step s20 f20 block20 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref5
  · exact reduce_refuted (by decide) (by decide) ref8
  · exact reduce_refuted (by decide) (by decide) ref10
  · exact ref19

private theorem ref21 : Refuted s21 := by
  refine H4FourCases.step s21 [] block21 ?_
  intro child hc; cases hc

private theorem ref22 : Refuted s22 := by
  refine H4FourCases.step s22 [] block22 ?_
  intro child hc; cases hc

private theorem ref23 : Refuted s23 := by
  refine H4FourCases.step s23 f23 block23 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact ref22

private theorem ref24 : Refuted s24 := by
  refine H4FourCases.step s24 f24 block24 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref23

private theorem ref25 : Refuted s25 := by
  refine H4FourCases.step s25 [] block25 ?_
  intro child hc; cases hc

private theorem ref26 : Refuted s26 := by
  refine H4FourCases.step s26 f26 block26 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref21
  · exact reduce_refuted (by decide) (by decide) ref24
  · exact reduce_refuted (by decide) (by decide) ref25

private theorem ref27 : Refuted s27 := by
  refine H4FourCases.step s27 [] block27 ?_
  intro child hc; cases hc

private theorem ref28 : Refuted s28 := by
  refine H4FourCases.step s28 f28 block28 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ref26
  · exact reduce_refuted (by decide) (by decide) ref27

private theorem ref29 : Refuted s29 := by
  refine H4FourCases.step s29 [] block29 ?_
  intro child hc; cases hc

private theorem ref30 : Refuted s30 := by
  refine H4FourCases.step s30 f30 block30 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref29

private theorem ref31 : Refuted s31 := by
  refine H4FourCases.step s31 f31 block31 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref20
  · exact reduce_refuted (by decide) (by decide) ref28
  · exact reduce_refuted (by decide) (by decide) ref30

private theorem ref32 : Refuted s32 := by
  refine H4FourCases.step s32 [] block32 ?_
  intro child hc; cases hc

private theorem ref33 : Refuted s33 := by
  refine H4FourCases.step s33 f33 block33 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref32

private theorem ref34 : Refuted s34 := by
  refine H4FourCases.step s34 f34 block34 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref33

private theorem ref35 : Refuted s35 := by
  refine H4FourCases.step s35 f35 block35 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref3
  · exact reduce_refuted (by decide) (by decide) ref31
  · exact reduce_refuted (by decide) (by decide) ref34

private theorem ref36 : Refuted s36 := by
  refine H4FourCases.step s36 [] block36 ?_
  intro child hc; cases hc

private theorem ref37 : Refuted s37 := by
  refine H4FourCases.step s37 f37 block37 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref36

private theorem ref38 : Refuted s38 := by
  refine H4FourCases.step s38 f38 block38 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref37

private theorem ref39 : Refuted s39 := by
  refine H4FourCases.step s39 [] block39 ?_
  intro child hc; cases hc

private theorem ref40 : Refuted s40 := by
  refine H4FourCases.step s40 f40 block40 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref39

private theorem ref41 : Refuted s41 := by
  refine H4FourCases.step s41 [] block41 ?_
  intro child hc; cases hc

private theorem ref42 : Refuted s42 := by
  refine H4FourCases.step s42 [] block42 ?_
  intro child hc; cases hc

private theorem ref43 : Refuted s43 := by
  refine H4FourCases.step s43 f43 block43 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref41
  · exact reduce_refuted (by decide) (by decide) ref42

private theorem ref44 : Refuted s44 := by
  refine H4FourCases.step s44 [] block44 ?_
  intro child hc; cases hc

private theorem ref45 : Refuted s45 := by
  refine H4FourCases.step s45 f45 block45 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref44

private theorem ref46 : Refuted s46 := by
  refine H4FourCases.step s46 f46 block46 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref43
  · exact reduce_refuted (by decide) (by decide) ref45

private theorem ref47 : Refuted s47 := by
  refine H4FourCases.step s47 f47 block47 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref46

private theorem ref48 : Refuted s48 := by
  refine H4FourCases.step s48 f48 block48 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref38
  · exact reduce_refuted (by decide) (by decide) ref40
  · exact reduce_refuted (by decide) (by decide) ref47

private theorem ref49 : Refuted s49 := by
  refine H4FourCases.step s49 [] block49 ?_
  intro child hc; cases hc

private theorem ref50 : Refuted s50 := by
  refine H4FourCases.step s50 f50 block50 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref49

private theorem ref51 : Refuted s51 := by
  refine H4FourCases.step s51 [] block51 ?_
  intro child hc; cases hc

private theorem ref52 : Refuted s52 := by
  refine H4FourCases.step s52 f52 block52 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref50
  · exact reduce_refuted (by decide) (by decide) ref51

private theorem ref53 : Refuted s53 := by
  refine H4FourCases.step s53 [] block53 ?_
  intro child hc; cases hc

private theorem ref54 : Refuted s54 := by
  refine H4FourCases.step s54 f54 block54 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref53

private theorem ref55 : Refuted s55 := by
  refine H4FourCases.step s55 f55 block55 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref54

private theorem ref56 : Refuted s56 := by
  refine H4FourCases.step s56 [] block56 ?_
  intro child hc; cases hc

private theorem ref57 : Refuted s57 := by
  refine H4FourCases.step s57 [] block57 ?_
  intro child hc; cases hc

theorem excluded :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro p prime high mod3 far T allowed balance w hw window
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ref35 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 487)) s35
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 5 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,281,383,487} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref48 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 1951)) s48
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref52 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 5503)) s52
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref55 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 2063)) s55
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref56 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6121)) s56
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref57 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6091)) s57
    dsimp only at window
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091} : Finset ℕ), (r+1).factorization 3
    decide +kernel

end PublicH3SixWindows

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H3 :=
  PublicH3SixWindows.excluded
