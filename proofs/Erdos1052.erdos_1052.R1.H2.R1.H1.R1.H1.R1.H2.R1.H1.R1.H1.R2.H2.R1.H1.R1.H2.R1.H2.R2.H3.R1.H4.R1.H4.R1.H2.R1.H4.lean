import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1

/-! Exclude windows 751 and 6091 via chunked FastSharp. -/

namespace PublicH4Windows751And6091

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

private abbrev s0 : State := (1680959553716782891008, 1049430696230781823171, [15583, 8191, 4583, 761, 751, 73, 43], 15583, 6)
private abbrev s1 : State := (118287012808496541912460369500045312, 73846057009039680050243724895180303, [1572607, 524287, 131071, 15583, 5503, 761, 751, 191, 73], 1572607, 6)
private abbrev s2 : State := (39429004269498847304153456500015104, 24615333792272037883340933213447527, [49217527, 1048447, 131071, 9343, 5503, 761, 487, 191], 49217527, 5)
private abbrev s3 : State := (4928625533687355913019182062501888, 3076916786550691606621135987742191, [6152191, 1048447, 131071, 9343, 5503, 761, 487, 191], 6152191, 5)
private abbrev f3 : List State := [(242574765205772382894987157698284422692864, 151438235018811901017549139247372954581657, [49217527, 1048447, 131071, 9343, 5503, 761, 487, 191], 49217527, 5)]
private abbrev s4 : State := (4700303586661678231257612288, 2934379788801402822942046303, [131071, 9343, 8191, 5503, 761, 751, 487, 191], 131071, 5)
private abbrev f4 : List State := [(30318149181571282344938630325738676420608, 18927472074376172927325127381572811147231, [6152191, 1048447, 131071, 9343, 5503, 761, 487, 191], 6152191, 5)]
private abbrev s5 : State := (19714502134749423652076728250007552, 12307667139149777358020690635367719, [6152191, 1048573, 524221, 9343, 5503, 761, 487, 191], 6152191, 5)
private abbrev s6 : State := (35860470479291368341504, 22387711917978826917793, [9343, 8191, 5503, 761, 751, 487, 191], 9343, 5)
private abbrev f6 : List State := [(4700303586661678231257612288, 2934379788801402822942046303, [131071, 9343, 8191, 5503, 761, 751, 487, 191], 131071, 5), (16665448793693570683836930674931750215598181107892224, 10404158069799143480319432602838512567692238906979703, [6152191, 1048573, 524221, 9343, 5503, 761, 487, 191], 6152191, 5)]
private abbrev s7 : State := (280159925619463815168, 174922719684518288023, [8191, 5503, 761, 751, 487, 191, 73], 8191, 5)
private abbrev f7 : List State := [(2617814344988269888929792, 1634302970012454364998889, [9343, 8191, 5503, 761, 751, 487, 191], 9343, 5)]
private abbrev s8 : State := (34199209670344704, 21355477925102953, [5503, 761, 751, 487, 191, 73], 5503, 5)
private abbrev f8 : List State := [(353872277285423403143534852271485057236992, 220920891836580477465191187389142096847223, [1572607, 524287, 131071, 15583, 5503, 761, 751, 191, 73], 1572607, 6), (280159925619463815168, 174922719684518288023, [8191, 5503, 761, 751, 487, 191, 73], 8191, 5)]
private abbrev s9 : State := (3206175906594816, 2002097222013377, [5843, 761, 751, 191, 73, 43], 5843, 6)
private abbrev s10 : State := (560319851238927630336, 349828323082885347619, [15583, 8191, 6007, 761, 191, 73, 43], 15583, 5)
private abbrev s11 : State := (17509995351216488448, 10932836638732282891, [8191, 6007, 761, 487, 191, 73, 43], 8191, 5)
private abbrev f11 : List State := [(272875767553357755973632, 170366393341365164290453, [15583, 8191, 6007, 761, 191, 73, 43], 15583, 5)]
private abbrev s12 : State := (860651291502992840196096, 537305483775637849139471, [16381, 15583, 6143, 761, 751, 191, 73, 43], 16381, 6)
private abbrev s13 : State := (1641562064176545792, 1025082343892062499, [6143, 761, 751, 487, 191, 73, 43], 6143, 6)
private abbrev f13 : List State := [(3433152632877393990420510277632, 2143320708974243566060785190007, [16381, 15583, 6143, 761, 751, 191, 73, 43], 16381, 6)]
private abbrev s14 : State := (534362651099136, 333686818238299, [6277, 761, 751, 487, 191], 6277, 5)
private abbrev s15 : State := (2188749418902061056, 1366832081852496163, [8191, 761, 751, 487, 191, 73, 43], 8191, 5)
private abbrev s16 : State := (267181325549568, 166869989238493, [761, 751, 487, 191, 73, 43], 761, 5)
private abbrev f16 : List State := [(156357814808073994172891136, 97614895071298632845896907, [15583, 8191, 4583, 761, 751, 73, 43], 15583, 6), (1470566015824822272, 918285550779426979, [5503, 761, 751, 487, 191, 73], 5503, 5), (1561407666511675392, 975021347120514599, [5843, 761, 751, 191, 73, 43], 5843, 6), (13150006508763582824448, 8210560315687944451141, [8191, 6007, 761, 487, 191, 73, 43], 8191, 5), (1641562064176545792, 1025082343892062499, [6143, 761, 751, 487, 191, 73, 43], 6143, 6), (1677364361800187904, 1047442922450020561, [6277, 761, 751, 487, 191], 6277, 5), (2188749418902061056, 1366832081852496163, [8191, 761, 751, 487, 191, 73, 43], 8191, 5)]
private abbrev s17 : State := (44530220924928, 27848211081851, [751, 487, 191, 127, 73, 43], 751, 4)
private abbrev f17 : List State := [(33932028344795136, 21192488633288611, [761, 751, 487, 191, 73, 43], 761, 5)]
private abbrev s18 : State := (1804916577278084440802923118592, 1126800871639048901868027191137, [783487, 524287, 16381, 8221, 6091, 751, 73, 61], 783487, 6)
private abbrev s19 : State := (13447676429734263128064, 8395859944199096388163, [8221, 8191, 6121, 6091, 751, 73, 61], 8221, 6)
private abbrev f19 : List State := [(90493302780731397475909085521313267712, 56494540376263746727385386633053985207, [783487, 524287, 16381, 8221, 6091, 751, 73, 61], 783487, 6)]
private abbrev s20 : State := (7392938300531033869528773093752832, 4615375435503493140534390289869001, [6152191, 194911, 131071, 32887, 16381, 12241, 73, 61], 6152191, 6)
private abbrev s21 : State := (28201821519970069387545673728, 17606353245190139117328203341, [131071, 32887, 16381, 12241, 6091, 751, 73, 61], 131071, 6)
private abbrev f21 : List State := [(33817820778589430001774117442450423283712, 21112301085016484315965223412949655903341, [6152191, 194911, 131071, 32887, 16381, 12241, 73, 61], 6152191, 6)]
private abbrev s22 : State := (13447676429734263128064, 8396195306480185217593, [12241, 8191, 6091, 4111, 751, 73, 61], 12241, 6)
private abbrev f22 : List State := [(949645604608077660470772368123363328, 592862271702289837715755174070364541, [131071, 32887, 16381, 12241, 6091, 751, 73, 61], 131071, 6)]
private abbrev s23 : State := (410390516044136448, 256325632687463683, [6091, 4111, 3061, 751, 73, 61], 6091, 6)
private abbrev f23 : List State := [(169222480673873558057301049344, 105651578885874207355570302673, [8221, 8191, 6121, 6091, 751, 73, 61], 8221, 6), (251960789152220882721658896384, 157314314212624519187390350933, [12241, 8191, 6091, 4111, 751, 73, 61], 12241, 6)]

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
private theorem block2 : H4FourCases.publishedCount H4FourCases.leafTable [] s2 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block3 : H4FourCases.publishedCount H4FourCases.leafTable f3 s3 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block4 : H4FourCases.publishedCount H4FourCases.leafTable f4 s4 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5 : H4FourCases.publishedCount H4FourCases.leafTable [] s5 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6 : H4FourCases.publishedCount H4FourCases.leafTable f6 s6 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block7 : H4FourCases.publishedCount H4FourCases.leafTable f7 s7 ≠ 0 := by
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
private theorem block10 : H4FourCases.publishedCount H4FourCases.leafTable [] s10 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11 : H4FourCases.publishedCount H4FourCases.leafTable f11 s11 ≠ 0 := by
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
private theorem block15 : H4FourCases.publishedCount H4FourCases.leafTable [] s15 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block16 : H4FourCases.publishedCount H4FourCases.leafTable f16 s16 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block17 : H4FourCases.publishedCount H4FourCases.leafTable f17 s17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block18 : H4FourCases.publishedCount H4FourCases.leafTable [] s18 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block19 : H4FourCases.publishedCount H4FourCases.leafTable f19 s19 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block20 : H4FourCases.publishedCount H4FourCases.leafTable [] s20 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block21 : H4FourCases.publishedCount H4FourCases.leafTable f21 s21 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block22 : H4FourCases.publishedCount H4FourCases.leafTable f22 s22 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block23 : H4FourCases.publishedCount H4FourCases.leafTable f23 s23 ≠ 0 := by
  decide +kernel

private theorem ref0 : Refuted s0 := by
  refine H4FourCases.step s0 [] block0 ?_
  intro child hc; cases hc

private theorem ref1 : Refuted s1 := by
  refine H4FourCases.step s1 [] block1 ?_
  intro child hc; cases hc

private theorem ref2 : Refuted s2 := by
  refine H4FourCases.step s2 [] block2 ?_
  intro child hc; cases hc

private theorem ref3 : Refuted s3 := by
  refine H4FourCases.step s3 f3 block3 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref2

private theorem ref4 : Refuted s4 := by
  refine H4FourCases.step s4 f4 block4 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref3

private theorem ref5 : Refuted s5 := by
  refine H4FourCases.step s5 [] block5 ?_
  intro child hc; cases hc

private theorem ref6 : Refuted s6 := by
  refine H4FourCases.step s6 f6 block6 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ref4
  · exact reduce_refuted (by decide) (by decide) ref5

private theorem ref7 : Refuted s7 := by
  refine H4FourCases.step s7 f7 block7 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6

private theorem ref8 : Refuted s8 := by
  refine H4FourCases.step s8 f8 block8 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref1
  · exact ref7

private theorem ref9 : Refuted s9 := by
  refine H4FourCases.step s9 [] block9 ?_
  intro child hc; cases hc

private theorem ref10 : Refuted s10 := by
  refine H4FourCases.step s10 [] block10 ?_
  intro child hc; cases hc

private theorem ref11 : Refuted s11 := by
  refine H4FourCases.step s11 f11 block11 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref10

private theorem ref12 : Refuted s12 := by
  refine H4FourCases.step s12 [] block12 ?_
  intro child hc; cases hc

private theorem ref13 : Refuted s13 := by
  refine H4FourCases.step s13 f13 block13 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref12

private theorem ref14 : Refuted s14 := by
  refine H4FourCases.step s14 [] block14 ?_
  intro child hc; cases hc

private theorem ref15 : Refuted s15 := by
  refine H4FourCases.step s15 [] block15 ?_
  intro child hc; cases hc

private theorem ref16 : Refuted s16 := by
  refine H4FourCases.step s16 f16 block16 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref0
  · exact reduce_refuted (by decide) (by decide) ref8
  · exact reduce_refuted (by decide) (by decide) ref9
  · exact reduce_refuted (by decide) (by decide) ref11
  · exact ref13
  · exact reduce_refuted (by decide) (by decide) ref14
  · exact ref15

private theorem ref17 : Refuted s17 := by
  refine H4FourCases.step s17 f17 block17 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref16

private theorem ref18 : Refuted s18 := by
  refine H4FourCases.step s18 [] block18 ?_
  intro child hc; cases hc

private theorem ref19 : Refuted s19 := by
  refine H4FourCases.step s19 f19 block19 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref18

private theorem ref20 : Refuted s20 := by
  refine H4FourCases.step s20 [] block20 ?_
  intro child hc; cases hc

private theorem ref21 : Refuted s21 := by
  refine H4FourCases.step s21 f21 block21 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref20

private theorem ref22 : Refuted s22 := by
  refine H4FourCases.step s22 f22 block22 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref21

private theorem ref23 : Refuted s23 := by
  refine H4FourCases.step s23 f23 block23 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref19
  · exact reduce_refuted (by decide) (by decide) ref22

theorem excluded :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro p prime high mod3 far T allowed balance W hW window
  simp only [Finset.mem_insert, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl
  · refine ref17 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 751)) s17
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 4 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,487,751} : Finset ℕ), (r+1).factorization 3
    decide +kernel
  · refine ref23 p prime high mod3 far T allowed balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6091)) s23
    rw [window]
    refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
    change 6 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091} : Finset ℕ), (r+1).factorization 3
    decide +kernel

end PublicH4Windows751And6091

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H4 :=
  PublicH4Windows751And6091.excluded
