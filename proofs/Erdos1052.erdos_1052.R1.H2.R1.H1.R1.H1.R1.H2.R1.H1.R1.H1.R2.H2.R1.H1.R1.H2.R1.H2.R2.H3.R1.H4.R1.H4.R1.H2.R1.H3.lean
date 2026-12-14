import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1

/-! Exclude window (127, {5,11,19,31,37,43,47,61,71,127}) via chunked FastSharp. -/

namespace PublicH4H2H3Window127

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

private abbrev s0 : State := (12524124635136, 7855852299059, [191, 127, 71, 61, 47, 43, 37], 191, 6)
private abbrev s1 : State := (860651291502992840196096, 537303087961134612455671, [263071, 75181, 8191, 6007, 1951, 283], 263071, 6)
private abbrev s2 : State := (26895352859468526256128, 16790785324602436790821, [75181, 8221, 8191, 6007, 1951, 283], 75181, 6)
private abbrev f2 : List State := [(7075414267446104139252105216, 4417168686128487648998071291, [263071, 75181, 8191, 6007, 1951, 283], 263071, 6)]
private abbrev s3 : State := (25048249270272, 15656503372859, [751, 283, 257, 127, 61, 37], 751, 6)
private abbrev f3 : List State := [(229941278968779831645635863568751676882944, 143552481821039685460274962557826395739133, [75181, 8221, 8191, 6007, 1951, 283], 75181, 6)]
private abbrev s4 : State := (391378894848, 245824186151, [257, 127, 71, 61, 47, 37], 257, 6)
private abbrev f4 : List State := [(83586007814897664, 52245751755230483, [751, 283, 257, 127, 61, 37], 751, 6)]
private abbrev s5 : State := (62016461371341034966200022204439756537856, 38716573327715624991546374404007343024053, [6152191, 1994623, 524287, 131071, 16381, 5503, 383, 283, 127, 37], 6152191, 6)
private abbrev s6 : State := (59143506404248270956230184750022656, 36923026114774971387715222519910693, [524287, 131071, 16381, 15583, 5503, 751, 383, 283, 127, 37], 524287, 6)
private abbrev f6 : List State := [(725768290679755118256599504454850329323186946048, 453093591986510230766693631405572466184207242149, [6152191, 1994623, 524287, 131071, 16381, 5503, 383, 283, 127, 37], 6152191, 6)]
private abbrev s7 : State := (13447676429734263128064, 8396455516475969651711, [8191, 5503, 751, 487, 383, 283, 127, 37], 8191, 6)
private abbrev f7 : List State := [(235924452486155225065008462880981125169152, 147286578863281312040109613790706592858781, [524287, 131071, 16381, 15583, 5503, 751, 383, 283, 127, 37], 524287, 6)]
private abbrev s8 : State := (102597629011034112, 64068669215299757, [6007, 487, 383, 283, 127, 43, 37], 6007, 6)
private abbrev s9 : State := (13447676429734263128064, 8395693549614815276351, [15583, 12241, 8191, 3181, 283, 127, 47], 15583, 6)
private abbrev s10 : State := (210119944214597861376, 131201847388707822959, [8191, 6121, 3181, 487, 283, 127, 47], 8191, 6)
private abbrev f10 : List State := [(40086541756658467783550435328, 25026949585772642457287157377, [15583, 12241, 8191, 3181, 283, 127, 47], 15583, 6)]
private abbrev s11 : State := (451229144319521110200730779648, 281702971071836843666089190957, [131071, 18793, 15583, 12241, 8191, 5503, 283, 47], 131071, 6)
private abbrev s12 : State := (1721302583005985680392192, 1074676934080488967696343, [15583, 12241, 9397, 8191, 5503, 283, 47], 15583, 6)
private abbrev f12 : List State := [(4240200269170539872556267136352256, 2647162819162050819930240127422929, [131071, 18793, 15583, 12241, 8191, 5503, 283, 47], 131071, 6)]
private abbrev s13 : State := (3206175906594816, 2003836790378729, [1531, 487, 283, 127, 47, 43, 37], 1531, 6)
private abbrev f13 : List State := [(1566664406841079436499228819456, 978247282446229824443139691679, [8191, 6121, 3181, 487, 283, 127, 47], 8191, 6), (4858710042599652695887689783058460634513408, 3033483864904488579075075976053716052404807, [15583, 12241, 9397, 8191, 5503, 283, 47], 15583, 6)]
private abbrev s14 : State := (1721302583005985680392192, 1074612578664585736828939, [15607, 8191, 6361, 6121, 6007, 283, 127], 15607, 6)
private abbrev s15 : State := (26264993026824732672, 16400339292974508397, [6361, 6121, 6007, 1951, 283, 127], 6361, 6)
private abbrev f15 : List State := [(3358261339444678062445166592, 2096569140974606772553259989, [15607, 8191, 6361, 6121, 6007, 283, 127], 15607, 6)]
private abbrev s16 : State := (13770420664047885443137536, 8597211926177648923954813, [25447, 15607, 12241, 8191, 6007, 283, 127], 25447, 6)
private abbrev s17 : State := (112807286079880277550182694912, 70425706623318639509037088477, [131071, 15607, 12721, 12241, 8191, 751, 283, 127], 131071, 6)
private abbrev s18 : State := (215162822875748210049024, 134327806728112923103681, [16381, 12721, 12241, 1951, 751, 283, 127], 16381, 6)
private abbrev s19 : State := (820781032088272896, 512760262958271781, [3181, 3061, 1951, 751, 283, 127], 3181, 6)
private abbrev f19 : List State := [(192063228789146797902818967552, 119927772858312453962541391027, [6361, 6121, 6007, 1951, 283, 127], 6361, 6), (1202524108718989686854446067562672392503296, 750765344154419878457429753276573590229893, [25447, 15607, 12241, 8191, 6007, 283, 127], 25447, 6), (83439019931770644363622674729422603534941028352, 52091067366792841076569094040957693307327148467, [131071, 15607, 12721, 12241, 8191, 751, 283, 127], 131071, 6), (668157631539377878270653518595322086948864, 417135953106383661891139933293909902625391, [16381, 12721, 12241, 1951, 751, 283, 127], 16381, 6)]
private abbrev s20 : State := (1603087953297408, 1003295541041303, [751, 383, 283, 127, 61, 43, 37], 751, 6)
private abbrev f20 : List State := [(46709077580126157295067332608, 29180205153605430972561416963, [3181, 3061, 1951, 751, 283, 127], 3181, 6)]
private abbrev s21 : State := (65229815808, 41130116749, [127, 71, 61, 47, 43, 37], 127, 5)
private abbrev f21 : List State := [(12524124635136, 7855852299059, [191, 127, 71, 61, 47, 43, 37], 191, 6), (16829292478464, 10570440004493, [257, 127, 71, 61, 47, 37], 257, 6), (117706852853318948181050916864, 73493763709393855038913449161, [8191, 5503, 751, 487, 383, 283, 127, 37], 8191, 6), (15684233642017902123024384, 9794261200693538249372399, [6007, 487, 383, 283, 127, 43, 37], 6007, 6), (5318318027110002720768, 3323910364286895439517, [1531, 487, 283, 127, 47, 43, 37], 1531, 6), (5349504500153450496, 3347997220454828111, [751, 383, 283, 127, 61, 43, 37], 751, 6)]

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
private theorem block8 : H4FourCases.publishedCount H4FourCases.leafTable [] s8 ≠ 0 := by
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
private theorem block12 : H4FourCases.publishedCount H4FourCases.leafTable f12 s12 ≠ 0 := by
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
private theorem block18 : H4FourCases.publishedCount H4FourCases.leafTable [] s18 ≠ 0 := by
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
private theorem block21 : H4FourCases.publishedCount H4FourCases.leafTable f21 s21 ≠ 0 := by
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
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref1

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
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref5

private theorem ref7 : Refuted s7 := by
  refine H4FourCases.step s7 f7 block7 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6

private theorem ref8 : Refuted s8 := by
  refine H4FourCases.step s8 [] block8 ?_
  intro child hc; cases hc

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
  refine H4FourCases.step s12 f12 block12 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref11

private theorem ref13 : Refuted s13 := by
  refine H4FourCases.step s13 f13 block13 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref10
  · exact reduce_refuted (by decide) (by decide) ref12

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
  refine H4FourCases.step s18 [] block18 ?_
  intro child hc; cases hc

private theorem ref19 : Refuted s19 := by
  refine H4FourCases.step s19 f19 block19 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref15
  · exact reduce_refuted (by decide) (by decide) ref16
  · exact reduce_refuted (by decide) (by decide) ref17
  · exact reduce_refuted (by decide) (by decide) ref18

private theorem ref20 : Refuted s20 := by
  refine H4FourCases.step s20 f20 block20 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref19

private theorem ref21 : Refuted s21 := by
  refine H4FourCases.step s21 f21 block21 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref0
  · exact reduce_refuted (by decide) (by decide) ref4
  · exact reduce_refuted (by decide) (by decide) ref7
  · exact reduce_refuted (by decide) (by decide) ref8
  · exact reduce_refuted (by decide) (by decide) ref13
  · exact reduce_refuted (by decide) (by decide) ref20

theorem excluded :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro p prime high mod3 far T allowed balance W hW window
  simp only [Finset.mem_singleton] at hW
  subst hW
  refine ref21 p prime high mod3 far T allowed balance ?_
  change H4FourCases.MatchesPrefix (T.filter (· ≤ 127)) s21
  rw [window]
  refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  change 5 = ∑ r ∈ ({5,11,19,31,37,43,47,61,71,127} : Finset ℕ), (r+1).factorization 3
  decide +kernel

end PublicH4H2H3Window127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H3 :=
  PublicH4H2H3Window127.excluded
