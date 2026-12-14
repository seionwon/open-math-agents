import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1

/-! Exclude window (6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6007}) via chunked FastSharp. -/

namespace PublicH4Window6007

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

private abbrev s0 : State := (946296102467972335299682956000362496, 590768013342668424479772221217275309, [6209773, 524287, 131071, 6143, 6007, 5503, 1531, 73, 61], 6209773, 6)
private abbrev s1 : State := (121125901115900458918359418368046399488, 75618318122850168144837870529987274051, [3135487, 524287, 388111, 131071, 6143, 6007, 5503, 73, 61], 3135487, 6)
private abbrev s2 : State := (1892592204935944670599365912000724992, 1181536315794127356061084236898146863, [4194271, 524287, 388111, 6143, 6007, 5503, 1531, 73, 61], 4194271, 6)
private abbrev s3 : State := (59143506404248270956230184750022656, 36923018671767290832252463423197263, [524287, 388111, 131071, 6143, 6007, 5503, 1531, 73, 61], 524287, 6)
private abbrev f3 : List State := [(1140325410894752471199316875677630821361277468672, 711899558501304787782106922301153874839351398213, [6209773, 524287, 131071, 6143, 6007, 5503, 1531, 73, 61], 6209773, 6), (185443754608443602604008269521479037616128, 115771645046083607429746779781410516572081, [3135487, 524287, 388111, 131071, 6143, 6007, 5503, 73, 61], 3135487, 6), (248063952893159203920129489451847025426432, 154865146447452066686282372014477007480273, [4194271, 524287, 388111, 6143, 6007, 5503, 1531, 73, 61], 4194271, 6)]
private abbrev s4 : State := (112807286079880277550182694912, 70425203508321379000914505649, [388111, 131071, 6143, 6007, 5503, 1531, 73, 61], 388111, 6)
private abbrev f4 : List State := [(59143506404248270956230184750022656, 36923018671767290832252463423197263, [524287, 388111, 131071, 6143, 6007, 5503, 1531, 73, 61], 524287, 6)]
private abbrev s5 : State := (60562950557950229459179709184023199744, 37809156818493912930080061059545366849, [1048573, 499711, 131071, 6143, 6007, 5503, 1531, 191, 127, 73], 1048573, 6)
private abbrev s6 : State := (1938014417854407342693750693888742391808, 1209893017981923198082278168406860094411, [4194271, 1397761, 524287, 499711, 6143, 6007, 1531, 191, 73], 4194271, 6)
private abbrev s7 : State := (7752057671417629370775002775554969567232, 4839573610735138297538158518127652205419, [1572607, 524287, 499711, 131071, 6007, 5503, 1531, 191, 127, 73], 1572607, 6)
private abbrev s8 : State := (57757330472898702105693539794944, 36057724944752452075420653649813, [499711, 131071, 6143, 6007, 5503, 1531, 191, 127, 73], 499711, 6)
private abbrev f8 : List State := [(31752367659176051952464952188963971324182528, 19822849400897718128372884972725861749161663, [1048573, 499711, 131071, 6143, 6007, 5503, 1531, 191, 127, 73], 1048573, 6), (177527995865010173537181714142818612200499427934208, 110829868299532721061589749754532096633173671761461, [4194271, 1397761, 524287, 499711, 6143, 6007, 1531, 191, 73], 4194271, 6), (47620890275518497224670842050234178051506176, 29729500690745954561776907776858167497888917, [1572607, 524287, 499711, 131071, 6007, 5503, 1531, 191, 127, 73], 1572607, 6)]
private abbrev s9 : State := (236574025616993083824920739000090624, 147692289718691801493320752945713017, [892351, 524287, 131071, 6143, 6007, 5503, 1531, 127, 61], 892351, 6)
private abbrev s10 : State := (14785876601062067739057546187505664, 9230763044605588180356537675846019, [1397761, 1048573, 131071, 6143, 6007, 1531, 191, 73, 61], 1397761, 6)
private abbrev s11 : State := (3696469150265516934764386546876416, 2307694612935627111104678829655681, [524287, 131071, 6143, 6007, 5503, 1531, 191, 127, 73, 61], 524287, 6)
private abbrev f11 : List State := [(3298551639177734567770869863878263570432, 2059273595547719788221371258322076596031, [892351, 524287, 131071, 6143, 6007, 5503, 1531, 127, 61], 892351, 6), (5417755483889799405417641174505695615970705408, 3382282867273964188738669623870794655123796093, [1397761, 1048573, 131071, 6143, 6007, 1531, 191, 73, 61], 1397761, 6)]
private abbrev s12 : State := (7050455379992517346886418432, 4401586560291647725586708863, [131071, 6143, 6007, 5503, 1531, 191, 127, 73, 61], 131071, 6)
private abbrev f12 : List State := [(2736366338439655892534781630480384, 1708304161501351690425183163527793, [388111, 131071, 6143, 6007, 5503, 1531, 73, 61], 388111, 6), (3523197158846820828447305927491584, 2199521221629899576600659872638593, [499711, 131071, 6143, 6007, 5503, 1531, 191, 127, 73], 499711, 6), (3696469150265516934764386546876416, 2307694612935627111104678829655681, [524287, 131071, 6143, 6007, 5503, 1531, 191, 127, 73, 61], 524287, 6)]
private abbrev s13 : State := (110163365312383083545100288, 68774854695325351732757383, [149503, 6143, 6007, 5503, 1531, 191, 127, 61], 149503, 6)
private abbrev s14 : State := (430325645751496420098048, 268654450878754629640729, [26717, 8191, 6007, 5503, 1531, 191, 127], 26717, 6)
private abbrev s15 : State := (3969053527765826237836801421084144418422784, 2477860700204774206149134721747000600193627, [1048573, 499711, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127], 1048573, 6)
private abbrev s16 : State := (3785184409871889341198731824001449984, 2363078870240578582653887446793881399, [499711, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127], 499711, 6)
private abbrev f16 : List State := [(2080923166911761740756743106655942824701626155008, 1299110152928260454219311395860569703673716118949, [1048573, 499711, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127], 1048573, 6)]
private abbrev s17 : State := (242251802231800917836718836736092798976, 151237061882070147795816741990571841563, [524287, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127, 61], 524287, 6)
private abbrev s18 : State := (462058643783189616845548318359552, 288462353409621348223047189784549, [195967, 131071, 28031, 8191, 6007, 5503, 191, 127, 61], 195967, 6)
private abbrev f18 : List State := [(230896249002185249813122641264088449024, 144147811084675293541887134254426765339, [499711, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127], 499711, 6), (242251802231800917836718836736092798976, 151237061882070147795816741990571841563, [524287, 195967, 131071, 28031, 8191, 6007, 5503, 191, 127, 61], 524287, 6)]
private abbrev s19 : State := (1938014417854407342693750693888742391808, 1209893376970355107967553584482298386667, [776221, 524287, 262111, 131071, 28031, 6007, 5503, 1531, 61], 776221, 6)
private abbrev s20 : State := (1848234575132758467382193273438208, 1153847926486254223140168953829431, [388111, 262111, 131071, 28031, 6007, 5503, 1531, 61], 388111, 6)
private abbrev f20 : List State := [(752164713727891888180214275555853698426994688, 469572928429341491308395189227009309147716037, [776221, 524287, 262111, 131071, 28031, 6007, 5503, 1531, 61], 776221, 6)]
private abbrev s21 : State := (31752428222126609902694411368673155347382272, 19822887492390136633890555412344826553035879, [4194271, 524287, 524221, 499711, 28031, 6007, 5503, 1531, 191, 127], 4194271, 6)
private abbrev s22 : State := (1892592204935944670599365912000724992, 1181538702715067735755759055656682617, [524221, 499711, 131071, 28031, 6007, 5503, 1531, 191, 127], 524221, 6)
private abbrev f22 : List State := [(4161822519502356886556059192503359144536741773312, 2598205686515067598740668988451448761132965696409, [4194271, 524287, 524221, 499711, 28031, 6007, 5503, 1531, 191, 127], 4194271, 6)]
private abbrev s23 : State := (242251802231800917836718836736092798976, 151236823903105695039656993654918091391, [1048573, 524221, 131071, 28031, 6007, 5503, 1531, 191, 127, 61], 1048573, 6)
private abbrev s24 : State := (115514660945797404211387079589888, 72115681216912349020540717251097, [262111, 131071, 28031, 6007, 5503, 1531, 191, 127, 61], 262111, 6)
private abbrev f24 : List State := [(44832626088995322143289862233790611456, 27988889152777068690711078313040507767, [388111, 262111, 131071, 28031, 6007, 5503, 1531, 61], 388111, 6), (30260223361105889006883694312185743731064832, 18891351745348296276487343472070952982893707, [524221, 499711, 131071, 28031, 6007, 5503, 1531, 191, 127], 524221, 6), (33290579358057176613250164332806141951011226386432, 20783174538323144111121654800609074362444966421087, [1048573, 524221, 131071, 28031, 6007, 5503, 1531, 191, 127, 61], 1048573, 6)]
private abbrev s25 : State := (293768974166354889453600768, 183399957818044252832004587, [74167, 31231, 8191, 6007, 5503, 1531, 191], 74167, 5)
private abbrev s26 : State := (3696469150265516934764386546876416, 2307692760938976638579431123533997, [262111, 132071, 131071, 31231, 6007, 1531, 191, 127, 73], 262111, 6)
private abbrev s27 : State := (3696469150265516934764386546876416, 2307694226970895584039202914706501, [262111, 144167, 131071, 31231, 5503, 1531, 191, 127, 73], 262111, 6)
private abbrev s28 : State := (1848234575132758467382193273438208, 1153848542631108023377324786707563, [388111, 144167, 131071, 31231, 8191, 5503, 1531, 73], 388111, 6)
private abbrev s29 : State := (115514660945797404211387079589888, 72115719726064933287290922831781, [144167, 131071, 31231, 8191, 5503, 1531, 191, 127, 73], 144167, 6)
private abbrev f29 : List State := [(30277778809824849212655090205464723456, 18902323413118605728865111074360949691, [262111, 144167, 131071, 31231, 5503, 1531, 191, 127, 73], 262111, 6), (44832626088995322143289862233790611456, 27988904098602787323063767351165355691, [388111, 144167, 131071, 31231, 8191, 5503, 1531, 73], 388111, 6)]
private abbrev s30 : State := (693642378655096502194326981152454636282014859264, 433037529183744543720393203334397937223644514599, [49209343, 33554167, 1048573, 262111, 149503, 31231, 5503, 1531, 191, 127], 49209343, 5)
private abbrev s31 : State := (5419081083242941423393179540253551845953241088, 3383105715204818075070175555422224888432748577, [67268671, 33554167, 1048573, 262111, 149503, 31231, 6007, 1531, 127], 67268671, 5)
private abbrev s32 : State := (330754460647152186486400118423678701535232, 206488444392340365534826732489855581809063, [1048573, 262111, 149503, 131071, 31231, 6007, 5503, 1531, 191, 127], 1048573, 5)
private abbrev f32 : List State := [(2290637421165038561198969984450982527450681476752487459080634368, 1430033688311244818838615580152450673304602377970979933258024513, [49209343, 33554167, 1048573, 262111, 149503, 31231, 5503, 1531, 191, 127], 49209343, 5), (3131278022224332777950574562056308731057477385517244531221725184, 1954841496215986328427701901176557756242666766543652019047196161, [67268671, 33554167, 1048573, 262111, 149503, 31231, 6007, 1531, 127], 67268671, 5)]
private abbrev s33 : State := (315432034155990778433227652000120832, 196923289453705526973159458130102131, [262111, 149503, 131071, 31231, 6007, 5503, 1531, 191, 127], 262111, 5)
private abbrev f33 : List State := [(173410263909313478396395258887995235391802179584, 108259207045126953225157703096908913419928213081, [1048573, 262111, 149503, 131071, 31231, 6007, 5503, 1531, 191, 127], 1048573, 5)]
private abbrev s34 : State := (118287012808496541912460369500045312, 73846318237787747149827960948674551, [374771, 149503, 131071, 8191, 6007, 5503, 1531, 191, 127], 374771, 6)
private abbrev s35 : State := (165377230323576093243200059211839350767616, 103244315526473417205307058750284713501721, [776221, 524287, 149503, 131071, 31231, 8191, 6007, 5503, 1531], 776221, 5)
private abbrev s36 : State := (43352648665943531387145436322028414767625928704, 27064852459675780987981688367412645834637420821, [3135487, 1048573, 1048447, 388111, 149503, 131071, 31231, 6007, 5503], 3135487, 5)
private abbrev s37 : State := (82688615161788046621600029605919675383808, 51622224267695829441575180108025614408611, [524287, 388111, 149503, 131071, 31231, 8191, 6007, 5503, 1531], 524287, 5)
private abbrev f37 : List State := [(64184722238113441124711618180766182265770213376, 40070254543295124424968927878631750441866439031, [776221, 524287, 149503, 131071, 31231, 8191, 6007, 5503, 1531], 776221, 5), (285034114599340846621026081683466105363798331320036866654208, 177945442666013436244282943478778415106364512718062964002967, [3135487, 1048573, 1048447, 388111, 149503, 131071, 31231, 6007, 5503], 3135487, 5)]
private abbrev s38 : State := (9857251067374711826038364125003776, 6153876273469262913182388841153811, [149503, 131071, 31231, 8191, 6007, 5503, 1531, 191, 127], 149503, 5)
private abbrev f38 : List State := [(2583703791771720466146567697532989734912, 1612998663915301971437149121543666555021, [262111, 149503, 131071, 31231, 6007, 5503, 1531, 191, 127], 262111, 5), (3694221697022155500468049799855915139072, 2306294364884349131236277048388054902281, [374771, 149503, 131071, 8191, 6007, 5503, 1531, 191, 127], 374771, 6), (2005777737979492646900151918150793565785030656, 1252200294061497734764289143880377328709677027, [524287, 388111, 149503, 131071, 31231, 8191, 6007, 5503, 1531], 524287, 5)]
private abbrev s39 : State := (14785876601062067739057546187505664, 9230782093389138873724494510862441, [196583, 195967, 131071, 31231, 6007, 5503, 191, 127, 73], 196583, 6)
private abbrev s40 : State := (338692567702683838962073721265846990372077568, 211444102890730671846449754619728600961387741, [33554167, 1048573, 1048447, 223087, 195967, 31231, 6007, 5503, 127], 33554167, 5)
private abbrev s41 : State := (661508921294304372972800236847357403070464, 412977268074897975621273243193295513466727, [1048447, 524287, 223087, 195967, 131071, 31231, 6007, 5503, 127], 1048447, 5)
private abbrev f41 : List State := [(97619787138829127422249268450955353224748164852767099879161856, 60943552602764274009061070333299726898322003519612124345423747, [33554167, 1048573, 1048447, 223087, 195967, 31231, 6007, 5503, 127], 33554167, 5)]
private abbrev s42 : State := (9857251067374711826038364125003776, 6153858448014432011185734440229913, [223087, 195967, 131071, 31231, 8191, 6007, 5503, 127], 223087, 5)
private abbrev f42 : List State := [(5418419574321647119020206740016704488550170624, 3382696802801489318313849134996283550805960857, [1048447, 524287, 223087, 195967, 131071, 31231, 6007, 5503, 127], 1048447, 5)]
private abbrev s43 : State := (315432034155990778433227652000120832, 196923094369875698985816048361732831, [388111, 262111, 195967, 131071, 31231, 6007, 5503, 73], 388111, 5)
private abbrev s44 : State := (19714502134749423652076728250007552, 12307725109904318172633447351686897, [262111, 195967, 131071, 31231, 6007, 5503, 191, 127, 73], 262111, 5)
private abbrev f44 : List State := [(7651434852521868312454803154566931021824, 4776763500130074830298939885110553281567, [388111, 262111, 195967, 131071, 31231, 6007, 5503, 73], 388111, 5)]
private abbrev s45 : State := (616078191710919489127397757812736, 384617877064397412363619105103057, [195967, 131071, 31231, 8191, 6007, 5503, 191, 127, 73], 195967, 5)
private abbrev f45 : List State := [(121111115239299396850620360821858893824, 75609336126950436514677334538474254231, [196583, 195967, 131071, 31231, 6007, 5503, 191, 127, 73], 196583, 6), (137439651632405606990452910994927648768, 85803248340665225531962695300125676959, [223087, 195967, 131071, 31231, 8191, 6007, 5503, 127], 223087, 5), (161481486985732529134160481095811858432, 100812576375226270152040567257667373327, [262111, 195967, 131071, 31231, 6007, 5503, 191, 127, 73], 262111, 5)]
private abbrev s46 : State := (2584019223805876456925000925184989855744, 1613192992090542288568961427644662032073, [524287, 524221, 223087, 131071, 31231, 6007, 5503, 1531, 127], 524287, 5)
private abbrev s47 : State := (154019547927729872281849439453184, 96154593085894620636647026772021, [262111, 131071, 31231, 6007, 5503, 1531, 191, 127, 73], 262111, 5)
private abbrev s48 : State := (4813110872741558508807794982912, 3004842497898076912585796842901, [131071, 31231, 8191, 6007, 5503, 1531, 191, 127, 73], 131071, 5)
private abbrev f48 : List State := [(166618616790466145217240961400672373178368, 104019419660895920529262474191766932756781, [262111, 132071, 131071, 31231, 6007, 1531, 191, 127, 73], 262111, 6), (693896568301405007097802187096457216, 433199128394472054256756573450508467, [144167, 131071, 31231, 8191, 5503, 1531, 191, 127, 73], 144167, 6), (719579327918353963300800581125275648, 449232967963256192662314385404228203, [149503, 131071, 31231, 8191, 6007, 5503, 1531, 191, 127], 149503, 5), (943215711509417737854045967211298816, 588849969785592438328700849912780267, [195967, 131071, 31231, 8191, 6007, 5503, 191, 127, 73], 195967, 5), (77352461962370043988485569981842986219749709019348992, 48290836387376652064352372360082294754168291186850639, [524287, 524221, 223087, 131071, 31231, 6007, 5503, 1531, 127], 524287, 5), (1261574117076035383860628758561030144, 787602271966562837634775796289624011, [262111, 131071, 31231, 6007, 5503, 1531, 191, 127, 73], 262111, 5)]
private abbrev s49 : State := (36721121770794361181700096, 22925303826918821955930731, [31231, 8191, 6007, 5503, 1531, 191, 127, 73], 31231, 5)
private abbrev f49 : List State := [(2723532159496276180124332720128, 1700301008931088268005514526077, [74167, 31231, 8191, 6007, 5503, 1531, 191], 74167, 5), (4813110872741558508807794982912, 3004842497898076912585796842901, [131071, 31231, 8191, 6007, 5503, 1531, 191, 127, 73], 131071, 5)]
private abbrev s50 : State := (110163365312383083545100288, 68775310851510899532758657, [74167, 36671, 8191, 6007, 5503, 1531, 61], 74167, 6)
private abbrev s51 : State := (127009712888506439610777645474692621389529088, 79291542541393183892850225733209253397229859, [1048573, 499711, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127], 1048573, 6)
private abbrev s52 : State := (121125901115900458918359418368046399488, 75618523976292717715266582043605217183, [499711, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127], 499711, 6)
private abbrev f52 : List State := [(66589541341176375704215779412990170390452036960256, 41571524964399408203630766298987079835873451085533, [1048573, 499711, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127], 1048573, 6)]
private abbrev s53 : State := (3969053527765826237836801421084144418422784, 2477862117958000803871414308331298975123707, [2096893, 1048573, 149503, 146683, 131071, 6007, 5503, 1531, 127, 61], 2096893, 6)
private abbrev s54 : State := (1984526763882913118918400710542072209211392, 1238931649820335166752224704516170074758953, [1048573, 1048447, 149503, 146683, 131071, 6007, 5503, 1531, 127, 61], 1048573, 6)
private abbrev f54 : List State := [(4161342264025497221581280939531407963062112616448, 2597907103986712068816572717327025416571525233029, [2096893, 1048573, 149503, 146683, 131071, 6007, 5503, 1531, 127, 61], 2096893, 6)]
private abbrev s55 : State := (7752057671417629370775002775554969567232, 4839585988456274497979476538426479622371, [524287, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127, 61], 524287, 6)
private abbrev f55 : List State := [(8522420830087120209269241393309413838565509917835264, 5320511212871699134710254583281777908538340645666601, [1048573, 1048447, 149503, 146683, 131071, 6007, 5503, 1531, 127, 61], 1048573, 6)]
private abbrev s56 : State := (924117287566379233691096636719104, 576925622757301544076255487998271, [195967, 146683, 131071, 8191, 6007, 5503, 127, 73, 61], 195967, 6)
private abbrev s57 : State := (7219666309112337763211692474368, 4507254427742572290134293795003, [146683, 131071, 8191, 6007, 5503, 1531, 127, 73, 61], 146683, 6)
private abbrev f57 : List State := [(539373637669104743563454489992910616920064, 336729287266431471986082089840174032115899, [499711, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127], 499711, 6), (565900210013486944066575202615512778407936, 353289777157308038352501787305133012433083, [524287, 149503, 146683, 131071, 8191, 6007, 5503, 1531, 127, 61], 524287, 6), (1414823567264126606781068950816948224, 883273128441428663980747152125352901, [195967, 146683, 131071, 8191, 6007, 5503, 127, 73, 61], 195967, 6)]
private abbrev s58 : State := (13770420664047885443137536, 8597029769363160833904641, [36671, 8191, 6007, 5503, 1531, 127, 73, 61], 36671, 6)
private abbrev f58 : List State := [(1021324559811103567546624770048, 637615906904357549568205509047, [74167, 36671, 8191, 6007, 5503, 1531, 61], 74167, 6), (264752383221458538114735974727548928, 165285527119747868451514687756555013, [146683, 131071, 8191, 6007, 5503, 1531, 127, 73, 61], 146683, 6)]
private abbrev s59 : State := (60562950557950229459179709184023199744, 37809260172517416828146717448715630957, [524287, 131071, 48991, 48767, 8191, 6007, 5503, 191, 73, 61], 524287, 6)
private abbrev s60 : State := (57757330472898702105693539794944, 36057792227802490182129870772867, [144167, 131071, 74167, 48991, 8191, 5503, 191, 61], 144167, 6)
private abbrev s61 : State := (630864068311981556866455304000241664, 393847686369522620318161768513246097, [499711, 262111, 131071, 74167, 48991, 6007, 5503, 191], 499711, 5)
private abbrev s62 : State := (7219666309112337763211692474368, 4507284799762116392445778202371, [144167, 131071, 48991, 8191, 5503, 191, 127, 73, 61], 144167, 6)
private abbrev s63 : State := (2295070110674647573856256, 1432848120513902219091821, [48991, 8191, 6007, 5503, 191, 127, 73, 61], 48991, 5)
private abbrev f63 : List State := [(3216557542361162910401862038285627424768, 2008090793005949017076505873835046491699, [144167, 131071, 74167, 48991, 8191, 5503, 191, 61], 144167, 6), (2922329178128905693880669153107058435549036544, 1824406624862706292854512460406347962350214837, [499711, 262111, 131071, 74167, 48991, 6007, 5503, 191], 499711, 5), (43368535518837812943612636693528576, 27075259792171033169421789661642597, [144167, 131071, 48991, 8191, 5503, 191, 127, 73, 61], 144167, 6)]
private abbrev s64 : State := (71720940958582736683008, 44777417740131540434561, [8191, 6007, 5503, 1531, 191, 127, 73, 61], 8191, 5)
private abbrev f64 : List State := [(1916240100531413558696607744, 1196318269763094365790166237, [26717, 8191, 6007, 5503, 1531, 191, 127], 26717, 6), (51641060205140621147509016704818610176, 32239418004119510741452423071890549887, [195967, 131071, 28031, 8191, 6007, 5503, 191, 127, 61], 195967, 6), (69071182909912937266369424531216400384, 43121066773884220710389178095272693471, [262111, 131071, 28031, 6007, 5503, 1531, 191, 127, 61], 262111, 6), (2239988428018456032083705856, 1398443533442048139311774591, [31231, 8191, 6007, 5503, 1531, 191, 127, 73], 31231, 5), (2630150346833146119639269376, 1642032685948363719275786431, [36671, 8191, 6007, 5503, 1531, 127, 73, 61], 36671, 6), (11775678417636168765354525114613918888624128, 7351519120163768975814363300575921136386209, [524287, 131071, 48991, 48767, 8191, 6007, 5503, 191, 73, 61], 524287, 6), (3513752339442885435573927936, 2193690472506784297429577951, [48991, 8191, 6007, 5503, 191, 127, 73, 61], 48991, 5)]
private abbrev s65 : State := (1120639702477855260672, 699657682999966522361, [9343, 6007, 5503, 1531, 191, 127, 61], 9343, 5)
private abbrev s66 : State := (8754997675608244224, 5466660693460083071, [6007, 5503, 1531, 191, 127, 73, 61], 6007, 5)
private abbrev f66 : List State := [(7050455379992517346886418432, 4401586560291647725586708863, [131071, 6143, 6007, 5503, 1531, 191, 127, 73, 61], 131071, 6), (8041925667803965098792321024, 5020564392758750676491288959, [149503, 6143, 6007, 5503, 1531, 191, 127, 61], 149503, 6), (71720940958582736683008, 44777417740131540434561, [8191, 6007, 5503, 1531, 191, 127, 73, 61], 8191, 5), (81806698280883434029056, 51075010858997556132353, [9343, 6007, 5503, 1531, 191, 127, 61], 9343, 5)]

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
private theorem block10 : H4FourCases.publishedCount H4FourCases.leafTable [] s10 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11 : H4FourCases.publishedCount H4FourCases.leafTable f11 s11 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block12 : H4FourCases.publishedCount H4FourCases.leafTable f12 s12 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block13 : H4FourCases.publishedCount H4FourCases.leafTable [] s13 ≠ 0 := by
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
private theorem block17 : H4FourCases.publishedCount H4FourCases.leafTable [] s17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block18 : H4FourCases.publishedCount H4FourCases.leafTable f18 s18 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block19 : H4FourCases.publishedCount H4FourCases.leafTable [] s19 ≠ 0 := by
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
private theorem block22 : H4FourCases.publishedCount H4FourCases.leafTable f22 s22 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block23 : H4FourCases.publishedCount H4FourCases.leafTable [] s23 ≠ 0 := by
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
private theorem block26 : H4FourCases.publishedCount H4FourCases.leafTable [] s26 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block27 : H4FourCases.publishedCount H4FourCases.leafTable [] s27 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block28 : H4FourCases.publishedCount H4FourCases.leafTable [] s28 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block29 : H4FourCases.publishedCount H4FourCases.leafTable f29 s29 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block30 : H4FourCases.publishedCount H4FourCases.leafTable [] s30 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block31 : H4FourCases.publishedCount H4FourCases.leafTable [] s31 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block32 : H4FourCases.publishedCount H4FourCases.leafTable f32 s32 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block33 : H4FourCases.publishedCount H4FourCases.leafTable f33 s33 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block34 : H4FourCases.publishedCount H4FourCases.leafTable [] s34 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block35 : H4FourCases.publishedCount H4FourCases.leafTable [] s35 ≠ 0 := by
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
private theorem block40 : H4FourCases.publishedCount H4FourCases.leafTable [] s40 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block41 : H4FourCases.publishedCount H4FourCases.leafTable f41 s41 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block42 : H4FourCases.publishedCount H4FourCases.leafTable f42 s42 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block43 : H4FourCases.publishedCount H4FourCases.leafTable [] s43 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block44 : H4FourCases.publishedCount H4FourCases.leafTable f44 s44 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block45 : H4FourCases.publishedCount H4FourCases.leafTable f45 s45 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block46 : H4FourCases.publishedCount H4FourCases.leafTable [] s46 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block47 : H4FourCases.publishedCount H4FourCases.leafTable [] s47 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block48 : H4FourCases.publishedCount H4FourCases.leafTable f48 s48 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block49 : H4FourCases.publishedCount H4FourCases.leafTable f49 s49 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block50 : H4FourCases.publishedCount H4FourCases.leafTable [] s50 ≠ 0 := by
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
private theorem block57 : H4FourCases.publishedCount H4FourCases.leafTable f57 s57 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block58 : H4FourCases.publishedCount H4FourCases.leafTable f58 s58 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block59 : H4FourCases.publishedCount H4FourCases.leafTable [] s59 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block60 : H4FourCases.publishedCount H4FourCases.leafTable [] s60 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block61 : H4FourCases.publishedCount H4FourCases.leafTable [] s61 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block62 : H4FourCases.publishedCount H4FourCases.leafTable [] s62 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block63 : H4FourCases.publishedCount H4FourCases.leafTable f63 s63 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block64 : H4FourCases.publishedCount H4FourCases.leafTable f64 s64 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block65 : H4FourCases.publishedCount H4FourCases.leafTable [] s65 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block66 : H4FourCases.publishedCount H4FourCases.leafTable f66 s66 ≠ 0 := by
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
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref0
  · exact reduce_refuted (by decide) (by decide) ref1
  · exact reduce_refuted (by decide) (by decide) ref2

private theorem ref4 : Refuted s4 := by
  refine H4FourCases.step s4 f4 block4 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact ref3

private theorem ref5 : Refuted s5 := by
  refine H4FourCases.step s5 [] block5 ?_
  intro child hc; cases hc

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
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref5
  · exact reduce_refuted (by decide) (by decide) ref6
  · exact reduce_refuted (by decide) (by decide) ref7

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
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref9
  · exact reduce_refuted (by decide) (by decide) ref10

private theorem ref12 : Refuted s12 := by
  refine H4FourCases.step s12 f12 block12 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref4
  · exact reduce_refuted (by decide) (by decide) ref8
  · exact ref11

private theorem ref13 : Refuted s13 := by
  refine H4FourCases.step s13 [] block13 ?_
  intro child hc; cases hc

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
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref15

private theorem ref17 : Refuted s17 := by
  refine H4FourCases.step s17 [] block17 ?_
  intro child hc; cases hc

private theorem ref18 : Refuted s18 := by
  refine H4FourCases.step s18 f18 block18 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref16
  · exact ref17

private theorem ref19 : Refuted s19 := by
  refine H4FourCases.step s19 [] block19 ?_
  intro child hc; cases hc

private theorem ref20 : Refuted s20 := by
  refine H4FourCases.step s20 f20 block20 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref19

private theorem ref21 : Refuted s21 := by
  refine H4FourCases.step s21 [] block21 ?_
  intro child hc; cases hc

private theorem ref22 : Refuted s22 := by
  refine H4FourCases.step s22 f22 block22 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref21

private theorem ref23 : Refuted s23 := by
  refine H4FourCases.step s23 [] block23 ?_
  intro child hc; cases hc

private theorem ref24 : Refuted s24 := by
  refine H4FourCases.step s24 f24 block24 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref20
  · exact reduce_refuted (by decide) (by decide) ref22
  · exact reduce_refuted (by decide) (by decide) ref23

private theorem ref25 : Refuted s25 := by
  refine H4FourCases.step s25 [] block25 ?_
  intro child hc; cases hc

private theorem ref26 : Refuted s26 := by
  refine H4FourCases.step s26 [] block26 ?_
  intro child hc; cases hc

private theorem ref27 : Refuted s27 := by
  refine H4FourCases.step s27 [] block27 ?_
  intro child hc; cases hc

private theorem ref28 : Refuted s28 := by
  refine H4FourCases.step s28 [] block28 ?_
  intro child hc; cases hc

private theorem ref29 : Refuted s29 := by
  refine H4FourCases.step s29 f29 block29 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref27
  · exact reduce_refuted (by decide) (by decide) ref28

private theorem ref30 : Refuted s30 := by
  refine H4FourCases.step s30 [] block30 ?_
  intro child hc; cases hc

private theorem ref31 : Refuted s31 := by
  refine H4FourCases.step s31 [] block31 ?_
  intro child hc; cases hc

private theorem ref32 : Refuted s32 := by
  refine H4FourCases.step s32 f32 block32 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref30
  · exact reduce_refuted (by decide) (by decide) ref31

private theorem ref33 : Refuted s33 := by
  refine H4FourCases.step s33 f33 block33 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref32

private theorem ref34 : Refuted s34 := by
  refine H4FourCases.step s34 [] block34 ?_
  intro child hc; cases hc

private theorem ref35 : Refuted s35 := by
  refine H4FourCases.step s35 [] block35 ?_
  intro child hc; cases hc

private theorem ref36 : Refuted s36 := by
  refine H4FourCases.step s36 [] block36 ?_
  intro child hc; cases hc

private theorem ref37 : Refuted s37 := by
  refine H4FourCases.step s37 f37 block37 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref35
  · exact reduce_refuted (by decide) (by decide) ref36

private theorem ref38 : Refuted s38 := by
  refine H4FourCases.step s38 f38 block38 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref33
  · exact reduce_refuted (by decide) (by decide) ref34
  · exact reduce_refuted (by decide) (by decide) ref37

private theorem ref39 : Refuted s39 := by
  refine H4FourCases.step s39 [] block39 ?_
  intro child hc; cases hc

private theorem ref40 : Refuted s40 := by
  refine H4FourCases.step s40 [] block40 ?_
  intro child hc; cases hc

private theorem ref41 : Refuted s41 := by
  refine H4FourCases.step s41 f41 block41 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref40

private theorem ref42 : Refuted s42 := by
  refine H4FourCases.step s42 f42 block42 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref41

private theorem ref43 : Refuted s43 := by
  refine H4FourCases.step s43 [] block43 ?_
  intro child hc; cases hc

private theorem ref44 : Refuted s44 := by
  refine H4FourCases.step s44 f44 block44 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref43

private theorem ref45 : Refuted s45 := by
  refine H4FourCases.step s45 f45 block45 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref39
  · exact reduce_refuted (by decide) (by decide) ref42
  · exact reduce_refuted (by decide) (by decide) ref44

private theorem ref46 : Refuted s46 := by
  refine H4FourCases.step s46 [] block46 ?_
  intro child hc; cases hc

private theorem ref47 : Refuted s47 := by
  refine H4FourCases.step s47 [] block47 ?_
  intro child hc; cases hc

private theorem ref48 : Refuted s48 := by
  refine H4FourCases.step s48 f48 block48 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref26
  · exact reduce_refuted (by decide) (by decide) ref29
  · exact reduce_refuted (by decide) (by decide) ref38
  · exact reduce_refuted (by decide) (by decide) ref45
  · exact reduce_refuted (by decide) (by decide) ref46
  · exact reduce_refuted (by decide) (by decide) ref47

private theorem ref49 : Refuted s49 := by
  refine H4FourCases.step s49 f49 block49 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref25
  · exact ref48

private theorem ref50 : Refuted s50 := by
  refine H4FourCases.step s50 [] block50 ?_
  intro child hc; cases hc

private theorem ref51 : Refuted s51 := by
  refine H4FourCases.step s51 [] block51 ?_
  intro child hc; cases hc

private theorem ref52 : Refuted s52 := by
  refine H4FourCases.step s52 f52 block52 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref51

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
  refine H4FourCases.step s57 f57 block57 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref52
  · exact reduce_refuted (by decide) (by decide) ref55
  · exact reduce_refuted (by decide) (by decide) ref56

private theorem ref58 : Refuted s58 := by
  refine H4FourCases.step s58 f58 block58 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref50
  · exact reduce_refuted (by decide) (by decide) ref57

private theorem ref59 : Refuted s59 := by
  refine H4FourCases.step s59 [] block59 ?_
  intro child hc; cases hc

private theorem ref60 : Refuted s60 := by
  refine H4FourCases.step s60 [] block60 ?_
  intro child hc; cases hc

private theorem ref61 : Refuted s61 := by
  refine H4FourCases.step s61 [] block61 ?_
  intro child hc; cases hc

private theorem ref62 : Refuted s62 := by
  refine H4FourCases.step s62 [] block62 ?_
  intro child hc; cases hc

private theorem ref63 : Refuted s63 := by
  refine H4FourCases.step s63 f63 block63 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref60
  · exact reduce_refuted (by decide) (by decide) ref61
  · exact reduce_refuted (by decide) (by decide) ref62

private theorem ref64 : Refuted s64 := by
  refine H4FourCases.step s64 f64 block64 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref14
  · exact reduce_refuted (by decide) (by decide) ref18
  · exact reduce_refuted (by decide) (by decide) ref24
  · exact reduce_refuted (by decide) (by decide) ref49
  · exact reduce_refuted (by decide) (by decide) ref58
  · exact reduce_refuted (by decide) (by decide) ref59
  · exact reduce_refuted (by decide) (by decide) ref63

private theorem ref65 : Refuted s65 := by
  refine H4FourCases.step s65 [] block65 ?_
  intro child hc; cases hc

private theorem ref66 : Refuted s66 := by
  refine H4FourCases.step s66 f66 block66 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ref12
  · exact reduce_refuted (by decide) (by decide) ref13
  · exact ref64
  · exact reduce_refuted (by decide) (by decide) ref65

theorem excluded :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro p prime high mod3 far T allowed balance W hW window
  simp only [Finset.mem_singleton] at hW
  subst hW
  refine ref66 p prime high mod3 far T allowed balance ?_
  change H4FourCases.MatchesPrefix (T.filter (· ≤ 6007)) s66
  rw [window]
  refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  change 5 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6007} : Finset ℕ), (r+1).factorization 3
  decide +kernel

end PublicH4Window6007

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1.H3 :=
  PublicH4Window6007.excluded
