import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1

-- Credit: @seionwon
-- Adapted from the H4FourCases/FastSharp template in OMAReductions, extended with the specialized sp = 6 dual-cover checker FastRTL6.

/-! Exclude window (6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007}) via hybrid chunked FastSharp and FastRTL6. -/

namespace FastRTL6

open scoped BigOperators

open private TernarySupport.weight from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernarySupport.tops from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernarySupport.spent from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private BalanceProfile.target from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private BalanceProfile.Data from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryCheck.powMod from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryCheck.excl from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryCheck.fermat from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryCheck.keep from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.Support from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.Support.mk from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.odd3 from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.bigChild from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.mass from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.bottoms from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private TernaryPaths.cdiv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private H4FourCases.Leads from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.Matches from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
open private H4FourCases.MatchesPrefix from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

open TernarySupport (weight tops spent)
open TernaryPaths (mass bottoms bigChild odd3 mem_odd3 shift_eq odd3_eq_empty le_bigChild
  mem_bottoms bottom_attach bottom_leaf mass_le_two mass_le_free mass_le_of_parents
  mass_nonneg leaf_mass_le refute_additive refute_split attach_sum_le le_cdiv)
open TernaryCheck (ble_iff blt_iff ble_false blt_false)

noncomputable section

private abbrev Cand6 := Nat × List Nat × Nat
private abbrev State := Nat × Nat × List Nat × Nat × Nat
private abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

private abbrev P0 : Nat := 340282366920938463463374607431768211456
private abbrev twoP0 : Nat := 680564733841876926926749214863536422912
private abbrev B0 : Nat := 309485009821345068724781056
private abbrev Bm1 : Nat := 309485009821345068724781055
private abbrev tnum0 : Nat := 6561
private abbrev tden0 : Nat := 4096
private abbrev lnum0 : Nat := 2030531149437844995903288508416
private abbrev lden0 : Nat := 1267650600228229401496703209472
private abbrev beyond6 : Nat := 8796093022208
private abbrev tailB0 : Nat := 2199023255552

private def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

private def powModF (b e m : Nat) : Nat := powModAuxF b m 16 e
private def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

private def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 7) false (sel (Nat.beq r 17) false (sel (Nat.beq r 67) false
    (sel (Nat.beq r 83) false (sel (Nat.beq r 331) false (sel (Nat.beq r 661) false true)))))

private def trialSmall (r : Nat) : Bool :=
  sel (Nat.beq (Nat.mod r 3) 0) false
  (sel (Nat.beq (Nat.mod r 5) 0) (Nat.beq r 5)
  (sel (Nat.beq (Nat.mod r 7) 0) false
  (sel (Nat.beq (Nat.mod r 11) 0) (Nat.beq r 11)
  (sel (Nat.beq (Nat.mod r 13) 0) (Nat.beq r 13)
  (sel (Nat.beq (Nat.mod r 17) 0) false
  (sel (Nat.beq (Nat.mod r 19) 0) (Nat.beq r 19)
  (sel (Nat.beq (Nat.mod r 23) 0) (Nat.beq r 23)
  (sel (Nat.beq (Nat.mod r 29) 0) (Nat.beq r 29)
  (sel (Nat.beq (Nat.mod r 31) 0) (Nat.beq r 31) true)))))))))

private def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (trialSmall r)
      (sel (sel (Nat.blt 661 r) true (notExcl r))
        (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
        false)
      false)
    false

private def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

private def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b
private def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a
private def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

private def scan43Step (j r : Nat) (f : Nat → Nat) (acc : Nat) (cont : Nat → Nat) : Nat :=
  sel (Nat.ble (cdivF P0 (Nat.mul r j)) acc) acc
    ((fun q =>
      sel (Nat.ble q B0)
        (cont (sel (keepLit q) (maxF acc (f q)) acc))
        (cont acc))
      (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1))

private def scan43 (r : Nat) (f : Nat → Nat) : Nat :=
  scan43Step 1 r f tailB0 (fun acc =>
  scan43Step 2 r f acc (fun acc =>
  scan43Step 4 r f acc (fun acc =>
  scan43Step 8 r f acc (fun acc =>
  scan43Step 16 r f acc (fun acc =>
  scan43Step 32 r f acc (fun acc =>
    maxF acc (cdivF P0 (Nat.mul 43 r))))))))

private def pm43_0 (r : Nat) : Nat := cdivF twoP0 (Nat.add r 1)
private def pm43_1 (r : Nat) : Nat := cdivF (Nat.add P0 (Nat.mul r (scan43 r pm43_0))) (Nat.add r 1)
private def pm43_2 (r : Nat) : Nat := cdivF (Nat.add P0 (Nat.mul r (scan43 r pm43_1))) (Nat.add r 1)

private def pm43Lit (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pm43_2 0)
    (fun k _ => Nat.add (pm43_2 (Nat.succ k)) 0) r

private def leaf6Ents : List (Nat × Nat) :=
  [(31, 20066713886601299238645381188720622864),
   (127, 2786749941397392890895889405076143374),
   (8191, 66469391884076685883447049153577729),
   (131071, 3678825222725282003543372614171915),
   (524287, 981264745439609837158388193131786),
   (2147483647, 162141355994151534893247203568),
   (2305843009213693951, 151005913771575863345)]

private def jumpStep (k lim w : Nat) (cont : Nat → Nat) : Nat :=
  (fun wk => sel (Nat.ble wk lim) (cont wk) (cont w)) (Nat.mul w k)

private def jumpFast (D1 w : Nat) : Nat :=
  sel (Nat.ble (Nat.mul w 16) D1)
    (jumpStep 18446744073709551616 D1 w (fun w =>
    jumpStep 4294967296 D1 w (fun w =>
    jumpStep 65536 D1 w (fun w =>
    jumpStep 256 D1 w (fun w =>
    jumpStep 16 D1 w (fun w =>
    jumpStep 4 D1 w (fun w =>
    jumpStep 2 D1 w (fun w => w))))))))
    (jumpStep 8 D1 w (fun w =>
    jumpStep 4 D1 w (fun w =>
    jumpStep 2 D1 w (fun w => w))))

private def emitW4 (N1 : Nat) (g : List Nat) (mg : Nat) (f : Nat) : Nat → List Cand6 → List Cand6 :=
  Nat.rec (motive := fun _ => Nat → List Cand6 → List Cand6)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt N1 w) acc
        ((fun r => ih (Nat.mul 4 w) (sel (keepLit r) ((r, g, mg) :: acc) acc)) (Nat.sub w 1)))
    f

private def emitV0 (D1 N1 : Nat) (g : List Nat) (mg m : Nat) (acc : List Cand6) : List Cand6 :=
  (fun w2 =>
    sel (Nat.blt N1 w2) acc
      ((fun w0 =>
        (fun w1 => emitW4 N1 g mg 48 (sel (Nat.beq (Nat.mod w1 3) 1) (Nat.mul 2 w1) w1) acc)
          (sel (Nat.ble w0 D1) (Nat.mul 2 w0) w0))
        (sel (Nat.blt D1 w2) w2 (jumpFast D1 w2))))
    (Nat.mul 2 m)

private def subsetsAsc0 (D1 N1 : Nat) (ts : List Nat) : Nat → List Nat → Nat → List Cand6 → List Cand6 :=
  List.rec (motive := fun _ => Nat → List Nat → Nat → List Cand6 → List Cand6)
    (fun _ _ _ acc => acc)
    (fun t _ ih m g mg acc =>
      (fun mt =>
        sel (Nat.blt N1 (Nat.mul 2 mt)) acc
          ((fun nmg => ih m g mg (ih mt (t :: g) nmg (emitV0 D1 N1 (t :: g) nmg mt acc)))
            (sel (Nat.beq mg 0) t mg)))
        (Nat.mul m t))
    ts

private def subsetsAsc0H (D1 N1 H : Nat) (ts : List Nat) : Nat → List Nat → Nat → List Cand6 → List Cand6 :=
  List.rec (motive := fun _ => Nat → List Nat → Nat → List Cand6 → List Cand6)
    (fun _ _ _ acc => acc)
    (fun t _ ih m g mg acc =>
      (fun mt =>
        sel (Nat.blt N1 (Nat.mul 2 mt)) acc
          ((fun nmg => ih m g mg (ih mt (t :: g) nmg (emitV0 D1 N1 (H :: t :: g) nmg mt acc)))
            (sel (Nat.beq mg 0) t mg)))
        (Nat.mul m t))
    ts

private def insCand (x : Cand6) (l : List Cand6) : List Cand6 :=
  List.rec (motive := fun _ => List Cand6) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

private def splitLoHi (E : Nat) (cs : List Cand6) : List Cand6 × List Cand6 :=
  List.rec (motive := fun _ => List Cand6 × List Cand6) ([], [])
    (fun c _ ih => sel (Nat.ble c.1 E) (insCand c ih.1, ih.2) (ih.1, c :: ih.2)) cs

private def initY (base : Nat) (tops : List Nat) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) [] (fun t _ ih => (t, base) :: ih) tops

private def getY (t : Nat) (y : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => sel (Nat.beq p.1 t) p.2 ih) y

private def sumG (g : List Nat) (y : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add (getY t y) ih) g

private def addY (t d : Nat) (y : List (Nat × Nat)) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) []
    (fun p _ ih => sel (Nat.beq p.1 t) ((p.1, Nat.add p.2 d) :: ih) (p :: ih)) y

private def updY (c : Cand6) (st : List (Nat × Nat) × Nat) : List (Nat × Nat) × Nat :=
  sel (Nat.beq c.2.2 0) st
    ((fun cur =>
      sel (Nat.ble (cdivF twoP0 (Nat.add c.1 1)) cur) st
        ((fun w =>
          sel (Nat.blt cur w)
            ((fun diff => (addY c.2.2 diff st.1, Nat.add st.2 diff)) (Nat.sub w cur))
            st)
          (pm43Lit c.1)))
      (sumG c.2.1 st.1))

private def foldUpdHi (csHi : List Cand6) (st : List (Nat × Nat) × Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => List (Nat × Nat) × Nat → List (Nat × Nat) × Nat) (fun s => s)
    (fun c _ ih s => ih (updY c s)) csHi st

private def rtlSums (csLo : List Cand6) (stHi : List (Nat × Nat) × Nat) :
    List (Cand6 × Nat) × (List (Nat × Nat) × Nat) :=
  List.rec (motive := fun _ => List (Cand6 × Nat) × (List (Nat × Nat) × Nat))
    ([], stHi)
    (fun c _ ih =>
      (fun st1 => ((c, st1.2) :: ih.1, st1)) (updY c ih.2))
    csLo

private def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

private def leaf6F (n : Nat) : Nat := leafAtF leaf6Ents beyond6 n

private def forcesNext6 (num den t n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    ((fun lf =>
      sel (Nat.blt lf P0)
        (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) P0) lden0)
          (Nat.mul (Nat.mul (Nat.mul den lnum0) (Nat.sub n (Nat.mul 2 t))) (Nat.sub P0 lf)))
        false)
      (leaf6F n))
    false

private def massCut (num den m : Nat) : Bool :=
  sel (Nat.blt m P0)
    (Nat.blt (Nat.mul (Nat.mul num P0) lden0) (Nat.mul (Nat.mul den lnum0) (Nat.sub P0 m)))
    false

private def findEnd6 (num den t f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble B0 E) none
      (sel (forcesNext6 num den t E) (some E) (ih (Nat.mul 2 E))))
    f

private def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

private def anyMem (g1 g2 : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (memNat g2 x) true ih) g1

private def filterDisj (r : Nat) (gused : List Nat) (cs : List Cand6) : List Cand6 :=
  List.rec (motive := fun _ => List Cand6) []
    (fun c _ ih => sel (Nat.ble c.1 r) ih (sel (anyMem c.2.1 gused) ih (c :: ih)))
    cs

private def filterGt (D : Nat) (cs : List Cand6) : List Cand6 :=
  List.rec (motive := fun _ => List Cand6) []
    (fun c _ ih => sel (Nat.ble c.1 D) ih (c :: ih))
    cs

private def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

private def removeAsc (topsAsc g : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) topsAsc

private def snoc (l : List Nat) (p : Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [p] (fun x _ ih => x :: ih) l

private def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

private def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

private def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

private def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

private def loopRTL (peCur : Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → List Cand6 → Nat)
    (num den t : Nat) (topsAsc : List Nat) (allCs : List Cand6) (csWithSums : List (Cand6 × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun pair _ ih acc =>
      (fun c asum =>
        (fun n =>
          sel (sel (massCut num den (Nat.add (leaf6F n) asum)) true (forcesNext6 num den t n)) acc
            (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1)
                (removeAsc topsAsc c.2.1) c.1 peCur (filterDisj c.1 c.2.1 allCs))
              (fun cnt => ih (Nat.add acc cnt))))
          (Nat.sub c.1 1))
        pair.1 pair.2)
    csWithSums

private def nodeRTL (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → List Cand6 → Nat)
    (num den : Nat) (topsOldAsc : List Nat) (H pePrev : Nat) (csPrev : List Cand6) : Nat :=
  (fun topsAsc =>
    sel (memState fr (num, den, topsAsc, H, 6)) 1
      (sel (Nat.ble (Nat.mul tnum0 den) (Nat.mul num tden0)) 1
        (sel (Nat.ble (Nat.mul lnum0 den) (Nat.mul num lden0)) 0
          ((fun D t =>
            (fun E0 => Option.rec (motive := fun _ => Nat) 0
              (fun E =>
                (fun PE =>
                  (fun peCur allCs =>
                    (fun lh =>
                      (fun base =>
                        (fun stHi =>
                          loopRTL peCur rec num den t topsAsc allCs (rtlSums lh.1 stHi).1 1)
                          (foldUpdHi lh.2 (initY base topsAsc, Nat.mul t base)))
                        (cdivF twoP0 (Nat.add peCur 2)))
                      (splitLoHi E allCs))
                    (sel (Nat.beq pePrev 0) PE (sel (Nat.blt pePrev PE) (minF Bm1 (Nat.mul 8 PE)) pePrev))
                    (sel (Nat.beq pePrev 0)
                      (subsetsAsc0 (Nat.add D 1) (Nat.add PE 1) topsAsc 1 [] 0 (emitV0 (Nat.add D 1) (Nat.add PE 1) [] 0 1 []))
                      (sel (Nat.blt pePrev PE)
                        ((fun peNew =>
                          (fun D1 N1 =>
                            subsetsAsc0H D1 N1 H topsOldAsc H [] 0
                              (emitV0 D1 N1 [H] H H
                                (subsetsAsc0 (Nat.add (maxF D pePrev) 1) N1 topsOldAsc 1 [] 0
                                  (emitV0 (Nat.add (maxF D pePrev) 1) N1 [] 0 1 (filterGt D csPrev)))))
                            (Nat.add D 1) (Nat.add peNew 1))
                          (minF Bm1 (Nat.mul 8 PE)))
                        ((fun D1 N1 =>
                          subsetsAsc0H D1 N1 H topsOldAsc H [] 0 (emitV0 D1 N1 [H] H H (filterGt D csPrev)))
                          (Nat.add D 1) (Nat.add pePrev 1)))))
                  (minF Bm1 (Nat.mul 4 E)))
              (findEnd6 num den t 128 E0))
            (maxF D (Nat.add (Nat.div (Nat.mul (Nat.mul 2 t) (Nat.mul den lnum0)) (Nat.sub (Nat.mul den lnum0) (Nat.mul num lden0))) 1)))
          (maxF H (Nat.div (Nat.mul num tden0) (Nat.sub (Nat.mul tnum0 den) (Nat.mul num tden0))))
          (lenL topsAsc)))))
    (sel (Nat.beq pePrev 0) topsOldAsc (snoc topsOldAsc H))

private def runRTL (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → List Cand6 → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → List Cand6 → Nat)
    (fun _ _ _ _ _ _ => 0) (fun _ ih => nodeRTL fr ih) f

private def runOf6 (fr : List State) (st : State) : Nat :=
  runRTL fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 0 []

/- ## Basic helper lemmas -/

private theorem sel_true {α : Sort u} (t e : α) : sel true t e = t := rfl
private theorem sel_false {α : Sort u} (t e : α) : sel false t e = e := rfl
private theorem cdivF_eq (a b : ℕ) : cdivF a b = TernaryPaths.cdiv a b := rfl

private theorem toSup {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X) : TernaryPaths.Support X := by
  obtain ⟨hprime, _, hclosed, hunique, _, _, _⟩ := c
  exact TernaryPaths.Support.mk hprime hclosed hunique

private theorem mul_mod3_ne_zero {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) : (a * b) % 3 ≠ 0 := by
  intro h
  have h3 : (3 : ℕ).Prime := by decide
  rcases h3.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
  · exact ha (Nat.mod_eq_zero_of_dvd h1)
  · exact hb (Nat.mod_eq_zero_of_dvd h2)

private theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h, sel_true]; exact (max_eq_right h).symm
  · rw [ble_false h, sel_false]; exact (max_eq_left (by omega)).symm

private theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h, sel_true]; exact (min_eq_left h).symm
  · rw [ble_false h, sel_false]; exact (min_eq_right (by omega)).symm

private theorem lenL_eq (l : List ℕ) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem memNat_iff (g : List ℕ) (t : ℕ) : memNat g t = true ↔ t ∈ g := by
  induction g with
  | nil => simp [memNat]
  | cons x xs ih =>
    show sel (Nat.beq x t) true (memNat xs t) = true ↔ _
    by_cases h : x = t
    · subst h; simp
    · rw [TernaryCheck.beq_false h, sel_false, ih]; simp [Ne.symm h]

private theorem anyMem_iff (g1 g2 : List ℕ) : anyMem g1 g2 = true ↔ ∃ x ∈ g1, x ∈ g2 := by
  induction g1 with
  | nil => simp [anyMem]
  | cons x xs ih =>
    show sel (memNat g2 x) true (anyMem xs g2) = true ↔ _
    cases hm : memNat g2 x
    · rw [sel_false, ih]
      have hx : x ∉ g2 := fun h => by rw [(memNat_iff g2 x).mpr h] at hm; cases hm
      constructor
      · rintro ⟨y, hy, hy2⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩
      · rintro ⟨y, hy, hy2⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hy2 hx
        · exact ⟨y, hy, hy2⟩
    · rw [sel_true]
      exact ⟨fun _ => ⟨x, List.mem_cons_self, (memNat_iff g2 x).mp hm⟩, fun _ => rfl⟩

private theorem eqList_iff (a : List ℕ) : ∀ b, eqList a b = true ↔ a = b := by
  induction a with
  | nil => intro b; cases b <;> simp [eqList]
  | cons x xs ih =>
    intro b
    cases b with
    | nil => simp [eqList]
    | cons y ys =>
      show sel (Nat.beq x y) (eqList xs ys) false = true ↔ _
      by_cases h : x = y
      · subst h; simp [ih]
      · rw [TernaryCheck.beq_false h, sel_false]; simp [h]

private theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  unfold eqState
  by_cases h1 : a1 = b1
  · subst h1; simp only [Nat.beq_refl]
    by_cases h2 : a2 = b2
    · subst h2; simp only [Nat.beq_refl]
      by_cases h4 : a4 = b4
      · subst h4; simp only [Nat.beq_refl]
        by_cases h5 : a5 = b5
        · subst h5; simp only [Nat.beq_refl]; rw [eqList_iff]; simp
        · rw [TernaryCheck.beq_false h5]; simp [h5]
      · rw [TernaryCheck.beq_false h4]; simp [h4]
    · rw [TernaryCheck.beq_false h2]; simp [h2]
  · rw [TernaryCheck.beq_false h1]; simp [h1]

private theorem memState_iff (fr : List State) (st : State) : memState fr st = true ↔ st ∈ fr := by
  induction fr with
  | nil => simp [memState]
  | cons x xs ih =>
    show sel (eqState x st) true (memState xs st) = true ↔ _
    by_cases h : x = st
    · subst h; rw [(eqState_iff x x).mpr rfl, sel_true]; simp
    · have hf : eqState x st = false := Bool.eq_false_iff.mpr (fun ht => h ((eqState_iff x st).mp ht))
      rw [hf, sel_false, ih]; simp [Ne.symm h]

private theorem snoc_eq (l : List ℕ) (p : ℕ) : snoc l p = l ++ [p] := by
  induction l with
  | nil => rfl
  | cons x xs ih => show x :: snoc xs p = _; rw [ih]; rfl

private theorem removeAsc_eq (l g : List ℕ) : removeAsc l g = l.filter (fun t => !memNat g t) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show sel (memNat g x) (removeAsc xs g) (x :: removeAsc xs g) = _
    cases hm : memNat g x <;> simp [ih, hm]

private theorem mem_removeAsc {l g : List ℕ} {t : ℕ} : t ∈ removeAsc l g ↔ t ∈ l ∧ t ∉ g := by
  rw [removeAsc_eq, List.mem_filter]
  constructor
  · rintro ⟨ht, hnm⟩
    exact ⟨ht, fun hg => by rw [(memNat_iff g t).mpr hg] at hnm; cases hnm⟩
  · rintro ⟨ht, hng⟩
    refine ⟨ht, ?_⟩
    cases hm : memNat g t
    · rfl
    · exact absurd ((memNat_iff g t).mp hm) hng

private theorem pairwise_removeAsc {l g : List ℕ} (hp : l.Pairwise (· < ·)) :
    (removeAsc l g).Pairwise (· < ·) := by
  rw [removeAsc_eq]; exact hp.filter _

private theorem pairwise_snoc {l : List ℕ} {p : ℕ} (hp : l.Pairwise (· < ·)) (hlt : ∀ t ∈ l, t < p) :
    (snoc l p).Pairwise (· < ·) := by
  rw [snoc_eq]
  exact List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx⟩

private theorem nodup_of_pairwise_lt {l : List ℕ} (hp : l.Pairwise (· < ·)) : l.Nodup :=
  hp.imp (fun h => Nat.ne_of_lt h)

private theorem bind0_ne {c : ℕ} {k : ℕ → ℕ} (h : bind0 c k ≠ 0) : c ≠ 0 ∧ k c ≠ 0 := by
  cases c with
  | zero => exact absurd rfl h
  | succ c => exact ⟨by omega, h⟩

/- ## Primality filter `keepLit` -/

private theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < 256 ^ f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he; have h0 : e = 0 := by omega
    subst h0; rfl
  | succ f ih =>
    intro e he
    show sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (powModAuxF b m f (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m) = _
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · rfl
    · rw [TernaryCheck.beq_false (by omega), sel_false]
      have hdiv : e / 256 < 256 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ] using he
      change ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256)) % m = _
      rw [ih (e / 256) hdiv]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem powModF_eq {b e m : ℕ} (he : e < 256 ^ 16) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m 16 e he

private theorem fermatF_eq {b r : ℕ} (hr : r - 1 < 256 ^ 16) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  change sel (Nat.beq r b) true (Nat.beq (powModF b (r - 1) r) 1) = _
  rw [powModF_eq hr]
  cases Nat.beq r b <;> rfl

private theorem notExcl_eq (r : ℕ) : notExcl r = !TernaryCheck.excl.contains r := by
  unfold notExcl
  by_cases h7 : r = 7; · subst h7; rfl
  by_cases h17 : r = 17; · subst h17; rfl
  by_cases h67 : r = 67; · subst h67; rfl
  by_cases h83 : r = 83; · subst h83; rfl
  by_cases h331 : r = 331; · subst h331; rfl
  by_cases h661 : r = 661; · subst h661; rfl
  rw [TernaryCheck.beq_false h7, TernaryCheck.beq_false h17, TernaryCheck.beq_false h67,
    TernaryCheck.beq_false h83, TernaryCheck.beq_false h331, TernaryCheck.beq_false h661]
  simp [TernaryCheck.excl, h7, h17, h67, h83, h331, h661]

private theorem prime_mod_zero {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r % p = 0) : r = p := by
  have hd : p ∣ r := Nat.dvd_of_mod_eq_zero h
  rcases hr.eq_one_or_self_of_dvd p hd with h1 | h2
  · exact absurd h1 hp.ne_one
  · exact h2.symm

private theorem trialSmall_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (he : r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) : trialSmall r = true := by
  have hne : ∀ p, p.Prime → (p = 3 ∨ p = 7 ∨ p = 17) → r % p ≠ 0 := by
    intro p hp hcase h0
    have eq := prime_mod_zero hr hp h0
    rcases hcase with rfl | rfl | rfl
    · omega
    · exact he (by rw [eq]; decide)
    · exact he (by rw [eq]; decide)
  have step : ∀ p, p.Prime → ∀ b : Bool, b = true →
      sel (Nat.beq (Nat.mod r p) 0) (Nat.beq r p) b = true := by
    intro p hp b hb
    by_cases h : r % p = 0
    · have eq := prime_mod_zero hr hp h
      subst eq
      change sel (Nat.beq (r % r) 0) (Nat.beq r r) b = true
      rw [Nat.mod_self, Nat.beq_refl, sel_true, Nat.beq_refl]
    · change sel (Nat.beq (r % p) 0) _ b = true
      rw [TernaryCheck.beq_false h, sel_false]; exact hb
  unfold trialSmall
  rw [show Nat.mod r 3 = r % 3 from rfl, TernaryCheck.beq_false (hne 3 (by decide) (Or.inl rfl)), sel_false]
  apply step 5 (by decide)
  rw [show Nat.mod r 7 = r % 7 from rfl, TernaryCheck.beq_false (hne 7 (by decide) (Or.inr (Or.inl rfl))), sel_false]
  apply step 11 (by decide)
  apply step 13 (by decide)
  rw [show Nat.mod r 17 = r % 17 from rfl, TernaryCheck.beq_false (hne 17 (by decide) (Or.inr (Or.inr rfl))), sel_false]
  apply step 19 (by decide)
  apply step 23 (by decide)
  apply step 29 (by decide)
  exact step 31 (by decide) true rfl

private theorem keepLit_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (he : r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) (hB : r ≤ B0) : keepLit r = true := by
  have hkeep : TernaryCheck.keep r = true := TernaryCheck.keep_of_prime hr h3 he
  have hlt : r - 1 < 256 ^ 16 := lt_of_le_of_lt (Nat.sub_le r 1) (lt_of_le_of_lt hB (by decide))
  have hkf : keepF r = true := by
    unfold keepF
    rw [trialSmall_of_prime hr h3 he, notExcl_eq,
      fermatF_eq hlt, fermatF_eq hlt, fermatF_eq hlt, fermatF_eq hlt]
    unfold TernaryCheck.keep at hkeep
    cases h1 : Nat.blt 3 r <;> cases h2 : Nat.blt 661 r <;>
      cases h3' : TernaryCheck.excl.contains r <;>
      cases h4 : TernaryCheck.fermat 2 r <;> cases h5 : TernaryCheck.fermat 3 r <;>
      cases h6 : TernaryCheck.fermat 5 r <;> cases h7 : TernaryCheck.fermat 7 r <;>
      simp_all
  cases r with
  | zero => omega
  | succ n => show sel (keepF (Nat.succ n)) true false = true; rw [hkf]

/- ## Sharp sp = 6 path mass `pm43Lit` and leaf bound `leaf6F` -/

private theorem pm43Lit_eq (r : ℕ) : pm43Lit r = pm43_2 r := by
  cases r with
  | zero => rfl
  | succ n => exact Nat.add_zero _

private theorem v3_zero_above {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 y : ℕ} (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hy : y ∈ X) (hHy : H0 < y) (hyB : y ≤ B0) : (y + 1).factorization 3 = 0 := by
  obtain ⟨_, _, _, _, _, hcap, _⟩ := c
  have hnot : y ∉ X.filter (· ≤ H0) := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsub : insert y (X.filter (· ≤ H0)) ⊆ X.filter (· ≤ B0) := by
    refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hy, hyB⟩) ?_
    intro t ht; obtain ⟨htX, htH⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htX, by omega⟩
  have hle := (Finset.sum_le_sum_of_subset (f := fun u => (u + 1).factorization 3) hsub).trans hcap
  rw [Finset.sum_insert hnot] at hle
  unfold spent at hsp6
  omega

private theorem scan43Step_ge {j r : ℕ} {f : ℕ → ℕ} {acc : ℕ} {cont : ℕ → ℕ}
    (hcont : ∀ a, a ≤ cont a) : acc ≤ scan43Step j r f acc cont := by
  unfold scan43Step
  by_cases h1 : cdivF P0 (r * j) ≤ acc
  · rw [show Nat.mul r j = r * j from rfl, ble_iff.mpr h1, sel_true]
  · rw [show Nat.mul r j = r * j from rfl, ble_false h1, sel_false]
    dsimp only
    cases Nat.ble (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1) B0
    · rw [sel_false]; exact hcont acc
    · rw [sel_true]
      cases keepLit (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1)
      · rw [sel_false]; exact hcont acc
      · rw [sel_true, maxF_eq]; exact le_trans (le_max_left _ _) (hcont _)

private theorem scan43Step_spec {X : Finset ℕ} (c : TernaryPaths.Support X)
    {j r y m : ℕ} {f : ℕ → ℕ} {acc : ℕ} {cont : ℕ → ℕ}
    (hy : y ∈ X) (hyB : y ≤ B0) (hym : y + 1 = 2 * r * m) (hkeep : keepLit y = true)
    (hr : 1 ≤ r) (hj : 1 ≤ j) (hf : (P0 : ℚ) * mass X y ≤ f y)
    (hcont : ∀ a : ℕ, (j < m ∨ (P0 : ℚ) * mass X y ≤ a) → (P0 : ℚ) * mass X y ≤ cont a)
    (hpre : j ≤ m ∨ (P0 : ℚ) * mass X y ≤ acc) :
    (P0 : ℚ) * mass X y ≤ scan43Step j r f acc cont := by
  have c' := c; obtain ⟨hprime, _, _⟩ := c'
  have hG : j ≤ m → (P0 : ℚ) * mass X y ≤ cdivF P0 (r * j) := by
    intro hjm
    have h2 := mass_le_two c y (by have := (hprime y hy).2; omega)
    have hy1 : (y : ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
    have hrj : (0 : ℚ) < r * j := by exact_mod_cast (show 0 < r * j by positivity)
    have hle : (r : ℚ) * j ≤ r * m := by exact_mod_cast Nat.mul_le_mul_left r hjm
    calc (P0 : ℚ) * mass X y ≤ P0 * (2 / ((y : ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P0 / (r * m) := by rw [hy1]; field_simp
      _ ≤ P0 / (r * j) := div_le_div_of_nonneg_left (by positivity) hrj hle
      _ = ((P0 : ℕ) : ℚ) / ((r * j : ℕ) : ℚ) := by push_cast; ring
      _ ≤ cdivF P0 (r * j) := le_cdiv (by exact_mod_cast hrj)
  unfold scan43Step
  by_cases h1 : cdivF P0 (r * j) ≤ acc
  · rw [show Nat.mul r j = r * j from rfl, ble_iff.mpr h1, sel_true]
    rcases hpre with hjm | hacc
    · exact (hG hjm).trans (by exact_mod_cast h1)
    · exact hacc
  · rw [show Nat.mul r j = r * j from rfl, ble_false h1, sel_false]
    dsimp only
    rcases hpre with hjm | hacc
    · rcases eq_or_lt_of_le hjm with rfl | hlt
      · have hyq : Nat.sub (Nat.mul (Nat.mul 2 j) r) 1 = y := by
          have : 2 * j * r = 2 * r * j := by ring
          change 2 * j * r - 1 = y; omega
        rw [hyq, ble_iff.mpr hyB, sel_true, hkeep, sel_true, maxF_eq]
        exact hcont _ (Or.inr (hf.trans (by exact_mod_cast le_max_right _ _)))
      · cases Nat.ble (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1) B0
        · rw [sel_false]; exact hcont _ (Or.inl hlt)
        · rw [sel_true]
          cases keepLit (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1)
          · rw [sel_false]; exact hcont _ (Or.inl hlt)
          · rw [sel_true]; exact hcont _ (Or.inl hlt)
    · cases Nat.ble (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1) B0
      · rw [sel_false]; exact hcont _ (Or.inr hacc)
      · rw [sel_true]
        cases keepLit (Nat.sub (Nat.mul (Nat.mul 2 j) r) 1)
        · rw [sel_false]; exact hcont _ (Or.inr hacc)
        · rw [sel_true, maxF_eq]; exact hcont _ (Or.inr (hacc.trans (by exact_mod_cast le_max_left _ _)))

private theorem scan43_ge_tail (r : ℕ) (f : ℕ → ℕ) : tailB0 ≤ scan43 r f := by
  unfold scan43
  refine scan43Step_ge (fun _ => scan43Step_ge (fun _ => scan43Step_ge (fun _ =>
    scan43Step_ge (fun _ => scan43Step_ge (fun _ => scan43Step_ge (fun _ => by
      rw [maxF_eq]; exact le_max_left _ _))))))

private theorem scan43_spec {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 r y : ℕ} (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t)
    {f : ℕ → ℕ} (hy : y ∈ X) (hb : bigChild y = r) (hlt : r < y) (hHr : H0 < r)
    (hf : (P0 : ℚ) * mass X y ≤ f y) :
    (P0 : ℚ) * mass X y ≤ scan43 r f := by
  have c' := c; obtain ⟨hprime, hexcl, hclosed, hunique, _, _, _⟩ := c'
  let sup : TernaryPaths.Support X := toSup c
  by_cases hyB : y ≤ B0
  · have hv3 := v3_zero_above c hH0B hsp6 hy (by omega) hyB
    have hr : 1 ≤ r := by omega
    have hkeep : keepLit y = true :=
      keepLit_of_prime (hprime y hy).1 (hprime y hy).2 (hexcl y hy) hyB
    have hsh := shift_eq sup hy
    rw [hv3, pow_zero, mul_one] at hsh
    have h0 : bigChild y ≠ 0 := by omega
    have hrmem : r ∈ odd3 (y + 1) := hb ▸ TernaryPaths.bigChild_mem h0
    have ha : 1 ≤ (y + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega)
        (even_iff_two_dvd.mp (((hprime y hy).1.odd_of_ne_two (by omega)).add_one))
    set R := (odd3 (y + 1)).erase r
    set m := 2 ^ ((y + 1).factorization 2 - 1) * ∏ t ∈ R, t
    have hym : y + 1 = 2 * r * m := by
      have hprod : ∏ t ∈ odd3 (y + 1), t = r * ∏ t ∈ R, t :=
        (Finset.mul_prod_erase (odd3 (y + 1)) id hrmem).symm
      have h2a : 2 ^ (y + 1).factorization 2 = 2 * 2 ^ ((y + 1).factorization 2 - 1) := by
        conv_lhs => rw [show (y + 1).factorization 2 = (y + 1).factorization 2 - 1 + 1 by omega, pow_succ']
      rw [hsh, hprod, h2a]; ring
    have hm_pos : 1 ≤ m := by
      apply Nat.mul_pos (by positivity)
      exact Finset.prod_pos (fun t ht => (mem_odd3.mp (Finset.mem_of_mem_erase ht)).1.pos)
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 ∨ m = 32 ∨ 43 ≤ m := by
      by_cases hR : R = ∅
      · have hm2 : m = 2 ^ ((y + 1).factorization 2 - 1) := by simp [m, hR]
        set k := (y + 1).factorization 2 - 1
        by_cases hk : k ≤ 5
        · interval_cases k <;> simp [hm2]
        · right; right; right; right; right; right
          have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · obtain ⟨t, htR⟩ := Finset.nonempty_iff_ne_empty.mpr hR
        have ht_odd : t ∈ odd3 (y + 1) := Finset.mem_of_mem_erase htR
        obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht_odd
        have htX := (hclosed y hy t htp ht2 ht3 htd).1
        have ht43 : 43 ≤ t := by
          by_contra hlt43
          have htK : t ∈ X.filter (· ≤ H0) := Finset.mem_filter.mpr ⟨htX, by omega⟩
          have htntop : t ∉ tops (X.filter (· ≤ H0)) := fun htop => hlt43 (hmin43 t htop)
          rw [TernarySupport.tops, Finset.mem_filter] at htntop
          push Not at htntop
          obtain ⟨u, huK, hdu⟩ := htntop htK
          obtain ⟨huX, huH⟩ := Finset.mem_filter.mp huK
          have heq := hunique t htX y hy u huX htd hdu
          omega
        right; right; right; right; right; right
        have h1 : 1 ≤ 2 ^ ((y + 1).factorization 2 - 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : t ≤ ∏ u ∈ R, u := by
          have := Finset.single_le_prod' (f := id) (fun u hu =>
            (mem_odd3.mp (Finset.mem_of_mem_erase hu)).1.one_lt.le) htR
          simpa using this
        have : 1 * t ≤ m := Nat.mul_le_mul h1 h2
        omega
    have h43 : 43 ≤ m → (P0 : ℚ) * mass X y ≤ cdivF P0 (43 * r) := by
      intro hm43
      have h2 := mass_le_two sup y (by have := (hprime y hy).2; omega)
      have hy1 : (y : ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
      have h43r : (0 : ℚ) < 43 * r := by exact_mod_cast (show 0 < 43 * r by positivity)
      have hle : (43 : ℚ) * r ≤ r * m := by exact_mod_cast (show 43 * r ≤ r * m by nlinarith)
      calc (P0 : ℚ) * mass X y ≤ P0 * (2 / ((y : ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = P0 / (r * m) := by rw [hy1]; field_simp
        _ ≤ P0 / (43 * r) := div_le_div_of_nonneg_left (by positivity) h43r hle
        _ = ((P0 : ℕ) : ℚ) / ((43 * r : ℕ) : ℚ) := by push_cast; ring
        _ ≤ cdivF P0 (43 * r) := le_cdiv (by exact_mod_cast h43r)
    unfold scan43
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a1 ha1 => ?_) (Or.inl hm_pos)
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a2 ha2 => ?_)
      (by rcases ha1 with h | h; exact Or.inl (by omega); exact Or.inr h)
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a4 ha4 => ?_)
      (by rcases ha2 with h | h; exact Or.inl (by rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;> omega); exact Or.inr h)
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a8 ha8 => ?_)
      (by rcases ha4 with h | h; exact Or.inl (by rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;> omega); exact Or.inr h)
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a16 ha16 => ?_)
      (by rcases ha8 with h | h; exact Or.inl (by rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;> omega); exact Or.inr h)
    refine scan43Step_spec sup hy hyB hym hkeep hr (by norm_num) hf (fun a32 ha32 => ?_)
      (by rcases ha16 with h | h; exact Or.inl (by rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;> omega); exact Or.inr h)
    rw [maxF_eq]
    rcases ha32 with h | h
    · have hm43 : 43 ≤ m := by rcases hm_cases with hm|hm|hm|hm|hm|hm|hm <;> omega
      exact (h43 hm43).trans (by exact_mod_cast le_max_right a32 _)
    · exact h.trans (by exact_mod_cast le_max_left a32 _)
  · have htail : (P0 : ℚ) * mass X y ≤ tailB0 := by
      have h2 := mass_le_two sup y (by have := (hprime y hy).2; omega)
      have hyB' : (B0 : ℚ) + 1 ≤ (y : ℚ) + 1 := by exact_mod_cast (show B0 + 1 ≤ y + 1 by omega)
      calc (P0 : ℚ) * mass X y ≤ P0 * (2 / ((y : ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ P0 * (2 / ((B0 : ℚ) + 1)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hyB') (by positivity)
        _ = ((twoP0 : ℕ) : ℚ) / ((B0 + 1 : ℕ) : ℚ) := by push_cast; ring
        _ ≤ cdivF twoP0 (B0 + 1) := le_cdiv (by positivity)
        _ = tailB0 := by decide
    exact htail.trans (by exact_mod_cast scan43_ge_tail r f)

private theorem pm43_0_le {X : Finset ℕ} (c : TernaryPaths.Support X) {r : ℕ} (hr : 1 ≤ r) :
    (P0 : ℚ) * mass X r ≤ pm43_0 r := by
  unfold pm43_0
  calc (P0 : ℚ) * mass X r ≤ P0 * (2 / ((r : ℚ) + 1)) := mul_le_mul_of_nonneg_left (mass_le_two c r hr) (by positivity)
    _ = ((twoP0 : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) := by push_cast; ring
    _ ≤ cdivF twoP0 (r + 1) := le_cdiv (by omega)

private theorem pm43_step_le {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 r : ℕ} (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t)
    {f : ℕ → ℕ} (hf : ∀ y ∈ X, H0 < y → (P0 : ℚ) * mass X y ≤ f y) (hHr : H0 < r) :
    (P0 : ℚ) * mass X r ≤ cdivF (P0 + r * scan43 r f) (r + 1) := by
  set S := scan43 r f
  have hP0 : (0 : ℚ) < P0 := by norm_num
  have hM := mass_le_of_parents (X := X) (r := r) (M := (S : ℚ) / P0) (by positivity)
    (fun y hy hb hlt => by
      rw [le_div_iff₀ hP0]
      linarith [scan43_spec c hH0 hH0B hsp6 hmin43 hy hb hlt hHr (hf y hy (by omega))])
  calc (P0 : ℚ) * mass X r ≤ P0 * ((1 + r * ((S : ℚ) / P0)) / ((r : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ((P0 + r * S : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) := by push_cast; field_simp
    _ ≤ cdivF (P0 + r * S) (r + 1) := le_cdiv (by omega)

private theorem pm43_le {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 r : ℕ} (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t) (hHr : H0 < r) :
    (P0 : ℚ) * mass X r ≤ pm43Lit r := by
  let sup : TernaryPaths.Support X := toSup c
  rw [pm43Lit_eq]
  apply pm43_step_le c hH0 hH0B hsp6 hmin43 _ hHr
  intro y hy hHy
  exact pm43_step_le c hH0 hH0B hsp6 hmin43 (fun z _ hHz => pm43_0_le sup (by omega)) hHy

private def mersList : List ℕ :=
  [31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]

set_option maxHeartbeats 0 in
private theorem mers_complete : ∀ a ∈ Finset.range 89,
    3 < 2 ^ a - 1 → keepLit (2 ^ a - 1) = true → 2 ^ a - 1 ∈ mersList := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem leaf6Ents_ok :
    leaf6Ents =
      [(31, beyond6 + pm43Lit 31 + pm43Lit 127 + pm43Lit 8191 + pm43Lit 131071 + pm43Lit 524287 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (127, beyond6 + pm43Lit 127 + pm43Lit 8191 + pm43Lit 131071 + pm43Lit 524287 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (8191, beyond6 + pm43Lit 8191 + pm43Lit 131071 + pm43Lit 524287 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (131071, beyond6 + pm43Lit 131071 + pm43Lit 524287 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (524287, beyond6 + pm43Lit 524287 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (2147483647, beyond6 + pm43Lit 2147483647 + pm43Lit 2305843009213693951),
       (2305843009213693951, beyond6 + pm43Lit 2305843009213693951)] := by
  decide +kernel

private theorem leaf6F_eq_sum (n : ℕ) :
    beyond6 + ∑ q ∈ (mersList.toFinset.filter (fun r => n < r)), pm43Lit q = leaf6F n := by
  unfold leaf6F
  rw [leaf6Ents_ok]
  have step : ∀ (r v : ℕ) (rest : List (ℕ × ℕ)),
      leafAtF ((r, v) :: rest) beyond6 n = if r ≤ n then leafAtF rest beyond6 n else v := by
    intro r v rest
    show sel (Nat.ble r n) (leafAtF rest beyond6 n) v = _
    by_cases h : r ≤ n
    · rw [ble_iff.mpr h, sel_true, if_pos h]
    · rw [ble_false h, sel_false, if_neg h]
  repeat rw [step]
  have hmem : ∀ x, x ∈ mersList.toFinset ↔
      x = 31 ∨ x = 127 ∨ x = 8191 ∨ x = 131071 ∨ x = 524287 ∨ x = 2147483647 ∨ x = 2305843009213693951 := by
    intro x; simp [mersList]
  by_cases h1 : 31 ≤ n
  · rw [if_pos h1]
    by_cases h2 : 127 ≤ n
    · rw [if_pos h2]
      by_cases h3 : 8191 ≤ n
      · rw [if_pos h3]
        by_cases h4 : 131071 ≤ n
        · rw [if_pos h4]
          by_cases h5 : 524287 ≤ n
          · rw [if_pos h5]
            by_cases h6 : 2147483647 ≤ n
            · rw [if_pos h6]
              by_cases h7 : 2305843009213693951 ≤ n
              · rw [if_pos h7]
                have hf : mersList.toFinset.filter (fun r => n < r) = ∅ := by ext x; simp [hmem]; omega
                rw [hf]; simp [leafAtF]
              · rw [if_neg h7]
                have hf : mersList.toFinset.filter (fun r => n < r) = {2305843009213693951} := by ext x; simp [hmem]; omega
                rw [hf]; simp
            · rw [if_neg h6]
              have hf : mersList.toFinset.filter (fun r => n < r) = {2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
              rw [hf, Finset.sum_pair (by decide)]; ring
          · rw [if_neg h5]
            have hf : mersList.toFinset.filter (fun r => n < r) = {524287, 2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
            rw [hf]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
        · rw [if_neg h4]
          have hf : mersList.toFinset.filter (fun r => n < r) = {131071, 524287, 2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
          rw [hf]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
      · rw [if_neg h3]
        have hf : mersList.toFinset.filter (fun r => n < r) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
        rw [hf]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
    · rw [if_neg h2]
      have hf : mersList.toFinset.filter (fun r => n < r) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
      rw [hf]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
  · rw [if_neg h1]
    have hf : mersList.toFinset.filter (fun r => n < r) = {31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by ext x; simp [hmem]; omega
    rw [hf]; simp [Finset.sum_insert, Finset.sum_singleton]; ring

private theorem leaf6F_le {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 n : ℕ} (hH0 : 43 ≤ H0) (hH0n : H0 ≤ n) (hnB : n ≤ B0)
    (hsp6 : 6 ≤ spent (X.filter (· ≤ H0))) (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t) :
    (P0 : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ leaf6F n := by
  classical
  have c' := c; obtain ⟨hprime, hexcl, hclosed, hunique, hbud, _, _⟩ := c'
  let sup : TernaryPaths.Support X := toSup c
  set Lf := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  set S := Lf.filter (· ≤ B0)
  set G := Lf.filter (fun q => ¬ q ≤ B0)
  have hLf {q} (hq : q ∈ Lf) : q ∈ bottoms X n ∧ bigChild q = 0 := by
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hq; exact ⟨hb, by simpa using h0⟩
  have hSsub : S ⊆ mersList.toFinset.filter (fun r => n < r) := by
    intro q hq
    obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb, h0⟩ := hLf hl
    obtain ⟨hqX, hnq, -⟩ := mem_bottoms hb
    have hv3 := v3_zero_above c (hH0n.trans hnB) hsp6 hqX (by omega) hqB
    have hsh := bottom_leaf sup hb h0
    rw [hv3, pow_zero, mul_one] at hsh
    set a := (q + 1).factorization 2
    have hqa : q = 2 ^ a - 1 := by omega
    have ha89 : a < 89 := by
      by_contra hge
      have : 2 ^ 89 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hB : B0 + 1 < 2 ^ 89 := by decide
      omega
    have hk : keepLit (2 ^ a - 1) = true := hqa ▸ keepLit_of_prime (hprime q hqX).1 (hprime q hqX).2 (hexcl q hqX) hqB
    have hmem := mers_complete a (Finset.mem_range.mpr ha89) (hqa ▸ (hprime q hqX).2) hk
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hqa ▸ hmem), hnq⟩
  have hSq : (P0 : ℚ) * ∑ q ∈ S, mass X q ≤
      ((∑ q ∈ mersList.toFinset.filter (fun r => n < r), pm43Lit q : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P0 : ℚ) * mass X q ≤ ∑ q ∈ S, (pm43Lit q : ℚ) := by
          apply Finset.sum_le_sum; intro q hq
          obtain ⟨hl, -⟩ := Finset.mem_filter.mp hq
          have hnq := (mem_bottoms (hLf hl).1).2.1
          exact pm43_le c hH0 (hH0n.trans hnB) hsp6 hmin43 (by omega)
      _ = ((∑ q ∈ S, pm43Lit q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast Finset.sum_le_sum_of_subset hSsub
  have hGsum : ∑ q ∈ G, (q + 1).factorization 3 ≤ 1 := by
    have hdisj : Disjoint (X.filter (· ≤ H0)) G := Finset.disjoint_left.mpr (fun q hq1 hq2 => by
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (mem_bottoms (hLf (Finset.mem_filter.mp hq2).1).1).2.1
      omega)
    have hsub : X.filter (· ≤ H0) ∪ G ⊆ X := by
      intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hLf (Finset.mem_filter.mp h).1).1).1
    have h1 : spent (X.filter (· ≤ H0) ∪ G) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 : spent (X.filter (· ≤ H0) ∪ G) = spent (X.filter (· ≤ H0)) + ∑ q ∈ G, (q + 1).factorization 3 := by
      unfold spent; rw [Finset.sum_union hdisj]
    omega
  have hGm := leaf_mass_le sup (N := B0) (F := G)
    (fun q hq => (mem_bottoms (hLf (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => (hLf (Finset.mem_filter.mp hq).1).2)
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega) hGsum
  have hGq : (P0 : ℚ) * ∑ q ∈ G, mass X q ≤ beyond6 := by
    calc (P0 : ℚ) * ∑ q ∈ G, mass X q ≤ P0 * (4 * ((1 : ℚ) + 1) / ((B0 : ℚ) + 2)) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = ((8 * P0 : ℕ) : ℚ) / ((B0 + 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ cdivF (8 * P0) (B0 + 2) := le_cdiv (by positivity)
      _ = beyond6 := by decide
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B0), mul_add, ← leaf6F_eq_sum n]
  push_cast at hSq hGq ⊢
  linarith

/- ## Candidate generator completeness and validity -/

private theorem jumpStep_spec {P : ℕ → Prop} {k lim w : ℕ} {cont : ℕ → ℕ}
    (hk : ∃ c, k = 2 ^ c) (hub : lim < w * (k * k))
    (hcont : ∀ w', (∃ a, w' = w * 2 ^ a) → (w ≤ lim → w' ≤ lim) → lim < w' * k → P (cont w')) :
    P (jumpStep k lim w cont) := by
  unfold jumpStep
  dsimp only
  by_cases h : w * k ≤ lim
  · rw [show Nat.mul w k = w * k from rfl, ble_iff.mpr h, sel_true]
    obtain ⟨c, rfl⟩ := hk
    exact hcont (w * 2 ^ c) ⟨c, rfl⟩ (fun _ => h) (by rwa [mul_assoc])
  · rw [show Nat.mul w k = w * k from rfl, ble_false h, sel_false]
    exact hcont w ⟨0, by simp⟩ (fun hw => hw) (by omega)

private theorem jumpFast_spec {D1 w : ℕ} (hD1 : D1 ≤ B0 + 1) (hw : 1 ≤ w) :
    (∃ a, jumpFast D1 w = w * 2 ^ a) ∧ (w ≤ D1 → jumpFast D1 w ≤ D1) ∧ D1 < 2 * jumpFast D1 w := by
  have step : ∀ {k k2 w0 : ℕ} {cont : ℕ → ℕ}, (∃ c, k = 2 ^ c) → k2 = k * k →
      (∃ a, w0 = w * 2 ^ a) → (w ≤ D1 → w0 ≤ D1) → D1 < w0 * k2 →
      (∀ w1, (∃ a, w1 = w * 2 ^ a) → (w ≤ D1 → w1 ≤ D1) → D1 < w1 * k →
        (∃ a, cont w1 = w * 2 ^ a) ∧ (w ≤ D1 → cont w1 ≤ D1) ∧ D1 < 2 * cont w1) →
      (∃ a, jumpStep k D1 w0 cont = w * 2 ^ a) ∧ (w ≤ D1 → jumpStep k D1 w0 cont ≤ D1) ∧ D1 < 2 * jumpStep k D1 w0 cont := by
    intro k k2 w0 cont hk hk2 ⟨a0, ha0⟩ hle hub hcont
    apply jumpStep_spec (P := fun x => (∃ a, x = w * 2 ^ a) ∧ (w ≤ D1 → x ≤ D1) ∧ D1 < 2 * x) hk (hk2 ▸ hub)
    intro w1 ⟨a1, ha1⟩ hle1 hub1
    exact hcont w1 ⟨a0 + a1, by rw [ha1, ha0, pow_add, mul_assoc]⟩ (fun h => hle1 (hle h)) hub1
  unfold jumpFast
  by_cases h16 : w * 16 ≤ D1
  · rw [show Nat.mul w 16 = w * 16 from rfl, ble_iff.mpr h16, sel_true]
    have hub0 : D1 < w * (18446744073709551616 * 18446744073709551616) := by
      have : B0 + 1 < 18446744073709551616 * 18446744073709551616 := by decide
      nlinarith
    exact step ⟨64, by norm_num⟩ rfl ⟨0, by simp⟩ id hub0 (fun _ ha hle hub =>
      step ⟨32, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub =>
      step ⟨16, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub =>
      step ⟨8, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub =>
      step ⟨4, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub =>
      step ⟨2, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub =>
      step ⟨1, by norm_num⟩ (by norm_num) ha hle hub (fun _ ha hle hub => ⟨ha, hle, by omega⟩)))))))
  · rw [show Nat.mul w 16 = w * 16 from rfl, ble_false h16, sel_false]
    have hub0 : D1 < w * (8 * 8) := by omega
    exact step (k := 8) (k2 := 64) ⟨3, by norm_num⟩ rfl ⟨0, by simp⟩ id hub0 (fun _ ha hle hub =>
      step (k := 4) (k2 := 16) ⟨2, by norm_num⟩ (by norm_num) ha hle (by omega) (fun _ ha hle hub =>
      step (k := 2) (k2 := 4) ⟨1, by norm_num⟩ (by norm_num) ha hle (by omega) (fun _ ha hle hub => ⟨ha, hle, by omega⟩)))

private theorem emitW4_subset {N1 : ℕ} {g : List ℕ} {mg : ℕ} :
    ∀ f w acc x, x ∈ acc → x ∈ emitW4 N1 g mg f w acc := by
  intro f
  induction f with
  | zero => intro _ _ _ h; exact h
  | succ f ih =>
    intro w acc x hx
    show x ∈ sel (Nat.blt N1 w) acc _
    cases Nat.blt N1 w
    · rw [sel_false]; dsimp only
      apply ih
      cases keepLit (Nat.sub w 1)
      · exact hx
      · exact List.mem_cons_of_mem _ hx
    · rw [sel_true]; exact hx

private theorem emitW4_valid {N1 : ℕ} {g : List ℕ} {mg : ℕ} {P : Cand6 → Prop}
    (hg : ∀ r, P (r, g, mg)) :
    ∀ f w acc, (∀ c ∈ acc, P c) → ∀ c ∈ emitW4 N1 g mg f w acc, P c := by
  intro f
  induction f with
  | zero => intro _ _ h; exact h
  | succ f ih =>
    intro w acc hacc c hc
    change c ∈ sel (Nat.blt N1 w) acc _ at hc
    cases hblt : Nat.blt N1 w
    · rw [hblt, sel_false] at hc; dsimp only at hc
      refine ih _ _ ?_ c hc
      intro x hx
      cases hk : keepLit (Nat.sub w 1)
      · rw [hk, sel_false] at hx; exact hacc x hx
      · rw [hk, sel_true] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hg _
        · exact hacc x hx
    · rw [hblt, sel_true] at hc; exact hacc c hc

private theorem emitW4_gt {D N1 : ℕ} {g : List ℕ} {mg : ℕ} :
    ∀ f w acc, D + 1 < w → (∀ c ∈ acc, D < c.1) → ∀ c ∈ emitW4 N1 g mg f w acc, D < c.1 := by
  intro f
  induction f with
  | zero => intro _ _ _ h; exact h
  | succ f ih =>
    intro w acc hw hacc c hc
    change c ∈ sel (Nat.blt N1 w) acc _ at hc
    cases hblt : Nat.blt N1 w
    · rw [hblt, sel_false] at hc; dsimp only at hc
      refine ih (Nat.mul 4 w) _ (by change D + 1 < 4 * w; omega) ?_ c hc
      intro x hx
      cases hk : keepLit (Nat.sub w 1)
      · rw [hk, sel_false] at hx; exact hacc x hx
      · rw [hk, sel_true] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · show D < w - 1; omega
        · exact hacc x hx
    · rw [hblt, sel_true] at hc; exact hacc c hc

private theorem emitW4_mem {N1 : ℕ} {g : List ℕ} {mg : ℕ} :
    ∀ f w acc d r, d < f → r + 1 = w * 4 ^ d → r + 1 ≤ N1 → keepLit r = true →
      (r, g, mg) ∈ emitW4 N1 g mg f w acc := by
  intro f
  induction f with
  | zero => intro _ _ _ _ hd; omega
  | succ f ih =>
    intro w acc d r hd hr hN hk
    have hwN : w ≤ N1 := by
      have h4 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by norm_num)
      have : w * 1 ≤ w * 4 ^ d := Nat.mul_le_mul_left w h4
      omega
    show (r, g, mg) ∈ sel (Nat.blt N1 w) acc _
    rw [blt_false (by omega), sel_false]
    dsimp only
    rcases d with _ | d
    · have hwr : Nat.sub w 1 = r := by
        change w - 1 = r; simp at hr; omega
      rw [hwr, hk, sel_true]
      exact emitW4_subset f _ _ _ List.mem_cons_self
    · exact ih (Nat.mul 4 w) _ d r (by omega)
        (by rw [hr, pow_succ']; change w * (4 * 4 ^ d) = (4 * w) * 4 ^ d; ring) hN hk

private theorem emitV0_subset {D1 N1 : ℕ} {g : List ℕ} {mg m : ℕ} {acc : List Cand6} {x : Cand6}
    (hx : x ∈ acc) : x ∈ emitV0 D1 N1 g mg m acc := by
  unfold emitV0; dsimp only
  cases Nat.blt N1 (Nat.mul 2 m)
  · rw [sel_false]; exact emitW4_subset _ _ _ _ hx
  · rw [sel_true]; exact hx

private theorem emitV0_valid {D0 D N1 : ℕ} {g : List ℕ} {mg m : ℕ} {acc : List Cand6}
    {tops : List ℕ} (hD0 : D0 ≤ D) (hD : D ≤ B0) (hm : 1 ≤ m) (hg : mg ≠ 0 → mg ∈ g ∧ mg ∈ tops)
    (hacc : ∀ c ∈ acc, D0 < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops)) :
    ∀ c ∈ emitV0 (D + 1) N1 g mg m acc, D0 < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops) := by
  unfold emitV0; dsimp only
  intro c hc
  cases hblt : Nat.blt N1 (Nat.mul 2 m)
  · rw [hblt, sel_false] at hc
    set w2 : ℕ := Nat.mul 2 m
    have hw2_pos : 1 ≤ w2 := by change 1 ≤ 2 * m; omega
    set w0 : ℕ := sel (Nat.blt (D + 1) w2) w2 (jumpFast (D + 1) w2)
    set w1 : ℕ := sel (Nat.ble w0 (D + 1)) (Nat.mul 2 w0) w0
    have hw1_gt : D + 1 < w1 := by
      by_cases hlt : D + 1 < w2
      · have hw0eq : w0 = w2 := by simp only [w0, blt_iff.mpr hlt]
        have hw1eq : w1 = w2 := by simp only [w1, hw0eq, ble_false (by omega : ¬ w2 ≤ D + 1)]
        omega
      · have hw0eq : w0 = jumpFast (D + 1) w2 := by simp only [w0, blt_false hlt]
        obtain ⟨_, hle, hgt⟩ := jumpFast_spec (by omega : D + 1 ≤ B0 + 1) hw2_pos
        have hw0le : w0 ≤ D + 1 := hw0eq ▸ hle (by omega)
        have hw1eq : w1 = 2 * w0 := by simp only [w1, ble_iff.mpr hw0le]; rfl
        rw [hw1eq, hw0eq]; exact hgt
    have hws_gt : D0 + 1 < sel (Nat.beq (Nat.mod w1 3) 1) (Nat.mul 2 w1) w1 := by
      cases Nat.beq (Nat.mod w1 3) 1
      · rw [sel_false]; omega
      · rw [sel_true]; change D0 + 1 < 2 * w1; omega
    exact ⟨emitW4_gt 48 _ _ hws_gt (fun x hx => (hacc x hx).1) c hc,
      emitW4_valid (P := fun x => x.2.2 ≠ 0 → x.2.2 ∈ x.2.1 ∧ x.2.2 ∈ tops) (fun _ => hg) 48 _ _
        (fun x hx => (hacc x hx).2) c hc⟩
  · rw [hblt, sel_true] at hc; exact hacc c hc

private theorem pow2_mod3_eq {k : ℕ} (h : 2 ^ k % 3 = 1) : ∃ d, k = 2 * d := by
  refine ⟨k / 2, ?_⟩
  have hmod : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exact h0
    · have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
      norm_num at h
  omega

private theorem emitV0_mem {D1 N1 : ℕ} {g : List ℕ} {mg m r a : ℕ} {acc : List Cand6}
    (hD1 : D1 ≤ B0 + 1) (hN1 : N1 ≤ B0 + 1) (hm3 : m % 3 ≠ 0) (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * m)
    (hD : D1 < r + 1) (hN : r + 1 ≤ N1) (hr3 : r % 3 ≠ 0) (hk : keepLit r = true) :
    (r, g, mg) ∈ emitV0 D1 N1 g mg m acc := by
  have hmpos : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm3)
  have hw2_le : 2 * m ≤ r + 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have := Nat.mul_le_mul_right m this
    omega
  unfold emitV0; dsimp only
  rw [show Nat.mul 2 m = 2 * m from rfl, blt_false (by omega), sel_false]
  set w2 := 2 * m
  set w0 := sel (Nat.blt D1 w2) w2 (jumpFast D1 w2)
  set w1 := sel (Nat.ble w0 D1) (Nat.mul 2 w0) w0
  have hw1 : ∃ b, 1 ≤ b ∧ b ≤ a ∧ w1 = 2 ^ b * m := by
    by_cases hlt : D1 < w2
    · have hw0 : w0 = w2 := by simp only [w0, blt_iff.mpr hlt]
      have hw1eq : w1 = w2 := by simp only [w1, hw0, ble_false (by omega : ¬ w2 ≤ D1)]
      exact ⟨1, le_rfl, ha, by simp [hw1eq, w2]⟩
    · have hw0 : w0 = jumpFast D1 w2 := by simp only [w0, blt_false hlt]
      obtain ⟨⟨c, hc⟩, hle, _⟩ := jumpFast_spec hD1 (by omega : 1 ≤ w2)
      have hw0_le : w0 ≤ D1 := hw0 ▸ hle (by omega)
      have hw1eq : w1 = 2 * w0 := by simp only [w1, ble_iff.mpr hw0_le]; rfl
      have hca : c + 1 < a := by
        by_contra hge
        have : 2 ^ a ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ a * m ≤ w2 * 2 ^ c := by
          have := Nat.mul_le_mul_right m this
          simp only [w2, pow_succ'] at this ⊢; linarith
        omega
      refine ⟨c + 2, by omega, by omega, ?_⟩
      rw [hw1eq, hw0, hc]; simp only [w2, pow_succ']; ring
  obtain ⟨b, hb1, hba, hw1eq⟩ := hw1
  have h2pow_ne0 : ∀ k, 2 ^ k % 3 ≠ 0 := fun k h0 => by
    have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr1_mod3 : (r + 1) % 3 = 2 := by
    have hnot0 : (r + 1) % 3 ≠ 0 := by rw [hr]; exact mul_mod3_ne_zero (h2pow_ne0 a) hm3
    have hnot1 : (r + 1) % 3 ≠ 1 := by omega
    have := Nat.mod_lt (r + 1) (by norm_num : 0 < 3)
    omega
  have hw1_mod3 : w1 % 3 = 1 ∨ w1 % 3 = 2 := by
    have hnot0 : w1 % 3 ≠ 0 := by rw [hw1eq]; exact mul_mod3_ne_zero (h2pow_ne0 b) hm3
    have := Nat.mod_lt w1 (by norm_num : 0 < 3); omega
  set ws := sel (Nat.beq (Nat.mod w1 3) 1) (Nat.mul 2 w1) w1
  have hws : ∃ e, 1 ≤ e ∧ e ≤ a ∧ ws = 2 ^ e * m ∧ ws % 3 = 2 := by
    rcases hw1_mod3 with h1 | h2
    · have hne : w1 ≠ r + 1 := by omega
      have hlt : b < a := lt_of_le_of_ne hba (fun he => hne (by rw [hw1eq, hr, he]))
      have hwseq : ws = 2 * w1 := by
        show sel (Nat.beq (w1 % 3) 1) (Nat.mul 2 w1) w1 = 2 * w1
        rw [h1, Nat.beq_refl, sel_true]; rfl
      refine ⟨b + 1, by omega, by omega, by rw [hwseq, hw1eq, pow_succ']; ring, by omega⟩
    · have hwseq : ws = w1 := by
        show sel (Nat.beq (w1 % 3) 1) _ w1 = w1
        rw [h2]; rfl
      exact ⟨b, hb1, hba, hwseq ▸ hw1eq, hwseq ▸ h2⟩
  obtain ⟨e, he1, hea, hwseq, hws2⟩ := hws
  have hdiff_mod : 2 ^ (a - e) % 3 = 1 := by
    have hmul : (r + 1) % 3 = (2 ^ (a - e) * ws) % 3 := by
      congr 1; rw [hr, hwseq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hea]
    rw [hr1_mod3, Nat.mul_mod, hws2] at hmul
    have := Nat.mod_lt (2 ^ (a - e)) (by norm_num : 0 < 3)
    omega
  obtain ⟨d, hd⟩ := pow2_mod3_eq hdiff_mod
  have hd48 : d < 48 := by
    by_contra hge
    have h4 : 4 ^ 48 ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hws2' : 2 ≤ ws := by
      rw [hwseq]
      have : 2 ≤ 2 ^ e := by calc 2 = 2 ^ 1 := by norm_num
                                _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
      nlinarith
    have hbig : B0 + 1 < 2 * 4 ^ 48 := by decide
    have hrw : r + 1 = ws * 4 ^ d := by
      rw [hr, hwseq, show 4 ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← hd]
      calc 2 ^ a * m = 2 ^ (e + (a - e)) * m := by rw [Nat.add_sub_of_le hea]
        _ = 2 ^ e * m * 2 ^ (a - e) := by rw [pow_add]; ring
    have : 2 * 4 ^ 48 ≤ ws * 4 ^ d := Nat.mul_le_mul hws2' h4
    omega
  apply emitW4_mem 48 ws acc d r hd48 _ hN hk
  rw [hr, hwseq, show 4 ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← hd]
  calc 2 ^ a * m = 2 ^ (e + (a - e)) * m := by rw [Nat.add_sub_of_le hea]
    _ = 2 ^ e * m * 2 ^ (a - e) := by rw [pow_add]; ring

private theorem subsetsAsc0_subset {D1 N1 : ℕ} :
    ∀ ts m g mg acc x, x ∈ acc → x ∈ subsetsAsc0 D1 N1 ts m g mg acc := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ hx; exact hx
  | cons t ts ih =>
    intro m g mg acc x hx
    show x ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _
    cases Nat.blt N1 (Nat.mul 2 (Nat.mul m t))
    · rw [sel_false]; dsimp only
      exact ih _ _ _ _ _ (ih _ _ _ _ _ (emitV0_subset hx))
    · rw [sel_true]; exact hx

private theorem subsetsAsc0H_subset {D1 N1 H : ℕ} :
    ∀ ts m g mg acc x, x ∈ acc → x ∈ subsetsAsc0H D1 N1 H ts m g mg acc := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ hx; exact hx
  | cons t ts ih =>
    intro m g mg acc x hx
    show x ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _
    cases Nat.blt N1 (Nat.mul 2 (Nat.mul m t))
    · rw [sel_false]; dsimp only
      exact ih _ _ _ _ _ (ih _ _ _ _ _ (emitV0_subset hx))
    · rw [sel_true]; exact hx

private theorem subsetsAsc0_valid {D0 D N1 : ℕ} {tops : List ℕ} (hD0 : D0 ≤ D) (hD : D ≤ B0) :
    ∀ ts m g mg acc, (∀ t ∈ ts, 1 ≤ t ∧ t ∈ tops) → 1 ≤ m →
      (mg ≠ 0 → mg ∈ g ∧ mg ∈ tops) →
      (∀ c ∈ acc, D0 < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops)) →
      ∀ c ∈ subsetsAsc0 (D + 1) N1 ts m g mg acc,
        D0 < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops) := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ _ _ hacc; exact hacc
  | cons t ts ih =>
    intro m g mg acc hts hm hmg hacc c hc
    change c ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _ at hc
    cases hblt : Nat.blt N1 (Nat.mul 2 (Nat.mul m t))
    · rw [hblt, sel_false] at hc
      have ht1 := (hts t List.mem_cons_self).1
      have httops := (hts t List.mem_cons_self).2
      have hts' : ∀ u ∈ ts, 1 ≤ u ∧ u ∈ tops := fun u hu => hts u (List.mem_cons_of_mem _ hu)
      set nmg := sel (Nat.beq mg 0) t mg
      have hnmg : nmg ≠ 0 → nmg ∈ t :: g ∧ nmg ∈ tops := by
        intro hne
        by_cases h0 : mg = 0
        · subst h0; simp only [nmg, Nat.beq_refl] at hne ⊢
          exact ⟨List.mem_cons_self, httops⟩
        · simp only [nmg, TernaryCheck.beq_false h0] at hne ⊢
          exact ⟨List.mem_cons_of_mem _ (hmg h0).1, (hmg h0).2⟩
      have hmt : 1 ≤ Nat.mul m t := by change 1 ≤ m * t; nlinarith
      change c ∈ subsetsAsc0 (D + 1) N1 ts m g mg
        (subsetsAsc0 (D + 1) N1 ts (Nat.mul m t) (t :: g) nmg
          (emitV0 (D + 1) N1 (t :: g) nmg (Nat.mul m t) acc)) at hc
      have h1 := emitV0_valid (N1 := N1) hD0 hD hmt hnmg hacc
      have h2 := ih (Nat.mul m t) (t :: g) nmg _ hts' hmt hnmg h1
      exact ih m g mg _ hts' hm hmg h2 c hc
    · rw [hblt, sel_true] at hc; exact hacc c hc

private theorem subsetsAsc0H_valid {D N1 H : ℕ} {tops : List ℕ} (hD : D ≤ B0) :
    ∀ ts m g mg acc, (∀ t ∈ ts, 1 ≤ t ∧ t ∈ tops) → 1 ≤ m →
      (mg ≠ 0 → mg ∈ g ∧ mg ∈ tops) →
      (∀ c ∈ acc, D < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops)) →
      ∀ c ∈ subsetsAsc0H (D + 1) N1 H ts m g mg acc,
        D < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ tops) := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ _ _ hacc; exact hacc
  | cons t ts ih =>
    intro m g mg acc hts hm hmg hacc c hc
    change c ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _ at hc
    cases hblt : Nat.blt N1 (Nat.mul 2 (Nat.mul m t))
    · rw [hblt, sel_false] at hc
      have ht1 := (hts t List.mem_cons_self).1
      have httops := (hts t List.mem_cons_self).2
      have hts' : ∀ u ∈ ts, 1 ≤ u ∧ u ∈ tops := fun u hu => hts u (List.mem_cons_of_mem _ hu)
      set nmg := sel (Nat.beq mg 0) t mg
      have hnmg : nmg ≠ 0 → nmg ∈ t :: g ∧ nmg ∈ tops := by
        intro hne
        by_cases h0 : mg = 0
        · subst h0; simp only [nmg, Nat.beq_refl] at hne ⊢
          exact ⟨List.mem_cons_self, httops⟩
        · simp only [nmg, TernaryCheck.beq_false h0] at hne ⊢
          exact ⟨List.mem_cons_of_mem _ (hmg h0).1, (hmg h0).2⟩
      have hnmgH : nmg ≠ 0 → nmg ∈ H :: t :: g ∧ nmg ∈ tops :=
        fun hne => ⟨List.mem_cons_of_mem _ (hnmg hne).1, (hnmg hne).2⟩
      have hmt : 1 ≤ Nat.mul m t := by change 1 ≤ m * t; nlinarith
      change c ∈ subsetsAsc0H (D + 1) N1 H ts m g mg
        (subsetsAsc0H (D + 1) N1 H ts (Nat.mul m t) (t :: g) nmg
          (emitV0 (D + 1) N1 (H :: t :: g) nmg (Nat.mul m t) acc)) at hc
      have h1 := emitV0_valid (N1 := N1) le_rfl hD hmt hnmgH hacc
      have h2 := ih (Nat.mul m t) (t :: g) nmg _ hts' hmt hnmg h1
      exact ih m g mg _ hts' hm hmg h2 c hc
    · rw [hblt, sel_true] at hc; exact hacc c hc

private theorem subsetsAsc0_mem {D1 N1 : ℕ} (hD1 : D1 ≤ B0 + 1) (hN1 : N1 ≤ B0 + 1) :
    ∀ (ts : List ℕ) (m : ℕ) (g : List ℕ) (mg : ℕ) (acc : List Cand6)
      (U : Finset ℕ) (r a : ℕ),
      ts.Pairwise (· < ·) → (∀ t ∈ ts, 4 ≤ t ∧ t % 3 ≠ 0) →
      (∀ t ∈ g, t ∉ ts) → g.Nodup → m % 3 ≠ 0 → 1 ≤ m →
      (g = [] → mg = 0) → (g ≠ [] → mg ∈ g ∧ mg ≠ 0) →
      U ⊆ ts.toFinset → U.Nonempty →
      1 ≤ a → r + 1 = 2 ^ a * (m * ∏ t ∈ U, t) → D1 < r + 1 → r + 1 ≤ N1 →
      r % 3 ≠ 0 → keepLit r = true →
      ∃ g' mg', (r, g', mg') ∈ subsetsAsc0 D1 N1 ts m g mg acc ∧
        g'.toFinset = g.toFinset ∪ U ∧ g'.Nodup ∧ mg' ∈ g' ∧ mg' ≠ 0 := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ _ U _ _ _ _ _ _ _ _ _ _ hU hne
    obtain ⟨x, hx⟩ := hne
    have := hU hx; simp at this
  | cons t ts ih =>
    intro m g mg acc U r a hpw hts4 hdisj hndg hm3 hm1 hmg0 hmgne hU hne ha hr hD hN hr3 hk
    have htpw := List.pairwise_cons.mp hpw
    have ht4 := (hts4 t List.mem_cons_self).1
    have ht3 := (hts4 t List.mem_cons_self).2
    have hts4' : ∀ u ∈ ts, 4 ≤ u ∧ u % 3 ≠ 0 := fun u hu => hts4 u (List.mem_cons_of_mem _ hu)
    have ht_le_prod : t ≤ ∏ u ∈ U, u := by
      obtain ⟨u, hu⟩ := hne
      have htu : t ≤ u := by
        have := List.mem_toFinset.mp (hU hu)
        rcases List.mem_cons.mp this with rfl | hu'
        · exact le_rfl
        · exact (htpw.1 u hu').le
      have hu_le : u ≤ ∏ v ∈ U, v := by
        have := Finset.single_le_prod' (f := id) (fun v hv => by
          have hv' := List.mem_toFinset.mp (hU hv)
          have := (hts4 v hv').1; show 1 ≤ v; omega) hu
        simpa using this
      exact htu.trans hu_le
    have h2mt_le : 2 * (m * t) ≤ N1 := by
      have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      have hmt : m * t ≤ m * ∏ u ∈ U, u := Nat.mul_le_mul_left m ht_le_prod
      have h1 : 2 * (m * t) ≤ 2 ^ a * (m * ∏ u ∈ U, u) := Nat.mul_le_mul h2a hmt
      omega
    show ∃ g' mg', (r, g', mg') ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _ ∧ _
    rw [show Nat.mul 2 (Nat.mul m t) = 2 * (m * t) from rfl, blt_false (by omega), sel_false]
    dsimp only
    set nmg := sel (Nat.beq mg 0) t mg
    have hnmg : nmg ∈ t :: g ∧ nmg ≠ 0 := by
      by_cases hg : g = []
      · subst hg; have h0 := hmg0 rfl; subst h0
        have hn : nmg = t := by simp [nmg]
        rw [hn]; exact ⟨List.mem_cons_self, by omega⟩
      · obtain ⟨hmem, hne0⟩ := hmgne hg
        have hn : nmg = mg := by simp [nmg, TernaryCheck.beq_false hne0]
        rw [hn]; exact ⟨List.mem_cons_of_mem _ hmem, hne0⟩
    have hmt3 : (m * t) % 3 ≠ 0 := mul_mod3_ne_zero hm3 ht3
    by_cases htU : t ∈ U
    · set U' := U.erase t
      have hU' : U' ⊆ ts.toFinset := by
        intro x hx
        obtain ⟨hne_t, hxU⟩ := Finset.mem_erase.mp hx
        have := List.mem_toFinset.mp (hU hxU)
        rcases List.mem_cons.mp this with rfl | hx'
        · exact absurd rfl hne_t
        · exact List.mem_toFinset.mpr hx'
      have hprod : ∏ u ∈ U, u = t * ∏ u ∈ U', u := (Finset.mul_prod_erase U id htU).symm
      by_cases hU'e : U' = ∅
      · refine ⟨t :: g, nmg, ?_, ?_, ?_, hnmg.1, hnmg.2⟩
        · apply subsetsAsc0_subset; apply subsetsAsc0_subset
          apply emitV0_mem hD1 hN1 hmt3 ha _ hD hN hr3 hk
          rw [hr, hprod, hU'e]; simp
        · rw [List.toFinset_cons]
          have : U = {t} := by
            ext y; simp only [Finset.mem_singleton]
            constructor
            · intro hy; by_contra hne_t
              have : y ∈ U' := Finset.mem_erase.mpr ⟨hne_t, hy⟩
              rw [hU'e] at this; exact Finset.notMem_empty y this
            · rintro rfl; exact htU
          rw [this]; ext x; simp
        · exact List.nodup_cons.mpr ⟨fun h => hdisj t h List.mem_cons_self, hndg⟩
      · have hU'ne : U'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU'e
        have hdisj' : ∀ u ∈ t :: g, u ∉ ts := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact fun h => Nat.lt_irrefl u (htpw.1 u h)
          · exact fun h => hdisj u hu' (List.mem_cons_of_mem _ h)
        have hndg' : (t :: g).Nodup := List.nodup_cons.mpr ⟨fun h => hdisj t h List.mem_cons_self, hndg⟩
        obtain ⟨g', mg', hmem, hset, hnd', hmg1, hmg2⟩ :=
          ih (m * t) (t :: g) nmg (emitV0 D1 N1 (t :: g) nmg (m * t) acc) U' r a
            htpw.2 hts4' hdisj' hndg' hmt3 (by nlinarith)
            (fun h => by cases h) (fun _ => hnmg) hU' hU'ne ha
            (by rw [hr, hprod]; ring) hD hN hr3 hk
        refine ⟨g', mg', subsetsAsc0_subset _ _ _ _ _ _ hmem, ?_, hnd', hmg1, hmg2⟩
        rw [hset, List.toFinset_cons]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, U']
        constructor
        · rintro ((rfl | hg) | ⟨_, hxU⟩)
          · exact Or.inr htU
          · exact Or.inl hg
          · exact Or.inr hxU
        · rintro (hg | hxU)
          · exact Or.inl (Or.inr hg)
          · by_cases hxt : x = t
            · exact Or.inl (Or.inl hxt)
            · exact Or.inr ⟨hxt, hxU⟩
    · have hU' : U ⊆ ts.toFinset := by
        intro x hx
        have := List.mem_toFinset.mp (hU hx)
        rcases List.mem_cons.mp this with rfl | hx'
        · exact absurd hx htU
        · exact List.mem_toFinset.mpr hx'
      exact ih m g mg _ U r a htpw.2 hts4' (fun u hu h => hdisj u hu (List.mem_cons_of_mem _ h))
        hndg hm3 hm1 hmg0 hmgne hU' hne ha hr hD hN hr3 hk

private theorem subsetsAsc0H_mem {D1 N1 H : ℕ} (hD1 : D1 ≤ B0 + 1) (hN1 : N1 ≤ B0 + 1) :
    ∀ (ts : List ℕ) (m : ℕ) (g : List ℕ) (mg : ℕ) (acc : List Cand6)
      (U : Finset ℕ) (r a : ℕ),
      ts.Pairwise (· < ·) → (∀ t ∈ ts, 4 ≤ t ∧ t % 3 ≠ 0 ∧ t < H) →
      (∀ t ∈ g, t ∉ ts ∧ t ≠ H) → g.Nodup → m % 3 ≠ 0 → 1 ≤ m →
      (g = [] → mg = 0) → (g ≠ [] → mg ∈ g ∧ mg ≠ 0) →
      U ⊆ ts.toFinset → U.Nonempty →
      1 ≤ a → r + 1 = 2 ^ a * (m * ∏ t ∈ U, t) → D1 < r + 1 → r + 1 ≤ N1 →
      r % 3 ≠ 0 → keepLit r = true →
      ∃ g' mg', (r, g', mg') ∈ subsetsAsc0H D1 N1 H ts m g mg acc ∧
        g'.toFinset = insert H (g.toFinset ∪ U) ∧ g'.Nodup ∧ mg' ∈ g' ∧ mg' ≠ 0 := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ _ U _ _ _ _ _ _ _ _ _ _ hU hne
    obtain ⟨x, hx⟩ := hne; have := hU hx; simp at this
  | cons t ts ih =>
    intro m g mg acc U r a hpw hts4 hdisj hndg hm3 hm1 hmg0 hmgne hU hne ha hr hD hN hr3 hk
    have htpw := List.pairwise_cons.mp hpw
    have ht4 := (hts4 t List.mem_cons_self).1
    have ht3 := (hts4 t List.mem_cons_self).2.1
    have htH := (hts4 t List.mem_cons_self).2.2
    have hts4' : ∀ u ∈ ts, 4 ≤ u ∧ u % 3 ≠ 0 ∧ u < H := fun u hu => hts4 u (List.mem_cons_of_mem _ hu)
    have ht_le_prod : t ≤ ∏ u ∈ U, u := by
      obtain ⟨u, hu⟩ := hne
      have htu : t ≤ u := by
        have := List.mem_toFinset.mp (hU hu)
        rcases List.mem_cons.mp this with rfl | hu'
        · exact le_rfl
        · exact (htpw.1 u hu').le
      have hu_le : u ≤ ∏ v ∈ U, v := by
        have := Finset.single_le_prod' (f := id) (fun v hv => by
          have := (hts4 v (List.mem_toFinset.mp (hU hv))).1; show 1 ≤ v; omega) hu
        simpa using this
      exact htu.trans hu_le
    have h2mt_le : 2 * (m * t) ≤ N1 := by
      have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      have hmt : m * t ≤ m * ∏ u ∈ U, u := Nat.mul_le_mul_left m ht_le_prod
      have h1 : 2 * (m * t) ≤ 2 ^ a * (m * ∏ u ∈ U, u) := Nat.mul_le_mul h2a hmt
      omega
    show ∃ g' mg', (r, g', mg') ∈ sel (Nat.blt N1 (Nat.mul 2 (Nat.mul m t))) acc _ ∧ _
    rw [show Nat.mul 2 (Nat.mul m t) = 2 * (m * t) from rfl, blt_false (by omega), sel_false]
    dsimp only
    set nmg := sel (Nat.beq mg 0) t mg
    have hnmg : nmg ∈ t :: g ∧ nmg ≠ 0 := by
      by_cases hg : g = []
      · subst hg; have h0 := hmg0 rfl; subst h0
        have hn : nmg = t := by simp [nmg]
        rw [hn]; exact ⟨List.mem_cons_self, by omega⟩
      · obtain ⟨hmem, hne0⟩ := hmgne hg
        have hn : nmg = mg := by simp [nmg, TernaryCheck.beq_false hne0]
        rw [hn]; exact ⟨List.mem_cons_of_mem _ hmem, hne0⟩
    have hmt3 : (m * t) % 3 ≠ 0 := mul_mod3_ne_zero hm3 ht3
    by_cases htU : t ∈ U
    · set U' := U.erase t
      have hU' : U' ⊆ ts.toFinset := by
        intro x hx
        obtain ⟨hne_t, hxU⟩ := Finset.mem_erase.mp hx
        have := List.mem_toFinset.mp (hU hxU)
        rcases List.mem_cons.mp this with rfl | hx'
        · exact absurd rfl hne_t
        · exact List.mem_toFinset.mpr hx'
      have hprod : ∏ u ∈ U, u = t * ∏ u ∈ U', u := (Finset.mul_prod_erase U id htU).symm
      by_cases hU'e : U' = ∅
      · refine ⟨H :: t :: g, nmg, ?_, ?_, ?_, List.mem_cons_of_mem _ hnmg.1, hnmg.2⟩
        · apply subsetsAsc0H_subset; apply subsetsAsc0H_subset
          apply emitV0_mem hD1 hN1 hmt3 ha _ hD hN hr3 hk
          rw [hr, hprod, hU'e]; simp
        · rw [List.toFinset_cons, List.toFinset_cons]
          have : U = {t} := by
            ext y; simp only [Finset.mem_singleton]
            constructor
            · intro hy; by_contra hne_t
              have : y ∈ U' := Finset.mem_erase.mpr ⟨hne_t, hy⟩
              rw [hU'e] at this; exact Finset.notMem_empty y this
            · rintro rfl; exact htU
          rw [this]; ext x; simp
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun h => (hdisj t h).1 List.mem_cons_self, hndg⟩⟩
          intro hHmem
          rcases List.mem_cons.mp hHmem with hHt | hHg
          · omega
          · exact (hdisj H hHg).2 rfl
      · have hU'ne : U'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU'e
        have hdisj' : ∀ u ∈ t :: g, u ∉ ts ∧ u ≠ H := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨fun h => Nat.lt_irrefl u (htpw.1 u h), by omega⟩
          · exact ⟨fun h => (hdisj u hu').1 (List.mem_cons_of_mem _ h), (hdisj u hu').2⟩
        have hndg' : (t :: g).Nodup := List.nodup_cons.mpr ⟨fun h => (hdisj t h).1 List.mem_cons_self, hndg⟩
        obtain ⟨g', mg', hmem, hset, hnd', hmg1, hmg2⟩ :=
          ih (m * t) (t :: g) nmg (emitV0 D1 N1 (H :: t :: g) nmg (m * t) acc) U' r a
            htpw.2 hts4' hdisj' hndg' hmt3 (by nlinarith)
            (fun h => by cases h) (fun _ => hnmg) hU' hU'ne ha
            (by rw [hr, hprod]; ring) hD hN hr3 hk
        refine ⟨g', mg', subsetsAsc0H_subset _ _ _ _ _ _ hmem, ?_, hnd', hmg1, hmg2⟩
        rw [hset, List.toFinset_cons]
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, U']
        constructor
        · rintro (rfl | (rfl | hg) | ⟨_, hxU⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htU)
          · exact Or.inr (Or.inl hg)
          · exact Or.inr (Or.inr hxU)
        · rintro (rfl | hg | hxU)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr hg))
          · by_cases hxt : x = t
            · exact Or.inr (Or.inl (Or.inl hxt))
            · exact Or.inr (Or.inr ⟨hxt, hxU⟩)
    · have hU' : U ⊆ ts.toFinset := by
        intro x hx
        have := List.mem_toFinset.mp (hU hx)
        rcases List.mem_cons.mp this with rfl | hx'
        · exact absurd hx htU
        · exact List.mem_toFinset.mpr hx'
      exact ih m g mg _ U r a htpw.2 hts4'
        (fun u hu => ⟨fun h => (hdisj u hu).1 (List.mem_cons_of_mem _ h), (hdisj u hu).2⟩)
        hndg hm3 hm1 hmg0 hmgne hU' hne ha hr hD hN hr3 hk

/- ## Coverage, splitting, and dual-cover invariants -/

private def Covers (ts : List ℕ) (D pe : ℕ) (cs : List Cand6) : Prop :=
  ∀ r : ℕ, ∀ U : Finset ℕ, r.Prime → 3 < r → r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) →
    D < r → r ≤ pe → U ⊆ ts.toFinset →
    (∃ a, 1 ≤ a ∧ r + 1 = 2 ^ a * ∏ t ∈ U, t) →
    ∃ g mg, (r, g, mg) ∈ cs ∧ g.toFinset = U ∧ g.Nodup ∧ (U.Nonempty → mg ∈ g ∧ mg ≠ 0)

private theorem mem_insCand {x y : Cand6} : ∀ {l : List Cand6}, y ∈ insCand x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insCand]
  | cons z zs ih =>
    show y ∈ sel (Nat.ble x.1 z.1) (x :: z :: zs) (z :: insCand x zs) ↔ _
    cases Nat.ble x.1 z.1
    · rw [sel_false]; simp [ih]; tauto
    · rw [sel_true]; simp

private theorem insCand_sorted (x : Cand6) :
    ∀ {l : List Cand6}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      (insCand x l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; simp [insCand]
  | cons y ys ih =>
    intro h
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    show (sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)).Pairwise _
    by_cases hxy : x.1 ≤ y.1
    · rw [ble_iff.mpr hxy, sel_true]
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy z hz)
    · rw [ble_false hxy, sel_false]
      refine List.Pairwise.cons ?_ (ih hys)
      intro z hz
      rcases mem_insCand.mp hz with rfl | hz
      · omega
      · exact hy z hz

private theorem splitLoHi_spec (E : ℕ) : ∀ cs : List Cand6,
    (splitLoHi E cs).1.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (∀ c, c ∈ (splitLoHi E cs).1 ↔ c ∈ cs ∧ c.1 ≤ E) ∧
    (∀ c, c ∈ (splitLoHi E cs).2 ↔ c ∈ cs ∧ E < c.1) := by
  intro cs
  induction cs with
  | nil => simp [splitLoHi]
  | cons x xs ih =>
    obtain ⟨hsort, hlo, hhi⟩ := ih
    have heq : splitLoHi E (x :: xs) =
        sel (Nat.ble x.1 E) (insCand x (splitLoHi E xs).1, (splitLoHi E xs).2)
          ((splitLoHi E xs).1, x :: (splitLoHi E xs).2) := rfl
    rw [heq]
    by_cases hx : x.1 ≤ E
    · rw [ble_iff.mpr hx, sel_true]
      refine ⟨insCand_sorted x hsort, ?_, ?_⟩
      · intro c; rw [mem_insCand, hlo]; constructor
        · rintro (rfl | ⟨hc, hle⟩); exact ⟨List.mem_cons_self, hx⟩; exact ⟨List.mem_cons_of_mem _ hc, hle⟩
        · rintro ⟨hc, hle⟩; rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr ⟨hc, hle⟩
      · intro c; rw [hhi]; constructor
        · rintro ⟨hc, hgt⟩; exact ⟨List.mem_cons_of_mem _ hc, hgt⟩
        · rintro ⟨hc, hgt⟩; rcases List.mem_cons.mp hc with rfl | hc
          · omega
          · exact ⟨hc, hgt⟩
    · rw [ble_false hx, sel_false]
      refine ⟨hsort, ?_, ?_⟩
      · intro c; rw [hlo]; constructor
        · rintro ⟨hc, hle⟩; exact ⟨List.mem_cons_of_mem _ hc, hle⟩
        · rintro ⟨hc, hle⟩; rcases List.mem_cons.mp hc with rfl | hc
          · omega
          · exact ⟨hc, hle⟩
      · intro c; simp only [List.mem_cons, hhi]; constructor
        · rintro (rfl | ⟨hc, hgt⟩); exact ⟨Or.inl rfl, by omega⟩; exact ⟨Or.inr hc, hgt⟩
        · rintro ⟨rfl | hc, hgt⟩; exact Or.inl rfl; exact Or.inr ⟨hc, hgt⟩

private theorem mem_filterGt {D : ℕ} {cs : List Cand6} {c : Cand6} :
    c ∈ filterGt D cs ↔ c ∈ cs ∧ D < c.1 := by
  induction cs with
  | nil => simp [filterGt]
  | cons x xs ih =>
    show c ∈ sel (Nat.ble x.1 D) (filterGt D xs) (x :: filterGt D xs) ↔ _
    by_cases hx : x.1 ≤ D
    · rw [ble_iff.mpr hx, sel_true, ih]; constructor
      · rintro ⟨hc, hgt⟩; exact ⟨List.mem_cons_of_mem _ hc, hgt⟩
      · rintro ⟨hc, hgt⟩; rcases List.mem_cons.mp hc with rfl | hc; omega; exact ⟨hc, hgt⟩
    · rw [ble_false hx, sel_false, List.mem_cons, ih]; constructor
      · rintro (rfl | ⟨hc, hgt⟩); exact ⟨List.mem_cons_self, by omega⟩; exact ⟨List.mem_cons_of_mem _ hc, hgt⟩
      · rintro ⟨hc, hgt⟩; rcases List.mem_cons.mp hc with rfl | hc; exact Or.inl rfl; exact Or.inr ⟨hc, hgt⟩

private theorem mem_filterDisj {r : ℕ} {gused : List ℕ} {cs : List Cand6} {c : Cand6} :
    c ∈ filterDisj r gused cs ↔ c ∈ cs ∧ r < c.1 ∧ ∀ x ∈ c.2.1, x ∉ gused := by
  induction cs with
  | nil => simp [filterDisj]
  | cons x xs ih =>
    show c ∈ sel (Nat.ble x.1 r) (filterDisj r gused xs)
      (sel (anyMem x.2.1 gused) (filterDisj r gused xs) (x :: filterDisj r gused xs)) ↔ _
    by_cases hxr : x.1 ≤ r
    · rw [ble_iff.mpr hxr, sel_true, ih]; constructor
      · rintro ⟨hc, hgt, hd⟩; exact ⟨List.mem_cons_of_mem _ hc, hgt, hd⟩
      · rintro ⟨hc, hgt, hd⟩; rcases List.mem_cons.mp hc with rfl | hc; omega; exact ⟨hc, hgt, hd⟩
    · rw [ble_false hxr, sel_false]
      cases ham : anyMem x.2.1 gused
      · rw [sel_false, List.mem_cons, ih]
        have hdisj : ∀ z ∈ x.2.1, z ∉ gused := fun z hz hzg => by
          rw [(anyMem_iff x.2.1 gused).mpr ⟨z, hz, hzg⟩] at ham; cases ham
        constructor
        · rintro (rfl | ⟨hc, hgt, hd⟩)
          · exact ⟨List.mem_cons_self, by omega, hdisj⟩
          · exact ⟨List.mem_cons_of_mem _ hc, hgt, hd⟩
        · rintro ⟨hc, hgt, hd⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr ⟨hc, hgt, hd⟩
      · rw [sel_true, ih]
        obtain ⟨z, hz1, hz2⟩ := (anyMem_iff x.2.1 gused).mp ham
        constructor
        · rintro ⟨hc, hgt, hd⟩; exact ⟨List.mem_cons_of_mem _ hc, hgt, hd⟩
        · rintro ⟨hc, hgt, hd⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact absurd hz2 (hd z hz1)
          · exact ⟨hc, hgt, hd⟩

private def DualOK {X : Finset ℕ} (H0 base : ℕ) (tops : List ℕ) (cs : List Cand6)
    (st : List (ℕ × ℕ) × ℕ) : Prop :=
  st.1.map Prod.fst = tops ∧
  st.2 = (st.1.map Prod.snd).sum ∧
  (∀ p ∈ st.1, base ≤ p.2) ∧
  (∀ c ∈ cs, c.1 ∈ X → H0 < c.1 → c.2.2 ≠ 0 → c.2.2 ∈ tops →
    (P0 : ℚ) * mass X c.1 ≤ (sumG c.2.1 st.1 : ℚ))

private theorem initY_spec (base : ℕ) (tops : List ℕ) :
    (initY base tops).map Prod.fst = tops ∧
    ((initY base tops).map Prod.snd).sum = tops.length * base ∧
    (∀ p ∈ initY base tops, base ≤ p.2) := by
  induction tops with
  | nil => simp [initY]
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by show t :: (initY base ts).map Prod.fst = t :: ts; rw [h1], ?_, ?_⟩
    · show base + ((initY base ts).map Prod.snd).sum = (ts.length + 1) * base
      rw [h2]; ring
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact le_rfl
      · exact h3 p hp

private theorem getY_addY_same (t d : ℕ) :
    ∀ y : List (ℕ × ℕ), (y.map Prod.fst).Nodup → t ∈ y.map Prod.fst →
      getY t (addY t d y) = getY t y + d := by
  intro y
  induction y with
  | nil => intro _ ht; simp at ht
  | cons p ys ih =>
    intro hnd ht
    obtain ⟨hpnd, hysnd⟩ := List.nodup_cons.mp hnd
    show getY t (sel (Nat.beq p.1 t) ((p.1, Nat.add p.2 d) :: addY t d ys) (p :: addY t d ys)) = _
    by_cases hpt : p.1 = t
    · subst hpt
      simp only [Nat.beq_refl]
      show sel (Nat.beq p.1 p.1) (Nat.add p.2 d) _ = sel (Nat.beq p.1 p.1) p.2 _ + d
      simp
    · rw [TernaryCheck.beq_false hpt, sel_false]
      show sel (Nat.beq p.1 t) p.2 (getY t (addY t d ys)) = sel (Nat.beq p.1 t) p.2 (getY t ys) + d
      rw [TernaryCheck.beq_false hpt, sel_false, sel_false]
      have ht' : t ∈ ys.map Prod.fst := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h.symm hpt
        · exact h
      exact ih hysnd ht'

private theorem getY_addY_ne {t u d : ℕ} (hne : u ≠ t) :
    ∀ y : List (ℕ × ℕ), getY u (addY t d y) = getY u y := by
  intro y
  induction y with
  | nil => rfl
  | cons p ys ih =>
    show getY u (sel (Nat.beq p.1 t) ((p.1, Nat.add p.2 d) :: addY t d ys) (p :: addY t d ys)) = _
    by_cases hpt : p.1 = t
    · subst hpt
      simp only [Nat.beq_refl]
      show sel (Nat.beq p.1 u) (Nat.add p.2 d) (getY u (addY p.1 d ys)) =
        sel (Nat.beq p.1 u) p.2 (getY u ys)
      rw [TernaryCheck.beq_false (Ne.symm hne), sel_false, sel_false, ih]
    · rw [TernaryCheck.beq_false hpt, sel_false]
      show sel (Nat.beq p.1 u) p.2 (getY u (addY t d ys)) = sel (Nat.beq p.1 u) p.2 (getY u ys)
      cases Nat.beq p.1 u
      · rw [sel_false, sel_false, ih]
      · rfl

private theorem addY_map_fst (t d : ℕ) : ∀ y : List (ℕ × ℕ), (addY t d y).map Prod.fst = y.map Prod.fst := by
  intro y
  induction y with
  | nil => rfl
  | cons p ys ih =>
    show (sel (Nat.beq p.1 t) ((p.1, Nat.add p.2 d) :: addY t d ys) (p :: addY t d ys)).map Prod.fst = _
    cases Nat.beq p.1 t
    · rw [sel_false]; simp [ih]
    · rw [sel_true]; simp [ih]

private theorem addY_sum_snd (t d : ℕ) :
    ∀ y : List (ℕ × ℕ), (y.map Prod.fst).Nodup → t ∈ y.map Prod.fst →
      ((addY t d y).map Prod.snd).sum = (y.map Prod.snd).sum + d := by
  intro y
  induction y with
  | nil => intro _ ht; simp at ht
  | cons p ys ih =>
    intro hnd ht
    obtain ⟨hpnd, hysnd⟩ := List.nodup_cons.mp hnd
    show ((sel (Nat.beq p.1 t) ((p.1, Nat.add p.2 d) :: addY t d ys) (p :: addY t d ys)).map Prod.snd).sum = _
    by_cases hpt : p.1 = t
    · subst hpt
      simp only [Nat.beq_refl, List.map_cons, List.sum_cons]
      have hnoop : addY p.1 d ys = ys := by
        clear ih hnd ht
        induction ys with
        | nil => rfl
        | cons q qs ihq =>
          have hne : q.1 ≠ p.1 := fun h => hpnd (by rw [List.map_cons, h]; exact List.mem_cons_self)
          show sel (Nat.beq q.1 p.1) _ (q :: addY p.1 d qs) = q :: qs
          rw [TernaryCheck.beq_false hne, sel_false]
          congr 1; exact ihq (fun h => hpnd (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp hysnd).2
      rw [hnoop]; show p.2 + d + (ys.map Prod.snd).sum = p.2 + (ys.map Prod.snd).sum + d; omega
    · rw [TernaryCheck.beq_false hpt, sel_false, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have ht' : t ∈ ys.map Prod.fst := by
        rcases List.mem_cons.mp ht with h | h; exact absurd h.symm hpt; exact h
      rw [ih hysnd ht']; omega

private theorem addY_ge (t d base : ℕ) :
    ∀ y : List (ℕ × ℕ), (∀ p ∈ y, base ≤ p.2) → ∀ p ∈ addY t d y, base ≤ p.2 := by
  intro y h
  induction y with
  | nil => intro _ hp; cases hp
  | cons q qs ih =>
    intro p hp
    change p ∈ sel (Nat.beq q.1 t) ((q.1, Nat.add q.2 d) :: addY t d qs) (q :: addY t d qs) at hp
    have hq := h q List.mem_cons_self
    have hqs : ∀ x ∈ qs, base ≤ x.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hb : Nat.beq q.1 t
    · rw [hb, sel_false] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hq
      · exact ih hqs p hp
    · rw [hb, sel_true] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · change base ≤ q.2 + d; omega
      · exact ih hqs p hp

private theorem sumG_addY_ge (t d : ℕ) (y : List (ℕ × ℕ)) (hnd : (y.map Prod.fst).Nodup)
    (ht : t ∈ y.map Prod.fst) : ∀ g : List ℕ, sumG g y ≤ sumG g (addY t d y) := by
  intro g
  induction g with
  | nil => exact le_rfl
  | cons x xs ih =>
    show getY x y + sumG xs y ≤ getY x (addY t d y) + sumG xs (addY t d y)
    by_cases hxt : x = t
    · subst hxt; rw [getY_addY_same x d y hnd ht]; omega
    · rw [getY_addY_ne hxt y]; omega

private theorem sumG_addY_mem {t d : ℕ} {y : List (ℕ × ℕ)} (hnd : (y.map Prod.fst).Nodup)
    (ht : t ∈ y.map Prod.fst) : ∀ {g : List ℕ}, t ∈ g → sumG g y + d ≤ sumG g (addY t d y) := by
  intro g
  induction g with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    show getY x y + sumG xs y + d ≤ getY x (addY t d y) + sumG xs (addY t d y)
    rcases List.mem_cons.mp h with rfl | hxs
    · rw [getY_addY_same t d y hnd ht]
      have := sumG_addY_ge t d y hnd ht xs
      omega
    · have := ih hxs
      by_cases hxt : x = t
      · subst hxt; rw [getY_addY_same x d y hnd ht]; omega
      · rw [getY_addY_ne hxt y]; omega

private theorem sumG_eq_finset {g : List ℕ} (hnd : g.Nodup) (y : List (ℕ × ℕ)) :
    sumG g y = ∑ t ∈ g.toFinset, getY t y := by
  induction g with
  | nil => simp [sumG]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hx])]
    show getY x y + sumG xs y = _
    rw [ih hxs]

private theorem sum_getY_eq_sum_snd :
    ∀ y : List (ℕ × ℕ), (y.map Prod.fst).Nodup →
      ∑ t ∈ (y.map Prod.fst).toFinset, getY t y = (y.map Prod.snd).sum := by
  intro y
  induction y with
  | nil => intro _; simp
  | cons p ys ih =>
    intro hnd
    obtain ⟨hp, hys⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simp [hp]),
      List.map_cons, List.sum_cons]
    have hfirst : getY p.1 (p :: ys) = p.2 := by
      show sel (Nat.beq p.1 p.1) p.2 _ = p.2; simp
    have hrest : ∑ t ∈ (ys.map Prod.fst).toFinset, getY t (p :: ys) =
        ∑ t ∈ (ys.map Prod.fst).toFinset, getY t ys := by
      apply Finset.sum_congr rfl
      intro t ht
      have hne : p.1 ≠ t := fun h => hp (h ▸ List.mem_toFinset.mp ht)
      show sel (Nat.beq p.1 t) p.2 (getY t ys) = getY t ys
      rw [TernaryCheck.beq_false hne, sel_false]
    rw [hfirst, hrest, ih hys]

private theorem getY_ge_base {base : ℕ} {y : List (ℕ × ℕ)} (hge : ∀ p ∈ y, base ≤ p.2) :
    ∀ t ∈ y.map Prod.fst, base ≤ getY t y := by
  induction y with
  | nil => intro _ ht; simp at ht
  | cons p ys ih =>
    intro t ht
    show base ≤ sel (Nat.beq p.1 t) p.2 (getY t ys)
    by_cases hpt : p.1 = t
    · subst hpt; simp only [Nat.beq_refl]; exact hge p List.mem_cons_self
    · rw [TernaryCheck.beq_false hpt, sel_false]
      rcases List.mem_cons.mp ht with h | h
      · exact absurd h.symm hpt
      · exact ih (fun q hq => hge q (List.mem_cons_of_mem _ hq)) t h

private theorem updY_ok {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 base : ℕ} {tops : List ℕ} {cs : List Cand6} {cand : Cand6} {st : List (ℕ × ℕ) × ℕ}
    (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ TernarySupport.tops (X.filter (· ≤ H0)), 43 ≤ t)
    (hnd : tops.Nodup) (hcand : cand.2.2 ≠ 0 → cand.2.2 ∈ cand.2.1 ∧ cand.2.2 ∈ tops)
    (hok : DualOK (X := X) H0 base tops cs st) :
    DualOK (X := X) H0 base tops (cand :: cs) (updY cand st) := by
  let sup : TernaryPaths.Support X := toSup c
  obtain ⟨hfst, hsum, hge, hcov⟩ := hok
  have hndy : (st.1.map Prod.fst).Nodup := hfst.symm ▸ hnd
  unfold updY
  by_cases h0 : cand.2.2 = 0
  · rw [h0]; simp only [Nat.beq_refl]
    refine ⟨hfst, hsum, hge, fun x hx hxX hHx hm0 hmt => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd h0 hm0
    · exact hcov x hx hxX hHx hm0 hmt
  · rw [TernaryCheck.beq_false h0, sel_false]
    dsimp only
    obtain ⟨hmem_g, hmem_tops⟩ := hcand h0
    have hmem_fst : cand.2.2 ∈ st.1.map Prod.fst := hfst.symm ▸ hmem_tops
    by_cases hgr : cdivF twoP0 (cand.1 + 1) ≤ sumG cand.2.1 st.1
    · rw [show Nat.add cand.1 1 = cand.1 + 1 from rfl, ble_iff.mpr hgr, sel_true]
      refine ⟨hfst, hsum, hge, fun x hx hxX hHx hm0 hmt => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (pm43_0_le sup (by omega)).trans (by exact_mod_cast hgr)
      · exact hcov x hx hxX hHx hm0 hmt
    · rw [show Nat.add cand.1 1 = cand.1 + 1 from rfl, ble_false hgr, sel_false]
      by_cases hlt : sumG cand.2.1 st.1 < pm43Lit cand.1
      · rw [blt_iff.mpr hlt, sel_true]
        set d := pm43Lit cand.1 - sumG cand.2.1 st.1
        refine ⟨by rw [addY_map_fst, hfst], by rw [addY_sum_snd _ _ _ hndy hmem_fst, hsum]; rfl,
          addY_ge _ _ _ _ hge, fun x hx hxX hHx hm0 hmt => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · have hle := pm43_le c hH0 hH0B hsp6 hmin43 hHx
          have hinc := sumG_addY_mem (d := d) hndy hmem_fst hmem_g
          have hpm : pm43Lit x.1 ≤ sumG x.2.1 (addY x.2.2 d st.1) := by omega
          exact hle.trans (by exact_mod_cast hpm)
        · exact (hcov x hx hxX hHx hm0 hmt).trans
            (by exact_mod_cast sumG_addY_ge _ d st.1 hndy hmem_fst x.2.1)
      · rw [blt_false hlt, sel_false]
        refine ⟨hfst, hsum, hge, fun x hx hxX hHx hm0 hmt => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (pm43_le c hH0 hH0B hsp6 hmin43 hHx).trans (by exact_mod_cast (show pm43Lit x.1 ≤ _ by omega))
        · exact hcov x hx hxX hHx hm0 hmt

private theorem foldUpdHi_ok {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 base : ℕ} {tops : List ℕ}
    (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ TernarySupport.tops (X.filter (· ≤ H0)), 43 ≤ t) (hnd : tops.Nodup) :
    ∀ (csHi cs0 : List Cand6) (st : List (ℕ × ℕ) × ℕ),
      (∀ cand ∈ csHi, cand.2.2 ≠ 0 → cand.2.2 ∈ cand.2.1 ∧ cand.2.2 ∈ tops) →
      DualOK (X := X) H0 base tops cs0 st →
      DualOK (X := X) H0 base tops (csHi ++ cs0) (foldUpdHi csHi st) := by
  intro csHi
  induction csHi with
  | nil => intro _ _ _ h; exact h
  | cons a rest ih =>
    intro cs0 st hvalid hok
    have h1 := updY_ok c hH0 hH0B hsp6 hmin43 hnd (hvalid a List.mem_cons_self) hok
    have h2 := ih (a :: cs0) (updY a st) (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h1
    refine ⟨h2.1, h2.2.1, h2.2.2.1, fun x hx => h2.2.2.2 x ?_⟩
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto

private def RtlCov {X : Finset ℕ} (H0 base : ℕ) (tops : List ℕ) (csHi : List Cand6) :
    List Cand6 → List (Cand6 × ℕ) → Prop
  | [], [] => True
  | c :: rest, (c', s) :: ps =>
      c' = c ∧ (∃ st, DualOK (X := X) H0 base tops ((c :: rest) ++ csHi) st ∧ st.2 = s) ∧
      RtlCov (X := X) H0 base tops csHi rest ps
  | _, _ => False

private theorem rtlSums_spec {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 base : ℕ} {tops : List ℕ} {csHi : List Cand6} {stHi : List (ℕ × ℕ) × ℕ}
    (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ TernarySupport.tops (X.filter (· ≤ H0)), 43 ≤ t) (hnd : tops.Nodup)
    (hhi : DualOK (X := X) H0 base tops csHi stHi) :
    ∀ csLo : List Cand6,
      (∀ cand ∈ csLo, cand.2.2 ≠ 0 → cand.2.2 ∈ cand.2.1 ∧ cand.2.2 ∈ tops) →
      DualOK (X := X) H0 base tops (csLo ++ csHi) (rtlSums csLo stHi).2 ∧
      RtlCov (X := X) H0 base tops csHi csLo (rtlSums csLo stHi).1 := by
  intro csLo
  induction csLo with
  | nil => intro _; exact ⟨hhi, trivial⟩
  | cons a rest ih =>
    intro hvalid
    obtain ⟨hdok, hcov⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    have h1 := updY_ok c hH0 hH0B hsp6 hmin43 hnd (hvalid a List.mem_cons_self) hdok
    exact ⟨h1, rfl, ⟨_, h1, rfl⟩, hcov⟩

private theorem loopRTL_spec {X : Finset ℕ} {H0 base peCur num den t : ℕ}
    {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → List Cand6 → ℕ}
    {topsAsc : List ℕ} {allCs csHi : List Cand6} :
    ∀ (csLo : List Cand6) (ps : List (Cand6 × ℕ)) (acc : ℕ),
      RtlCov (X := X) H0 base topsAsc csHi csLo ps →
      loopRTL peCur rec num den t topsAsc allCs ps acc ≠ 0 →
      (∃ pre y rest, csLo = pre ++ y :: rest ∧
        (∀ z ∈ pre, rec (num * (z.1 + 1)) (den * z.1) (removeAsc topsAsc z.2.1) z.1 peCur
          (filterDisj z.1 z.2.1 allCs) ≠ 0) ∧
        (forcesNext6 num den t (y.1 - 1) = true ∨
         ∃ st, DualOK (X := X) H0 base topsAsc ((y :: rest) ++ csHi) st ∧
           massCut num den (leaf6F (y.1 - 1) + st.2) = true)) ∨
      (∀ z ∈ csLo, rec (num * (z.1 + 1)) (den * z.1) (removeAsc topsAsc z.2.1) z.1 peCur
        (filterDisj z.1 z.2.1 allCs) ≠ 0) := by
  intro csLo
  induction csLo with
  | nil =>
    intro ps acc hcov _
    cases ps with
    | nil => exact Or.inr (fun _ hz => by cases hz)
    | cons _ _ => exact False.elim hcov
  | cons c rest ih =>
    intro ps acc hcov hrun
    cases ps with
    | nil => exact False.elim hcov
    | cons p ps' =>
      rcases p with ⟨c', s⟩
      obtain ⟨hc', ⟨st, hst, rfl⟩, hcov'⟩ := hcov
      rw [hc'] at hrun
      change sel (sel (massCut num den (Nat.add (leaf6F (Nat.sub c.1 1)) st.2)) true
          (forcesNext6 num den t (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1)
          (removeAsc topsAsc c.2.1) c.1 peCur (filterDisj c.1 c.2.1 allCs))
          (fun cnt => loopRTL peCur rec num den t topsAsc allCs ps' (Nat.add acc cnt))) ≠ 0 at hrun
      by_cases hm : massCut num den (leaf6F (c.1 - 1) + st.2) = true
      · exact Or.inl ⟨[], c, rest, rfl, (fun _ hz => by cases hz), Or.inr ⟨st, hst, hm⟩⟩
      · by_cases hf : forcesNext6 num den t (c.1 - 1) = true
        · exact Or.inl ⟨[], c, rest, rfl, (fun _ hz => by cases hz), Or.inl hf⟩
        · have hmf : massCut num den (Nat.add (leaf6F (Nat.sub c.1 1)) st.2) = false :=
            Bool.eq_false_iff.mpr hm
          have hff : forcesNext6 num den t (Nat.sub c.1 1) = false := Bool.eq_false_iff.mpr hf
          simp only [hmf, hff] at hrun
          obtain ⟨hrec, hrest⟩ := bind0_ne hrun
          rcases ih ps' _ hcov' hrest with ⟨pre, y, rest', heq, hpre, hcut⟩ | hall
          · refine Or.inl ⟨c :: pre, y, rest', by rw [heq]; rfl, ?_, hcut⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hrec
            · exact hpre z hz
          · refine Or.inr ?_
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hrec
            · exact hall z hz

/- ## Dual-cover attachment bound and `runRTL_sound` -/

private theorem attach_sum_le_dual {X : Finset ℕ} (c : TernaryPaths.Support X) (n : ℕ)
    {f M : ℕ → ℚ} (hM : ∀ t, 0 ≤ M t)
    (h : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → f q ≤ ∑ t ∈ odd3 (q + 1), M t) :
    ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), f q ≤
      ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
  classical
  have c' := c; obtain ⟨_, hclosed, hunique⟩ := c'
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  have hdisj : (A : Set ℕ).PairwiseDisjoint (fun q => odd3 (q + 1)) := by
    intro q hq q' hq' hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨htp, htd1, -, ht2', ht3'⟩ := mem_odd3.mp ht1
    obtain ⟨-, htd2, -⟩ := mem_odd3.mp ht2
    have hqX := (mem_bottoms (Finset.mem_filter.mp hq).1).1
    have hq'X := (mem_bottoms (Finset.mem_filter.mp hq').1).1
    exact hne (hunique t (hclosed q hqX t htp ht2' ht3' htd1).1 q hqX q' hq'X htd1 htd2)
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, ∑ t ∈ odd3 (q + 1), M t :=
        Finset.sum_le_sum (fun q hq => h q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    _ = ∑ t ∈ A.biUnion (fun q => odd3 (q + 1)), M t := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨q, hq, htq⟩ := Finset.mem_biUnion.mp ht
          exact (bottom_attach c (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2).2.2.1 htq
        · exact fun t _ _ => hM t

private theorem findEnd6_spec {num den t : ℕ} :
    ∀ k E0 E, findEnd6 num den t k E0 = some E →
      forcesNext6 num den t E = true ∧ E < B0 ∧ E0 ≤ E := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [findEnd6] at h
  | succ k ih =>
    intro E0 E h
    change sel (Nat.ble B0 E0) none (sel (forcesNext6 num den t E0) (some E0) (findEnd6 num den t k (Nat.mul 2 E0))) = some E at h
    by_cases hb : B0 ≤ E0
    · rw [ble_iff.mpr hb, sel_true] at h; cases h
    · rw [ble_false hb, sel_false] at h
      cases hf : forcesNext6 num den t E0
      · rw [hf, sel_false] at h
        obtain ⟨a, b, c⟩ := ih _ _ h
        exact ⟨a, b, by have : 2 * E0 ≤ E := c; omega⟩
      · rw [hf, sel_true] at h; cases h; exact ⟨hf, by omega, le_rfl⟩

private theorem refute_forcesNext6 {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 num den n : ℕ} {ts : List ℕ}
    (hH0 : 43 ≤ H0) (hH0n : H0 ≤ n) (hnB : n < B0)
    (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t)
    (hden : 0 < den) (hw : (num : ℚ) / den = weight (X.filter (· ≤ n)))
    (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hf : forcesNext6 num den ts.length n = true) : False := by
  have c' := c; obtain ⟨hprime, _, hclosed, hunique, _, _, hwin⟩ := c'
  let sup : TernaryPaths.Support X := toSup c
  unfold forcesNext6 at hf
  dsimp only at hf
  by_cases h2t : 2 * ts.length < n
  · rw [show Nat.mul 2 ts.length = 2 * ts.length from rfl, blt_iff.mpr h2t, sel_true] at hf
    by_cases hlf : leaf6F n < P0
    · rw [blt_iff.mpr hlf, sel_true] at hf
      have hineq : num * n * P0 * lden0 < den * lnum0 * (n - 2 * ts.length) * (P0 - leaf6F n) :=
        blt_iff.mp hf
      have hcard : (tops (X.filter (· ≤ n))).card = ts.length := by
        rw [← hts, List.toFinset_card_of_nodup hnd]
      have hP0 : (0 : ℚ) < P0 := by norm_num
      have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      have hdq : (0 : ℚ) < den := by exact_mod_cast hden
      have hleaf := leaf6F_le c hH0 hH0n hnB.le hsp6 hmin43
      have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (leaf6F n : ℚ) / P0 := by
        rw [le_div_iff₀ hP0]; linarith
      have hatt := attach_sum_le sup n (f := mass X) (M := fun _ => 2 / (n : ℚ)) (fun _ => by positivity)
        (fun q hq _ => by
          obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
          have h2 := mass_le_two sup q (by have := (hprime q hqX).2; omega)
          have hq' : (n : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast (show n ≤ q + 1 by omega)
          exact h2.trans (div_le_div_of_nonneg_left (by norm_num) hn0 hq'))
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hatt
      have hA1 : (ts.length : ℚ) * (2 / n) < 1 := by
        rw [mul_div_assoc', div_lt_one hn0]; exact_mod_cast (show ts.length * 2 < n by omega)
      have hL1 : (leaf6F n : ℚ) / P0 < 1 := by rw [div_lt_one hP0]; exact_mod_cast hlf
      refine refute_split sup hwin.1 hatt hA1 hl hL1 ?_
      have hq : ((num : ℚ) * n * P0 * lden0) <
          (den : ℚ) * lnum0 * ((n : ℚ) - 2 * ts.length) * ((P0 : ℚ) - leaf6F n) := by
        have h' : ((num * n * P0 * lden0 : ℕ) : ℚ) < ((den * lnum0 * (n - 2 * ts.length) * (P0 - leaf6F n) : ℕ) : ℚ) := by
          exact_mod_cast hineq
        simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 2 * ts.length ≤ n), Nat.cast_sub hlf.le, Nat.cast_ofNat] using h'
      have hlnum : (lnum0 : ℚ) = (B0 : ℚ) * (3 : ℚ) ^ 8 := by norm_num
      have hlden : (lden0 : ℚ) = ((B0 : ℚ) + 1) * (2 : ℚ) ^ 12 := by norm_num
      have hW : BalanceProfile.target 12 8 = (3 : ℚ) ^ 8 / (2 : ℚ) ^ 12 := rfl
      rw [hW, ← hw]
      have h212 : (0 : ℚ) < (2 : ℚ) ^ 12 := by positivity
      have hden_pos : (0 : ℚ) < den * n * P0 * (2 : ℚ) ^ 12 := by positivity
      rw [← mul_le_mul_iff_of_pos_right hden_pos]
      have lhs_eq : ((B0 : ℚ) + 1) * ((num : ℚ) / den) * (den * n * P0 * (2 : ℚ) ^ 12) =
          (num : ℚ) * n * P0 * lden0 := by rw [hlden]; field_simp
      have rhs_eq : (B0 : ℚ) * ((3 : ℚ) ^ 8 / (2 : ℚ) ^ 12) * (1 - (ts.length : ℚ) * (2 / n)) *
          (1 - (leaf6F n : ℚ) / P0) * (den * n * P0 * (2 : ℚ) ^ 12) =
          (den : ℚ) * lnum0 * ((n : ℚ) - 2 * ts.length) * ((P0 : ℚ) - leaf6F n) := by
        rw [hlnum]; field_simp
      rw [lhs_eq, rhs_eq]; linarith
    · rw [blt_false hlf, sel_false] at hf; cases hf
  · rw [show Nat.mul 2 ts.length = 2 * ts.length from rfl, blt_false h2t, sel_false] at hf; cases hf

private theorem refute_dual {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 num den n peCur : ℕ} {ts : List ℕ} {cs : List Cand6} {st : List (ℕ × ℕ) × ℕ}
    (hH0 : 43 ≤ H0) (hH0n : H0 ≤ n) (hnB : n < B0) (_hpeB : peCur < B0)
    (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t)
    (hden : 0 < den) (hw : (num : ℚ) / den = weight (X.filter (· ≤ n)))
    (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hdok : DualOK (X := X) H0 (cdivF twoP0 (peCur + 2)) ts cs st)
    (hcov : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → q ≤ peCur →
      ∃ g mg, (q, g, mg) ∈ cs ∧ g.toFinset = odd3 (q + 1) ∧ g.Nodup ∧ mg ≠ 0 ∧ mg ∈ ts)
    (hmc : massCut num den (leaf6F n + st.2) = true) : False := by
  have c' := c; obtain ⟨hprime, _, hclosed, hunique, _, _, hwin⟩ := c'
  let sup : TernaryPaths.Support X := toSup c
  obtain ⟨hfst, hsum, hge, hdual⟩ := hdok
  unfold massCut at hmc
  by_cases hmP : leaf6F n + st.2 < P0
  · rw [blt_iff.mpr hmP, sel_true] at hmc
    have hineq : num * P0 * lden0 < den * lnum0 * (P0 - (leaf6F n + st.2)) := blt_iff.mp hmc
    have hP0 : (0 : ℚ) < P0 := by norm_num
    have hleaf := leaf6F_le c hH0 hH0n hnB.le hsp6 hmin43
    have hatt : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ (st.2 : ℚ) / P0 := by
      have hndy : (st.1.map Prod.fst).Nodup := hfst.symm ▸ hnd
      have hsum_eq : ∑ t ∈ tops (X.filter (· ≤ n)), ((getY t st.1 : ℚ) / P0) = (st.2 : ℚ) / P0 := by
        rw [← Finset.sum_div, ← hts, ← hfst, hsum]
        congr 1
        exact_mod_cast sum_getY_eq_sum_snd st.1 hndy
      rw [← hsum_eq]
      apply attach_sum_le_dual sup n (fun _ => by positivity)
      intro q hq h0
      rw [← Finset.sum_div, le_div_iff₀ hP0]
      obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
      by_cases hqpe : q ≤ peCur
      · obtain ⟨g, mg, hmem, hset, hndg, hmg0, hmgts⟩ := hcov q hq h0 hqpe
        have hd := hdual (q, g, mg) hmem hqX (by omega) hmg0 hmgts
        rw [sumG_eq_finset hndg st.1, hset] at hd
        simpa [mul_comm] using hd
      · have hfr : (P0 : ℚ) * mass X q ≤ cdivF twoP0 (peCur + 2) := by
          rw [cdivF_eq]
          have := mass_le_free (P := P0) sup hqX (by omega : peCur < q)
          simpa only [show 2 * P0 = twoP0 by rfl] using this
        have hba := bottom_attach sup hq h0
        have hbmem : bigChild q ∈ odd3 (q + 1) := hba.1
        have hbts : bigChild q ∈ st.1.map Prod.fst := by
          rw [hfst]; exact List.mem_toFinset.mp (hts.symm ▸ hba.2.2.1 hbmem)
        have hgb := getY_ge_base hge (bigChild q) hbts
        have hle_sum : getY (bigChild q) st.1 ≤ ∑ t ∈ odd3 (q + 1), getY t st.1 :=
          Finset.single_le_sum (f := fun t => getY t st.1) (fun _ _ => Nat.zero_le _) hbmem
        have hfin : (P0 : ℚ) * mass X q ≤ ((∑ t ∈ odd3 (q + 1), getY t st.1 : ℕ) : ℚ) :=
          hfr.trans (by exact_mod_cast hgb.trans hle_sum)
        rw [Nat.cast_sum] at hfin
        simpa [mul_comm] using hfin
    have htot : ∑ q ∈ bottoms X n, mass X q ≤ ((leaf6F n + st.2 : ℕ) : ℚ) / P0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0)]
      have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (leaf6F n : ℚ) / P0 := by
        rw [le_div_iff₀ hP0]; linarith
      calc _ ≤ (st.2 : ℚ) / P0 + (leaf6F n : ℚ) / P0 := add_le_add hatt hl
        _ = _ := by push_cast; ring
    have hlt1 : ((leaf6F n + st.2 : ℕ) : ℚ) / P0 < 1 := by rw [div_lt_one hP0]; exact_mod_cast hmP
    refine refute_additive sup hwin.1 htot hlt1 ?_
    have hq : (num : ℚ) * P0 * lden0 < (den : ℚ) * lnum0 * ((P0 : ℚ) - ((leaf6F n : ℚ) + st.2)) := by
      have h' : ((num * P0 * lden0 : ℕ) : ℚ) < ((den * lnum0 * (P0 - (leaf6F n + st.2)) : ℕ) : ℚ) := by
        exact_mod_cast hineq
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hmP.le] using h'
    have hlnum : (lnum0 : ℚ) = (B0 : ℚ) * (3 : ℚ) ^ 8 := by norm_num
    have hlden : (lden0 : ℚ) = ((B0 : ℚ) + 1) * (2 : ℚ) ^ 12 := by norm_num
    have hW : BalanceProfile.target 12 8 = (3 : ℚ) ^ 8 / (2 : ℚ) ^ 12 := rfl
    rw [hW, ← hw]
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h212 : (0 : ℚ) < (2 : ℚ) ^ 12 := by positivity
    have hden_pos : (0 : ℚ) < den * P0 * (2 : ℚ) ^ 12 := by positivity
    rw [← mul_le_mul_iff_of_pos_right hden_pos]
    have lhs_eq : ((B0 : ℚ) + 1) * ((num : ℚ) / den) * (den * P0 * (2 : ℚ) ^ 12) =
        (num : ℚ) * P0 * lden0 := by rw [hlden]; field_simp
    have rhs_eq : (B0 : ℚ) * ((3 : ℚ) ^ 8 / (2 : ℚ) ^ 12) * (1 - ((leaf6F n : ℚ) + st.2) / P0) *
        (den * P0 * (2 : ℚ) ^ 12) =
        (den : ℚ) * lnum0 * ((P0 : ℚ) - ((leaf6F n : ℚ) + st.2)) := by
      rw [hlnum]; field_simp
    rw [Nat.cast_add]
    rw [lhs_eq, rhs_eq]; linarith
  · rw [blt_false hmP, sel_false] at hmc; cases hmc

private def Inv6 (X : Finset ℕ) (H0 num den : ℕ) (topsOldAsc : List ℕ) (H pePrev : ℕ)
    (csPrev : List Cand6) : Prop :=
  let topsAsc := sel (Nat.beq pePrev 0) topsOldAsc (snoc topsOldAsc H)
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧
  H0 ≤ H ∧ H ≤ B0 ∧
  topsAsc.Pairwise (· < ·) ∧
  topsAsc.toFinset = tops (X.filter (· ≤ H)) ∧
  (∀ t ∈ topsAsc, 43 ≤ t) ∧
  6 = spent (X.filter (· ≤ H)) ∧
  (pePrev ≠ 0 →
    pePrev < B0 ∧
    (∀ t ∈ topsOldAsc, t < H) ∧
    topsOldAsc.Pairwise (· < ·) ∧
    Covers topsOldAsc H pePrev csPrev ∧
    ∀ c ∈ csPrev, H < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ topsOldAsc))

set_option maxHeartbeats 800000 in
private theorem runRTL_sound {X : Finset ℕ} (c : BalanceProfile.Data 12 8 B0 X)
    {H0 : ℕ} (hH0 : 43 ≤ H0) (hH0B : H0 ≤ B0) (hsp6 : 6 ≤ spent (X.filter (· ≤ H0)))
    (hmin43 : ∀ t ∈ tops (X.filter (· ≤ H0)), 43 ≤ t)
    (fr : List State)
    (hfr : ∀ st ∈ fr, H4FourCases.Matches X st → False) :
    ∀ f num den topsOldAsc H pePrev csPrev,
      runRTL fr f num den topsOldAsc H pePrev csPrev ≠ 0 →
      Inv6 X H0 num den topsOldAsc H pePrev csPrev → False := by
  have steps := BalanceProfile.steps (s := 12) (v := 8) (bits := 88) (by decide) c
  have c' := c; obtain ⟨hprime, hexcl, hclosed, hunique, _, _, hwin⟩ := c'
  let sup : TernaryPaths.Support X := toSup c
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; exact absurd rfl h
  | succ f ih =>
    intro num den topsOldAsc H pePrev csPrev hrun hI
    classical
    dsimp only [Inv6] at hI
    set topsAsc := sel (Nat.beq pePrev 0) topsOldAsc (snoc topsOldAsc H)
    obtain ⟨hden, hw, hH0H, hHB, hpw, hts, hts43, hspH, hprev⟩ := hI
    have hnd : topsAsc.Nodup := nodup_of_pairwise_lt hpw
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h212 : (0 : ℚ) < 2 ^ 12 := by positivity
    have hupper : weight X < (3 : ℚ) ^ 8 / 2 ^ 12 := hwin.2
    change nodeRTL fr (runRTL fr f) num den topsOldAsc H pePrev csPrev ≠ 0 at hrun
    unfold nodeRTL at hrun
    dsimp only at hrun
    change sel (memState fr (num, den, topsAsc, H, 6)) 1 _ ≠ 0 at hrun
    -- Frontier check
    by_cases h0 : memState fr (num, den, topsAsc, H, 6) = true
    · exact hfr _ ((memState_iff fr _).mp h0) ⟨hden, hw, hnd, hts, hspH⟩
    rw [Bool.eq_false_iff.mpr h0, sel_false] at hrun
    -- Target exceeded check
    by_cases h1 : tnum0 * den ≤ num * tden0
    · have h1q : ((3 ^ 8 * den : ℕ) : ℚ) ≤ ((num * 2 ^ 12 : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ 8 / 2 ^ 12 ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h212 hdq]; linarith
      linarith [SharpCheck.weight_mono' hKX]
    rw [show Nat.mul tnum0 den = tnum0 * den from rfl,
      show Nat.mul num tden0 = num * tden0 from rfl, ble_false h1, sel_false] at hrun
    -- Window check
    by_cases h2 : lnum0 * den ≤ num * lden0
    · rw [show Nat.mul lnum0 den = lnum0 * den from rfl,
        show Nat.mul num lden0 = num * lden0 from rfl, ble_iff.mpr h2, sel_true] at hrun
      exact hrun rfl
    rw [show Nat.mul lnum0 den = lnum0 * den from rfl,
      show Nat.mul num lden0 = num * lden0 from rfl, ble_false h2, sel_false] at hrun
    set D := maxF H (Nat.div (num * tden0) (Nat.sub (tnum0 * den) (num * tden0))) with hDdef
    have hHD : H ≤ D := by rw [hDdef, maxF_eq]; exact le_max_left _ _
    set t := lenL topsAsc with htdef
    have ht_eq : t = topsAsc.length := lenL_eq topsAsc
    set E0 := maxF D (Nat.add (Nat.div (Nat.mul (Nat.mul 2 t) (Nat.mul den lnum0))
      (Nat.sub (Nat.mul den lnum0) (num * lden0))) 1)
    cases hEq : findEnd6 num den t 128 E0 with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0E⟩ := findEnd6_spec 128 E0 E hEq
      have hBm1 : Bm1 + 1 = B0 := rfl
      have hDE : D ≤ E := le_trans (by dsimp only [E0]; rw [maxF_eq]; exact le_max_left _ _) hE0E
      have hDB : D < B0 := lt_of_le_of_lt hDE hEB
      set PE := minF Bm1 (Nat.mul 4 E) with hPEdef
      have hPE_eq : PE = min Bm1 (4 * E) := minF_eq Bm1 (4 * E)
      have hPEB : PE < B0 := by rw [hPE_eq]; have := min_le_left Bm1 (4 * E); omega
      have hEPE : E ≤ PE := by rw [hPE_eq]; exact le_min (by omega) (by omega)
      set peCur := sel (Nat.beq pePrev 0) PE (sel (Nat.blt pePrev PE) (minF Bm1 (Nat.mul 8 PE)) pePrev)
      set allCs := sel (Nat.beq pePrev 0)
        (subsetsAsc0 (Nat.add D 1) (Nat.add PE 1) topsAsc 1 [] 0
          (emitV0 (Nat.add D 1) (Nat.add PE 1) [] 0 1 []))
        (sel (Nat.blt pePrev PE)
          ((fun peNew => (fun D1 N1 =>
            subsetsAsc0H D1 N1 H topsOldAsc H [] 0
              (emitV0 D1 N1 [H] H H
                (subsetsAsc0 (Nat.add (maxF D pePrev) 1) N1 topsOldAsc 1 [] 0
                  (emitV0 (Nat.add (maxF D pePrev) 1) N1 [] 0 1 (filterGt D csPrev)))))
            (Nat.add D 1) (Nat.add peNew 1)) (minF Bm1 (Nat.mul 8 PE)))
          ((fun D1 N1 =>
            subsetsAsc0H D1 N1 H topsOldAsc H [] 0 (emitV0 D1 N1 [H] H H (filterGt D csPrev)))
            (Nat.add D 1) (Nat.add pePrev 1)))
      -- Prove peCur bounds, allCs validity, and allCs Covers topsAsc D peCur!
      have hts_props : ∀ u ∈ topsAsc, 4 ≤ u ∧ u % 3 ≠ 0 := by
        intro u hu
        have huK : u ∈ K := (Finset.mem_filter.mp (hts.symm ▸ List.mem_toFinset.mpr hu)).1
        have hup := hprime u (Finset.mem_filter.mp huK).1
        refine ⟨by omega, fun h0 => ?_⟩
        have := prime_mod_zero hup.1 (by decide) h0; omega
      have hpeCur_bounds : E ≤ peCur ∧ peCur < B0 ∧ peCur ≠ 0 := by
        by_cases hp0 : pePrev = 0
        · have hpe : peCur = PE := by subst hp0; rfl
          rw [hpe]; exact ⟨hEPE, hPEB, by omega⟩
        · obtain ⟨hprevB, _⟩ := hprev hp0
          by_cases hlt : pePrev < PE
          · have hpe : peCur = minF Bm1 (Nat.mul 8 PE) := by
              dsimp only [peCur]; rw [TernaryCheck.beq_false hp0, sel_false, blt_iff.mpr hlt, sel_true]
            rw [hpe, show Nat.mul 8 PE = 8 * PE from rfl, minF_eq]
            refine ⟨le_min (by omega) (by omega), lt_of_le_of_lt (min_le_left _ _) (by omega), ?_⟩
            have : 0 < min Bm1 (8 * PE) := lt_min (by decide) (by omega); omega
          · have hpe : peCur = pePrev := by
              dsimp only [peCur]; rw [TernaryCheck.beq_false hp0, sel_false, blt_false hlt, sel_false]
            rw [hpe]; exact ⟨by omega, hprevB, hp0⟩
      have hallCs_valid : ∀ c ∈ allCs, D < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ topsAsc) := by
        by_cases hp0 : pePrev = 0
        · subst hp0; simp only [allCs, Nat.beq_refl]
          apply subsetsAsc0_valid le_rfl (by omega : D ≤ B0) _ _ _ _ _
            (fun u hu => ⟨by have := hts43 u hu; omega, hu⟩) le_rfl (fun h => absurd rfl h)
          exact emitV0_valid le_rfl (by omega) le_rfl (fun h => absurd rfl h) (fun _ hc => by cases hc)
        · obtain ⟨hprevB, hltH, hpwOld, _, hcsValid⟩ := hprev hp0
          have htopEq : topsAsc = snoc topsOldAsc H := by
            simp only [topsAsc, TernaryCheck.beq_false hp0]
          have hHmem : H ∈ topsAsc := by rw [htopEq, snoc_eq]; simp
          have holdSub : ∀ u ∈ topsOldAsc, u ∈ topsAsc := fun u hu => by
            rw [htopEq, snoc_eq]; exact List.mem_append_left _ hu
          have hfilt : ∀ c ∈ filterGt D csPrev, D < c.1 ∧ (c.2.2 ≠ 0 → c.2.2 ∈ c.2.1 ∧ c.2.2 ∈ topsAsc) := by
            intro c hc; obtain ⟨hc1, hgt⟩ := mem_filterGt.mp hc
            exact ⟨hgt, fun hne => ⟨((hcsValid c hc1).2 hne).1, holdSub _ ((hcsValid c hc1).2 hne).2⟩⟩
          by_cases hlt : pePrev < PE
          · have hcs : allCs =
                subsetsAsc0H (Nat.add D 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) H topsOldAsc H [] 0
                  (emitV0 (Nat.add D 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) [H] H H
                    (subsetsAsc0 (Nat.add (maxF D pePrev) 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) topsOldAsc 1 [] 0
                      (emitV0 (Nat.add (maxF D pePrev) 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) [] 0 1 (filterGt D csPrev)))) := by
              dsimp only [allCs]; rw [TernaryCheck.beq_false hp0, sel_false, blt_iff.mpr hlt, sel_true]
            rw [hcs]
            have hM : D ≤ maxF D pePrev := by rw [maxF_eq]; exact le_max_left _ _
            have hMB : maxF D pePrev ≤ B0 := by rw [maxF_eq]; exact max_le hDB.le hprevB.le
            have hstep1 := emitV0_valid (N1 := Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) (g := []) (mg := 0) (m := 1)
              hM hMB le_rfl (fun h => absurd rfl h) hfilt
            have hstep2 := subsetsAsc0_valid (N1 := Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) hM hMB topsOldAsc 1 [] 0 _
              (fun u hu => ⟨by have := hts43 u (holdSub u hu); omega, holdSub u hu⟩) le_rfl (fun h => absurd rfl h) hstep1
            have hstep3 := emitV0_valid (N1 := Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) (g := [H]) (mg := H) (m := H)
              le_rfl hDB.le (by omega) (fun _ => ⟨List.mem_cons_self, hHmem⟩) hstep2
            exact subsetsAsc0H_valid hDB.le _ _ _ _ _
              (fun u hu => ⟨by have := hts43 u (holdSub u hu); omega, holdSub u hu⟩)
              (by omega) (fun h => absurd rfl h) hstep3
          · have hcs : allCs =
                subsetsAsc0H (Nat.add D 1) (Nat.add pePrev 1) H topsOldAsc H [] 0
                  (emitV0 (Nat.add D 1) (Nat.add pePrev 1) [H] H H (filterGt D csPrev)) := by
              dsimp only [allCs]; rw [TernaryCheck.beq_false hp0, sel_false, blt_false hlt, sel_false]
            rw [hcs]
            apply subsetsAsc0H_valid hDB.le _ _ _ _ _
              (fun u hu => ⟨by have := hts43 u (holdSub u hu); omega, holdSub u hu⟩)
              (by omega) (fun h => absurd rfl h)
            exact emitV0_valid (N1 := Nat.add pePrev 1) (g := [H]) (mg := H) (m := H)
              le_rfl hDB.le (by omega) (fun _ => ⟨List.mem_cons_self, hHmem⟩) hfilt
      have hallCs_cov : Covers topsAsc D peCur allCs := by
        intro r U hrp hr3 hrexcl hDr hrpe hU ⟨a, ha1, hr_eq⟩
        have hrB : r ≤ B0 := le_trans hrpe hpeCur_bounds.2.1.le
        have hr_mod3 : r % 3 ≠ 0 := fun h0 => by have := prime_mod_zero hrp (by decide) h0; omega
        have hk : keepLit r = true := keepLit_of_prime hrp hr3 hrexcl hrB
        by_cases hp0 : pePrev = 0
        · subst hp0
          have hpe : peCur = PE := rfl
          rw [hpe] at hrpe
          have hcs : allCs = subsetsAsc0 (Nat.add D 1) (Nat.add PE 1) topsAsc 1 [] 0
              (emitV0 (Nat.add D 1) (Nat.add PE 1) [] 0 1 []) := rfl
          rw [hcs]
          by_cases hUe : U = ∅
          · subst hUe
            refine ⟨[], 0, subsetsAsc0_subset _ _ _ _ _ _ ?_, by simp, List.nodup_nil, fun ⟨_, hx⟩ => by simp at hx⟩
            exact emitV0_mem (D1 := Nat.add D 1) (N1 := Nat.add PE 1)
              (by show D + 1 ≤ B0 + 1; omega) (by show PE + 1 ≤ B0 + 1; omega)
              (by decide) ha1 (by simpa using hr_eq) (by show D + 1 < r + 1; omega)
              (by show r + 1 ≤ PE + 1; omega) hr_mod3 hk
          · obtain ⟨g', mg', hm, hs, hnd', hm1, hm2⟩ :=
              subsetsAsc0_mem (D1 := Nat.add D 1) (N1 := Nat.add PE 1)
                (by show D + 1 ≤ B0 + 1; omega) (by show PE + 1 ≤ B0 + 1; omega)
                topsAsc 1 [] 0 (emitV0 (Nat.add D 1) (Nat.add PE 1) [] 0 1 []) U r a hpw hts_props
                (fun _ h => by cases h) List.nodup_nil (by decide) le_rfl (fun _ => rfl) (fun h => absurd rfl h)
                hU (Finset.nonempty_iff_ne_empty.mpr hUe) ha1 (by simpa using hr_eq)
                (by show D + 1 < r + 1; omega) (by show r + 1 ≤ PE + 1; omega) hr_mod3 hk
            exact ⟨g', mg', hm, by simpa using hs, hnd', fun _ => ⟨hm1, hm2⟩⟩
        · obtain ⟨hprevB, hltH, hpwOld, hcovPrev, _⟩ := hprev hp0
          have htopEq : topsAsc = snoc topsOldAsc H := by
            dsimp only [topsAsc]; rw [TernaryCheck.beq_false hp0, sel_false]
          have hHprops : 4 ≤ H ∧ H % 3 ≠ 0 := hts_props H (by rw [htopEq, snoc_eq]; simp)
          have holdProps : ∀ u ∈ topsOldAsc, 4 ≤ u ∧ u % 3 ≠ 0 ∧ u < H := fun u hu =>
            let h := hts_props u (by rw [htopEq, snoc_eq]; exact List.mem_append_left _ hu)
            ⟨h.1, h.2, hltH u hu⟩
          have hpe_lt : pePrev < PE → peCur = minF Bm1 (Nat.mul 8 PE) := fun hlt => by
            dsimp only [peCur]; rw [TernaryCheck.beq_false hp0, sel_false, blt_iff.mpr hlt, sel_true]
          have hpe_ge : ¬ pePrev < PE → peCur = pePrev := fun hge => by
            dsimp only [peCur]; rw [TernaryCheck.beq_false hp0, sel_false, blt_false hge, sel_false]
          have hcs_lt : pePrev < PE → allCs =
              subsetsAsc0H (Nat.add D 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) H topsOldAsc H [] 0
                (emitV0 (Nat.add D 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) [H] H H
                  (subsetsAsc0 (Nat.add (maxF D pePrev) 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) topsOldAsc 1 [] 0
                    (emitV0 (Nat.add (maxF D pePrev) 1) (Nat.add (minF Bm1 (Nat.mul 8 PE)) 1) [] 0 1 (filterGt D csPrev)))) :=
            fun hlt => by
              dsimp only [allCs]; rw [TernaryCheck.beq_false hp0, sel_false, blt_iff.mpr hlt, sel_true]
          have hcs_ge : ¬ pePrev < PE → allCs =
              subsetsAsc0H (Nat.add D 1) (Nat.add pePrev 1) H topsOldAsc H [] 0
                (emitV0 (Nat.add D 1) (Nat.add pePrev 1) [H] H H (filterGt D csPrev)) :=
            fun hge => by
              dsimp only [allCs]; rw [TernaryCheck.beq_false hp0, sel_false, blt_false hge, sel_false]
          by_cases hHU : H ∈ U
          · set U' := U.erase H
            have hU' : U' ⊆ topsOldAsc.toFinset := by
              intro x hx
              obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
              have := List.mem_toFinset.mp (hU hxU)
              rw [htopEq, snoc_eq, List.mem_append, List.mem_singleton] at this
              rcases this with hx' | rfl
              · exact List.mem_toFinset.mpr hx'
              · exact absurd rfl hne
            have hprod : ∏ u ∈ U, u = H * ∏ u ∈ U', u := (Finset.mul_prod_erase U id hHU).symm
            by_cases hlt : pePrev < PE
            · rw [hpe_lt hlt] at hrpe
              rw [hcs_lt hlt]
              set peNew := minF Bm1 (Nat.mul 8 PE)
              have hpeNewB : peNew < B0 := by
                dsimp only [peNew]; rw [minF_eq]; have := min_le_left Bm1 (8 * PE); omega
              by_cases hU'e : U' = ∅
              · have hUeq : U = {H} := by
                  ext x; simp only [Finset.mem_singleton]; constructor
                  · intro hx; by_contra hne
                    have : x ∈ U' := Finset.mem_erase.mpr ⟨hne, hx⟩
                    rw [hU'e] at this; exact Finset.notMem_empty x this
                  · rintro rfl; exact hHU
                refine ⟨[H], H, subsetsAsc0H_subset _ _ _ _ _ _ ?_, by simp [hUeq], List.nodup_singleton H,
                  fun _ => ⟨List.mem_cons_self, by omega⟩⟩
                exact emitV0_mem (D1 := Nat.add D 1) (N1 := Nat.add peNew 1)
                  (by show D + 1 ≤ B0 + 1; omega) (by show peNew + 1 ≤ B0 + 1; omega)
                  hHprops.2 ha1 (by rw [hr_eq, hprod, hU'e]; simp)
                  (by show D + 1 < r + 1; omega) (by show r + 1 ≤ peNew + 1; omega) hr_mod3 hk
              · obtain ⟨g', mg', hm, hs, hnd', hm1, hm2⟩ :=
                  subsetsAsc0H_mem (D1 := Nat.add D 1) (N1 := Nat.add peNew 1)
                    (by show D + 1 ≤ B0 + 1; omega) (by show peNew + 1 ≤ B0 + 1; omega)
                    topsOldAsc H [] 0
                    (emitV0 (Nat.add D 1) (Nat.add peNew 1) [H] H H
                      (subsetsAsc0 (Nat.add (maxF D pePrev) 1) (Nat.add peNew 1) topsOldAsc 1 [] 0
                        (emitV0 (Nat.add (maxF D pePrev) 1) (Nat.add peNew 1) [] 0 1 (filterGt D csPrev))))
                    U' r a hpwOld holdProps (fun _ h => by cases h) List.nodup_nil
                    hHprops.2 (by omega) (fun _ => rfl) (fun h => absurd rfl h) hU'
                    (Finset.nonempty_iff_ne_empty.mpr hU'e) ha1 (by rw [hr_eq, hprod])
                    (by show D + 1 < r + 1; omega) (by show r + 1 ≤ peNew + 1; omega) hr_mod3 hk
                refine ⟨g', mg', hm, ?_, hnd', fun _ => ⟨hm1, hm2⟩⟩
                rw [hs]; simp only [List.toFinset_nil, Finset.empty_union, U', Finset.insert_erase hHU]
            · rw [hpe_ge hlt] at hrpe
              rw [hcs_ge hlt]
              by_cases hU'e : U' = ∅
              · have hUeq : U = {H} := by
                  ext x; simp only [Finset.mem_singleton]; constructor
                  · intro hx; by_contra hne
                    have : x ∈ U' := Finset.mem_erase.mpr ⟨hne, hx⟩
                    rw [hU'e] at this; exact Finset.notMem_empty x this
                  · rintro rfl; exact hHU
                refine ⟨[H], H, subsetsAsc0H_subset _ _ _ _ _ _ ?_, by simp [hUeq], List.nodup_singleton H,
                  fun _ => ⟨List.mem_cons_self, by omega⟩⟩
                exact emitV0_mem (D1 := Nat.add D 1) (N1 := Nat.add pePrev 1)
                  (by show D + 1 ≤ B0 + 1; omega) (by show pePrev + 1 ≤ B0 + 1; omega)
                  hHprops.2 ha1 (by rw [hr_eq, hprod, hU'e]; simp)
                  (by show D + 1 < r + 1; omega) (by show r + 1 ≤ pePrev + 1; omega) hr_mod3 hk
              · obtain ⟨g', mg', hm, hs, hnd', hm1, hm2⟩ :=
                  subsetsAsc0H_mem (D1 := Nat.add D 1) (N1 := Nat.add pePrev 1)
                    (by show D + 1 ≤ B0 + 1; omega) (by show pePrev + 1 ≤ B0 + 1; omega)
                    topsOldAsc H [] 0 (emitV0 (Nat.add D 1) (Nat.add pePrev 1) [H] H H (filterGt D csPrev))
                    U' r a hpwOld holdProps
                    (fun _ h => by cases h) List.nodup_nil hHprops.2 (by omega) (fun _ => rfl) (fun h => absurd rfl h)
                    hU' (Finset.nonempty_iff_ne_empty.mpr hU'e) ha1 (by rw [hr_eq, hprod])
                    (by show D + 1 < r + 1; omega) (by show r + 1 ≤ pePrev + 1; omega) hr_mod3 hk
                refine ⟨g', mg', hm, ?_, hnd', fun _ => ⟨hm1, hm2⟩⟩
                rw [hs]; simp only [List.toFinset_nil, Finset.empty_union, U', Finset.insert_erase hHU]
          · -- H ∉ U: U ⊆ topsOldAsc.toFinset
            have hUold : U ⊆ topsOldAsc.toFinset := by
              intro x hx
              have := List.mem_toFinset.mp (hU hx)
              rw [htopEq, snoc_eq, List.mem_append, List.mem_singleton] at this
              rcases this with hx' | rfl
              · exact List.mem_toFinset.mpr hx'
              · exact absurd hx hHU
            by_cases hrprev : r ≤ pePrev
            · obtain ⟨g', mg', hm, hs, hnd', hmg⟩ := hcovPrev r U hrp hr3 hrexcl (by omega) hrprev hUold ⟨a, ha1, hr_eq⟩
              have hmf : (r, g', mg') ∈ filterGt D csPrev := mem_filterGt.mpr ⟨hm, hDr⟩
              refine ⟨g', mg', ?_, hs, hnd', hmg⟩
              by_cases hlt : pePrev < PE
              · rw [hcs_lt hlt]
                exact subsetsAsc0H_subset _ _ _ _ _ _ (emitV0_subset (subsetsAsc0_subset _ _ _ _ _ _ (emitV0_subset hmf)))
              · rw [hcs_ge hlt]
                exact subsetsAsc0H_subset _ _ _ _ _ _ (emitV0_subset hmf)
            · have hlt : pePrev < PE := by
                by_contra hge
                rw [hpe_ge hge] at hrpe; omega
              rw [hpe_lt hlt] at hrpe
              rw [hcs_lt hlt]
              set peNew := minF Bm1 (Nat.mul 8 PE)
              have hM_lt : maxF D pePrev < r := by rw [maxF_eq]; omega
              have hM_B : Nat.add (maxF D pePrev) 1 ≤ B0 + 1 := by show maxF D pePrev + 1 ≤ B0 + 1; rw [maxF_eq]; omega
              have hN_B : Nat.add peNew 1 ≤ B0 + 1 := by
                show peNew + 1 ≤ B0 + 1; dsimp only [peNew]; rw [minF_eq]; have := min_le_left Bm1 (8 * PE); omega
              by_cases hUe : U = ∅
              · subst hUe
                refine ⟨[], 0, subsetsAsc0H_subset _ _ _ _ _ _ (emitV0_subset (subsetsAsc0_subset _ _ _ _ _ _ ?_)),
                  by simp, List.nodup_nil, fun ⟨_, hx⟩ => by simp at hx⟩
                exact emitV0_mem (D1 := Nat.add (maxF D pePrev) 1) (N1 := Nat.add peNew 1)
                  hM_B hN_B (by decide) ha1 (by simpa using hr_eq)
                  (by show maxF D pePrev + 1 < r + 1; omega) (by show r + 1 ≤ peNew + 1; omega) hr_mod3 hk
              · obtain ⟨g', mg', hm, hs, hnd', hm1, hm2⟩ :=
                  subsetsAsc0_mem (D1 := Nat.add (maxF D pePrev) 1) (N1 := Nat.add peNew 1)
                    hM_B hN_B topsOldAsc 1 [] 0
                    (emitV0 (Nat.add (maxF D pePrev) 1) (Nat.add peNew 1) [] 0 1 (filterGt D csPrev))
                    U r a hpwOld
                    (fun u hu => ⟨(holdProps u hu).1, (holdProps u hu).2.1⟩)
                    (fun _ h => by cases h) List.nodup_nil (by decide) le_rfl (fun _ => rfl) (fun h => absurd rfl h)
                    hUold (Finset.nonempty_iff_ne_empty.mpr hUe) ha1 (by simpa using hr_eq)
                    (by show maxF D pePrev + 1 < r + 1; omega) (by show r + 1 ≤ peNew + 1; omega) hr_mod3 hk
                exact ⟨g', mg', subsetsAsc0H_subset _ _ _ _ _ _ (emitV0_subset hm), by simpa using hs, hnd', fun _ => ⟨hm1, hm2⟩⟩
      -- Now splitLoHi, foldUpdHi, rtlSums, loopRTL!
      set lh := splitLoHi E allCs
      obtain ⟨hlo_sort, hlo_mem, hhi_mem⟩ := splitLoHi_spec E allCs
      set base := cdivF twoP0 (peCur + 2)
      set stInit := (initY base topsAsc, t * base)
      have hinit_ok : DualOK (X := X) H0 base topsAsc [] stInit := by
        obtain ⟨h1, h2, h3⟩ := initY_spec base topsAsc
        exact ⟨h1, by dsimp only [stInit]; rw [h2, ht_eq], h3, fun _ hx => by cases hx⟩
      have hhi_ok : DualOK (X := X) H0 base topsAsc lh.2 (foldUpdHi lh.2 stInit) := by
        have := foldUpdHi_ok c hH0 hH0B hsp6 hmin43 hnd lh.2 [] stInit
          (fun cand hc => (hallCs_valid cand (hhi_mem cand |>.mp hc).1).2) hinit_ok
        simpa using this
      obtain ⟨_, hrtl_cov⟩ := rtlSums_spec c hH0 hH0B hsp6 hmin43 hnd hhi_ok lh.1
        (fun cand hc => (hallCs_valid cand (hlo_mem cand |>.mp hc).1).2)
      -- Helper to refute when no unseen prime <= E
      have hcut_forces : ∀ n, H ≤ n → n < B0 → (∀ p ∈ X, H < p → n < p) →
          forcesNext6 num den t n = true → False := by
        intro n hHn hnB hmiss hfn
        have hflt := SharpCheck.filter_shift hHn hmiss
        exact refute_forcesNext6 c hH0 (hH0H.trans hHn) hnB hsp6 hmin43 hden
          (by rw [hflt]; exact hw) hnd (by rw [hflt]; exact hts) (ht_eq ▸ hfn)
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      · have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hltK : ∀ u ∈ K, u < p := fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
        have hmin' : ∀ u ∈ X \ K, p ≤ u := fun u hu => by
          obtain ⟨huX, huK⟩ := Finset.mem_sdiff.mp hu
          exact hpmin u huX (by by_contra h; exact huK (Finset.mem_filter.mpr ⟨huX, by omega⟩))
        -- p > D
        have hpD : D < p := by
          rw [hDdef, maxF_eq]
          refine max_lt hHp ?_
          by_contra hle
          push Not at hle
          have hmul : p * (tnum0 * den - num * tden0) ≤ num * tden0 :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hmq : (p : ℚ) * (3 ^ 8 * den - num * 2 ^ 12) ≤ num * 2 ^ 12 := by
            have : ((p * (tnum0 * den - num * tden0) : ℕ) : ℚ) ≤ ((num * tden0 : ℕ) : ℚ) := by
              exact_mod_cast hmul
            push_cast [Nat.cast_sub (by omega : num * tden0 ≤ tnum0 * den)] at this
            linarith
          have hins := SharpCheck.weight_mono' (Finset.insert_subset hpX hKX)
          rw [SharpCheck.weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ 8 / 2 ^ 12 ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h212 (by positivity)]
            nlinarith
          linarith
        -- p is covered in allCs, hence in lh.1!
        obtain ⟨j, hj, U, hU, hshift⟩ := BalanceProfile.Data.least_shift c hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        have hpB : p < B0 := lt_of_le_of_lt hpE hEB
        have hpv3 := v3_zero_above c hH0B hsp6 hpX (by omega) hpB.le
        rw [hpv3, pow_zero, mul_one] at hshift
        obtain ⟨gp, mgp, hpmem_all, hgp_set, hgp_nd, hmgp⟩ :=
          hallCs_cov p U (hprime p hpX).1 (hprime p hpX).2 (hexcl p hpX) hpD (hpE.trans hpeCur_bounds.1)
            (hts.symm ▸ hU) ⟨j, hj, hshift⟩
        have hpmem_lo : (p, gp, mgp) ∈ lh.1 := (hlo_mem _).mpr ⟨hpmem_all, hpE⟩
        -- Child refutation helper for p with any valid attachment list g'
        have hchild_refute : ∀ (g' : List ℕ) (U' : Finset ℕ) (j' : ℕ),
            g'.toFinset = U' → U' ⊆ tops K → p + 1 = 2 ^ j' * ∏ t ∈ U', t →
            runRTL fr f (num * (p + 1)) (den * p) (removeAsc topsAsc g') p peCur
              (filterDisj p g' allCs) ≠ 0 → False := by
          intro g' U' j' hg'_set hU' hsh' hchild
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, hKdef]; constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          have htopsAsc' : sel (Nat.beq peCur 0) (removeAsc topsAsc g') (snoc (removeAsc topsAsc g') p) =
              snoc (removeAsc topsAsc g') p := by
            rw [TernaryCheck.beq_false hpeCur_bounds.2.2, sel_false]
          have hrem_lt : ∀ u ∈ removeAsc topsAsc g', u < p := by
            intro u hu
            have hu' := (mem_removeAsc.mp hu).1
            have huK : u ∈ K := (Finset.mem_filter.mp (hts.symm ▸ List.mem_toFinset.mpr hu')).1
            exact hltK u huK
          refine ih _ _ _ _ _ _ hchild ?_
          dsimp only [Inv6]
          rw [htopsAsc']
          refine ⟨Nat.mul_pos hden (by omega), ?_, by omega, hpB.le,
            pairwise_snoc (pairwise_removeAsc hpw) hrem_lt, ?_, ?_, ?_, fun _ => ⟨hpeCur_bounds.2.1, hrem_lt, pairwise_removeAsc hpw, ?_, ?_⟩⟩
          · rw [hK', SharpCheck.weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast; field_simp
          · rw [hK']
            have ht := TernarySound.tops_insert steps hKX hpX hpK hltK hU'
              (show p + 1 = 2 ^ j' * 3 ^ 0 * ∏ t ∈ U', t by simpa using hsh')
            change tops (insert p K) = _ at ht
            rw [ht, snoc_eq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
            ext u
            have hm : u ∈ topsAsc ↔ u ∈ tops K := by rw [← List.mem_toFinset, hts]
            simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
              Finset.mem_filter, List.mem_toFinset, mem_removeAsc, hm]
            rw [← List.mem_toFinset, hg'_set]; tauto
          · intro u hu
            rw [snoc_eq, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl
            · exact hts43 u (mem_removeAsc.mp hu).1
            · omega
          · rw [hK']; unfold spent at hspH ⊢; rw [Finset.sum_insert hpK, hpv3]; omega
          · intro r' U'' hrp' hr3' hrexcl' hpr' hrpe' hU'' hex'
            have hU''sub : U'' ⊆ topsAsc.toFinset := fun x hx =>
              List.mem_toFinset.mpr (mem_removeAsc.mp (List.mem_toFinset.mp (hU'' hx))).1
            obtain ⟨g'', mg'', hmem', hset', hnd', hmg'⟩ :=
              hallCs_cov r' U'' hrp' hr3' hrexcl' (by omega) hrpe' hU''sub hex'
            refine ⟨g'', mg'', mem_filterDisj.mpr ⟨hmem', hpr', fun x hxg'' hxg' => ?_⟩, hset', hnd', hmg'⟩
            have hxU'' : x ∈ U'' := hset' ▸ List.mem_toFinset.mpr hxg''
            exact (mem_removeAsc.mp (List.mem_toFinset.mp (hU'' hxU''))).2 hxg'
          · intro x hx
            obtain ⟨hx1, hxgt, hxdisj⟩ := mem_filterDisj.mp hx
            refine ⟨hxgt, fun hne => ⟨((hallCs_valid x hx1).2 hne).1,
              mem_removeAsc.mpr ⟨((hallCs_valid x hx1).2 hne).2, hxdisj _ ((hallCs_valid x hx1).2 hne).1⟩⟩⟩
        -- Apply loopRTL_spec!
        rcases loopRTL_spec lh.1 (rtlSums lh.1 (foldUpdHi lh.2 stInit)).1 1 hrtl_cov hrun with
          ⟨pre, y, rest, hlo_eq, hpre, hcut⟩ | hall
        · rw [hlo_eq, List.mem_append] at hpmem_lo
          rcases hpmem_lo with hp_pre | hp_rest
          · exact hchild_refute gp U j hgp_set hU hshift (hpre _ hp_pre)
          · have hyp : y.1 ≤ p := by
              rw [hlo_eq] at hlo_sort
              have hpw_rest := (List.pairwise_append.mp hlo_sort).2.1
              rcases List.mem_cons.mp hp_rest with heq | hp_tail
              · rw [← heq]
              · exact (List.pairwise_cons.mp hpw_rest).1 _ hp_tail
            have hyD : D < y.1 := (hallCs_valid y ((hlo_mem y).mp (hlo_eq ▸ List.mem_append_right _ List.mem_cons_self)).1).1
            have hmiss : ∀ q ∈ X, H < q → y.1 - 1 < q := fun q hq hHq => by
              have := hpmin q hq hHq; omega
            rcases hcut with hfn | ⟨st, hst, hmc⟩
            · exact hcut_forces (y.1 - 1) (by omega) (by omega) hmiss hfn
            · have hflt := SharpCheck.filter_shift (by omega : H ≤ y.1 - 1) hmiss
              refine refute_dual c hH0 (by omega) (by omega) hpeCur_bounds.2.1 hsp6 hmin43 hden
                (by rw [hflt]; exact hw) hnd (by rw [hflt]; exact hts) hst ?_ hmc
              -- Every bottom q > y.1 - 1 with q <= peCur is in (y :: rest) ++ lh.2!
              intro q hq h0 hqpe
              obtain ⟨hqX, hqn, -⟩ := mem_bottoms hq
              have hba := bottom_attach sup hq h0
              rw [hflt] at hba
              have hqv3 := v3_zero_above c hH0B hsp6 hqX (by omega) (hqpe.trans hpeCur_bounds.2.1.le)
              have hqsh := hba.2.2.2
              rw [hqv3, pow_zero, mul_one] at hqsh
              have hq2 : 1 ≤ (q + 1).factorization 2 :=
                Nat.prime_two.factorization_pos_of_dvd (by omega)
                  (even_iff_two_dvd.mp (((hprime q hqX).1.odd_of_ne_two (by omega)).add_one))
              have hodd_ne : (odd3 (q + 1)).Nonempty := ⟨bigChild q, hba.1⟩
              obtain ⟨gq, mgq, hqmem, hqset, hqnd, hqmg⟩ :=
                hallCs_cov q (odd3 (q + 1)) (hprime q hqX).1 (hprime q hqX).2 (hexcl q hqX)
                  (by omega) hqpe (hts.symm ▸ hba.2.2.1) ⟨(q + 1).factorization 2, hq2, hqsh⟩
              have hmg_mem := hqmg hodd_ne
              have hmg_ts : mgq ∈ topsAsc := List.mem_toFinset.mp (hts.symm ▸ hba.2.2.1 (hqset ▸ List.mem_toFinset.mpr hmg_mem.1))
              have hq_in : (q, gq, mgq) ∈ (y :: rest) ++ lh.2 := by
                by_cases hqE : q ≤ E
                · apply List.mem_append_left
                  have hqlo : (q, gq, mgq) ∈ lh.1 := (hlo_mem _).mpr ⟨hqmem, hqE⟩
                  rw [hlo_eq, List.mem_append] at hqlo
                  rcases hqlo with hq_pre | hq_r
                  · exfalso
                    have hqp_le : q ≤ y.1 := by
                      rw [hlo_eq] at hlo_sort
                      exact (List.pairwise_append.mp hlo_sort).2.2 _ hq_pre y List.mem_cons_self
                    have hpq : p ≤ q := hpmin q hqX (by omega)
                    have heqp : q = p := by omega
                    subst heqp
                    exact hchild_refute gq (odd3 (q + 1)) _ hqset hba.2.2.1 hqsh (hpre _ hq_pre)
                  · exact hq_r
                · exact List.mem_append_right _ ((hhi_mem _).mpr ⟨hqmem, by omega⟩)
              exact ⟨gq, mgq, hq_in, hqset, hqnd, hmg_mem.2, hmg_ts⟩
        · exact hchild_refute gp U j hgp_set hU hshift (hall _ hpmem_lo)
      · push Not at hex
        exact hcut_forces E (hHD.trans hDE) hEB (fun q hq hHq => hex q hq hHq) hfE

/- ## Top-level step theorem connecting `runOf6` to `H4FourCases.Leads` -/

theorem step (s : State) (fr : List State)
    (hH43 : 43 ≤ s.2.2.2.1) (hHB : s.2.2.2.1 ≤ B0) (hsp : s.2.2.2.2 = 6)
    (hpw : s.2.2.1.Pairwise (· < ·)) (hmin : ∀ t ∈ s.2.2.1, 43 ≤ t)
    (verified : runOf6 fr s ≠ 0)
    (childStep : ∀ child ∈ fr, H4FourCases.Leads (fun _ => False) child) :
    H4FourCases.Leads (fun _ => False) s := by
  intro p hp h400 hp3 far T allowed balance hm
  have normalized : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 12) * 3 ^ 8 * (∏ r ∈ T, r) := by
    simpa only [show 3 * 4 = 12 by decide, show (9 : ℕ) ^ 4 = 3 ^ 8 by decide] using balance
  have data := BalanceProfile.extract (s := 12) (v := 8) (B := 2 ^ 88)
    hp h400 hp3 (by omega) far allowed normalized
  change BalanceProfile.Data 12 8 B0 T at data
  obtain ⟨hden, hw, hnd, hts, hspT⟩ := hm
  have hsp6 : 6 ≤ spent (T.filter (· ≤ s.2.2.2.1)) := by
    change s.2.2.2.2 = spent (T.filter (· ≤ s.2.2.2.1)) at hspT; omega
  have hmin43 : ∀ t ∈ tops (T.filter (· ≤ s.2.2.2.1)), 43 ≤ t := fun t ht =>
    hmin t (List.mem_toFinset.mp (hts ▸ ht))
  refine runRTL_sound data hH43 hHB hsp6 hmin43 fr
    (fun child hc hmc => childStep child hc p hp h400 hp3 far T allowed balance hmc)
    96 s.1 s.2.1 s.2.2.1 s.2.2.2.1 0 [] verified ?_
  dsimp only [Inv6]
  refine ⟨hden, hw, le_rfl, hHB, hpw, hts, hmin, by rw [← hsp]; exact hspT, fun h => absurd rfl h⟩

end

end FastRTL6

namespace PublicH4H2H2Window6007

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

private theorem rev_refuted {n d : ℕ} {tops : List ℕ} {H sp : ℕ}
    (h : Refuted (n, d, tops.reverse, H, sp)) : Refuted (n, d, tops, H, sp) := by
  intro p hp h400 hp3 far T allowed balance hm
  apply h p hp h400 hp3 far T allowed balance
  obtain ⟨hd, hw, hnd, hts, hsp⟩ := hm
  exact ⟨hd, hw, List.nodup_reverse.mpr hnd, by simpa using hts, hsp⟩

private theorem reduce_rev_refuted {n1 d1 n2 d2 : ℕ} {tops : List ℕ} {H sp : ℕ}
    (hd2 : 0 < d2) (heq : n1 * d2 = n2 * d1)
    (h : Refuted (n2, d2, tops.reverse, H, sp)) : Refuted (n1, d1, tops, H, sp) :=
  reduce_refuted hd2 heq (rev_refuted h)

private abbrev s6_0 : State := (6885210332023942721568768, 4298436028405657446805597, [43, 73, 191, 1531, 6007, 6143, 8191, 15493], 15493, 6)
private abbrev s6_1 : State := (7570368819743778682397463648002899968, 4726144182181718981663066717117156797, [43, 61, 73, 6007, 16381, 131071, 388111, 1572607, 3135487], 3135487, 6)
private abbrev s6_2 : State := (3696469150265516934764386546876416, 2307688324946080708013190660304561, [43, 61, 73, 1531, 6007, 16381, 131071, 388111, 1572607], 1572607, 6)
private abbrev f6_2 : List State := [(11590234663027725162750516845092439851008, 7235726742920211760926155143906367056207, [43, 61, 73, 6007, 16381, 131071, 388111, 1572607, 3135487], 3135487, 6)]
private abbrev s6_3 : State := (7392938300531033869528773093752832, 4615382240552347165226426727206293, [43, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 499711], 499711, 6)
private abbrev s6_4 : State := (254019425777012879221555290949385242779058176, 158583087336367702033352532144164649009958753, [73, 191, 1531, 6007, 6143, 16381, 131071, 524287, 7995391, 22368223], 22368223, 6)
private abbrev s6_5 : State := (60562950557950229459179709184023199744, 37809160771451274790344799804704331267, [61, 73, 191, 1531, 6007, 6143, 16381, 131071, 524287, 699007], 699007, 6)
private abbrev f6_5 : List State := [(10831242762000858941627323654900072754354928224305152, 6761891975913675076008886859626262027440758521554531, [73, 191, 1531, 6007, 6143, 16381, 131071, 524287, 7995391, 22368223], 22368223, 6)]
private abbrev s6_6 : State := (8128621624864412135089769310380327768929861632, 5074658976141118565148880470808661612699448119, [43, 127, 6007, 6143, 16381, 131071, 524287, 892351, 3135487, 7995391], 7995391, 6)
private abbrev s6_7 : State := (969007208927203671346875346944371195904, 604946615623973469969229145292388803737, [43, 61, 127, 1531, 6007, 6143, 16381, 524287, 892351, 4194271], 4194271, 6)
private abbrev s6_8 : State := (7752057671417629370775002775554969567232, 4839571611189172355442154225600158700853, [43, 61, 73, 191, 1531, 16381, 131071, 1048573, 1572607, 24412447], 24412447, 6)
private abbrev s6_9 : State := (7752057671417629370775002775554969567232, 4839571658079648566128635440354019150581, [43, 73, 127, 191, 1531, 6007, 131071, 1048573, 1572607, 31975711], 31975711, 6)
private abbrev s6_10 : State := (1040463567982644753291490471728681954423022288896, 649556299244505713552761757312237137319748234233, [43, 73, 127, 191, 1531, 16381, 131071, 1048573, 1572607, 31981567, 49209343], 49209343, 6)
private abbrev s6_11 : State := (127009712888506439610777645474692621389529088, 79291542046431016591939459061150409666711617, [43, 73, 127, 191, 1531, 6007, 16381, 131071, 1048573, 1572607, 31981567], 31981567, 6)
private abbrev f6_11 : List State := [(6250064652871747033021983263674192500219094889398272, 3901884689561745821311439876174608483879727643037631, [43, 73, 127, 191, 1531, 16381, 131071, 1048573, 1572607, 31981567, 49209343], 49209343, 6)]
private abbrev s6_12 : State := (8523477548913825818963889944401362570633398590636032, 5321165078332777404659496531679494146398253694924679, [43, 61, 73, 1531, 1048573, 1572607, 33548287, 49209343, 67108351, 99356671], 99356671, 6)
private abbrev s6_13 : State := (4064310812432206067544884655190163884464930816, 2537329297628934961694409014681061526309220153, [43, 61, 73, 127, 191, 1531, 131071, 1048573, 1572607, 33548287, 49209343], 49209343, 6)
private abbrev f6_13 : List State := [(27099452866062534338444760370521120009220105458133155031547904, 16918055031563145168018970969255578539458051577221542887526713, [43, 61, 73, 1531, 1048573, 1572607, 33548287, 49209343, 67108351, 99356671], 99356671, 6)]
private abbrev s6_14 : State := (496131690970728279729600177635518052302848, 309732586571151992720128674572817129229697, [43, 61, 73, 127, 191, 1531, 6007, 131071, 1048573, 1572607, 33548287], 33548287, 6)
private abbrev f6_14 : List State := [(24414315050280261847742122123727314453980839411712, 15241737090857012314898314951189136588539485459071, [43, 61, 73, 127, 191, 1531, 131071, 1048573, 1572607, 33548287, 49209343], 49209343, 6)]
private abbrev s6_15 : State := (242251802231800917836718836736092798976, 151236619044723231107103257408562094211, [43, 61, 73, 127, 191, 1531, 6007, 16381, 131071, 1048573, 1572607], 1572607, 6)
private abbrev f6_15 : List State := [(5913959524890123853041171092440355178176053248, 3692055946888496509070909595013879471135044317, [43, 61, 73, 191, 1531, 16381, 131071, 1048573, 1572607, 24412447], 24412447, 6), (7746173859645023390082584548448323345330470912, 4835898423191166112866943806054790450045709021, [43, 73, 127, 191, 1531, 6007, 131071, 1048573, 1572607, 31975711], 31975711, 6), (7747592486198892816257436373956249904761274368, 4836784064832292012108307002730174989669408637, [43, 73, 127, 191, 1531, 6007, 16381, 131071, 1048573, 1572607, 31981567], 31981567, 6), (8127133229791499950250580509847421214772953088, 5073729500622040792748427818177317393911666557, [43, 61, 73, 127, 191, 1531, 6007, 131071, 1048573, 1572607, 33548287], 33548287, 6)]
private abbrev s6_16 : State := (3785184409871889341198731824001449984, 2363072917981046248409771241079240457, [43, 61, 73, 191, 1531, 6007, 16381, 131071, 1048573, 3120643], 3120643, 6)
private abbrev s6_17 : State := (260115891995661188322872617932170488605755572224, 162389074013346267419793128143092081838483650637, [43, 73, 127, 191, 6007, 6143, 16381, 1048573, 4194271, 7995391, 100335583], 100335583, 6)
private abbrev s6_18 : State := (8128621624864412135089769310380327768929861632, 5074658613493929147681186005387533975932562093, [43, 73, 127, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271, 7995391], 7995391, 6)
private abbrev f6_18 : List State := [(815589997845799712390918896182287448806994721885913088, 509168830510885047993284895981999362407501586284855219, [43, 73, 127, 191, 6007, 6143, 16381, 1048573, 4194271, 7995391, 100335583], 100335583, 6)]
private abbrev s6_19 : State := (127009712888506439610777645474692621389529088, 79291543663348976619613602598926236895131221, [61, 73, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271, 11184127], 11184127, 6)
private abbrev s6_20 : State := (3969053527765826237836801421084144418422784, 2477860857710685392536988305453800990445331, [43, 73, 127, 191, 6007, 16381, 1048573, 3135487, 4194271, 23982271], 23982271, 6)
private abbrev s6_21 : State := (1984526763882913118918400710542072209211392, 1238930429765657193447523937718535062311569, [43, 61, 73, 191, 6143, 16381, 1048573, 3135487, 4194271, 24412447], 24412447, 6)
private abbrev s6_22 : State := (254019425777012879221555290949385242779058176, 158583095203445443537191109456868794855533767, [43, 61, 73, 127, 191, 6007, 16381, 1048573, 3135487, 4194271, 25161727], 25161727, 6)
private abbrev s6_23 : State := (62016461371341034966200022204439756537856, 38716577516112680168931368875973616866503, [43, 61, 73, 127, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271], 4194271, 6)
private abbrev f6_23 : List State := [(495845919116729140240475927933199993904721559552, 309554175423129678008552346328639572531886287673, [43, 73, 127, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271, 7995391], 7995391, 6), (693600042084133666714456721937296405408218349568, 433011119945548761319709883792736179684311597881, [61, 73, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271, 11184127], 11184127, 6), (1487295645084993705320919738912913848904640888832, 928511454183921162347637868784564668542645768313, [43, 73, 127, 191, 6007, 16381, 1048573, 3135487, 4194271, 23982271], 23982271, 6), (1513973638371871706378539799664730925613069631488, 945166396633492450651988089322155495151810562841, [43, 61, 73, 191, 6143, 16381, 1048573, 3135487, 4194271, 24412447], 24412447, 6), (1560441332548190117058014152302073546391754375168, 974175953834765359648964985393545006797543930681, [43, 61, 73, 127, 191, 6007, 16381, 1048573, 3135487, 4194271, 25161727], 25161727, 6)]
private abbrev s6_24 : State := (946296102467972335299682956000362496, 590768418805038263654514643684529539, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 1048573], 1048573, 6)
private abbrev f6_24 : List State := [(1488152821109953038270963814069818064109568, 929046550791734808690935310260796944738173, [43, 61, 73, 127, 191, 1531, 6007, 16381, 131071, 1048573, 1572607], 1572607, 6), (2953053254390063060318943818544795220967424, 1843577330765011022205615541211621314173577, [43, 61, 73, 191, 1531, 6007, 16381, 131071, 1048573, 3120643], 3120643, 6), (12444824760465055455697903561958286816964358701056, 7769244033901654211808087281862331780489713925603, [43, 61, 73, 127, 191, 6007, 6143, 16381, 1048573, 3135487, 4194271], 4194271, 6)]
private abbrev s6_25 : State := (484503604463601835673437673472185597952, 302473267957006113810103737498383151607, [43, 61, 73, 127, 6007, 16381, 131071, 524287, 1169683, 1572607], 1572607, 6)
private abbrev s6_26 : State := (473148051233986167649841478000181248, 295384491103659064401462291126541441, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 524287], 524287, 6)
private abbrev f6_26 : List State := [(330734272996966203076580391853950693801984, 206475826972895411630072951733490353049087, [61, 73, 191, 1531, 6007, 6143, 16381, 131071, 524287, 699007], 699007, 6), (10584690444524412790032995426517262105485718571100143616, 6607970804014007528226151656215274405552316222862358847, [43, 127, 6007, 6143, 16381, 131071, 524287, 892351, 3135487, 7995391], 7995391, 6), (1770882915936931215492283121370676774666619584512, 1105553825392479933431822466738412435029579675361, [43, 61, 127, 1531, 6007, 6143, 16381, 524287, 892351, 4194271], 4194271, 6), (496130744674625811757264877952562051940352, 309732201990037096136634518993430938413693, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 1048573], 1048573, 6), (870334272203587154808467018948220536249967968256, 543345496510497671766110471476379299495801370221, [43, 61, 73, 127, 6007, 16381, 131071, 524287, 1169683, 1572607], 1572607, 6)]
private abbrev s6_27 : State := (902458288639042220401461559296, 563402279865148409938568553343, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071], 131071, 6)
private abbrev f6_27 : List State := [(550813644129396527852459247404351452348416, 343870370374147520807657258198168523335311, [43, 61, 73, 1531, 6007, 16381, 131071, 388111, 1572607], 1572607, 6), (450969236332393066041255158718922752, 281538316673693177078812030359583873, [43, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 499711], 499711, 6), (473148051233986167649841478000181248, 295384491103659064401462291126541441, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071, 524287], 524287, 6)]
private abbrev s6_28 : State := (881306922499064668360802304, 550198929026826717853291981, [43, 61, 73, 127, 191, 6007, 6143, 16381, 195967], 195967, 6)
private abbrev s6_29 : State := (63504856444253219805388822737346310694764544, 39645797760340201687136230461706721333793799, [43, 191, 6007, 6143, 18541, 131071, 195967, 499711, 524287, 1048447], 1048447, 6)
private abbrev s6_30 : State := (496131690970728279729600177635518052302848, 309732603042942775782407048235969398649979, [43, 191, 1531, 6007, 6143, 18541, 131071, 499711, 524221, 1048573], 1048573, 6)
private abbrev s6_31 : State := (63504856444253219805388822737346310694764544, 39645785788529463912616693945713382225329449, [43, 191, 1531, 6007, 18541, 131071, 499711, 524221, 524287, 1572607], 1572607, 6)
private abbrev s6_32 : State := (28878665236449351052846769897472, 18028932383123082886771537010743, [43, 61, 191, 1531, 6007, 6143, 18541, 131071, 262111], 262111, 6)
private abbrev f6_32 : List State := [(4158925498043366959940116529768805701655930490004176896, 2596396972445447485903489727827485046594237432275643183, [43, 191, 1531, 6007, 6143, 18541, 131071, 499711, 524221, 1048573], 1048573, 6), (6237384781261964561525945498979244189603909248202309632, 3893970237309674991120531684879925171322763360928330597, [43, 191, 1531, 6007, 18541, 131071, 499711, 524221, 524287, 1572607], 1572607, 6)]
private abbrev s6_33 : State := (6885210332023942721568768, 4298481635597540717013673, [43, 61, 191, 1531, 6007, 6143, 8191, 18541], 18541, 6)
private abbrev f6_33 : List State := [(48579035756685402824871948255062404693458142535614464, 30327674682526917175277515474912426507382801765612119, [43, 191, 6007, 6143, 18541, 131071, 195967, 499711, 524287, 1048447], 1048447, 6), (236545146951756634473867892230193152, 147674985150161171925545659654995913, [43, 61, 191, 1531, 6007, 6143, 18541, 131071, 262111], 262111, 6)]
private abbrev s6_34 : State := (28878665236449351052846769897472, 18029006924369152259583847158013, [73, 127, 191, 1531, 6007, 6143, 8191, 131071, 167863], 167863, 6)
private abbrev s6_35 : State := (27540841328095770886275072, 17194034461733747117907523, [73, 127, 191, 1531, 6007, 6143, 8191, 20983], 20983, 6)
private abbrev f6_35 : List State := [(605961032656416733141883772758654976, 378302652294037921862847864916586779, [73, 127, 191, 1531, 6007, 6143, 8191, 131071, 167863], 167863, 6)]
private abbrev s6_36 : State := (473148051233986167649841478000181248, 295384444257606143288473755133698791, [43, 73, 127, 191, 6007, 8191, 24571, 48991, 131071, 499711], 499711, 6)
private abbrev s6_37 : State := (3876028835708814685387501387777484783616, 2419786132596691699699965100338188064929, [61, 73, 191, 6007, 8191, 24571, 48991, 131071, 524287, 699007], 699007, 6)
private abbrev s6_38 : State := (992263381941456559459200355271036104605696, 619465163683795988777752432388456164299503, [43, 61, 73, 127, 191, 6007, 8191, 48991, 786271, 4194271, 16777183], 16777183, 6)
private abbrev s6_39 : State := (15876214111063304951347205684336577673691136, 9911442814570245451797879799131166210523567, [43, 61, 73, 127, 191, 6007, 8191, 524287, 786271, 4194271, 25083391], 25083391, 6)
private abbrev s6_40 : State := (127009712888506439610777645474692621389529088, 79291554665247853163068927385301958152739877, [43, 73, 127, 191, 6007, 8191, 48991, 131071, 524287, 786271, 7995391], 7995391, 6)
private abbrev s6_41 : State := (969007208927203671346875346944371195904, 604946629199262305364078451010515864367, [43, 61, 73, 127, 191, 6007, 8191, 48991, 131071, 524287, 786271], 786271, 6)
private abbrev f6_41 : List State := [(68187170102572880780681768933125270494116710440763392, 42568915932460843862127465952829588631292110986875631, [43, 61, 73, 127, 191, 6007, 8191, 48991, 786271, 4194271, 16777183], 16777183, 6), (101945923526469983114633947949966033924999758108164096, 63644341411787958609242881855315765942819772252540687, [43, 61, 73, 127, 191, 6007, 8191, 524287, 786271, 4194271, 25083391], 25083391, 6), (7747592486198892816257436373956249904761274368, 4836784834580119042947204570503419447317132497, [43, 73, 127, 191, 6007, 8191, 48991, 131071, 524287, 786271, 7995391], 7995391, 6)]
private abbrev s6_42 : State := (1016077703108051516886221163797540971116232704, 634332336550782175623519776762929543971024971, [43, 73, 127, 191, 6007, 24571, 48991, 131071, 524287, 2096893, 7995391], 7995391, 6)
private abbrev s6_43 : State := (248065845485364139864800088817759026151424, 154866303241895015591197834977069819707969, [43, 61, 73, 127, 191, 6007, 24571, 48991, 131071, 2096893, 16777183], 16777183, 6)
private abbrev s6_44 : State := (124032922742682069932400044408879513075712, 77433174702246096933752595519210223708139, [43, 61, 73, 127, 191, 6007, 24571, 48991, 524287, 1048447, 4194271], 4194271, 6)
private abbrev s6_45 : State := (3876028835708814685387501387777484783616, 2419787286371838674993553455963718899339, [43, 61, 73, 127, 191, 6007, 24571, 48991, 131071, 524287, 1048447], 1048447, 6)
private abbrev f6_45 : List State := [(64983520795022164612213283151722466751177950618451968, 40568893950839133100843098802653554686855142283972257, [43, 73, 127, 191, 6007, 24571, 48991, 131071, 524287, 2096893, 7995391], 7995391, 6), (136358603223695991363199064996506455420621614833729536, 85128014117235935002328481859010969267403735050511041, [43, 61, 73, 127, 191, 6007, 24571, 48991, 131071, 2096893, 16777183], 16777183, 6), (16257119216806081588109606220716246658346647552, 10149243641398098171203886447298403231649486869, [43, 61, 73, 127, 191, 6007, 24571, 48991, 524287, 1048447, 4194271], 4194271, 6)]
private abbrev s6_46 : State := (30281475278975114729589854592011599872, 18904606205818444410515931046394163467, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991, 131071, 524287], 524287, 6)
private abbrev f6_46 : List State := [(21166993471805836996901145078652844403326976, 13214452070110533372061509412946845022577269, [61, 73, 191, 6007, 8191, 24571, 48991, 131071, 524287, 699007], 699007, 6), (23809476130550321408664074149770144654557184, 14864143626055074105100771619779385303361557, [43, 61, 73, 127, 191, 6007, 8191, 48991, 131071, 524287, 786271], 786271, 6), (31748552193290901088009023867285377862598656, 19820477662671730586872196357798821504485749, [43, 61, 73, 127, 191, 6007, 24571, 48991, 131071, 524287, 1048447], 1048447, 6)]
private abbrev s6_47 : State := (57757330472898702105693539794944, 36057743575214423417929361297141, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991, 131071], 131071, 6)
private abbrev f6_47 : List State := [(28862031125273156226640330158011056128, 18018451099713974740596899063155626251, [43, 73, 127, 191, 6007, 8191, 24571, 48991, 131071, 499711], 499711, 6), (30281475278975114729589854592011599872, 18904606205818444410515931046394163467, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991, 131071, 524287], 524287, 6)]
private abbrev s6_48 : State := (14100910759985034693772836864, 8803193630089550183642755691, [43, 61, 73, 127, 191, 6007, 24571, 48991, 262111], 262111, 6)
private abbrev s6_49 : State := (440653461249532334180401152, 275100850494880052932604171, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991], 48991, 6)
private abbrev f6_49 : List State := [(57757330472898702105693539794944, 36057743575214423417929361297141, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991, 131071], 131071, 6), (115500560035037419176693306753024, 72106959024063505554217811864981, [43, 61, 73, 127, 191, 6007, 24571, 48991, 262111], 262111, 6)]
private abbrev s6_50 : State := (1804916577278084440802923118592, 1126827486959916765382414160681, [43, 61, 73, 127, 191, 1531, 6007, 8191, 24571, 131071], 131071, 6)
private abbrev s6_51 : State := (13770420664047885443137536, 8597077057166854341405911, [43, 61, 73, 127, 191, 1531, 6007, 8191, 24571], 24571, 6)
private abbrev f6_51 : List State := [(674640449173034003630194163712, 421179402107661361039816985801, [43, 61, 73, 127, 191, 6007, 8191, 24571, 48991], 48991, 6), (1804916577278084440802923118592, 1126827486959916765382414160681, [43, 61, 73, 127, 191, 1531, 6007, 8191, 24571, 131071], 131071, 6)]
private abbrev s6_52 : State := (15504115342835258741550005551109939134464, 9679148385552130925993310416795773522777, [61, 127, 191, 6007, 6143, 25111, 48991, 131071, 1048447, 1048573], 1048573, 6)
private abbrev s6_53 : State := (115514660945797404211387079589888, 72115550263333291294513895510797, [61, 127, 191, 6007, 6143, 8191, 25111, 48991, 131071], 131071, 6)
private abbrev f6_53 : List State := [(66581412735055626634915948385229795613793046233088, 41566471825824410817128122562976551394660291326809, [61, 127, 191, 6007, 6143, 25111, 48991, 131071, 1048447, 1048573], 1048573, 6)]
private abbrev s6_54 : State := (1938014417854407342693750693888742391808, 1209893055019142389954569588640805336747, [61, 1531, 6007, 6143, 8191, 50221, 388111, 524287, 4194271], 4194271, 6)
private abbrev s6_55 : State := (60562950557950229459179709184023199744, 37809166983824843982121181619580374347, [61, 1531, 6007, 6143, 8191, 50221, 131071, 388111, 524287], 524287, 6)
private abbrev f6_55 : List State := [(254017487762595024814212597198691354036666368, 158581892614414012193735390552738996292766037, [61, 1531, 6007, 6143, 8191, 50221, 388111, 524287, 4194271], 4194271, 6)]
private abbrev s6_56 : State := (115514660945797404211387079589888, 72115400503588385716451450483381, [61, 1531, 6007, 6143, 8191, 50221, 131071, 388111], 388111, 6)
private abbrev f6_56 : List State := [(60562950557950229459179709184023199744, 37809166983824843982121181619580374347, [61, 1531, 6007, 6143, 8191, 50221, 131071, 388111, 524287], 524287, 6)]
private abbrev s6_57 : State := (3969053527765826237836801421084144418422784, 2477860629911783602787418982150250952011863, [127, 191, 1531, 6007, 6143, 50221, 131071, 499711, 524287, 1048447], 1048447, 6)
private abbrev s6_58 : State := (62016461371341034966200022204439756537856, 38716572346808950348709824938196763586181, [127, 191, 1531, 6007, 6143, 8191, 50221, 131071, 499711, 1048573], 1048573, 6)
private abbrev s6_59 : State := (1938014417854407342693750693888742391808, 1209893576042575335863623411321597087213, [61, 127, 191, 1531, 6007, 6143, 50221, 131071, 1048573, 2096893], 2096893, 6)
private abbrev s6_60 : State := (3785184409871889341198731824001449984, 2363079025141362240375339793373960389, [61, 127, 191, 1531, 6007, 6143, 8191, 50221, 131071, 524287], 524287, 6)
private abbrev f6_60 : List State := [(8725885304728858322312215167081127940236809742992801792, 5447530461184048858369482533415041917107582606216682387, [61, 127, 191, 1531, 6007, 6143, 50221, 131071, 1048573, 2096893], 2096893, 6)]
private abbrev s6_61 : State := (27540841328095770886275072, 17194169162044658171777887, [61, 127, 191, 1531, 6007, 6143, 8191, 25111], 25111, 6)
private abbrev f6_61 : List State := [(176852945908015825847633618852118528, 110408907453163268971900774027030207, [61, 127, 191, 6007, 6143, 8191, 25111, 48991, 131071], 131071, 6), (70362004607547595896259483159544752766976, 43926754413360312133527030733999989318787, [61, 1531, 6007, 6143, 8191, 50221, 131071, 388111], 388111, 6), (49798667818669462374892206590172764706785900441370624, 31089063815018476560278130417944265369857012404264243, [127, 191, 1531, 6007, 6143, 50221, 131071, 499711, 524287, 1048447], 1048447, 6), (49804652504743690521885892894148128070875540579418112, 31092800028714249763927523324245357344402794864954137, [127, 191, 1531, 6007, 6143, 8191, 50221, 131071, 499711, 1048573], 1048573, 6), (95049765716293013246841354832500410548224, 59339277400324747218065157551413519328179, [61, 127, 191, 1531, 6007, 6143, 8191, 50221, 131071, 524287], 524287, 6)]
private abbrev s6_62 : State := (15140737639487557364794927296005799936, 9452339939974210188836282132034025693, [43, 127, 191, 6007, 6143, 8191, 31231, 48991, 131071, 149503], 149503, 6)
private abbrev s6_63 : State := (1762613844998129336721604608, 1100435413515678702678020473, [43, 73, 127, 191, 1531, 6007, 6143, 8191, 31231], 31231, 6)
private abbrev f6_63 : List State := [(1692174260802047873761575459383496218247168, 1056421868711337653334909399922518813526759, [43, 127, 191, 6007, 6143, 8191, 31231, 48991, 131071, 149503], 149503, 6)]
private abbrev s6_64 : State := (420239888429195722752, 262404680268360436693, [43, 61, 73, 127, 191, 1531, 6007, 6143], 6143, 6)
private abbrev f6_64 : List State := [(53339724442189484263993245696, 33299983912058628240402959959, [43, 73, 191, 1531, 6007, 6143, 8191, 15493], 15493, 6), (7392035842242394827308371632193536, 4614828074375430625806815020432513, [43, 61, 73, 127, 191, 1531, 6007, 6143, 16381, 131071], 131071, 6), (11051959838352643047469840789929984, 6899726203745527335928497677664001, [43, 61, 73, 127, 191, 6007, 6143, 16381, 195967], 195967, 6), (63832784988193972971664048128, 39851223243624799987433762383, [43, 61, 191, 1531, 6007, 6143, 8191, 18541], 18541, 6), (72239626803595207034699513856, 45099952393127618690271432829, [73, 127, 191, 1531, 6007, 6143, 8191, 20983], 20983, 6), (84591694139246160277193883648, 52811844362175986219256511273, [43, 61, 73, 127, 191, 1531, 6007, 8191, 24571], 24571, 6), (86450700928892624812017451008, 53972496999658182001210787293, [61, 127, 191, 1531, 6007, 6143, 8191, 25111], 25111, 6), (107519444544885889540017881088, 67126560224456400863359248853, [43, 73, 127, 191, 1531, 6007, 6143, 8191, 31231], 31231, 6)]
private abbrev s6_65 : State := (13447676429734263128064, 8395496925387274794283, [61, 127, 191, 6007, 6277, 8191, 18371], 18371, 6)
private abbrev s6_66 : State := (13447676429734263128064, 8396321862218669948071, [43, 61, 73, 127, 191, 6007, 16381, 18371], 18371, 6)
private abbrev s6_67 : State := (53790705718937052512256, 33581415219679652482357, [191, 1531, 6277, 8191, 15493, 144167], 144167, 6)
private abbrev s6_68 : State := (53790705718937052512256, 33581532712010064591673, [61, 127, 191, 1531, 6277, 16381, 144167], 144167, 6)
private abbrev s6_69 : State := (860651291502992840196096, 537339890756318665178971, [43, 61, 127, 191, 6007, 8191, 9343, 18371], 18371, 6)
private abbrev s6_70 : State := (1721302583005985680392192, 1074610420483754366802349, [43, 191, 6007, 8191, 9343, 15493, 18371], 18371, 6)
private abbrev s6_71 : State := (1848234575132758467382193273438208, 1153847077736512837775864262663781, [43, 127, 191, 6007, 9343, 16381, 18371, 131071, 499711], 499711, 6)
private abbrev s6_72 : State := (1721302583005985680392192, 1074614180256288127737361, [43, 61, 127, 191, 6007, 9343, 16381, 18371], 18371, 6)
private abbrev f6_72 : List State := [(112742309083098266510313789679730688, 70384671741927283104327720022490641, [43, 127, 191, 6007, 9343, 16381, 18371, 131071, 499711], 499711, 6)]
private abbrev s6_73 : State := (3442605166011971360784384, 2149292459391776865565541, [1531, 6007, 15493, 16381, 25111, 36671], 36671, 6)
private abbrev s6_74 : State := (6885210332023942721568768, 4298451703333177400813119, [127, 191, 1531, 6007, 9343, 16381, 125897], 125897, 6)
private abbrev s6_75 : State := (27540841328095770886275072, 17193824120513687577888721, [127, 191, 1531, 9343, 16381, 20983, 144167], 144167, 6)
private abbrev s6_76 : State := (27540841328095770886275072, 17194233768438244497416309, [43, 1531, 6007, 8191, 9343, 15493, 36671], 36671, 6)
private abbrev s6_77 : State := (27540841328095770886275072, 17194293926432834329511801, [43, 61, 127, 1531, 6007, 9343, 16381, 36671], 36671, 6)
private abbrev s6_78 : State := (110163365312383083545100288, 68775576841117876200596513, [127, 1531, 6007, 6277, 8191, 31231, 36671], 36671, 6)
private abbrev s6_79 : State := (110163365312383083545100288, 68776727894997824321792929, [191, 1531, 6007, 8191, 9343, 15493, 33023], 33023, 6)
private abbrev s6_80 : State := (110163365312383083545100288, 68776968526251320966584981, [61, 127, 191, 1531, 6007, 9343, 16381, 33023], 33023, 6)
private abbrev s6_81 : State := (7050455379992517346886418432, 4401565074095871176095171783, [61, 127, 191, 1531, 6277, 16381, 131071, 144167], 144167, 6)
private abbrev s6_82 : State := (7050455379992517346886418432, 4401584409225990872107293829, [61, 127, 191, 1531, 6007, 6277, 131071, 393143], 393143, 6)
private abbrev s6_83 : State := (14100910759985034693772836864, 8803196616662686048278410771, [43, 127, 1531, 6007, 9343, 16381, 31231, 36671], 36671, 6)
private abbrev s6_84 : State := (112807286079880277550182694912, 70425169091359547485857027467, [61, 1531, 6007, 6277, 131071, 388111, 393143], 393143, 6)
private abbrev s6_85 : State := (451229144319521110200730779648, 281700674634153600352462630039, [61, 191, 1531, 6007, 6277, 16381, 131071, 195071], 195071, 6)
private abbrev s6_86 : State := (1804916577278084440802923118592, 1126805468354424511572450521629, [127, 191, 1531, 6007, 6277, 16381, 131071, 374783], 374783, 6)
private abbrev s6_87 : State := (28878665236449351052846769897472, 18028865565197395412756327372413, [127, 191, 1531, 6007, 9343, 131071, 167863, 393143], 393143, 6)
private abbrev s6_88 : State := (57757330472898702105693539794944, 36057931681886584791954114882403, [127, 191, 6277, 8191, 31231, 48991, 131071, 144167], 144167, 6)
private abbrev s6_89 : State := (3696469150265516934764386546876416, 2307689170373656348180009407106307, [1531, 6007, 16381, 131071, 167863, 776221, 896927], 896927, 6)
private abbrev s6_90 : State := (3696469150265516934764386546876416, 2307697234722709241232302443119061, [43, 127, 191, 6007, 9343, 16381, 48991, 131071, 374771], 374771, 6)
private abbrev s6_91 : State := (7392938300531033869528773093752832, 4615395044948472283092877695696763, [43, 127, 191, 6007, 9343, 31231, 48991, 131071, 393143], 393143, 6)
private abbrev s6_92 : State := (14785876601062067739057546187505664, 9230752874935939695739932180694721, [1531, 6277, 16381, 131071, 499711, 776221, 1153343], 1153343, 6)
private abbrev s6_93 : State := (59143506404248270956230184750022656, 36923005895784302260704387508290623, [61, 1531, 6007, 6277, 16381, 131071, 776221, 6291437], 6291437, 6)
private abbrev s6_94 : State := (59143506404248270956230184750022656, 36923011889288928528753978667624819, [127, 191, 6007, 16381, 131071, 167863, 195967, 3587711], 3587711, 6)
private abbrev s6_95 : State := (118287012808496541912460369500045312, 73846019930748775642086729369166621, [191, 1531, 6007, 8191, 15493, 131071, 1048573, 2410367], 2410367, 6)
private abbrev s6_96 : State := (236574025616993083824920739000090624, 147692122067952568985102231842532879, [61, 1531, 6277, 16381, 131071, 388111, 524287, 576671], 576671, 6)
private abbrev s6_97 : State := (473148051233986167649841478000181248, 295384004211149195561779365594977137, [61, 191, 6007, 6277, 131071, 195967, 524287, 49929287], 49929287, 6)
private abbrev s6_98 : State := (946296102467972335299682956000362496, 590768239412448154895298504968698877, [61, 1531, 6277, 16381, 131071, 524287, 776221, 1153343], 1153343, 6)
private abbrev s6_99 : State := (946296102467972335299682956000362496, 590768437092676846929615226564656653, [61, 1531, 6277, 16381, 131071, 388111, 1048573, 1153343], 1153343, 6)
private abbrev s6_100 : State := (3785184409871889341198731824001449984, 2363072996794164249973752544290030881, [61, 6007, 6277, 16381, 131071, 524287, 776221, 1175807], 1175807, 6)
private abbrev s6_101 : State := (121125901115900458918359418368046399488, 75618312096148465840136036431622808221, [1531, 6007, 9343, 16381, 131071, 167863, 388111, 6291437], 6291437, 6)
private abbrev s6_102 : State := (242251802231800917836718836736092798976, 151236608917448320223681808695315481521, [61, 127, 6007, 6277, 195967, 524287, 67108351, 75090503], 75090503, 6)
private abbrev s6_103 : State := (969007208927203671346875346944371195904, 604946449146764757622064306657917029053, [61, 1531, 6007, 16381, 776221, 1048573, 4194271, 19282943], 19282943, 6)
private abbrev s6_104 : State := (969007208927203671346875346944371195904, 604946495381114994671476076713783615919, [1531, 6007, 16381, 131071, 167863, 388111, 524287, 896927], 896927, 6)
private abbrev s6_105 : State := (1938014417854407342693750693888742391808, 1209893290661993625971681376281997008279, [1531, 9343, 16381, 131071, 167863, 388111, 524287, 1153343], 1153343, 6)
private abbrev s6_106 : State := (1938014417854407342693750693888742391808, 1209894423584473980353779295775166311833, [61, 1531, 6007, 6277, 16381, 131071, 388111, 524287, 786431], 786431, 6)
private abbrev s6_107 : State := (3876028835708814685387501387777484783616, 2419785729563767316755816309332091090409, [61, 127, 6277, 131071, 195967, 524287, 49209343, 75090503], 75090503, 6)
private abbrev s6_108 : State := (3876028835708814685387501387777484783616, 2419785729776182528978026695316276451163, [61, 1531, 6007, 6277, 16381, 131071, 524287, 776221, 786431], 786431, 6)
private abbrev s6_109 : State := (7752057671417629370775002775554969567232, 4839571525013216560822382469302601274261, [61, 191, 6007, 6277, 16381, 131071, 195967, 524287, 49938431], 49938431, 6)
private abbrev s6_110 : State := (7752057671417629370775002775554969567232, 4839573242815643385162914126143678899587, [6007, 9343, 16381, 131071, 167863, 388111, 524287, 1175807], 1175807, 6)
private abbrev s6_111 : State := (62016461371341034966200022204439756537856, 38716571718767305602738137928931833810881, [43, 6007, 9343, 16381, 31231, 48991, 131071, 776221, 6291437], 6291437, 6)
private abbrev s6_112 : State := (62016461371341034966200022204439756537856, 38716613020445636555294300002028270678513, [43, 6007, 9343, 16381, 48991, 131071, 388111, 524287, 749543], 749543, 6)
private abbrev s6_113 : State := (248065845485364139864800088817759026151424, 154866390143866672298732023744803438192113, [43, 9343, 16381, 31231, 48991, 131071, 388111, 524287, 576671], 576671, 6)
private abbrev s6_114 : State := (248065845485364139864800088817759026151424, 154866486032859388470979479303717063854969, [43, 6007, 16381, 31231, 48991, 131071, 388111, 524287, 896927], 896927, 6)
private abbrev s6_115 : State := (496131690970728279729600177635518052302848, 309732573039445280804543448664455691857659, [43, 6007, 16381, 31231, 48991, 131071, 524287, 776221, 896927], 896927, 6)
private abbrev s6_116 : State := (992263381941456559459200355271036104605696, 619465307920895644972858849371300854852237, [6007, 9343, 16381, 131071, 167863, 3104887, 3135487, 3145721], 3145721, 6)
private abbrev s6_117 : State := (992263381941456559459200355271036104605696, 619466301331226725257749507243976000891421, [127, 191, 1531, 6007, 6277, 16381, 131071, 499711, 524287, 786431], 786431, 6)
private abbrev s6_118 : State := (3969053527765826237836801421084144418422784, 2477860777233594361029808771356107520347537, [43, 6007, 9343, 16381, 48991, 131071, 776221, 1048573, 11992703], 11992703, 6)
private abbrev s6_119 : State := (31752428222126609902694411368673155347382272, 19822894796976210262757539590786754424811701, [6007, 9343, 16381, 31231, 48991, 131071, 388111, 524287, 528383], 528383, 6)
private abbrev s6_120 : State := (63504856444253219805388822737346310694764544, 39645769277751731111404151004429294069298637, [1531, 6007, 6277, 16381, 131071, 16777183, 63963007, 298069103], 298069103, 6)
private abbrev s6_121 : State := (2032155406216103033772442327595081942232465408, 1268664673665731759937791171380863798936521549, [6007, 9343, 16381, 31231, 48991, 131071, 776221, 1048573, 8454143], 8454143, 6)

private abbrev s5_0 : State := (2241279404955710521344, 1399235339742213352997, [15493, 8191, 6277, 6007, 1531, 191], 15493, 5)
private abbrev f5_0 : List State := [(389276585540328277550043954863529000003698688, 243023522294241697894188725332007477427472879, [2410367, 1048573, 131071, 15493, 8191, 6007, 1531, 191], 2410367, 6), (323120769253654874441121792, 201723561224615672461518499, [144167, 15493, 8191, 6277, 1531, 191], 144167, 6)]
private abbrev s5_1 : State := (40375300371966819639453139456015466496, 25206101446182776657530958718328859399, [33548287, 524287, 195967, 131071, 6277, 6007, 191, 127, 61], 33548287, 5)
private abbrev s5_2 : State := (161501201487867278557812557824061865984, 100824406741195458917266969831927693613, [49209343, 524287, 195967, 131071, 16381, 6277, 191, 127, 61], 49209343, 5)
private abbrev f5_2 : List State := [(12127206616329503832014538104537948843919015936, 7570955416872957831413412149965275973030057339, [75090503, 49209343, 524287, 195967, 131071, 6277, 127, 61], 75090503, 6)]
private abbrev s5_3 : State := (10093825092991704909863284864003866624, 6301525455479419259111490520624837397, [67108351, 524287, 195967, 16381, 6277, 6007, 191, 127, 61], 67108351, 5)
private abbrev f5_3 : List State := [(757950413520593989500908631533621802744938496, 473184716119253698314569156273450914433940691, [75090503, 67108351, 524287, 195967, 6277, 6007, 127, 61], 75090503, 6)]
private abbrev s5_4 : State := (19714502134749423652076728250007552, 12307667088633171178815020712233237, [524287, 195967, 131071, 16381, 6277, 6007, 191, 127, 61], 524287, 5)
private abbrev f5_4 : List State := [(661387795393188472513881877428989356670976, 412901147789920064427014634764945045815019, [33548287, 524287, 195967, 131071, 6277, 6007, 191, 127, 61], 33548287, 5), (970137717337618742296780034849139628965888, 605652211294361121716022687780389655533291, [49209343, 524287, 195967, 131071, 16381, 6277, 191, 127, 61], 49209343, 5), (984331054862518781358550762892363065982976, 614513042368820041507183489052037701112019, [49929287, 524287, 195967, 131071, 6277, 6007, 191, 61], 49929287, 6), (984511324270038930088425352495481135038464, 614625583676678503224442573601430361831147, [49938431, 524287, 195967, 131071, 16381, 6277, 6007, 191, 61], 49938431, 6), (1323007748763515754240690610409850802274304, 825947242975142961711002174028818062462187, [67108351, 524287, 195967, 16381, 6277, 6007, 191, 127, 61], 67108351, 5)]
private abbrev s5_5 : State := (315432034155990778433227652000120832, 196922682460568512990662143890159567, [4194271, 1048573, 776221, 16381, 6277, 6007, 1531, 61], 4194271, 5)
private abbrev f5_5 : List State := [(6082458250436057445044336552769817996689408, 3797248861294242383593697652891745191365681, [19282943, 4194271, 1048573, 776221, 16381, 6007, 1531, 61], 19282943, 6)]
private abbrev s5_6 : State := (2464312766843677956509591031250944, 1538462272703484451088244608586343, [524287, 388111, 131071, 16381, 6277, 6007, 1531, 61], 524287, 5)
private abbrev f5_6 : List State := [(1421100171881277454536298879173544378368, 887186577262191081893509106678095004153, [576671, 524287, 388111, 131071, 16381, 6277, 1531, 61], 576671, 6), (1504329427455783776360428551111707396853989376, 939145459369163977504190918745895369737323093, [786431, 776221, 524287, 131071, 16381, 6277, 6007, 1531, 61], 786431, 6), (8412739682413629955505111065675157501456620091080704, 5252032405447110126481814998326952666706247312169249, [4194271, 1048573, 776221, 16381, 6277, 6007, 1531, 61], 4194271, 5), (12619169696682771937538425012209313454313224080982016, 7878086800025308377265648954878959443623064048778003, [6291437, 776221, 131071, 16381, 6277, 6007, 1531, 61], 6291437, 6), (2206178435236057896630149977179693928931131392, 1377306898564794227728327172757873485937041429, [1153343, 776221, 524287, 131071, 16381, 6277, 1531, 61], 1153343, 6), (2249148782651176720320132921632835961507282944, 1404133109127791998150213065860647656316616021, [1175807, 776221, 524287, 131071, 16381, 6277, 6007, 61], 1175807, 6), (1938014417854407342693750693888742391808, 1209894423584473980353779295775166311833, [786431, 524287, 388111, 131071, 16381, 6277, 6007, 1531, 61], 786431, 6), (2980257383260477251225890121861040246005694464, 1860561394949095654139446379987454184786885877, [1153343, 1048573, 388111, 131071, 16381, 6277, 1531, 61], 1153343, 6)]
private abbrev s5_7 : State := (2241279404955710521344, 1399240235289937766633, [16381, 6277, 6007, 1531, 191, 127, 61], 16381, 5)
private abbrev f5_7 : List State := [(42352085467615051702746715521024, 26440201400093898154803696900481, [144167, 131071, 16381, 6277, 1531, 191, 127, 61], 144167, 6), (57306101328579180995492809015296, 35775985678537507244762754014953, [195071, 131071, 16381, 6277, 6007, 1531, 191, 61], 195071, 6), (30182902768301367611329470950761562112, 18843038312697385074765796710429085847, [524287, 195967, 131071, 16381, 6277, 6007, 191, 127, 61], 524287, 5), (110099911213963150888978310234112, 68735133569619895205919481819369, [374783, 131071, 16381, 6277, 6007, 1531, 191, 127], 374783, 6), (44824416989980003175612257888899170304, 27983716793839047048852791965989038239, [393143, 388111, 131071, 6277, 6007, 1531, 61], 393143, 6), (184221085163175552961746429363887299811839608980316738254917174735135485330456576, 115008316645635659991745334500186045160331180858906912311356678283663728949973373, [298069103, 63963007, 16777183, 131071, 16381, 6277, 6007, 1531], 298069103, 6), (51006742008043506879875162934114343338734839136256, 31843267946524297331953331613180410191653668029909, [1153343, 776221, 499711, 131071, 16381, 6277, 1531], 1153343, 6), (59776834785327096191053149645054148608, 37318479348968422330047549470478922151, [524287, 388111, 131071, 16381, 6277, 6007, 1531, 61], 524287, 5), (115493509579657426659346420334592, 72102354207530956475989580212849, [393143, 131071, 6277, 6007, 1531, 191, 127, 61], 393143, 6), (60528066298428850127011221671533202380947456, 37787444381204830240722719941882536054376681, [786431, 524287, 499711, 131071, 16381, 6277, 6007, 1531, 191, 127], 786431, 6), (323120769253654874441121792, 201724267001044458002179711, [144167, 16381, 6277, 1531, 191, 127, 61], 144167, 6)]
private abbrev s5_8 : State := (20187650185983409819726569728007733248, 12603054019231963265528839298433096109, [1048573, 388111, 167863, 131071, 16381, 9343, 6007, 1531], 1048573, 5)
private abbrev f5_8 : List State := [(127009349510803091909400890396437517250330624, 79291320369594685271388964129216022884718633, [6291437, 388111, 167863, 131071, 16381, 9343, 6007, 1531], 6291437, 6)]
private abbrev s5_9 : State := (1147535055337323786928128, 716414307656576895408641, [20983, 16381, 9343, 6007, 1531, 191, 127], 20983, 5)
private abbrev f5_9 : List State := [(144472368396858390126677458944, 90194412091040061401261675977, [125897, 16381, 9343, 6007, 1531, 191, 127], 125897, 6), (17751546273658323464779803353255071084166774784, 11082206550886347799303868486960837547129159241, [3587711, 195967, 167863, 131071, 16381, 6007, 191, 127], 3587711, 6), (4608058943447922363318172368370644624549294932754432, 2876788823309821086219333832659537663563697101725927, [896927, 524287, 388111, 167863, 131071, 16381, 6007, 1531], 896927, 6), (5387155712127352189020734410110823072244541796909056, 3363175695262210888779427461670023743845348128719573, [1048573, 388111, 167863, 131071, 16381, 9343, 6007, 1531], 1048573, 5), (5925422256939242135599328142310277696600152983207936, 3699213260212502222637366408371081646006358495614343, [1153343, 524287, 388111, 167863, 131071, 16381, 9343, 1531], 1153343, 6), (6040833344680525859565554443733667490257921902641152, 3771263922224942277269271920432669550121514903764807, [1175807, 524287, 388111, 167863, 131071, 16381, 9343, 6007], 1175807, 6), (157337362366093462757275886852294278414811184375978454521628065792, 98224966676563352801758873462536797984414754454602975031691430649, [3145721, 3135487, 3104887, 167863, 131071, 16381, 9343, 6007], 3145721, 6), (6822350939180437455557934555285260222925000784478208, 4259163201106212119251969869405152110864996706000341, [896927, 776221, 167863, 131071, 16381, 6007, 1531], 896927, 6), (9926247675944762505597198081559527161856, 6196927158897469744301231228659756957999, [393143, 167863, 131071, 9343, 6007, 1531, 191, 127], 393143, 6), (165437833857871295713854357504, 103283301491925721280377547047, [144167, 20983, 16381, 9343, 1531, 191, 127], 144167, 6)]
private abbrev s5_10 : State := (143441881917165473366016, 89556056282857608380921, [16381, 9343, 6007, 1531, 191, 127, 61, 43], 16381, 5)
private abbrev f5_10 : List State := [(2635314254582164076680445952, 1645234309972377123565899691, [18371, 16381, 9343, 6007, 191, 127, 61, 43], 18371, 6), (3009984450149800293112479744, 1879154728983201196656865343, [20983, 16381, 9343, 6007, 1531, 191, 127], 20983, 5), (164289711264585639217147322302464, 102566043780736955148491763892921, [36671, 31231, 16381, 9343, 6007, 1531, 127, 43], 36671, 6), (10781470578331128885756613714323242836033536, 6730847419103130053636475577599790745552581, [374771, 131071, 48991, 16381, 9343, 6007, 191, 127, 43], 374771, 6), (3093054073070837877053199273555798820529618424485117952, 1930979421886101883180989631918237992589462786586885641, [528383, 524287, 388111, 131071, 48991, 31231, 16381, 9343, 6007], 528383, 6), (3375722350460850858913257274027922150240083189658812416, 2107448260444564376741614457747357922992522648540634217, [576671, 524287, 388111, 131071, 48991, 31231, 16381, 9343, 43], 576671, 6), (4387680403164759163256198515280757311226404115874578432, 2739210210810670411094089915226061133078626120535092961, [749543, 524287, 388111, 131071, 48991, 16381, 9343, 6007, 43], 749543, 6), (4075504561878868840025141361885528250171146217178250501685248, 2544317441030421357274200431979605126659888292745590937723109, [896927, 776221, 524287, 131071, 48991, 31231, 16381, 6007, 43], 896927, 6), (29975939791040380760469451337888459921172741892588774887943613448192, 18713831732643562139293512893189286720313104916134553491818266576867, [6291437, 776221, 131071, 48991, 31231, 16381, 9343, 6007, 43], 6291437, 6), (40280284337028400941698582933107136414890047209362634692777576759296, 25146784358757219114643169274581618794168644418596979110015876444913, [8454143, 1048573, 776221, 131071, 48991, 31231, 16381, 9343, 6007], 8454143, 6), (57139969119264806949954053578482420847267035991806161159617391886336, 35672204293163810684044317690011016309717340293964893563265340021873, [11992703, 1048573, 776221, 131071, 48991, 16381, 9343, 6007, 43], 11992703, 6), (5250436810447099979162071368610433935357599007987728384, 3277826084363114831052239545154801437554366981498298729, [896927, 524287, 388111, 131071, 48991, 31231, 16381, 6007, 43], 896927, 6), (11309997729412585077492176955866225282383872, 7060806590927424637116545618535891339187873, [393143, 131071, 48991, 31231, 9343, 6007, 191, 127, 43], 393143, 6), (4737024708432472592439312384, 2957409646628806801563154183, [33023, 16381, 9343, 6007, 1531, 191, 127, 61], 33023, 6), (5260300693666292239278538752, 3284110139948671356936753991, [36671, 16381, 9343, 6007, 1531, 127, 61, 43], 36671, 6)]
private abbrev s5_11 : State := (68398419340689408, 42716047577463851, [6007, 1531, 191, 127, 73, 61, 43], 6007, 5)
private abbrev f5_11 : List State := [(420239888429195722752, 262404680268360436693, [6143, 6007, 1531, 191, 127, 73, 61, 43], 6143, 6), (54503058276052340854386327552, 34026371319549407368551095501, [15493, 8191, 6277, 6007, 1531, 191], 15493, 5), (57626765243209593899351801856, 35976633872428764093734944517, [16381, 6277, 6007, 1531, 191, 127, 61], 16381, 5), (64626964415104789349218123776, 40347154683498493691838389947, [18371, 8191, 6277, 6007, 191, 127, 61], 18371, 6), (4028948466090111886739261286776832, 2515294027490438275049677765130857, [36671, 31231, 8191, 6277, 6007, 1531, 127], 36671, 6), (101709398376866210320548289744519057681416192, 63497230707359050697107284180235932565026529, [144167, 131071, 48991, 31231, 8191, 6277, 191, 127], 144167, 6), (1490351905708105832449169279680512, 930427749236801677033323924680389, [18371, 15493, 9343, 8191, 6007, 191, 43], 18371, 6), (2678934320384524657674796771835904, 1672500983236998627220698708002857, [33023, 15493, 9343, 8191, 6007, 1531, 191], 33023, 6), (2974863111589791916371431298957312, 1857259593504041930133853445210089, [36671, 15493, 9343, 8191, 6007, 1531, 43], 36671, 6), (85770069199195674640895705088, 53549416961940726928113045503, [16381, 9343, 6007, 1531, 191, 127, 61, 43], 16381, 5), (96188970292248988798836277248, 60054718210598442976397335873, [18371, 9343, 8191, 6007, 191, 127, 61, 43], 18371, 6), (130973182640296922530116366512456466432, 81769375300575278748073568089950358093, [36671, 25111, 16381, 15493, 6007, 1531], 36671, 6), (168639523900644577750699474944, 105293411003726115208858477891, [18371, 16381, 6007, 191, 127, 73, 61, 43], 18371, 6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_0 : FastRTL6.runOf6 [] s6_0 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_1 : FastRTL6.runOf6 [] s6_1 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_2 : FastRTL6.runOf6 f6_2 s6_2 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_3 : FastRTL6.runOf6 [] s6_3 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_4 : FastRTL6.runOf6 [] s6_4 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_5 : FastRTL6.runOf6 f6_5 s6_5 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_6 : FastRTL6.runOf6 [] s6_6 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_7 : FastRTL6.runOf6 [] s6_7 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_8 : FastRTL6.runOf6 [] s6_8 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_9 : FastRTL6.runOf6 [] s6_9 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_10 : FastRTL6.runOf6 [] s6_10 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_11 : FastRTL6.runOf6 f6_11 s6_11 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_12 : FastRTL6.runOf6 [] s6_12 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_13 : FastRTL6.runOf6 f6_13 s6_13 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_14 : FastRTL6.runOf6 f6_14 s6_14 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_15 : FastRTL6.runOf6 f6_15 s6_15 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_16 : FastRTL6.runOf6 [] s6_16 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_17 : FastRTL6.runOf6 [] s6_17 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_18 : FastRTL6.runOf6 f6_18 s6_18 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_19 : FastRTL6.runOf6 [] s6_19 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_20 : FastRTL6.runOf6 [] s6_20 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_21 : FastRTL6.runOf6 [] s6_21 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_22 : FastRTL6.runOf6 [] s6_22 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_23 : FastRTL6.runOf6 f6_23 s6_23 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_24 : FastRTL6.runOf6 f6_24 s6_24 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_25 : FastRTL6.runOf6 [] s6_25 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_26 : FastRTL6.runOf6 f6_26 s6_26 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_27 : FastRTL6.runOf6 f6_27 s6_27 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_28 : FastRTL6.runOf6 [] s6_28 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_29 : FastRTL6.runOf6 [] s6_29 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_30 : FastRTL6.runOf6 [] s6_30 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_31 : FastRTL6.runOf6 [] s6_31 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_32 : FastRTL6.runOf6 f6_32 s6_32 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_33 : FastRTL6.runOf6 f6_33 s6_33 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_34 : FastRTL6.runOf6 [] s6_34 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_35 : FastRTL6.runOf6 f6_35 s6_35 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_36 : FastRTL6.runOf6 [] s6_36 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_37 : FastRTL6.runOf6 [] s6_37 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_38 : FastRTL6.runOf6 [] s6_38 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_39 : FastRTL6.runOf6 [] s6_39 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_40 : FastRTL6.runOf6 [] s6_40 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_41 : FastRTL6.runOf6 f6_41 s6_41 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_42 : FastRTL6.runOf6 [] s6_42 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_43 : FastRTL6.runOf6 [] s6_43 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_44 : FastRTL6.runOf6 [] s6_44 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_45 : FastRTL6.runOf6 f6_45 s6_45 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_46 : FastRTL6.runOf6 f6_46 s6_46 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_47 : FastRTL6.runOf6 f6_47 s6_47 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_48 : FastRTL6.runOf6 [] s6_48 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_49 : FastRTL6.runOf6 f6_49 s6_49 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_50 : FastRTL6.runOf6 [] s6_50 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_51 : FastRTL6.runOf6 f6_51 s6_51 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_52 : FastRTL6.runOf6 [] s6_52 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_53 : FastRTL6.runOf6 f6_53 s6_53 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_54 : FastRTL6.runOf6 [] s6_54 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_55 : FastRTL6.runOf6 f6_55 s6_55 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_56 : FastRTL6.runOf6 f6_56 s6_56 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_57 : FastRTL6.runOf6 [] s6_57 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_58 : FastRTL6.runOf6 [] s6_58 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_59 : FastRTL6.runOf6 [] s6_59 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_60 : FastRTL6.runOf6 f6_60 s6_60 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_61 : FastRTL6.runOf6 f6_61 s6_61 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_62 : FastRTL6.runOf6 [] s6_62 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_63 : FastRTL6.runOf6 f6_63 s6_63 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_64 : FastRTL6.runOf6 f6_64 s6_64 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_65 : FastRTL6.runOf6 [] s6_65 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_66 : FastRTL6.runOf6 [] s6_66 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_67 : FastRTL6.runOf6 [] s6_67 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_68 : FastRTL6.runOf6 [] s6_68 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_69 : FastRTL6.runOf6 [] s6_69 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_70 : FastRTL6.runOf6 [] s6_70 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_71 : FastRTL6.runOf6 [] s6_71 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_72 : FastRTL6.runOf6 f6_72 s6_72 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_73 : FastRTL6.runOf6 [] s6_73 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_74 : FastRTL6.runOf6 [] s6_74 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_75 : FastRTL6.runOf6 [] s6_75 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_76 : FastRTL6.runOf6 [] s6_76 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_77 : FastRTL6.runOf6 [] s6_77 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_78 : FastRTL6.runOf6 [] s6_78 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_79 : FastRTL6.runOf6 [] s6_79 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_80 : FastRTL6.runOf6 [] s6_80 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_81 : FastRTL6.runOf6 [] s6_81 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_82 : FastRTL6.runOf6 [] s6_82 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_83 : FastRTL6.runOf6 [] s6_83 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_84 : FastRTL6.runOf6 [] s6_84 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_85 : FastRTL6.runOf6 [] s6_85 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_86 : FastRTL6.runOf6 [] s6_86 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_87 : FastRTL6.runOf6 [] s6_87 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_88 : FastRTL6.runOf6 [] s6_88 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_89 : FastRTL6.runOf6 [] s6_89 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_90 : FastRTL6.runOf6 [] s6_90 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_91 : FastRTL6.runOf6 [] s6_91 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_92 : FastRTL6.runOf6 [] s6_92 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_93 : FastRTL6.runOf6 [] s6_93 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_94 : FastRTL6.runOf6 [] s6_94 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_95 : FastRTL6.runOf6 [] s6_95 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_96 : FastRTL6.runOf6 [] s6_96 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_97 : FastRTL6.runOf6 [] s6_97 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_98 : FastRTL6.runOf6 [] s6_98 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_99 : FastRTL6.runOf6 [] s6_99 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_100 : FastRTL6.runOf6 [] s6_100 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_101 : FastRTL6.runOf6 [] s6_101 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_102 : FastRTL6.runOf6 [] s6_102 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_103 : FastRTL6.runOf6 [] s6_103 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_104 : FastRTL6.runOf6 [] s6_104 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_105 : FastRTL6.runOf6 [] s6_105 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_106 : FastRTL6.runOf6 [] s6_106 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_107 : FastRTL6.runOf6 [] s6_107 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_108 : FastRTL6.runOf6 [] s6_108 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_109 : FastRTL6.runOf6 [] s6_109 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_110 : FastRTL6.runOf6 [] s6_110 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_111 : FastRTL6.runOf6 [] s6_111 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_112 : FastRTL6.runOf6 [] s6_112 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_113 : FastRTL6.runOf6 [] s6_113 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_114 : FastRTL6.runOf6 [] s6_114 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_115 : FastRTL6.runOf6 [] s6_115 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_116 : FastRTL6.runOf6 [] s6_116 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_117 : FastRTL6.runOf6 [] s6_117 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_118 : FastRTL6.runOf6 [] s6_118 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_119 : FastRTL6.runOf6 [] s6_119 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_120 : FastRTL6.runOf6 [] s6_120 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6_121 : FastRTL6.runOf6 [] s6_121 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_0 : H4FourCases.publishedCount H4FourCases.leafTable f5_0 s5_0 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_1 : H4FourCases.publishedCount H4FourCases.leafTable [] s5_1 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_2 : H4FourCases.publishedCount H4FourCases.leafTable f5_2 s5_2 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_3 : H4FourCases.publishedCount H4FourCases.leafTable f5_3 s5_3 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_4 : H4FourCases.publishedCount H4FourCases.leafTable f5_4 s5_4 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_5 : H4FourCases.publishedCount H4FourCases.leafTable f5_5 s5_5 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_6 : H4FourCases.publishedCount H4FourCases.leafTable f5_6 s5_6 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_7 : H4FourCases.publishedCount H4FourCases.leafTable f5_7 s5_7 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_8 : H4FourCases.publishedCount H4FourCases.leafTable f5_8 s5_8 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_9 : H4FourCases.publishedCount H4FourCases.leafTable f5_9 s5_9 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_10 : H4FourCases.publishedCount H4FourCases.leafTable f5_10 s5_10 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5_11 : H4FourCases.publishedCount H4FourCases.leafTable f5_11 s5_11 ≠ 0 := by
  decide +kernel

private theorem ref6_0 : Refuted s6_0 := by
  refine FastRTL6.step s6_0 [] (by decide) (by decide) rfl (by decide) (by decide) block6_0 ?_
  intro child hc; cases hc

private theorem ref6_1 : Refuted s6_1 := by
  refine FastRTL6.step s6_1 [] (by decide) (by decide) rfl (by decide) (by decide) block6_1 ?_
  intro child hc; cases hc

private theorem ref6_2 : Refuted s6_2 := by
  refine FastRTL6.step s6_2 f6_2 (by decide) (by decide) rfl (by decide) (by decide) block6_2 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_1

private theorem ref6_3 : Refuted s6_3 := by
  refine FastRTL6.step s6_3 [] (by decide) (by decide) rfl (by decide) (by decide) block6_3 ?_
  intro child hc; cases hc

private theorem ref6_4 : Refuted s6_4 := by
  refine FastRTL6.step s6_4 [] (by decide) (by decide) rfl (by decide) (by decide) block6_4 ?_
  intro child hc; cases hc

private theorem ref6_5 : Refuted s6_5 := by
  refine FastRTL6.step s6_5 f6_5 (by decide) (by decide) rfl (by decide) (by decide) block6_5 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_4

private theorem ref6_6 : Refuted s6_6 := by
  refine FastRTL6.step s6_6 [] (by decide) (by decide) rfl (by decide) (by decide) block6_6 ?_
  intro child hc; cases hc

private theorem ref6_7 : Refuted s6_7 := by
  refine FastRTL6.step s6_7 [] (by decide) (by decide) rfl (by decide) (by decide) block6_7 ?_
  intro child hc; cases hc

private theorem ref6_8 : Refuted s6_8 := by
  refine FastRTL6.step s6_8 [] (by decide) (by decide) rfl (by decide) (by decide) block6_8 ?_
  intro child hc; cases hc

private theorem ref6_9 : Refuted s6_9 := by
  refine FastRTL6.step s6_9 [] (by decide) (by decide) rfl (by decide) (by decide) block6_9 ?_
  intro child hc; cases hc

private theorem ref6_10 : Refuted s6_10 := by
  refine FastRTL6.step s6_10 [] (by decide) (by decide) rfl (by decide) (by decide) block6_10 ?_
  intro child hc; cases hc

private theorem ref6_11 : Refuted s6_11 := by
  refine FastRTL6.step s6_11 f6_11 (by decide) (by decide) rfl (by decide) (by decide) block6_11 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_10

private theorem ref6_12 : Refuted s6_12 := by
  refine FastRTL6.step s6_12 [] (by decide) (by decide) rfl (by decide) (by decide) block6_12 ?_
  intro child hc; cases hc

private theorem ref6_13 : Refuted s6_13 := by
  refine FastRTL6.step s6_13 f6_13 (by decide) (by decide) rfl (by decide) (by decide) block6_13 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_12

private theorem ref6_14 : Refuted s6_14 := by
  refine FastRTL6.step s6_14 f6_14 (by decide) (by decide) rfl (by decide) (by decide) block6_14 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_13

private theorem ref6_15 : Refuted s6_15 := by
  refine FastRTL6.step s6_15 f6_15 (by decide) (by decide) rfl (by decide) (by decide) block6_15 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_8
  · exact reduce_refuted (by decide) (by decide) ref6_9
  · exact reduce_refuted (by decide) (by decide) ref6_11
  · exact reduce_refuted (by decide) (by decide) ref6_14

private theorem ref6_16 : Refuted s6_16 := by
  refine FastRTL6.step s6_16 [] (by decide) (by decide) rfl (by decide) (by decide) block6_16 ?_
  intro child hc; cases hc

private theorem ref6_17 : Refuted s6_17 := by
  refine FastRTL6.step s6_17 [] (by decide) (by decide) rfl (by decide) (by decide) block6_17 ?_
  intro child hc; cases hc

private theorem ref6_18 : Refuted s6_18 := by
  refine FastRTL6.step s6_18 f6_18 (by decide) (by decide) rfl (by decide) (by decide) block6_18 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_17

private theorem ref6_19 : Refuted s6_19 := by
  refine FastRTL6.step s6_19 [] (by decide) (by decide) rfl (by decide) (by decide) block6_19 ?_
  intro child hc; cases hc

private theorem ref6_20 : Refuted s6_20 := by
  refine FastRTL6.step s6_20 [] (by decide) (by decide) rfl (by decide) (by decide) block6_20 ?_
  intro child hc; cases hc

private theorem ref6_21 : Refuted s6_21 := by
  refine FastRTL6.step s6_21 [] (by decide) (by decide) rfl (by decide) (by decide) block6_21 ?_
  intro child hc; cases hc

private theorem ref6_22 : Refuted s6_22 := by
  refine FastRTL6.step s6_22 [] (by decide) (by decide) rfl (by decide) (by decide) block6_22 ?_
  intro child hc; cases hc

private theorem ref6_23 : Refuted s6_23 := by
  refine FastRTL6.step s6_23 f6_23 (by decide) (by decide) rfl (by decide) (by decide) block6_23 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_18
  · exact reduce_refuted (by decide) (by decide) ref6_19
  · exact reduce_refuted (by decide) (by decide) ref6_20
  · exact reduce_refuted (by decide) (by decide) ref6_21
  · exact reduce_refuted (by decide) (by decide) ref6_22

private theorem ref6_24 : Refuted s6_24 := by
  refine FastRTL6.step s6_24 f6_24 (by decide) (by decide) rfl (by decide) (by decide) block6_24 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_15
  · exact reduce_refuted (by decide) (by decide) ref6_16
  · exact reduce_refuted (by decide) (by decide) ref6_23

private theorem ref6_25 : Refuted s6_25 := by
  refine FastRTL6.step s6_25 [] (by decide) (by decide) rfl (by decide) (by decide) block6_25 ?_
  intro child hc; cases hc

private theorem ref6_26 : Refuted s6_26 := by
  refine FastRTL6.step s6_26 f6_26 (by decide) (by decide) rfl (by decide) (by decide) block6_26 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_5
  · exact reduce_refuted (by decide) (by decide) ref6_6
  · exact reduce_refuted (by decide) (by decide) ref6_7
  · exact reduce_refuted (by decide) (by decide) ref6_24
  · exact reduce_refuted (by decide) (by decide) ref6_25

private theorem ref6_27 : Refuted s6_27 := by
  refine FastRTL6.step s6_27 f6_27 (by decide) (by decide) rfl (by decide) (by decide) block6_27 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_2
  · exact reduce_refuted (by decide) (by decide) ref6_3
  · exact ref6_26

private theorem ref6_28 : Refuted s6_28 := by
  refine FastRTL6.step s6_28 [] (by decide) (by decide) rfl (by decide) (by decide) block6_28 ?_
  intro child hc; cases hc

private theorem ref6_29 : Refuted s6_29 := by
  refine FastRTL6.step s6_29 [] (by decide) (by decide) rfl (by decide) (by decide) block6_29 ?_
  intro child hc; cases hc

private theorem ref6_30 : Refuted s6_30 := by
  refine FastRTL6.step s6_30 [] (by decide) (by decide) rfl (by decide) (by decide) block6_30 ?_
  intro child hc; cases hc

private theorem ref6_31 : Refuted s6_31 := by
  refine FastRTL6.step s6_31 [] (by decide) (by decide) rfl (by decide) (by decide) block6_31 ?_
  intro child hc; cases hc

private theorem ref6_32 : Refuted s6_32 := by
  refine FastRTL6.step s6_32 f6_32 (by decide) (by decide) rfl (by decide) (by decide) block6_32 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_30
  · exact reduce_refuted (by decide) (by decide) ref6_31

private theorem ref6_33 : Refuted s6_33 := by
  refine FastRTL6.step s6_33 f6_33 (by decide) (by decide) rfl (by decide) (by decide) block6_33 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_29
  · exact reduce_refuted (by decide) (by decide) ref6_32

private theorem ref6_34 : Refuted s6_34 := by
  refine FastRTL6.step s6_34 [] (by decide) (by decide) rfl (by decide) (by decide) block6_34 ?_
  intro child hc; cases hc

private theorem ref6_35 : Refuted s6_35 := by
  refine FastRTL6.step s6_35 f6_35 (by decide) (by decide) rfl (by decide) (by decide) block6_35 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_34

private theorem ref6_36 : Refuted s6_36 := by
  refine FastRTL6.step s6_36 [] (by decide) (by decide) rfl (by decide) (by decide) block6_36 ?_
  intro child hc; cases hc

private theorem ref6_37 : Refuted s6_37 := by
  refine FastRTL6.step s6_37 [] (by decide) (by decide) rfl (by decide) (by decide) block6_37 ?_
  intro child hc; cases hc

private theorem ref6_38 : Refuted s6_38 := by
  refine FastRTL6.step s6_38 [] (by decide) (by decide) rfl (by decide) (by decide) block6_38 ?_
  intro child hc; cases hc

private theorem ref6_39 : Refuted s6_39 := by
  refine FastRTL6.step s6_39 [] (by decide) (by decide) rfl (by decide) (by decide) block6_39 ?_
  intro child hc; cases hc

private theorem ref6_40 : Refuted s6_40 := by
  refine FastRTL6.step s6_40 [] (by decide) (by decide) rfl (by decide) (by decide) block6_40 ?_
  intro child hc; cases hc

private theorem ref6_41 : Refuted s6_41 := by
  refine FastRTL6.step s6_41 f6_41 (by decide) (by decide) rfl (by decide) (by decide) block6_41 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_38
  · exact reduce_refuted (by decide) (by decide) ref6_39
  · exact reduce_refuted (by decide) (by decide) ref6_40

private theorem ref6_42 : Refuted s6_42 := by
  refine FastRTL6.step s6_42 [] (by decide) (by decide) rfl (by decide) (by decide) block6_42 ?_
  intro child hc; cases hc

private theorem ref6_43 : Refuted s6_43 := by
  refine FastRTL6.step s6_43 [] (by decide) (by decide) rfl (by decide) (by decide) block6_43 ?_
  intro child hc; cases hc

private theorem ref6_44 : Refuted s6_44 := by
  refine FastRTL6.step s6_44 [] (by decide) (by decide) rfl (by decide) (by decide) block6_44 ?_
  intro child hc; cases hc

private theorem ref6_45 : Refuted s6_45 := by
  refine FastRTL6.step s6_45 f6_45 (by decide) (by decide) rfl (by decide) (by decide) block6_45 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_42
  · exact reduce_refuted (by decide) (by decide) ref6_43
  · exact reduce_refuted (by decide) (by decide) ref6_44

private theorem ref6_46 : Refuted s6_46 := by
  refine FastRTL6.step s6_46 f6_46 (by decide) (by decide) rfl (by decide) (by decide) block6_46 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_37
  · exact reduce_refuted (by decide) (by decide) ref6_41
  · exact reduce_refuted (by decide) (by decide) ref6_45

private theorem ref6_47 : Refuted s6_47 := by
  refine FastRTL6.step s6_47 f6_47 (by decide) (by decide) rfl (by decide) (by decide) block6_47 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_36
  · exact ref6_46

private theorem ref6_48 : Refuted s6_48 := by
  refine FastRTL6.step s6_48 [] (by decide) (by decide) rfl (by decide) (by decide) block6_48 ?_
  intro child hc; cases hc

private theorem ref6_49 : Refuted s6_49 := by
  refine FastRTL6.step s6_49 f6_49 (by decide) (by decide) rfl (by decide) (by decide) block6_49 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ref6_47
  · exact reduce_refuted (by decide) (by decide) ref6_48

private theorem ref6_50 : Refuted s6_50 := by
  refine FastRTL6.step s6_50 [] (by decide) (by decide) rfl (by decide) (by decide) block6_50 ?_
  intro child hc; cases hc

private theorem ref6_51 : Refuted s6_51 := by
  refine FastRTL6.step s6_51 f6_51 (by decide) (by decide) rfl (by decide) (by decide) block6_51 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_49
  · exact ref6_50

private theorem ref6_52 : Refuted s6_52 := by
  refine FastRTL6.step s6_52 [] (by decide) (by decide) rfl (by decide) (by decide) block6_52 ?_
  intro child hc; cases hc

private theorem ref6_53 : Refuted s6_53 := by
  refine FastRTL6.step s6_53 f6_53 (by decide) (by decide) rfl (by decide) (by decide) block6_53 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_52

private theorem ref6_54 : Refuted s6_54 := by
  refine FastRTL6.step s6_54 [] (by decide) (by decide) rfl (by decide) (by decide) block6_54 ?_
  intro child hc; cases hc

private theorem ref6_55 : Refuted s6_55 := by
  refine FastRTL6.step s6_55 f6_55 (by decide) (by decide) rfl (by decide) (by decide) block6_55 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_54

private theorem ref6_56 : Refuted s6_56 := by
  refine FastRTL6.step s6_56 f6_56 (by decide) (by decide) rfl (by decide) (by decide) block6_56 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact ref6_55

private theorem ref6_57 : Refuted s6_57 := by
  refine FastRTL6.step s6_57 [] (by decide) (by decide) rfl (by decide) (by decide) block6_57 ?_
  intro child hc; cases hc

private theorem ref6_58 : Refuted s6_58 := by
  refine FastRTL6.step s6_58 [] (by decide) (by decide) rfl (by decide) (by decide) block6_58 ?_
  intro child hc; cases hc

private theorem ref6_59 : Refuted s6_59 := by
  refine FastRTL6.step s6_59 [] (by decide) (by decide) rfl (by decide) (by decide) block6_59 ?_
  intro child hc; cases hc

private theorem ref6_60 : Refuted s6_60 := by
  refine FastRTL6.step s6_60 f6_60 (by decide) (by decide) rfl (by decide) (by decide) block6_60 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_59

private theorem ref6_61 : Refuted s6_61 := by
  refine FastRTL6.step s6_61 f6_61 (by decide) (by decide) rfl (by decide) (by decide) block6_61 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_53
  · exact reduce_refuted (by decide) (by decide) ref6_56
  · exact reduce_refuted (by decide) (by decide) ref6_57
  · exact reduce_refuted (by decide) (by decide) ref6_58
  · exact reduce_refuted (by decide) (by decide) ref6_60

private theorem ref6_62 : Refuted s6_62 := by
  refine FastRTL6.step s6_62 [] (by decide) (by decide) rfl (by decide) (by decide) block6_62 ?_
  intro child hc; cases hc

private theorem ref6_63 : Refuted s6_63 := by
  refine FastRTL6.step s6_63 f6_63 (by decide) (by decide) rfl (by decide) (by decide) block6_63 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_62

private theorem ref6_64 : Refuted s6_64 := by
  refine FastRTL6.step s6_64 f6_64 (by decide) (by decide) rfl (by decide) (by decide) block6_64 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref6_0
  · exact reduce_refuted (by decide) (by decide) ref6_27
  · exact reduce_refuted (by decide) (by decide) ref6_28
  · exact reduce_refuted (by decide) (by decide) ref6_33
  · exact reduce_refuted (by decide) (by decide) ref6_35
  · exact reduce_refuted (by decide) (by decide) ref6_51
  · exact reduce_refuted (by decide) (by decide) ref6_61
  · exact reduce_refuted (by decide) (by decide) ref6_63

private theorem ref6_65 : Refuted s6_65 := by
  refine FastRTL6.step s6_65 [] (by decide) (by decide) rfl (by decide) (by decide) block6_65 ?_
  intro child hc; cases hc

private theorem ref6_66 : Refuted s6_66 := by
  refine FastRTL6.step s6_66 [] (by decide) (by decide) rfl (by decide) (by decide) block6_66 ?_
  intro child hc; cases hc

private theorem ref6_67 : Refuted s6_67 := by
  refine FastRTL6.step s6_67 [] (by decide) (by decide) rfl (by decide) (by decide) block6_67 ?_
  intro child hc; cases hc

private theorem ref6_68 : Refuted s6_68 := by
  refine FastRTL6.step s6_68 [] (by decide) (by decide) rfl (by decide) (by decide) block6_68 ?_
  intro child hc; cases hc

private theorem ref6_69 : Refuted s6_69 := by
  refine FastRTL6.step s6_69 [] (by decide) (by decide) rfl (by decide) (by decide) block6_69 ?_
  intro child hc; cases hc

private theorem ref6_70 : Refuted s6_70 := by
  refine FastRTL6.step s6_70 [] (by decide) (by decide) rfl (by decide) (by decide) block6_70 ?_
  intro child hc; cases hc

private theorem ref6_71 : Refuted s6_71 := by
  refine FastRTL6.step s6_71 [] (by decide) (by decide) rfl (by decide) (by decide) block6_71 ?_
  intro child hc; cases hc

private theorem ref6_72 : Refuted s6_72 := by
  refine FastRTL6.step s6_72 f6_72 (by decide) (by decide) rfl (by decide) (by decide) block6_72 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_refuted (by decide) (by decide) ref6_71

private theorem ref6_73 : Refuted s6_73 := by
  refine FastRTL6.step s6_73 [] (by decide) (by decide) rfl (by decide) (by decide) block6_73 ?_
  intro child hc; cases hc

private theorem ref6_74 : Refuted s6_74 := by
  refine FastRTL6.step s6_74 [] (by decide) (by decide) rfl (by decide) (by decide) block6_74 ?_
  intro child hc; cases hc

private theorem ref6_75 : Refuted s6_75 := by
  refine FastRTL6.step s6_75 [] (by decide) (by decide) rfl (by decide) (by decide) block6_75 ?_
  intro child hc; cases hc

private theorem ref6_76 : Refuted s6_76 := by
  refine FastRTL6.step s6_76 [] (by decide) (by decide) rfl (by decide) (by decide) block6_76 ?_
  intro child hc; cases hc

private theorem ref6_77 : Refuted s6_77 := by
  refine FastRTL6.step s6_77 [] (by decide) (by decide) rfl (by decide) (by decide) block6_77 ?_
  intro child hc; cases hc

private theorem ref6_78 : Refuted s6_78 := by
  refine FastRTL6.step s6_78 [] (by decide) (by decide) rfl (by decide) (by decide) block6_78 ?_
  intro child hc; cases hc

private theorem ref6_79 : Refuted s6_79 := by
  refine FastRTL6.step s6_79 [] (by decide) (by decide) rfl (by decide) (by decide) block6_79 ?_
  intro child hc; cases hc

private theorem ref6_80 : Refuted s6_80 := by
  refine FastRTL6.step s6_80 [] (by decide) (by decide) rfl (by decide) (by decide) block6_80 ?_
  intro child hc; cases hc

private theorem ref6_81 : Refuted s6_81 := by
  refine FastRTL6.step s6_81 [] (by decide) (by decide) rfl (by decide) (by decide) block6_81 ?_
  intro child hc; cases hc

private theorem ref6_82 : Refuted s6_82 := by
  refine FastRTL6.step s6_82 [] (by decide) (by decide) rfl (by decide) (by decide) block6_82 ?_
  intro child hc; cases hc

private theorem ref6_83 : Refuted s6_83 := by
  refine FastRTL6.step s6_83 [] (by decide) (by decide) rfl (by decide) (by decide) block6_83 ?_
  intro child hc; cases hc

private theorem ref6_84 : Refuted s6_84 := by
  refine FastRTL6.step s6_84 [] (by decide) (by decide) rfl (by decide) (by decide) block6_84 ?_
  intro child hc; cases hc

private theorem ref6_85 : Refuted s6_85 := by
  refine FastRTL6.step s6_85 [] (by decide) (by decide) rfl (by decide) (by decide) block6_85 ?_
  intro child hc; cases hc

private theorem ref6_86 : Refuted s6_86 := by
  refine FastRTL6.step s6_86 [] (by decide) (by decide) rfl (by decide) (by decide) block6_86 ?_
  intro child hc; cases hc

private theorem ref6_87 : Refuted s6_87 := by
  refine FastRTL6.step s6_87 [] (by decide) (by decide) rfl (by decide) (by decide) block6_87 ?_
  intro child hc; cases hc

private theorem ref6_88 : Refuted s6_88 := by
  refine FastRTL6.step s6_88 [] (by decide) (by decide) rfl (by decide) (by decide) block6_88 ?_
  intro child hc; cases hc

private theorem ref6_89 : Refuted s6_89 := by
  refine FastRTL6.step s6_89 [] (by decide) (by decide) rfl (by decide) (by decide) block6_89 ?_
  intro child hc; cases hc

private theorem ref6_90 : Refuted s6_90 := by
  refine FastRTL6.step s6_90 [] (by decide) (by decide) rfl (by decide) (by decide) block6_90 ?_
  intro child hc; cases hc

private theorem ref6_91 : Refuted s6_91 := by
  refine FastRTL6.step s6_91 [] (by decide) (by decide) rfl (by decide) (by decide) block6_91 ?_
  intro child hc; cases hc

private theorem ref6_92 : Refuted s6_92 := by
  refine FastRTL6.step s6_92 [] (by decide) (by decide) rfl (by decide) (by decide) block6_92 ?_
  intro child hc; cases hc

private theorem ref6_93 : Refuted s6_93 := by
  refine FastRTL6.step s6_93 [] (by decide) (by decide) rfl (by decide) (by decide) block6_93 ?_
  intro child hc; cases hc

private theorem ref6_94 : Refuted s6_94 := by
  refine FastRTL6.step s6_94 [] (by decide) (by decide) rfl (by decide) (by decide) block6_94 ?_
  intro child hc; cases hc

private theorem ref6_95 : Refuted s6_95 := by
  refine FastRTL6.step s6_95 [] (by decide) (by decide) rfl (by decide) (by decide) block6_95 ?_
  intro child hc; cases hc

private theorem ref6_96 : Refuted s6_96 := by
  refine FastRTL6.step s6_96 [] (by decide) (by decide) rfl (by decide) (by decide) block6_96 ?_
  intro child hc; cases hc

private theorem ref6_97 : Refuted s6_97 := by
  refine FastRTL6.step s6_97 [] (by decide) (by decide) rfl (by decide) (by decide) block6_97 ?_
  intro child hc; cases hc

private theorem ref6_98 : Refuted s6_98 := by
  refine FastRTL6.step s6_98 [] (by decide) (by decide) rfl (by decide) (by decide) block6_98 ?_
  intro child hc; cases hc

private theorem ref6_99 : Refuted s6_99 := by
  refine FastRTL6.step s6_99 [] (by decide) (by decide) rfl (by decide) (by decide) block6_99 ?_
  intro child hc; cases hc

private theorem ref6_100 : Refuted s6_100 := by
  refine FastRTL6.step s6_100 [] (by decide) (by decide) rfl (by decide) (by decide) block6_100 ?_
  intro child hc; cases hc

private theorem ref6_101 : Refuted s6_101 := by
  refine FastRTL6.step s6_101 [] (by decide) (by decide) rfl (by decide) (by decide) block6_101 ?_
  intro child hc; cases hc

private theorem ref6_102 : Refuted s6_102 := by
  refine FastRTL6.step s6_102 [] (by decide) (by decide) rfl (by decide) (by decide) block6_102 ?_
  intro child hc; cases hc

private theorem ref6_103 : Refuted s6_103 := by
  refine FastRTL6.step s6_103 [] (by decide) (by decide) rfl (by decide) (by decide) block6_103 ?_
  intro child hc; cases hc

private theorem ref6_104 : Refuted s6_104 := by
  refine FastRTL6.step s6_104 [] (by decide) (by decide) rfl (by decide) (by decide) block6_104 ?_
  intro child hc; cases hc

private theorem ref6_105 : Refuted s6_105 := by
  refine FastRTL6.step s6_105 [] (by decide) (by decide) rfl (by decide) (by decide) block6_105 ?_
  intro child hc; cases hc

private theorem ref6_106 : Refuted s6_106 := by
  refine FastRTL6.step s6_106 [] (by decide) (by decide) rfl (by decide) (by decide) block6_106 ?_
  intro child hc; cases hc

private theorem ref6_107 : Refuted s6_107 := by
  refine FastRTL6.step s6_107 [] (by decide) (by decide) rfl (by decide) (by decide) block6_107 ?_
  intro child hc; cases hc

private theorem ref6_108 : Refuted s6_108 := by
  refine FastRTL6.step s6_108 [] (by decide) (by decide) rfl (by decide) (by decide) block6_108 ?_
  intro child hc; cases hc

private theorem ref6_109 : Refuted s6_109 := by
  refine FastRTL6.step s6_109 [] (by decide) (by decide) rfl (by decide) (by decide) block6_109 ?_
  intro child hc; cases hc

private theorem ref6_110 : Refuted s6_110 := by
  refine FastRTL6.step s6_110 [] (by decide) (by decide) rfl (by decide) (by decide) block6_110 ?_
  intro child hc; cases hc

private theorem ref6_111 : Refuted s6_111 := by
  refine FastRTL6.step s6_111 [] (by decide) (by decide) rfl (by decide) (by decide) block6_111 ?_
  intro child hc; cases hc

private theorem ref6_112 : Refuted s6_112 := by
  refine FastRTL6.step s6_112 [] (by decide) (by decide) rfl (by decide) (by decide) block6_112 ?_
  intro child hc; cases hc

private theorem ref6_113 : Refuted s6_113 := by
  refine FastRTL6.step s6_113 [] (by decide) (by decide) rfl (by decide) (by decide) block6_113 ?_
  intro child hc; cases hc

private theorem ref6_114 : Refuted s6_114 := by
  refine FastRTL6.step s6_114 [] (by decide) (by decide) rfl (by decide) (by decide) block6_114 ?_
  intro child hc; cases hc

private theorem ref6_115 : Refuted s6_115 := by
  refine FastRTL6.step s6_115 [] (by decide) (by decide) rfl (by decide) (by decide) block6_115 ?_
  intro child hc; cases hc

private theorem ref6_116 : Refuted s6_116 := by
  refine FastRTL6.step s6_116 [] (by decide) (by decide) rfl (by decide) (by decide) block6_116 ?_
  intro child hc; cases hc

private theorem ref6_117 : Refuted s6_117 := by
  refine FastRTL6.step s6_117 [] (by decide) (by decide) rfl (by decide) (by decide) block6_117 ?_
  intro child hc; cases hc

private theorem ref6_118 : Refuted s6_118 := by
  refine FastRTL6.step s6_118 [] (by decide) (by decide) rfl (by decide) (by decide) block6_118 ?_
  intro child hc; cases hc

private theorem ref6_119 : Refuted s6_119 := by
  refine FastRTL6.step s6_119 [] (by decide) (by decide) rfl (by decide) (by decide) block6_119 ?_
  intro child hc; cases hc

private theorem ref6_120 : Refuted s6_120 := by
  refine FastRTL6.step s6_120 [] (by decide) (by decide) rfl (by decide) (by decide) block6_120 ?_
  intro child hc; cases hc

private theorem ref6_121 : Refuted s6_121 := by
  refine FastRTL6.step s6_121 [] (by decide) (by decide) rfl (by decide) (by decide) block6_121 ?_
  intro child hc; cases hc

private theorem ref5_0 : Refuted s5_0 := by
  refine H4FourCases.step s5_0 f5_0 block5_0 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact reduce_rev_refuted (by decide) (by decide) ref6_95
  · exact reduce_rev_refuted (by decide) (by decide) ref6_67

private theorem ref5_1 : Refuted s5_1 := by
  refine H4FourCases.step s5_1 [] block5_1 ?_
  intro child hc; cases hc

private theorem ref5_2 : Refuted s5_2 := by
  refine H4FourCases.step s5_2 f5_2 block5_2 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_rev_refuted (by decide) (by decide) ref6_107

private theorem ref5_3 : Refuted s5_3 := by
  refine H4FourCases.step s5_3 f5_3 block5_3 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_rev_refuted (by decide) (by decide) ref6_102

private theorem ref5_4 : Refuted s5_4 := by
  refine H4FourCases.step s5_4 f5_4 block5_4 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact reduce_refuted (by decide) (by decide) ref5_1
  · exact reduce_refuted (by decide) (by decide) ref5_2
  · exact reduce_rev_refuted (by decide) (by decide) ref6_97
  · exact reduce_rev_refuted (by decide) (by decide) ref6_109
  · exact reduce_refuted (by decide) (by decide) ref5_3

private theorem ref5_5 : Refuted s5_5 := by
  refine H4FourCases.step s5_5 f5_5 block5_5 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_rev_refuted (by decide) (by decide) ref6_103

private theorem ref5_6 : Refuted s5_6 := by
  refine H4FourCases.step s5_6 f5_6 block5_6 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_rev_refuted (by decide) (by decide) ref6_96
  · exact reduce_rev_refuted (by decide) (by decide) ref6_108
  · exact reduce_refuted (by decide) (by decide) ref5_5
  · exact reduce_rev_refuted (by decide) (by decide) ref6_93
  · exact reduce_rev_refuted (by decide) (by decide) ref6_98
  · exact reduce_rev_refuted (by decide) (by decide) ref6_100
  · exact rev_refuted ref6_106
  · exact reduce_rev_refuted (by decide) (by decide) ref6_99

private theorem ref5_7 : Refuted s5_7 := by
  refine H4FourCases.step s5_7 f5_7 block5_7 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_rev_refuted (by decide) (by decide) ref6_81
  · exact reduce_rev_refuted (by decide) (by decide) ref6_85
  · exact reduce_refuted (by decide) (by decide) ref5_4
  · exact reduce_rev_refuted (by decide) (by decide) ref6_86
  · exact reduce_rev_refuted (by decide) (by decide) ref6_84
  · exact reduce_rev_refuted (by decide) (by decide) ref6_120
  · exact reduce_rev_refuted (by decide) (by decide) ref6_92
  · exact reduce_refuted (by decide) (by decide) ref5_6
  · exact reduce_rev_refuted (by decide) (by decide) ref6_82
  · exact reduce_rev_refuted (by decide) (by decide) ref6_117
  · exact reduce_rev_refuted (by decide) (by decide) ref6_68

private theorem ref5_8 : Refuted s5_8 := by
  refine H4FourCases.step s5_8 f5_8 block5_8 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact reduce_rev_refuted (by decide) (by decide) ref6_101

private theorem ref5_9 : Refuted s5_9 := by
  refine H4FourCases.step s5_9 f5_9 block5_9 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_rev_refuted (by decide) (by decide) ref6_74
  · exact reduce_rev_refuted (by decide) (by decide) ref6_94
  · exact reduce_rev_refuted (by decide) (by decide) ref6_104
  · exact reduce_refuted (by decide) (by decide) ref5_8
  · exact reduce_rev_refuted (by decide) (by decide) ref6_105
  · exact reduce_rev_refuted (by decide) (by decide) ref6_110
  · exact reduce_rev_refuted (by decide) (by decide) ref6_116
  · exact reduce_rev_refuted (by decide) (by decide) ref6_89
  · exact reduce_rev_refuted (by decide) (by decide) ref6_87
  · exact reduce_rev_refuted (by decide) (by decide) ref6_75

private theorem ref5_10 : Refuted s5_10 := by
  refine H4FourCases.step s5_10 f5_10 block5_10 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reduce_rev_refuted (by decide) (by decide) ref6_72
  · exact reduce_refuted (by decide) (by decide) ref5_9
  · exact reduce_rev_refuted (by decide) (by decide) ref6_83
  · exact reduce_rev_refuted (by decide) (by decide) ref6_90
  · exact reduce_rev_refuted (by decide) (by decide) ref6_119
  · exact reduce_rev_refuted (by decide) (by decide) ref6_113
  · exact reduce_rev_refuted (by decide) (by decide) ref6_112
  · exact reduce_rev_refuted (by decide) (by decide) ref6_115
  · exact reduce_rev_refuted (by decide) (by decide) ref6_111
  · exact reduce_rev_refuted (by decide) (by decide) ref6_121
  · exact reduce_rev_refuted (by decide) (by decide) ref6_118
  · exact reduce_rev_refuted (by decide) (by decide) ref6_114
  · exact reduce_rev_refuted (by decide) (by decide) ref6_91
  · exact reduce_rev_refuted (by decide) (by decide) ref6_80
  · exact reduce_rev_refuted (by decide) (by decide) ref6_77

private theorem ref5_11 : Refuted s5_11 := by
  refine H4FourCases.step s5_11 f5_11 block5_11 ?_
  intro child hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rev_refuted ref6_64
  · exact reduce_refuted (by decide) (by decide) ref5_0
  · exact reduce_refuted (by decide) (by decide) ref5_7
  · exact reduce_rev_refuted (by decide) (by decide) ref6_65
  · exact reduce_rev_refuted (by decide) (by decide) ref6_78
  · exact reduce_rev_refuted (by decide) (by decide) ref6_88
  · exact reduce_rev_refuted (by decide) (by decide) ref6_70
  · exact reduce_rev_refuted (by decide) (by decide) ref6_79
  · exact reduce_rev_refuted (by decide) (by decide) ref6_76
  · exact reduce_refuted (by decide) (by decide) ref5_10
  · exact reduce_rev_refuted (by decide) (by decide) ref6_69
  · exact reduce_rev_refuted (by decide) (by decide) ref6_73
  · exact reduce_rev_refuted (by decide) (by decide) ref6_66

theorem excluded :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro p prime high mod3 far T allowed balance W hW window
  simp only [Finset.mem_singleton] at hW
  subst hW
  refine ref5_11 p prime high mod3 far T allowed balance ?_
  change H4FourCases.MatchesPrefix (T.filter (· ≤ 6007)) s5_11
  rw [window]
  refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  change 5 = ∑ r ∈ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007} : Finset ℕ), (r+1).factorization 3
  decide +kernel

end PublicH4H2H2Window6007

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H2 :=
  PublicH4H2H2Window6007.excluded
