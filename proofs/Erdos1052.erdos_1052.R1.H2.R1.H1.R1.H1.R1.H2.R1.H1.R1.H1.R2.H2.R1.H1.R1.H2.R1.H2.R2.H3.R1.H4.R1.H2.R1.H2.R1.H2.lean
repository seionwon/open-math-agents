import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Exclude the exact window (3061, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061})
via a verified chunked exact-once branch-and-bound certificate. -/

namespace ExactChunked
noncomputable section

private abbrev Cand := Nat × List Nat × Nat
private abbrev State := Nat × Nat × List Nat × Nat × Nat
private abbrev Stream := Nat × Nat × List Nat
private abbrev sel {α : Sort _} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c
private abbrev cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b
private abbrev maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a
private abbrev minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

private def P : Nat := 20282409603651670423947251286016
private def P2 : Nat := 40564819207303340847894502572032
private def B : Nat := 309485009821345068724781056
private def Bm1 : Nat := 309485009821345068724781055
private def BBOUND : Nat := 131072
private def TNUM : Nat := 6561
private def TDEN : Nat := 4096
private def LNUM : Nat := 2030531149437844995903288508416
private def LDEN : Nat := 1267650600228229401496703209472
private def PLDEN : Nat := 25711008708143844408671393560535351376912489957012626632343552

private def tab0 : List (Nat × Nat) × Nat := ([(8191, 3961884491686623447146835877), (131071, 219275070591287732335530083), (524287, 58487936582542052099608674), (2147483647, 9664377927431555682020), (2305843009213693951, 9000653849339)], 524288)
private def tab10 : List (Nat × Nat) × Nat := ([(8191, 3961884491686623447147098021), (131071, 219275070591287732335792227), (524287, 58487936582542052099870818), (2147483647, 9664377927431555944164), (2305843009213693951, 9000654111483)], 786432)
private def tab11 : List (Nat × Nat) × Nat := ([(6143, 8913644648828144546743594918), (8191, 5171035227732808831932289124), (131071, 245665265227216381606897590), (524287, 84878131218470701370976181), (786431, 26399859013856080827049527), (2147483647, 10067060340699510187194), (51539607551, 402682422268608354513), (824633720831, 25167659829901251673), (26388279066623, 786498089068084615), (108086391056891903, 201014591712551), (2305843009213693951, 9375681333361), (55340232221128654847, 375028008310), (226673591177742970257407, 92345814)], 786432)

private def leafAt (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

private def sqMod (m x : Nat) : Nat := Nat.mod (Nat.mul x x) m

private def powMod256Aux (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (ih (Nat.div e 256)))))))))) (Nat.pow b (Nat.mod e 256))) m))
    f

private def fermat256 (b r : Nat) : Bool :=
  Nat.beq (powMod256Aux b r 12 (Nat.sub r 1)) 1

private def keepBig (r : Nat) : Bool :=
  sel (Nat.beq (Nat.mod r 3) 0) false
  (sel (Nat.beq (Nat.mod r 5) 0) false
  (sel (Nat.beq (Nat.mod r 7) 0) false
  (sel (Nat.beq (Nat.mod r 11) 0) false
  (sel (Nat.beq (Nat.mod r 13) 0) false
  (sel (Nat.beq (Nat.mod r 17) 0) false
  (sel (Nat.beq (Nat.mod r 19) 0) false
  (sel (Nat.beq (Nat.mod r 23) 0) false
  (sel (Nat.beq (Nat.mod r 29) 0) false
  (sel (Nat.beq (Nat.mod r 31) 0) false
  (sel (Nat.beq (Nat.mod r 37) 0) false
  (sel (Nat.beq (Nat.mod r 41) 0) false
  (sel (Nat.beq (Nat.mod r 43) 0) false
  (sel (fermat256 2 r) (fermat256 3 r) false)))))))))))))

private def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepBig (Nat.succ n)) true false) r

private def scanAux (r : Nat) (f : Nat → Nat) (ms : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => (fun g => sel (Nat.ble acc g) g acc) (cdivF P (Nat.mul 43 r)))
    (fun m _ ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r m)) acc) acc
        ((fun y => sel (keepLit y)
            ((fun v => sel (Nat.ble acc v) (ih v) (ih acc)) (f y))
            (ih acc))
          (Nat.sub (Nat.mul (Nat.mul 2 r) m) 1)))
    ms

private def ms0 : List Nat := [1, 2, 4, 8, 16, 32]
private def ms1 : List Nat := [1, 2, 3, 4, 6, 8, 12, 16, 24, 32]

private def pm0D0 (r : Nat) : Nat := cdivF P2 (Nat.add r 1)
private def pm0D1 (r : Nat) : Nat := cdivF (Nat.add P (Nat.mul r (scanAux r pm0D0 ms0 BBOUND))) (Nat.add r 1)
private def pm0D2 (r : Nat) : Nat := cdivF (Nat.add P (Nat.mul r (scanAux r pm0D1 ms0 BBOUND))) (Nat.add r 1)
private def pm1D1 (r : Nat) : Nat := cdivF (Nat.add P (Nat.mul r (scanAux r pm0D0 ms1 BBOUND))) (Nat.add r 1)

private def pm0Lit (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pm0D2 0) (fun k _ => Nat.add (pm0D2 (Nat.succ k)) 0) r
private def pm1Lit (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pm1D1 0) (fun k _ => Nat.add (pm1D1 (Nat.succ k)) 0) r

private def startW (D1 w0 : Nat) : Nat :=
  (fun w => sel (Nat.ble w D1) (Nat.mul 2 w) w)
    (Nat.mul w0 (Nat.pow 2 (Nat.log2 (Nat.div D1 w0))))

private def scan0W (f : Nat) : Nat → Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat)
    (fun _ best Ncur => (best, Ncur))
    (fun _ ih w best Ncur =>
      sel (Nat.blt (Nat.add Ncur 1) w) (best, Ncur)
        (sel (keepLit (Nat.sub w 1))
          ((fun v0 => sel (Nat.blt best v0)
              ((fun q0 => sel (Nat.ble Ncur q0) (ih (Nat.mul 4 w) v0 Ncur) (ih (Nat.mul 4 w) v0 q0))
                (Nat.div P2 v0))
              (ih (Nat.mul 4 w) best Ncur))
            (pm0Lit (Nat.sub w 1)))
          (ih (Nat.mul 4 w) best Ncur)))
    f

private def scan0M (n1 m best Ncur : Nat) : Nat × Nat :=
  (fun w0 => sel (Nat.blt (Nat.add Ncur 1) w0) (best, Ncur)
    ((fun ws => sel (Nat.beq (Nat.mod ws 3) 1)
        (scan0W 48 (Nat.mul 2 ws) best Ncur)
        (scan0W 48 ws best Ncur))
      (startW n1 w0)))
    (Nat.mul 2 m)

private def dfs0Loop (n1 : Nat) (ts : List Nat) : Nat → Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat)
    (fun _ best Ncur => (best, Ncur))
    (fun x _ ih m best Ncur =>
      (fun mt => sel (Nat.blt (Nat.add Ncur 1) (Nat.mul 2 mt)) (best, Ncur)
        (Prod.rec (motive := fun _ => Nat × Nat)
          (fun b0 n0 => Prod.rec (motive := fun _ => Nat × Nat) (fun b1 n1' => ih m b1 n1') (ih mt b0 n0))
          (scan0M n1 mt best Ncur)))
        (Nat.mul m x))
    ts

private def best0Top (n1 t PE : Nat) (smaller : List Nat) : Nat :=
  Prod.rec (motive := fun _ => Nat)
    (fun b0 n0 => (dfs0Loop n1 smaller t b0 n0).1)
    (scan0M n1 t (cdivF P2 (Nat.add PE 2)) PE)

private def upd1 (w b0 N0 b1 N1 : Nat) : Nat × Nat × Nat × Nat :=
  sel (Nat.blt (Nat.add N1 1) w) (b0, N0, b1, N1)
    ((fun v1 => sel (Nat.blt b1 v1)
        ((fun q1 => sel (Nat.ble N1 q1) (b0, N0, v1, N1) (b0, N0, v1, q1)) (Nat.div P2 v1))
        (b0, N0, b1, N1))
      (pm1Lit (Nat.sub w 1)))

private def scan1W0 (f : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (fun _ b0 N0 b1 N1 => (b0, N0, b1, N1))
    (fun _ ih w b0 N0 b1 N1 =>
      sel (Nat.blt (Nat.add (maxF N0 N1) 1) w) (b0, N0, b1, N1)
        (sel (keepLit (Nat.sub w 1))
          (Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
            (fun a0 r1 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
              (fun a1 r2 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
                (fun a2 a3 => ih (Nat.mul 4 w) a0 a1 a2 a3) r2) r1)
            (sel (Nat.blt (Nat.add N0 1) w)
              (upd1 w b0 N0 b1 N1)
              ((fun v0 => sel (Nat.blt b0 v0)
                  ((fun q0 => sel (Nat.ble N0 q0) (upd1 w v0 N0 b1 N1) (upd1 w v0 q0 b1 N1)) (Nat.div P2 v0))
                  (upd1 w b0 N0 b1 N1))
                (pm0Lit (Nat.sub w 1)))))
          (ih (Nat.mul 4 w) b0 N0 b1 N1)))
    f

private def scan1W1 (f : Nat) : Nat → Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat)
    (fun _ b1 N1 => (b1, N1))
    (fun _ ih w b1 N1 =>
      sel (Nat.blt (Nat.add N1 1) w) (b1, N1)
        (sel (keepLit (Nat.sub w 1))
          ((fun v0 => sel (Nat.blt b1 v0)
              ((fun q0 => sel (Nat.ble N1 q0) (ih (Nat.mul 2 w) v0 N1) (ih (Nat.mul 2 w) v0 q0))
                (Nat.div P2 v0))
              (ih (Nat.mul 2 w) b1 N1))
            (pm0Lit (Nat.sub w 1)))
          (ih (Nat.mul 2 w) b1 N1)))
    f

private def scan1M (n1 m b0 N0 b1 N1 : Nat) : Nat × Nat × Nat × Nat :=
  Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
    (fun rb0 r1 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
      (fun rN0 r2 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
        (fun rb1 rN1 =>
          (fun w1 => sel (Nat.blt (Nat.add rN1 1) w1) (rb0, rN0, rb1, rN1)
            (Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
              (fun nb1 nN1 => (rb0, rN0, nb1, nN1))
              (scan1W1 96 (startW n1 w1) rb1 rN1)))
            (Nat.mul 6 m)) r2) r1)
    ((fun w0 => sel (Nat.blt (Nat.add (maxF N0 N1) 1) w0) (b0, N0, b1, N1)
      ((fun ws => sel (Nat.beq (Nat.mod ws 3) 1)
          (scan1W0 48 (Nat.mul 2 ws) b0 N0 b1 N1)
          (scan1W0 48 ws b0 N0 b1 N1))
        (startW n1 w0)))
      (Nat.mul 2 m))

private def dfs1Loop (n1 : Nat) (ts : List Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (fun _ b0 N0 b1 N1 => (b0, N0, b1, N1))
    (fun x _ ih m b0 N0 b1 N1 =>
      (fun mt => sel (Nat.blt (Nat.add (maxF N0 N1) 1) (Nat.mul 2 mt)) (b0, N0, b1, N1)
        (Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
          (fun a0 r1 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
            (fun a1 r2 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
              (fun a2 a3 =>
                Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
                  (fun c0 s1 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
                    (fun c1 s2 => Prod.rec (motive := fun _ => Nat × Nat × Nat × Nat)
                      (fun c2 c3 => ih m c0 c1 c2 c3) s2) s1)
                  (ih mt a0 a1 a2 a3)) r2) r1)
          (scan1M n1 mt b0 N0 b1 N1)))
        (Nat.mul m x))
    ts

private def best1Top (n1 t PE : Nat) (smaller : List Nat) : Nat × Nat :=
  (fun st => Prod.rec (motive := fun _ => Nat × Nat)
    (fun a0 r1 => Prod.rec (motive := fun _ => Nat × Nat)
      (fun a1 r2 => Prod.rec (motive := fun _ => Nat × Nat)
        (fun a2 a3 =>
          Prod.rec (motive := fun _ => Nat × Nat)
            (fun b0 s1 => Prod.rec (motive := fun _ => Nat × Nat)
              (fun _ s2 => Prod.rec (motive := fun _ => Nat × Nat)
                (fun b1 _ => (b0, b1)) s2) s1)
            (dfs1Loop n1 smaller t a0 a1 a2 a3)) r2) r1)
    (scan1M n1 t st PE st PE))
    (cdivF P2 (Nat.add PE 2))

private def snoc (l : List Nat) (x : Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [x] (fun h _ ih => h :: ih) l

private def attachSum0 (n1 PE : Nat) (ts : List Nat) : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat)
    (fun _ acc => acc)
    (fun t _ ih pref acc => ih (snoc pref t) (Nat.add acc (best0Top n1 t PE pref)))
    ts

private def attachSum1 (n1 PE : Nat) (ts : List Nat) : List Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat → Nat)
    (fun _ base bonus => Nat.add base bonus)
    (fun t _ ih pref base bonus =>
      Prod.rec (motive := fun _ => Nat)
        (fun b0 b1 =>
          (fun d => sel (Nat.ble bonus d) (ih (snoc pref t) (Nat.add base b0) d) (ih (snoc pref t) (Nat.add base b0) bonus))
            (Nat.sub b1 b0))
        (best1Top n1 t PE pref))
    ts

private def emitW4 (N1 : Nat) (g : List Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt N1 w) acc
        (sel (keepLit (Nat.sub w 1))
          (ih (Nat.mul 4 w) ((Nat.sub w 1, g, 0) :: acc))
          (ih (Nat.mul 4 w) acc)))
    f

private def emitW2 (N1 : Nat) (g : List Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt N1 w) acc
        (sel (keepLit (Nat.sub w 1))
          (ih (Nat.mul 2 w) ((Nat.sub w 1, g, 1) :: acc))
          (ih (Nat.mul 2 w) acc)))
    f

private def emitV (D1 N1 : Nat) (g : List Nat) (sp m : Nat) (acc : List Cand) : List Cand :=
  (fun acc0 =>
    sel (Nat.blt sp 6)
      ((fun w1 => sel (Nat.blt N1 w1) acc0 (emitW2 N1 g 96 (startW D1 w1) acc0)) (Nat.mul 6 m))
      acc0)
    ((fun w0 => sel (Nat.blt N1 w0) acc
      ((fun ws => sel (Nat.beq (Nat.mod ws 3) 1) (emitW4 N1 g 48 (Nat.mul 2 ws) acc) (emitW4 N1 g 48 ws acc))
        (startW D1 w0)))
      (Nat.mul 2 m))

private def subsEnum (D1 N1 sp : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      (fun mt => sel (Nat.blt N1 (Nat.mul 2 mt)) acc
        (ih m g (ih mt (t :: g) (emitV D1 N1 (t :: g) sp mt acc))))
        (Nat.mul m t))
    ts

private def multNum (idx : Nat) : Nat :=
  sel (Nat.ble idx 15)
    (sel (Nat.ble idx 7)
      (sel (Nat.ble idx 3)
        (sel (Nat.ble idx 1) (sel (Nat.beq idx 0) 32 33) (sel (Nat.beq idx 2) 34 35))
        (sel (Nat.ble idx 5) (sel (Nat.beq idx 4) 36 37) (sel (Nat.beq idx 6) 38 40)))
      (sel (Nat.ble idx 11)
        (sel (Nat.ble idx 9) (sel (Nat.beq idx 8) 42 44) (sel (Nat.beq idx 10) 46 48))
        (sel (Nat.ble idx 13) (sel (Nat.beq idx 12) 52 56) (sel (Nat.beq idx 14) 60 64))))
    (sel (Nat.ble idx 23)
      (sel (Nat.ble idx 19)
        (sel (Nat.ble idx 17) (sel (Nat.beq idx 16) 70 76) (sel (Nat.beq idx 18) 84 92))
        (sel (Nat.ble idx 21) (sel (Nat.beq idx 20) 104 116) (sel (Nat.beq idx 22) 132 152)))
      (sel (Nat.ble idx 27)
        (sel (Nat.ble idx 25) (sel (Nat.beq idx 24) 176 208) (sel (Nat.beq idx 26) 256 320))
        (sel (Nat.ble idx 29) (sel (Nat.beq idx 28) 416 576) (sel (Nat.beq idx 30) 1024 4096))))

private def peMult (peIdx : Nat) : Nat :=
  sel (Nat.ble peIdx 1) (sel (Nat.beq peIdx 0) 3 6) (sel (Nat.beq peIdx 2) 12 32)

private def nextCode (st : Stream) : Option (Nat × Stream) :=
  Nat.rec (motive := fun _ => Option (Nat × Stream))
    (List.rec (motive := fun _ => Option (Nat × Stream)) none
      (fun w ws _ => some (Nat.land w 127, (Nat.shiftRight w 7, 8, ws))) st.2.2)
    (fun k _ => some (Nat.land st.1 127, (Nat.shiftRight st.1 7, k, st.2.2)))
    st.2.1

private def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

private def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

private def prodL (g : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 1 (fun x _ ih => Nat.mul x ih) g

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

private def updateAsc (tops g : List Nat) (p : Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [p] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

private def runList (rec : Nat → Nat → List Nat → Nat → Nat → Stream → Option Stream)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Stream → Option Stream :=
  List.rec (motive := fun _ => Stream → Option Stream)
    (fun st => some st)
    (fun c _ ih st =>
      (fun pg =>
        sel (sel (Nat.beq (Nat.mod (Nat.add c.1 1) pg) 0) (Nat.beq (Nat.mod den pg) 0) false)
          (Option.rec (motive := fun _ => Option Stream) none ih
            (rec (Nat.mul num (Nat.div (Nat.add c.1 1) pg)) (Nat.mul (Nat.div den pg) c.1)
              (updateAsc tops c.2.1 c.1) c.1 (Nat.add sp c.2.2) st))
          (Option.rec (motive := fun _ => Option Stream) none ih
            (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1)
              (updateAsc tops c.2.1 c.1) c.1 (Nat.add sp c.2.2) st)))
        (prodL c.2.1))
    cs

private def checkCut (num den sp n PE : Nat) (tops : List Nat) : Bool :=
  (fun tot => sel (Nat.blt tot P)
    (Nat.blt (Nat.mul num PLDEN) (Nat.mul (Nat.mul den LNUM) (Nat.sub P tot)))
    false)
    (sel (Nat.beq sp 6)
      (attachSum0 (Nat.add n 1) PE tops [] (leafAt tab0.1 tab0.2 n))
      ((fun l0 l1 => attachSum1 (Nat.add n 1) PE tops [] l0 (Nat.sub l1 l0))
        (leafAt tab10.1 tab10.2 n) (leafAt tab11.1 tab11.2 n)))

private def node (fr : List State) (rec : Nat → Nat → List Nat → Nat → Nat → Stream → Option Stream)
    (num den : Nat) (tops : List Nat) (H sp : Nat) (st : Stream) : Option Stream :=
  sel (memState fr (num, den, tops, H, sp)) (some st)
  (sel (Nat.ble (Nat.mul TNUM den) (Nat.mul num TDEN)) (some st)
    (sel (Nat.ble (Nat.mul LNUM den) (Nat.mul num LDEN)) none
      (Option.rec (motive := fun _ => Option Stream) none
        (fun pair =>
          (fun idx peIdx =>
            (fun D_gap =>
              (fun D =>
                (fun n_cut =>
                  (fun PE =>
                    sel (checkCut num den sp n_cut PE tops)
                      (sel (Nat.ble n_cut D) (some pair.2)
                        (runList rec num den sp tops
                          (subsEnum (Nat.add D 1) (Nat.add n_cut 1) sp tops 1 []
                            (emitV (Nat.add D 1) (Nat.add n_cut 1) [] sp 1 []))
                          pair.2))
                      none)
                    (minF Bm1 (maxF n_cut (Nat.mul (peMult peIdx) (Nat.mul (Nat.add (lenL tops) 1) (Nat.add D_gap 1))))))
                  (minF Bm1 (Nat.div (Nat.mul D (multNum idx)) 32)))
                (maxF H D_gap))
              (Nat.div (Nat.mul num TDEN) (Nat.sub (Nat.mul TNUM den) (Nat.mul num TDEN))))
            (Nat.land pair.1 31) (Nat.shiftRight pair.1 5))
        (nextCode st))))

private def verify (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Stream → Option Stream :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Stream → Option Stream)
    (fun _ _ _ _ _ _ => none) (fun _ ih => node fr ih) f


/- Soundness proof for ExactChunked -/

open scoped BigOperators

open private
  TernarySupport.weight
  TernarySupport.tops
  TernarySupport.spent
  TernarySupport.excluded
  TernaryData.Steps
  BalanceProfile.Data
  BalanceProfile.Data.prime
  BalanceProfile.Data.excl
  BalanceProfile.Data.closed
  BalanceProfile.Data.unique
  BalanceProfile.Data.budget
  BalanceProfile.Data.cap
  BalanceProfile.Data.window
  BalanceProfile.target
  TernaryPaths.Support
  TernaryPaths.Support.mk
  TernaryPaths.Support.prime
  TernaryPaths.Support.closed
  TernaryPaths.Support.unique
  TernaryPaths.odd3
  TernaryPaths.bigChild
  TernaryPaths.mass
  TernaryPaths.above
  TernaryPaths.bottoms
  TernaryPaths.cdiv
  TernaryPaths.beyond
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/- Section 0: Primitives and numeric constants -/

private theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    sel c t e = if c = true then t else e := by
  cases c <;> rfl

private theorem sel_true {α : Sort _} (t e : α) : sel true t e = t := rfl
private theorem sel_false {α : Sort _} (t e : α) : sel false t e = e := rfl

private theorem sel_le {a b c : ℕ} {b0 : Bool} (h1 : a ≤ b) (h2 : a ≤ c) :
    a ≤ sel b0 b c := by
  cases b0 <;> assumption

private theorem cdivF_eq (a b : ℕ) : cdivF a b = TernaryPaths.cdiv a b := rfl

private theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  rw [maxF, sel_eq]
  by_cases h : a ≤ b
  · rw [if_pos (TernaryCheck.ble_iff.mpr h), max_eq_right h]
  · rw [if_neg (by rw [TernaryCheck.ble_false h]; decide), max_eq_left (by omega)]

private theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  rw [minF, sel_eq]
  by_cases h : a ≤ b
  · rw [if_pos (TernaryCheck.ble_iff.mpr h), min_eq_left h]
  · rw [if_neg (by rw [TernaryCheck.ble_false h]; decide), min_eq_right (by omega)]

private theorem P_eq : P = 2 ^ 104 := by decide
private theorem P2_eq : P2 = 2 * P := by decide
private theorem B_eq : B = 2 ^ 88 := by decide
private theorem Bm1_eq : Bm1 = B - 1 := by decide
private theorem BBOUND_eq : BBOUND = cdivF P2 (B + 2) := by decide
private theorem TNUM_eq : TNUM = 3 ^ 8 := by decide
private theorem TDEN_eq : TDEN = 2 ^ 12 := by decide
private theorem LNUM_eq : LNUM = 3 ^ 8 * 2 ^ 88 := by decide
private theorem LDEN_eq : LDEN = 2 ^ 12 * (2 ^ 88 + 1) := by decide
private theorem PLDEN_eq : PLDEN = P * LDEN := by decide
private theorem B_pos : 0 < B := by decide
private theorem P_pos : 0 < P := by decide
private theorem beyond1_eq : TernaryPaths.beyond P B 1 = 524288 := by decide
private theorem beyond2_eq : TernaryPaths.beyond P B 2 = 786432 := by decide

private theorem multNum_ge_32 (idx : ℕ) : 32 ≤ multNum idx := by
  unfold multNum
  repeat first | apply sel_le | omega

private theorem cdivF_anti {a b c : ℕ} (hb : 0 < b) (hbc : b ≤ c) :
    cdivF a c ≤ cdivF a b := by
  unfold cdivF
  have h1 : (a + c - 1) / c ≤ (a + b - 1) / b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h2 := Nat.div_add_mod (a + b - 1) b
    have h3 := Nat.mod_lt (a + b - 1) hb
    set q := (a + b - 1) / b
    have h4 : a ≤ b * q := by omega
    have h5 : b * q ≤ c * q := Nat.mul_le_mul_right q hbc
    omega
  exact h1


/- Definitional unfolding lemmas for kernel recursors -/

private theorem leafAt_cons (e : ℕ × ℕ) (rest : List (ℕ × ℕ)) (last n : ℕ) :
    leafAt (e :: rest) last n = sel (Nat.ble e.1 n) (leafAt rest last n) e.2 := rfl

private theorem scanAux_nil (r : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    scanAux r f [] acc = sel (Nat.ble acc (cdivF P (43 * r))) (cdivF P (43 * r)) acc := rfl

private theorem scanAux_cons (r : ℕ) (f : ℕ → ℕ) (m : ℕ) (rest : List ℕ) (acc : ℕ) :
    scanAux r f (m :: rest) acc =
      sel (Nat.ble (cdivF P (r * m)) acc) acc
        (sel (keepLit (2 * r * m - 1))
          (sel (Nat.ble acc (f (2 * r * m - 1))) (scanAux r f rest (f (2 * r * m - 1))) (scanAux r f rest acc))
          (scanAux r f rest acc)) := rfl

private theorem scan0W_succ (f w best Ncur : ℕ) :
    scan0W (f + 1) w best Ncur =
      sel (Nat.blt (Ncur + 1) w) (best, Ncur)
        (sel (keepLit (w - 1))
          (sel (Nat.blt best (pm0Lit (w - 1)))
            (sel (Nat.ble Ncur (P2 / pm0Lit (w - 1)))
              (scan0W f (4 * w) (pm0Lit (w - 1)) Ncur)
              (scan0W f (4 * w) (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1))))
            (scan0W f (4 * w) best Ncur))
          (scan0W f (4 * w) best Ncur)) := rfl

private theorem scan0M_eq (n1 m best Ncur : ℕ) :
    scan0M n1 m best Ncur =
      sel (Nat.blt (Ncur + 1) (2 * m)) (best, Ncur)
        (sel (Nat.beq (startW n1 (2 * m) % 3) 1)
          (scan0W 48 (2 * startW n1 (2 * m)) best Ncur)
          (scan0W 48 (startW n1 (2 * m)) best Ncur)) := rfl

private theorem startW_eq (D1 w0 : ℕ) :
    startW D1 w0 =
      sel (Nat.ble (w0 * 2 ^ Nat.log2 (D1 / w0)) D1)
        (2 * (w0 * 2 ^ Nat.log2 (D1 / w0))) (w0 * 2 ^ Nat.log2 (D1 / w0)) := rfl

private theorem dfs0Loop_cons (n1 x : ℕ) (rest : List ℕ) (m best Ncur : ℕ) :
    dfs0Loop n1 (x :: rest) m best Ncur =
      sel (Nat.blt (Ncur + 1) (2 * (m * x))) (best, Ncur)
        (let s1 := scan0M n1 (m * x) best Ncur
         let s2 := dfs0Loop n1 rest (m * x) s1.1 s1.2
         dfs0Loop n1 rest m s2.1 s2.2) := by
  conv_lhs => unfold dfs0Loop
  dsimp only
  rfl

private theorem best0Top_eq (n1 t PE : ℕ) (smaller : List ℕ) :
    best0Top n1 t PE smaller =
      (let s := scan0M n1 t (cdivF P2 (PE + 2)) PE
       (dfs0Loop n1 smaller t s.1 s.2).1) := by
  unfold best0Top
  dsimp only

private theorem upd1_eq (w b0 N0 b1 N1 : ℕ) :
    upd1 w b0 N0 b1 N1 =
      sel (Nat.blt (N1 + 1) w) (b0, N0, b1, N1)
        (sel (Nat.blt b1 (pm1Lit (w - 1)))
          (sel (Nat.ble N1 (P2 / pm1Lit (w - 1)))
            (b0, N0, pm1Lit (w - 1), N1)
            (b0, N0, pm1Lit (w - 1), P2 / pm1Lit (w - 1)))
          (b0, N0, b1, N1)) := rfl

private theorem scan1W0_succ (f w b0 N0 b1 N1 : ℕ) :
    scan1W0 (f + 1) w b0 N0 b1 N1 =
      sel (Nat.blt (maxF N0 N1 + 1) w) (b0, N0, b1, N1)
        (sel (keepLit (w - 1))
          (let s := sel (Nat.blt (N0 + 1) w) (upd1 w b0 N0 b1 N1)
            (sel (Nat.blt b0 (pm0Lit (w - 1)))
              (sel (Nat.ble N0 (P2 / pm0Lit (w - 1)))
                (upd1 w (pm0Lit (w - 1)) N0 b1 N1)
                (upd1 w (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) b1 N1))
              (upd1 w b0 N0 b1 N1))
           scan1W0 f (4 * w) s.1 s.2.1 s.2.2.1 s.2.2.2)
          (scan1W0 f (4 * w) b0 N0 b1 N1)) := by
  conv_lhs => unfold scan1W0
  dsimp only
  rfl

private theorem scan1W1_succ (f w b1 N1 : ℕ) :
    scan1W1 (f + 1) w b1 N1 =
      sel (Nat.blt (N1 + 1) w) (b1, N1)
        (sel (keepLit (w - 1))
          (sel (Nat.blt b1 (pm0Lit (w - 1)))
            (sel (Nat.ble N1 (P2 / pm0Lit (w - 1)))
              (scan1W1 f (2 * w) (pm0Lit (w - 1)) N1)
              (scan1W1 f (2 * w) (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1))))
            (scan1W1 f (2 * w) b1 N1))
          (scan1W1 f (2 * w) b1 N1)) := rfl

private theorem scan1M_eq (n1 m b0 N0 b1 N1 : ℕ) :
    scan1M n1 m b0 N0 b1 N1 =
      (let s0 := sel (Nat.blt (maxF N0 N1 + 1) (2 * m)) (b0, N0, b1, N1)
        (sel (Nat.beq (startW n1 (2 * m) % 3) 1)
          (scan1W0 48 (2 * startW n1 (2 * m)) b0 N0 b1 N1)
          (scan1W0 48 (startW n1 (2 * m)) b0 N0 b1 N1))
       sel (Nat.blt (s0.2.2.2 + 1) (6 * m)) s0
         (let s1 := scan1W1 96 (startW n1 (6 * m)) s0.2.2.1 s0.2.2.2
          (s0.1, s0.2.1, s1.1, s1.2))) := by
  unfold scan1M
  dsimp only
  rfl

private theorem dfs1Loop_cons (n1 x : ℕ) (rest : List ℕ) (m b0 N0 b1 N1 : ℕ) :
    dfs1Loop n1 (x :: rest) m b0 N0 b1 N1 =
      sel (Nat.blt (maxF N0 N1 + 1) (2 * (m * x))) (b0, N0, b1, N1)
        (let s1 := scan1M n1 (m * x) b0 N0 b1 N1
         let s2 := dfs1Loop n1 rest (m * x) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
         dfs1Loop n1 rest m s2.1 s2.2.1 s2.2.2.1 s2.2.2.2) := by
  conv_lhs => unfold dfs1Loop
  dsimp only
  rfl

private theorem best1Top_eq (n1 t PE : ℕ) (smaller : List ℕ) :
    best1Top n1 t PE smaller =
      (let st := cdivF P2 (PE + 2)
       let s1 := scan1M n1 t st PE st PE
       let s2 := dfs1Loop n1 smaller t s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
       (s2.1, s2.2.2.1)) := by
  unfold best1Top
  dsimp only

private theorem updateAsc_cons (x : ℕ) (rest g : List ℕ) (p : ℕ) :
    updateAsc (x :: rest) g p = sel (memNat g x) (updateAsc rest g p) (x :: updateAsc rest g p) := rfl

private theorem emitW4_succ (N1 : ℕ) (g : List ℕ) (f w : ℕ) (acc : List Cand) :
    emitW4 N1 g (f + 1) w acc =
      sel (Nat.blt N1 w) acc
        (sel (keepLit (w - 1))
          (emitW4 N1 g f (4 * w) ((w - 1, g, 0) :: acc))
          (emitW4 N1 g f (4 * w) acc)) := rfl

private theorem emitW2_succ (N1 : ℕ) (g : List ℕ) (f w : ℕ) (acc : List Cand) :
    emitW2 N1 g (f + 1) w acc =
      sel (Nat.blt N1 w) acc
        (sel (keepLit (w - 1))
          (emitW2 N1 g f (2 * w) ((w - 1, g, 1) :: acc))
          (emitW2 N1 g f (2 * w) acc)) := rfl

private theorem emitV_eq (D1 N1 : ℕ) (g : List ℕ) (sp m : ℕ) (acc : List Cand) :
    emitV D1 N1 g sp m acc =
      (let acc0 := sel (Nat.blt N1 (2 * m)) acc
        (sel (Nat.beq (startW D1 (2 * m) % 3) 1)
          (emitW4 N1 g 48 (2 * startW D1 (2 * m)) acc)
          (emitW4 N1 g 48 (startW D1 (2 * m)) acc))
       sel (Nat.blt sp 6)
         (sel (Nat.blt N1 (6 * m)) acc0 (emitW2 N1 g 96 (startW D1 (6 * m)) acc0))
         acc0) := rfl

private theorem subsEnum_cons (D1 N1 sp t : ℕ) (rest : List ℕ) (m : ℕ) (g : List ℕ) (acc : List Cand) :
    subsEnum D1 N1 sp (t :: rest) m g acc =
      sel (Nat.blt N1 (2 * (m * t))) acc
        (subsEnum D1 N1 sp rest m g
          (subsEnum D1 N1 sp rest (m * t) (t :: g) (emitV D1 N1 (t :: g) sp (m * t) acc))) := rfl

/- Section 1: Primality filter soundness -/

private theorem sqMod_eq (m x : ℕ) : sqMod m x = x ^ 2 % m := by
  change (x * x) % m = x ^ 2 % m
  rw [sq]

private theorem sqMod_pow (m x k : ℕ) : sqMod m (x ^ k % m) = x ^ (2 * k) % m := by
  rw [sqMod_eq, ← Nat.pow_mod, ← pow_mul, mul_comm]

private theorem pow256_sqMod (m x : ℕ) :
    sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m x))))))) = x ^ 256 % m := by
  have h1 : sqMod m x = x ^ 2 % m := sqMod_eq m x
  rw [h1, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow]

private theorem powMod256Aux_eq (b m : ℕ) :
    ∀ f e, e < 256 ^ f → powMod256Aux b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    rfl
  | succ f ih =>
    intro e he
    change sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (powMod256Aux b m f (Nat.div e 256))))))))))
        (Nat.pow b (Nat.mod e 256))) m) = b ^ e % m
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · rfl
    · rw [TernaryCheck.beq_false (by omega), sel_false]
      have hdiv : e / 256 < 256 ^ f := by
        rw [pow_succ] at he
        exact Nat.div_lt_of_lt_mul (by linarith)
      change (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (powMod256Aux b m f (e / 256))))))))) *
        b ^ (e % 256)) % m = b ^ e % m
      rw [ih (e / 256) hdiv, pow256_sqMod]
      calc (b ^ (e / 256) % m) ^ 256 % m * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by
            rw [Nat.mod_mod, ← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by
            rw [← pow_mul, ← pow_add, mul_comm (e / 256) 256, Nat.div_add_mod]

private theorem fermat256_ok {b r : ℕ} (hb : b.Prime) (hr : r.Prime) (hbr : b < r) (hB : r ≤ B) :
    fermat256 b r = true := by
  unfold fermat256
  have hlt : r - 1 < 256 ^ 12 := by
    have h1 : B < 256 ^ 12 := by decide
    omega
  change Nat.beq (powMod256Aux b r 12 (r - 1)) 1 = true
  rw [powMod256Aux_eq b r 12 (r - 1) hlt]
  have hcop : Nat.Coprime b r := (Nat.coprime_primes hb hr).mpr (by omega)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hr] at hf
  unfold Nat.ModEq at hf
  rw [hf, Nat.mod_eq_of_lt hr.one_lt]
  rfl

private theorem mod_beq_zero_false {r q : ℕ} (hr : r.Prime) (hq1 : 1 < q) (hqr : q < r) :
    Nat.beq (Nat.mod r q) 0 = false := by
  apply TernaryCheck.beq_false
  intro h0
  have hd : q ∣ r := Nat.dvd_of_mod_eq_zero h0
  rcases hr.eq_one_or_self_of_dvd q hd with h1 | h2 <;> omega

private theorem keepBig_of_prime {r : ℕ} (hr : r.Prime) (h43 : 43 < r) (hB : r ≤ B) :
    keepBig r = true := by
  unfold keepBig
  rw [mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      mod_beq_zero_false hr (by decide) (by omega), sel_false,
      fermat256_ok Nat.prime_two hr (by omega) hB, sel_true,
      fermat256_ok Nat.prime_three hr (by omega) hB]

private theorem keepLit_eq {r : ℕ} (hr : 0 < r) : keepLit r = keepBig r := by
  cases r with
  | zero => omega
  | succ k =>
    change sel (keepBig (k + 1)) true false = keepBig (k + 1)
    cases keepBig (k + 1) <;> rfl

/- Section 2: Window invariant, min odd prime 43, and chain 3-adic budget -/

private def K0 : Finset ℕ := {5, 11, 19, 31, 37, 43, 47, 61, 73, 127, 191, 383, 751, 1531, 3061}

private def GoodX (X : Finset ℕ) : Prop :=
  BalanceProfile.Data 12 8 B X ∧ X.filter (· ≤ 3061) = K0

private theorem GoodX.prime {X : Finset ℕ} (hX : GoodX X) :
    ∀ r ∈ X, r.Prime ∧ 3 < r := BalanceProfile.Data.prime hX.1
private theorem GoodX.closed {X : Finset ℕ} (hX : GoodX X) :
    ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r + 1 → t ∈ X ∧ ¬ t * t ∣ r + 1 :=
  BalanceProfile.Data.closed hX.1
private theorem GoodX.unique {X : Finset ℕ} (hX : GoodX X) :
    ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r + 1 → t ∣ u + 1 → r = u :=
  BalanceProfile.Data.unique hX.1
private theorem GoodX.budget {X : Finset ℕ} (hX : GoodX X) :
    TernarySupport.spent X ≤ 7 := BalanceProfile.Data.budget hX.1
private theorem GoodX.cap {X : Finset ℕ} (hX : GoodX X) :
    TernarySupport.spent (X.filter (· ≤ B)) ≤ 6 := BalanceProfile.Data.cap hX.1
private theorem GoodX.window {X : Finset ℕ} (hX : GoodX X) :
    (B : ℚ) * BalanceProfile.target 12 8 < ((B : ℚ) + 1) * TernarySupport.weight X ∧
      TernarySupport.weight X < BalanceProfile.target 12 8 :=
  BalanceProfile.Data.window hX.1
private theorem GoodX.support {X : Finset ℕ} (hX : GoodX X) : TernaryPaths.Support X :=
  TernaryPaths.Support.mk hX.prime hX.closed hX.unique

private theorem no_small_odd_dvd {X : Finset ℕ} (hX : GoodX X) {y t : ℕ}
    (hy : y ∈ X) (hy3061 : 3061 < y) (ht : t.Prime) (ht2 : t ≠ 2) (ht3 : t ≠ 3)
    (hd : t ∣ y + 1) : 43 ≤ t := by
  by_contra hlt
  push Not at hlt
  have htX : t ∈ X := (hX.closed y hy t ht ht2 ht3 hd).1
  have htK : t ∈ K0 := by
    rw [← hX.2]
    exact Finset.mem_filter.mpr ⟨htX, by omega⟩
  have memX : ∀ u ∈ K0, u ∈ X := fun u hu => by
    rw [← hX.2] at hu
    exact (Finset.mem_filter.mp hu).1
  simp only [K0, Finset.mem_insert, Finset.mem_singleton] at htK
  rcases htK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := hX.unique 5 htX y hy 19 (memX 19 (by decide)) hd (by decide); omega
  · have := hX.unique 11 htX y hy 43 (memX 43 (by decide)) hd (by decide); omega
  · have := hX.unique 19 htX y hy 37 (memX 37 (by decide)) hd (by decide); omega
  · have := hX.unique 31 htX y hy 61 (memX 61 (by decide)) hd (by decide); omega
  · have := hX.unique 37 htX y hy 73 (memX 73 (by decide)) hd (by decide); omega
  all_goals omega

private def chainB (X : Finset ℕ) (r : ℕ) : Finset ℕ :=
  let base : Finset ℕ := if r ∈ X ∧ r ≤ B then {r} else ∅
  if h : ∃ y ∈ X, TernaryPaths.bigChild y = r ∧ r < y then
    base ∪ chainB X h.choose
  else base
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

private theorem chainB_subset (X : Finset ℕ) (r : ℕ) : chainB X r ⊆ X.filter (· ≤ B) := by
  induction r using chainB.induct X with
  | case1 r h ih =>
    rw [chainB, dif_pos h]
    refine Finset.union_subset ?_ ih
    split_ifs with hr
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr hr)
    · exact Finset.empty_subset _
  | case2 r h =>
    rw [chainB, dif_neg h]
    split_ifs with hr
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr hr)
    · exact Finset.empty_subset _

private theorem mem_chainB_ge (X : Finset ℕ) (r : ℕ) : ∀ x ∈ chainB X r, r ≤ x := by
  induction r using chainB.induct X with
  | case1 r h ih =>
    intro x hx
    rw [chainB, dif_pos h] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · split_ifs at h1 with hr
      · rw [Finset.mem_singleton.mp h1]
      · exact absurd h1 (Finset.notMem_empty x)
    · exact le_trans h.choose_spec.2.2.le (ih x h2)
  | case2 r h =>
    intro x hx
    rw [chainB, dif_neg h] at hx
    split_ifs at hx with hr
    · rw [Finset.mem_singleton.mp hx]
    · exact absurd hx (Finset.notMem_empty x)

private theorem self_mem_chainB {X : Finset ℕ} {r : ℕ} (hrX : r ∈ X) (hrB : r ≤ B) :
    r ∈ chainB X r := by
  rw [chainB]
  by_cases h : ∃ y ∈ X, TernaryPaths.bigChild y = r ∧ r < y
  · rw [dif_pos h, if_pos ⟨hrX, hrB⟩]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self r)
  · rw [dif_neg h, if_pos ⟨hrX, hrB⟩]
    exact Finset.mem_singleton_self r

private theorem chainB_parent {X : Finset ℕ} (c : TernaryPaths.Support X) {y : ℕ}
    (hy : y ∈ X) (h0 : TernaryPaths.bigChild y ≠ 0) :
    chainB X (TernaryPaths.bigChild y) =
      (if TernaryPaths.bigChild y ∈ X ∧ TernaryPaths.bigChild y ≤ B then {TernaryPaths.bigChild y} else ∅) ∪
        chainB X y := by
  have hex : ∃ y' ∈ X, TernaryPaths.bigChild y' = TernaryPaths.bigChild y ∧ TernaryPaths.bigChild y < y' := by
    refine ⟨y, hy, rfl, ?_⟩
    have := (TernaryPaths.bigChild_closed c hy h0).2
    have := (TernaryPaths.mem_odd3.mp (TernaryPaths.bigChild_mem h0)).1.two_le
    omega
  conv_lhs => rw [chainB, dif_pos hex]
  obtain ⟨hy', hb', -⟩ := hex.choose_spec
  rw [TernaryPaths.bigChild_inj c hy' hy (by rw [hb']; exact h0) hb']

private def chainCostB (X : Finset ℕ) (r : ℕ) : ℕ := TernarySupport.spent (chainB X r)
private def ancCostB (X : Finset ℕ) (r : ℕ) : ℕ := TernarySupport.spent ((chainB X r).erase r)

private theorem chainCostB_eq {X : Finset ℕ} {r : ℕ} (hrX : r ∈ X) (hrB : r ≤ B) :
    chainCostB X r = (r + 1).factorization 3 + ancCostB X r := by
  unfold chainCostB ancCostB TernarySupport.spent
  rw [add_comm, Finset.sum_erase_add _ _ (self_mem_chainB hrX hrB)]

private theorem ancCostB_parent {X : Finset ℕ} (c : TernaryPaths.Support X) {y : ℕ}
    (hy : y ∈ X) (h0 : TernaryPaths.bigChild y ≠ 0) :
    ancCostB X (TernaryPaths.bigChild y) = chainCostB X y := by
  unfold ancCostB chainCostB
  congr 1
  rw [chainB_parent c hy h0]
  have hlt : TernaryPaths.bigChild y < y := by
    have := (TernaryPaths.bigChild_closed c hy h0).2
    have := (TernaryPaths.mem_odd3.mp (TernaryPaths.bigChild_mem h0)).1.two_le
    omega
  have hnot : TernaryPaths.bigChild y ∉ chainB X y := fun hm => by
    have := mem_chainB_ge X y _ hm; omega
  ext x
  simp only [Finset.mem_erase, Finset.mem_union]
  split_ifs
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | hx⟩
      · exact absurd rfl hne
      · exact hx
    · intro hx
      exact ⟨fun h => hnot (h ▸ hx), Or.inr hx⟩
  · simp only [Finset.notMem_empty, false_or]
    exact ⟨fun h => h.2, fun hx => ⟨fun h => hnot (h ▸ hx), hx⟩⟩

private theorem mem_chainB_step {X : Finset ℕ} (_c : TernaryPaths.Support X) (r : ℕ) :
    r ∈ X → r ≤ B → ∀ x ∈ chainB X r,
      x = r ∨ (TernaryPaths.bigChild x ∈ chainB X r ∧ TernaryPaths.bigChild x < x) := by
  induction r using chainB.induct X with
  | case1 r h ih =>
    intro hrX hrB x hx
    rw [chainB, dif_pos h] at hx
    rw [if_pos ⟨hrX, hrB⟩] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Or.inl (Finset.mem_singleton.mp h1)
    · obtain ⟨hyX, hby, hry⟩ := h.choose_spec
      have hxB : x ≤ B := (Finset.mem_filter.mp (chainB_subset X _ h2)).2
      have hyx : h.choose ≤ x := mem_chainB_ge X _ x h2
      have hyB : h.choose ≤ B := le_trans hyx hxB
      rcases ih hyX hyB x h2 with rfl | ⟨hb, hlt⟩
      · right
        refine ⟨?_, by rw [hby]; exact hry⟩
        rw [hby]
        exact self_mem_chainB hrX hrB
      · right
        refine ⟨?_, hlt⟩
        rw [chainB, dif_pos h]
        exact Finset.mem_union_right _ hb
  | case2 r h =>
    intro hrX hrB x hx
    rw [chainB, dif_neg h, if_pos ⟨hrX, hrB⟩] at hx
    exact Or.inl (Finset.mem_singleton.mp hx)

private theorem chainB_disj {X : Finset ℕ} (c : TernaryPaths.Support X) {n q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ TernaryPaths.bottoms X n) (hq₂ : q₂ ∈ TernaryPaths.bottoms X n)
    (hq₁B : q₁ ≤ B) (hq₂B : q₂ ≤ B) (hne : q₁ ≠ q₂) :
    Disjoint (chainB X q₁) (chainB X q₂) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hnon : (chainB X q₁ ∩ chainB X q₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
  obtain ⟨x, hxdef⟩ : ∃ x, x = (chainB X q₁ ∩ chainB X q₂).min' hnon := ⟨_, rfl⟩
  have hx : x ∈ chainB X q₁ ∩ chainB X q₂ := hxdef ▸ Finset.min'_mem _ hnon
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨hq₁X, hnq₁, hnb₁⟩ := TernaryPaths.mem_bottoms hq₁
  obtain ⟨hq₂X, hnq₂, hnb₂⟩ := TernaryPaths.mem_bottoms hq₂
  rcases mem_chainB_step c q₁ hq₁X hq₁B x hx1 with rfl | ⟨hb1, hlt1⟩
  · rcases mem_chainB_step c q₂ hq₂X hq₂B x hx2 with h12 | ⟨hb2, _⟩
    · exact hne h12
    · have hbxX : TernaryPaths.bigChild x ∈ X := (Finset.mem_filter.mp (chainB_subset X q₂ hb2)).1
      have hbxge : q₂ ≤ TernaryPaths.bigChild x := mem_chainB_ge X q₂ _ hb2
      exact hnb₁ (Finset.mem_filter.mpr ⟨hbxX, lt_of_lt_of_le hnq₂ hbxge⟩)
  · rcases mem_chainB_step c q₂ hq₂X hq₂B x hx2 with rfl | ⟨hb2, _⟩
    · have hbxX : TernaryPaths.bigChild x ∈ X := (Finset.mem_filter.mp (chainB_subset X q₁ hb1)).1
      have hbxge : q₁ ≤ TernaryPaths.bigChild x := mem_chainB_ge X q₁ _ hb1
      exact hnb₂ (Finset.mem_filter.mpr ⟨hbxX, lt_of_lt_of_le hnq₁ hbxge⟩)
    · have hmem : TernaryPaths.bigChild x ∈ chainB X q₁ ∩ chainB X q₂ :=
        Finset.mem_inter.mpr ⟨hb1, hb2⟩
      have hle := Finset.min'_le _ _ hmem
      rw [← hxdef] at hle
      omega

private theorem sum_chainCostB_le {X : Finset ℕ} (hX : GoodX X) {n : ℕ} (hn : n ≤ B) :
    TernarySupport.spent (X.filter (· ≤ n)) +
      ∑ q ∈ (TernaryPaths.bottoms X n).filter (· ≤ B), chainCostB X q ≤ 6 := by
  classical
  set U := (TernaryPaths.bottoms X n).filter (· ≤ B)
  have hpw : (U : Set ℕ).PairwiseDisjoint (chainB X) := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨hb1, hB1⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hb2, hB2⟩ := Finset.mem_filter.mp hq₂
    exact chainB_disj hX.support hb1 hb2 hB1 hB2 hne
  have hsum : ∑ q ∈ U, chainCostB X q = TernarySupport.spent (U.biUnion (chainB X)) := by
    unfold chainCostB TernarySupport.spent
    rw [Finset.sum_biUnion hpw]
  have hdisj : Disjoint (X.filter (· ≤ n)) (U.biUnion (chainB X)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxn : x ≤ n := (Finset.mem_filter.mp hx1).2
    obtain ⟨q, hqU, hxq⟩ := Finset.mem_biUnion.mp hx2
    have hnq : n < q := (TernaryPaths.mem_bottoms (Finset.mem_filter.mp hqU).1).2.1
    have hqx : q ≤ x := mem_chainB_ge X q x hxq
    omega
  have hsub : X.filter (· ≤ n) ∪ U.biUnion (chainB X) ⊆ X.filter (· ≤ B) := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      obtain ⟨hxX, hxn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxX, le_trans hxn hn⟩
    · intro x hx
      obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx
      exact chainB_subset X q hxq
  have hle : TernarySupport.spent (X.filter (· ≤ n) ∪ U.biUnion (chainB X)) ≤
      TernarySupport.spent (X.filter (· ≤ B)) :=
    Finset.sum_le_sum_of_subset hsub
  rw [TernaryPaths.spent_union hdisj] at hle
  change TernarySupport.spent (X.filter (· ≤ n)) + TernarySupport.spent (U.biUnion (chainB X)) ≤ TernarySupport.spent (X.filter (· ≤ B)) at hle
  have hcap := hX.cap
  rw [hsum]
  omega

/- Section 3: Path mass soundness (pm0D0, pm0D1, pm0D2, pm1D1) -/

private theorem scanAux_ge (r : ℕ) (f : ℕ → ℕ) :
    ∀ ms acc, acc ≤ scanAux r f ms acc := by
  intro ms
  induction ms with
  | nil =>
    intro acc
    rw [scanAux_nil, sel_eq]
    split_ifs with h
    · exact TernaryCheck.ble_iff.mp h
    · exact le_rfl
  | cons m rest ih =>
    intro acc
    rw [scanAux_cons, sel_eq]
    split_ifs with h1
    · exact le_rfl
    · cases keepLit (2 * r * m - 1)
      · exact ih acc
      · rw [sel_true, sel_eq]
        split_ifs with h2
        · exact le_trans (TernaryCheck.ble_iff.mp h2) (ih _)
        · exact ih acc

private theorem scanAux_tail (r : ℕ) (hr : 0 < r) (f : ℕ → ℕ) :
    ∀ ms, (∀ m ∈ ms, 0 < m ∧ m ≤ 43) → ∀ acc, cdivF P (43 * r) ≤ scanAux r f ms acc := by
  intro ms
  induction ms with
  | nil =>
    intro _ acc
    rw [scanAux_nil, sel_eq]
    split_ifs with h
    · exact le_rfl
    · have := TernaryCheck.ble_iff.not.mp (by simpa using h)
      omega
  | cons m rest ih =>
    intro hms acc
    obtain ⟨hm0, hm43⟩ := hms m List.mem_cons_self
    rw [scanAux_cons, sel_eq]
    split_ifs with h1
    · have hle : cdivF P (43 * r) ≤ cdivF P (r * m) :=
        cdivF_anti (Nat.mul_pos hr hm0) (by nlinarith)
      exact le_trans hle (TernaryCheck.ble_iff.mp h1)
    · have hrest : ∀ x ∈ rest, 0 < x ∧ x ≤ 43 := fun x hx => hms x (List.mem_cons_of_mem _ hx)
      cases keepLit (2 * r * m - 1)
      · exact ih hrest acc
      · rw [sel_true, sel_eq]
        split_ifs
        · exact ih hrest _
        · exact ih hrest acc

private theorem scanAux_mem (r : ℕ) (hr : 0 < r) (f : ℕ → ℕ) :
    ∀ ms, ms.Pairwise (· ≤ ·) → (∀ m ∈ ms, 0 < m) → ∀ acc m, m ∈ ms →
      keepLit (2 * r * m - 1) = true →
      min (cdivF P (r * m)) (f (2 * r * m - 1)) ≤ scanAux r f ms acc := by
  intro ms
  induction ms with
  | nil => intro _ _ _ m hm; simp at hm
  | cons m0 rest ih =>
    intro hpw hpos acc m hm hk
    obtain ⟨hm0_le, hrest_pw⟩ := List.pairwise_cons.mp hpw
    have hm0_pos : 0 < m0 := hpos m0 List.mem_cons_self
    rw [scanAux_cons, sel_eq]
    split_ifs with h1
    · have hm0m : m0 ≤ m := by
        rcases List.mem_cons.mp hm with rfl | hmr
        · exact le_rfl
        · exact hm0_le m hmr
      have hle : cdivF P (r * m) ≤ cdivF P (r * m0) :=
        cdivF_anti (Nat.mul_pos hr hm0_pos) (Nat.mul_le_mul_left r hm0m)
      exact le_trans (min_le_left _ _) (le_trans hle (TernaryCheck.ble_iff.mp h1))
    · rcases List.mem_cons.mp hm with rfl | hmr
      · rw [hk, sel_true, sel_eq]
        split_ifs with h2
        · exact le_trans (min_le_right _ _) (scanAux_ge r f rest _)
        · have hlt : f (2 * r * m - 1) ≤ acc := by
            have := TernaryCheck.ble_iff.not.mp (by simpa using h2); omega
          exact le_trans (min_le_right _ _) (le_trans hlt (scanAux_ge r f rest acc))
      · have hpos' : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
        cases keepLit (2 * r * m0 - 1)
        · exact ih hrest_pw hpos' acc m hmr hk
        · rw [sel_true, sel_eq]
          split_ifs
          · exact ih hrest_pw hpos' _ m hmr hk
          · exact ih hrest_pw hpos' acc m hmr hk

private theorem mem_ms0_of_lt43 {m : ℕ} (hm0 : 0 < m) (hm43 : m < 43)
    (hodd : TernaryPaths.odd3 m = ∅) (h3 : m.factorization 3 = 0) : m ∈ ms0 := by
  have hsh := TernaryPaths.shift_split (by omega : m ≠ 0)
  rw [h3, hodd, pow_zero, mul_one, Finset.prod_empty, mul_one] at hsh
  set a := m.factorization 2
  have ha : a ≤ 5 := by
    by_contra h
    push Not at h
    have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) h
    omega
  rw [hsh]
  interval_cases a <;> decide

private theorem mem_ms1_of_lt43 {m : ℕ} (hm0 : 0 < m) (hm43 : m < 43)
    (hodd : TernaryPaths.odd3 m = ∅) (h3 : m.factorization 3 ≤ 1) : m ∈ ms1 := by
  have hsh := TernaryPaths.shift_split (by omega : m ≠ 0)
  rw [hodd, Finset.prod_empty, mul_one] at hsh
  set a := m.factorization 2
  set b := m.factorization 3
  interval_cases b
  · simp only [pow_zero, mul_one] at hsh
    have ha : a ≤ 5 := by
      by_contra h
      push Not at h
      have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) h
      omega
    rw [hsh]
    interval_cases a <;> decide
  · simp only [pow_one] at hsh
    have ha : a ≤ 3 := by
      by_contra h
      push Not at h
      have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) h
      omega
    rw [hsh]
    interval_cases a <;> decide

private theorem pm0D0_sound {X : Finset ℕ} (c : TernaryPaths.Support X) {r : ℕ} (hr : 1 ≤ r) :
    (P : ℚ) * TernaryPaths.mass X r ≤ pm0D0 r := by
  unfold pm0D0
  rw [P2_eq, cdivF_eq]
  calc (P : ℚ) * TernaryPaths.mass X r
      ≤ P * (2 / ((r : ℚ) + 1)) := mul_le_mul_of_nonneg_left (TernaryPaths.mass_le_two c r hr) (by positivity)
    _ = ((2 * P : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) := by push_cast; ring
    _ ≤ TernaryPaths.cdiv (2 * P) (r + 1) := TernaryPaths.le_cdiv (by omega)

private theorem parent_mass_le_cdiv {X : Finset ℕ} (c : TernaryPaths.Support X) {r m y : ℕ}
    (hy1 : y + 1 = 2 * r * m) (hr : 0 < r) (hm : 0 < m) :
    (P : ℚ) * TernaryPaths.mass X y ≤ cdivF P (r * m) := by
  have hy_ge1 : 1 ≤ y := by nlinarith
  have h2 := TernaryPaths.mass_le_two c y hy_ge1
  have hyq : ((y : ℚ) + 1) = 2 * ((r * m : ℕ) : ℚ) := by
    have : ((y + 1 : ℕ) : ℚ) = ((2 * r * m : ℕ) : ℚ) := by exact_mod_cast hy1
    push_cast at this ⊢
    linarith
  calc (P : ℚ) * TernaryPaths.mass X y
      ≤ P * (2 / ((y : ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (P : ℚ) / ((r * m : ℕ) : ℚ) := by rw [hyq]; ring
    _ ≤ cdivF P (r * m) := by rw [cdivF_eq]; exact TernaryPaths.le_cdiv (Nat.mul_pos hr hm)

private theorem scanAux_parent_sound {X : Finset ℕ} (hX : GoodX X) {r : ℕ} {f : ℕ → ℕ}
    {ms : List ℕ} {bud : ℕ}
    (_hrX : r ∈ X) (hr3061 : 3061 < r) (_hrB : r ≤ B)
    (hpw : ms.Pairwise (· ≤ ·)) (hms43 : ∀ m ∈ ms, 0 < m ∧ m ≤ 43)
    (hms_cov : ∀ m, 0 < m → m < 43 → TernaryPaths.odd3 m = ∅ → m.factorization 3 ≤ bud → m ∈ ms)
    (hanc : ancCostB X r ≤ bud)
    (hf : ∀ y ∈ X, TernaryPaths.bigChild y = r → y ≤ B → (P : ℚ) * TernaryPaths.mass X y ≤ f y) :
    ∀ y ∈ X, TernaryPaths.bigChild y = r → r < y →
      (P : ℚ) * TernaryPaths.mass X y ≤ scanAux r f ms BBOUND := by
  intro y hy hb hry
  have c := hX.support
  by_cases hyB : B < y
  · have hfree := TernaryPaths.mass_le_free c (P := P) hy hyB
    have h1 : BBOUND ≤ scanAux r f ms BBOUND := scanAux_ge r f ms BBOUND
    have hbb : TernaryPaths.cdiv (2 * P) (B + 2) = BBOUND := by rw [BBOUND_eq, P2_eq, cdivF_eq]
    rw [hbb] at hfree
    exact hfree.trans (by exact_mod_cast h1)
  · push Not at hyB
    have h0 : TernaryPaths.bigChild y ≠ 0 := by omega
    obtain ⟨m, hym, h3m, hodd⟩ := TernaryPaths.parent_shape c hy h0
    rw [hb] at hym
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hym)
    by_cases hm43 : 43 ≤ m
    · have h1 := parent_mass_le_cdiv c hym (by omega) hm0
      have h2 : cdivF P (r * m) ≤ cdivF P (43 * r) :=
        cdivF_anti (by omega) (by nlinarith)
      have h3 := scanAux_tail r (by omega) f ms hms43 BBOUND
      exact h1.trans (by exact_mod_cast le_trans h2 h3)
    · push Not at hm43
      have hodd_emp : TernaryPaths.odd3 m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        obtain ⟨htp, htd, -, ht2, ht3⟩ := TernaryPaths.mem_odd3.mp ht
        have hty : t ∣ y + 1 := htd.trans ⟨2 * r, by rw [hym]; ring⟩
        have ht43 := no_small_odd_dvd hX hy (by omega) htp ht2 ht3 hty
        have htm : t ≤ m := Nat.le_of_dvd hm0 htd
        omega
      have hy3 : m.factorization 3 ≤ bud := by
        rw [← h3m]
        have h1 : ancCostB X r = chainCostB X y := by
          rw [← hb]; exact ancCostB_parent c hy h0
        have h2 := chainCostB_eq hy hyB
        omega
      have hm_mem : m ∈ ms := hms_cov m hm0 hm43 hodd_emp hy3
      have hk : keepLit (2 * r * m - 1) = true := by
        have hyeq : 2 * r * m - 1 = y := by omega
        rw [hyeq, keepLit_eq (by omega)]
        exact keepBig_of_prime (hX.prime y hy).1 (by omega) hyB
      have hmin := scanAux_mem r (by omega) f ms hpw (fun x hx => (hms43 x hx).1) BBOUND m hm_mem hk
      have hyeq : 2 * r * m - 1 = y := by omega
      rw [hyeq] at hmin
      have h1 := parent_mass_le_cdiv c hym (by omega) hm0
      have h2 := hf y hy hb hyB
      have hle : (P : ℚ) * TernaryPaths.mass X y ≤ (min (cdivF P (r * m)) (f y) : ℕ) := by
        rcases le_total (cdivF P (r * m)) (f y) with h | h
        · rw [min_eq_left h]; exact h1
        · rw [min_eq_right h]; exact h2
      exact hle.trans (by exact_mod_cast hmin)

private theorem lift_parent_bound {X : Finset ℕ} {r S : ℕ}
    (hS : ∀ y ∈ X, TernaryPaths.bigChild y = r → r < y → (P : ℚ) * TernaryPaths.mass X y ≤ S) :
    (P : ℚ) * TernaryPaths.mass X r ≤ cdivF (P + r * S) (r + 1) := by
  have hP' : (0 : ℚ) < P := by exact_mod_cast P_pos
  have hM := TernaryPaths.mass_le_of_parents (X := X) (r := r) (M := (S : ℚ) / P) (by positivity)
    (fun y hy hb hlt => by rw [le_div_iff₀ hP']; linarith [hS y hy hb hlt])
  calc (P : ℚ) * TernaryPaths.mass X r
      ≤ P * ((1 + r * ((S : ℚ) / P)) / ((r : ℚ) + 1)) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ((P + r * S : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) := by push_cast; field_simp
    _ ≤ cdivF (P + r * S) (r + 1) := by rw [cdivF_eq]; exact TernaryPaths.le_cdiv (by omega)

private theorem pm0D1_sound {X : Finset ℕ} (hX : GoodX X) {r : ℕ}
    (hrX : r ∈ X) (hr3061 : 3061 < r) (hrB : r ≤ B) (hanc : ancCostB X r = 0) :
    (P : ℚ) * TernaryPaths.mass X r ≤ pm0D1 r :=
  lift_parent_bound (scanAux_parent_sound (bud := 0) hX hrX hr3061 hrB
    (by decide) (by decide) (fun m hm0 hm43 hodd h3 => mem_ms0_of_lt43 hm0 hm43 hodd (by omega))
    (by omega) (fun y hy _ _ => pm0D0_sound hX.support (by have := (hX.prime y hy).2; omega)))

private theorem pm0D2_sound {X : Finset ℕ} (hX : GoodX X) {r : ℕ}
    (hrX : r ∈ X) (hr3061 : 3061 < r) (hrB : r ≤ B) (hanc : ancCostB X r = 0) :
    (P : ℚ) * TernaryPaths.mass X r ≤ pm0D2 r :=
  lift_parent_bound (scanAux_parent_sound (bud := 0) hX hrX hr3061 hrB
    (by decide) (by decide) (fun m hm0 hm43 hodd h3 => mem_ms0_of_lt43 hm0 hm43 hodd (by omega))
    (by omega) (fun y hy hb hyB => by
      have h0 : TernaryPaths.bigChild y ≠ 0 := by omega
      have hyanc : ancCostB X y = 0 := by
        have h1 : ancCostB X r = chainCostB X y := by rw [← hb]; exact ancCostB_parent hX.support hy h0
        have h2 := chainCostB_eq hy hyB
        omega
      have hry : r < y := by
        have := (TernaryPaths.bigChild_closed hX.support hy h0).2; omega
      exact pm0D1_sound hX hy (by omega) hyB hyanc))

private theorem pm1D1_sound {X : Finset ℕ} (hX : GoodX X) {r : ℕ}
    (hrX : r ∈ X) (hr3061 : 3061 < r) (hrB : r ≤ B) (hanc : ancCostB X r ≤ 1) :
    (P : ℚ) * TernaryPaths.mass X r ≤ pm1D1 r :=
  lift_parent_bound (scanAux_parent_sound (bud := 1) hX hrX hr3061 hrB
    (by decide) (by decide) (fun m hm0 hm43 hodd h3 => mem_ms1_of_lt43 hm0 hm43 hodd h3)
    hanc (fun y hy _ _ => pm0D0_sound hX.support (by have := (hX.prime y hy).2; omega)))

private theorem pm0Lit_eq {r : ℕ} (hr : 0 < r) : pm0Lit r = pm0D2 r := by
  cases r with
  | zero => omega
  | succ k => simp [pm0Lit]

private theorem pm1Lit_eq {r : ℕ} (hr : 0 < r) : pm1Lit r = pm1D1 r := by
  cases r with
  | zero => omega
  | succ k => simp [pm1Lit]

/- Section 4: Leaf table soundness (tab0, tab10, tab11) -/

private def enumLeavesW : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | f + 1, w, acc =>
    if B + 1 < w then acc
    else enumLeavesW f (2 * w) (if 3061 < w - 1 ∧ keepBig (w - 1) = true then (w - 1) :: acc else acc)

private def enumLeaves (j : ℕ) : List ℕ := (enumLeavesW 90 (2 * 3 ^ j) []).reverse

private def L0_list : List ℕ :=
  [8191, 131071, 524287, 2147483647, 2305843009213693951]

private def L1_only : List ℕ :=
  [6143, 786431, 51539607551, 824633720831, 26388279066623,
   108086391056891903, 55340232221128654847, 226673591177742970257407]

private def L1_list : List (ℕ × ℕ) :=
  [(6143, 1), (8191, 0), (131071, 0), (524287, 0), (786431, 1), (2147483647, 0),
   (51539607551, 1), (824633720831, 1), (26388279066623, 1), (108086391056891903, 1),
   (2305843009213693951, 0), (55340232221128654847, 1), (226673591177742970257407, 1)]

private theorem enumLeaves0_eq : enumLeaves 0 = L0_list := by decide +kernel
private theorem enumLeaves1_eq : enumLeaves 1 = L1_only := by decide +kernel

private theorem enumLeavesW_acc (x : ℕ) : ∀ f w acc, x ∈ acc → x ∈ enumLeavesW f w acc := by
  intro f
  induction f with
  | zero => intro w acc hx; exact hx
  | succ f ih =>
    intro w acc hx
    simp only [enumLeavesW]
    split_ifs
    · exact hx
    · exact ih _ _ (List.mem_cons_of_mem _ hx)
    · exact ih _ _ hx

private theorem mem_enumLeavesW : ∀ f w acc i x, i < f → x + 1 = w * 2 ^ i →
    3061 < x → x ≤ B → keepBig x = true → x ∈ enumLeavesW f w acc := by
  intro f
  induction f with
  | zero => intro _ _ i _ hi; omega
  | succ f ih =>
    intro w acc i x hi hx h3061 hxB hk
    have hw : w ≤ B + 1 := by
      have : w ≤ w * 2 ^ i := Nat.le_mul_of_pos_right w (by positivity)
      omega
    simp only [enumLeavesW, if_neg (by omega : ¬ B + 1 < w)]
    rcases i with _ | i
    · have hxw : w - 1 = x := by simp at hx; omega
      rw [if_pos ⟨by omega, by rw [hxw]; exact hk⟩]
      exact enumLeavesW_acc x _ _ _ (by rw [hxw]; exact List.mem_cons_self)
    · exact ih (2 * w) _ i x (by omega) (by rw [hx, pow_succ]; ring) h3061 hxB hk

private theorem mem_enumLeaves {X : Finset ℕ} (hX : GoodX X) {q j : ℕ}
    (hqX : q ∈ X) (hq3061 : 3061 < q) (hqB : q ≤ B) (h0 : TernaryPaths.bigChild q = 0)
    (hj : (q + 1).factorization 3 = j) : q ∈ enumLeaves j := by
  have hsh := TernaryPaths.shift_eq hX.support hqX
  rw [TernaryPaths.odd3_eq_empty h0, Finset.prod_empty, mul_one, hj] at hsh
  have hqo := hX.prime q hqX
  have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
  have ha : 1 ≤ (q + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
  obtain ⟨i, hi⟩ : ∃ i, (q + 1).factorization 2 = i + 1 := ⟨(q + 1).factorization 2 - 1, by omega⟩
  rw [hi] at hsh
  have hx : q + 1 = (2 * 3 ^ j) * 2 ^ i := by rw [hsh, pow_succ]; ring
  have hi90 : i < 90 := by
    by_contra h
    push Not at h
    have h1 : 2 ^ 90 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
    have h2 : 2 ^ i ≤ (2 * 3 ^ j) * 2 ^ i := Nat.le_mul_of_pos_left _ (by positivity)
    have h3 : B + 1 < 2 ^ 90 := by decide
    omega
  rw [enumLeaves, List.mem_reverse]
  exact mem_enumLeavesW 90 (2 * 3 ^ j) [] i q hi90 hx hq3061 hqB
    (keepBig_of_prime hqo.1 (by omega) hqB)

private def sum0L (L : List ℕ) : ℕ :=
  L.foldr (fun r acc => pm0D2 r + acc) 0

private def specTab0 (be : ℕ) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], be)
  | r :: rest => ((r, be + sum0L (r :: rest)) :: (specTab0 be rest).1, be)

private def sum0Pairs (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun x acc => if x.2 = 0 then pm0D2 x.1 + acc else acc) 0

private def bonus1Pairs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (r, j) :: rest =>
    max (bonus1Pairs rest) (if j = 0 then pm1D1 r - pm0D2 r else pm0D2 r)

private def specTab11 (be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | [] => ([], be)
  | x :: rest =>
    ((x.1, be + sum0Pairs (x :: rest) + bonus1Pairs (x :: rest)) :: (specTab11 be rest).1, be)

private theorem tab0_eq : specTab0 524288 L0_list = tab0 := by decide +kernel
private theorem tab10_eq : specTab0 786432 L0_list = tab10 := by decide +kernel
private theorem tab11_eq : specTab11 786432 L1_list = tab11 := by decide +kernel

private theorem specTab0_snd (be : ℕ) (L : List ℕ) : (specTab0 be L).2 = be := by
  cases L <;> rfl

private theorem specTab11_snd (be : ℕ) (L : List (ℕ × ℕ)) : (specTab11 be L).2 = be := by
  cases L <;> rfl

private theorem leafAt_specTab0 (be n : ℕ) :
    ∀ L : List ℕ, L.Pairwise (· < ·) →
      leafAt (specTab0 be L).1 (specTab0 be L).2 n = be + sum0L (L.filter (fun r => decide (n < r))) := by
  intro L
  induction L with
  | nil => intro _; simp [specTab0, leafAt, sum0L]
  | cons r rest ih =>
    intro hpw
    obtain ⟨hr_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have h2 : (specTab0 be (r :: rest)).2 = (specTab0 be rest).2 := by simp [specTab0_snd]
    rw [h2, specTab0, leafAt_cons, sel_eq]
    by_cases hrn : r ≤ n
    · rw [if_pos (TernaryCheck.ble_iff.mpr hrn), ih hpw']
      simp [show ¬ n < r by omega]
    · rw [if_neg (by rw [TernaryCheck.ble_false hrn]; decide)]
      have hall : ∀ x ∈ r :: rest, decide (n < x) = true := by
        intro x hx
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := hr_lt x hx'; omega
      rw [List.filter_eq_self.mpr hall]

private theorem leafAt_specTab11 (be n : ℕ) :
    ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Pairwise (· < ·) →
      leafAt (specTab11 be L).1 (specTab11 be L).2 n =
        be + sum0Pairs (L.filter (fun x => decide (n < x.1))) +
          bonus1Pairs (L.filter (fun x => decide (n < x.1))) := by
  intro L
  induction L with
  | nil => intro _; simp [specTab11, leafAt, sum0Pairs, bonus1Pairs]
  | cons x rest ih =>
    intro hpw
    obtain ⟨hx_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have h2 : (specTab11 be (x :: rest)).2 = (specTab11 be rest).2 := by simp [specTab11_snd]
    rw [h2, specTab11, leafAt_cons, sel_eq]
    by_cases hxn : x.1 ≤ n
    · rw [if_pos (TernaryCheck.ble_iff.mpr hxn), ih hpw']
      simp [show ¬ n < x.1 by omega]
    · rw [if_neg (by rw [TernaryCheck.ble_false hxn]; decide)]
      have hall : ∀ y ∈ x :: rest, decide (n < y.1) = true := by
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hx_lt y.1 (List.mem_map_of_mem hy'); omega
      rw [List.filter_eq_self.mpr hall]

private theorem sum_le_sum0L {S : Finset ℕ} {L : List ℕ}
    (hnd : L.Nodup) (hsub : ∀ q ∈ S, q ∈ L) :
    ∑ q ∈ S, pm0D2 q ≤ sum0L L := by
  have h1 : sum0L L = ∑ q ∈ L.toFinset, pm0D2 q := by
    clear hsub
    induction L with
    | nil => simp [sum0L]
    | cons r rest ih =>
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [sum0L, List.foldr_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnot)]
      exact congrArg (pm0D2 r + ·) (ih hnd')
  rw [h1]
  exact Finset.sum_le_sum_of_subset (fun q hq => List.mem_toFinset.mpr (hsub q hq))

private theorem sum0Pairs_eq {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup) :
    sum0Pairs L = ∑ q ∈ ((L.filter (fun x => decide (x.2 = 0))).map Prod.fst).toFinset, pm0D2 q := by
  induction L with
  | nil => simp [sum0Pairs]
  | cons x rest ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hstep : sum0Pairs (x :: rest) = if x.2 = 0 then pm0D2 x.1 + sum0Pairs rest else sum0Pairs rest := rfl
    rw [hstep, List.filter_cons]
    by_cases hx : x.2 = 0
    · simp only [hx, decide_true, if_true, List.map_cons, List.toFinset_cons]
      have hnot' : x.1 ∉ ((rest.filter (fun y => decide (y.2 = 0))).map Prod.fst).toFinset := by
        intro hm
        rw [List.mem_toFinset, List.mem_map] at hm
        obtain ⟨y, hy, hyx⟩ := hm
        exact hnot (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyx⟩)
      rw [Finset.sum_insert hnot', ih hnd']
    · simp only [hx, decide_false, if_false]
      exact ih hnd'

private theorem bonus1Pairs_ge {L : List (ℕ × ℕ)} {r j : ℕ} (hm : (r, j) ∈ L) :
    (if j = 0 then pm1D1 r - pm0D2 r else pm0D2 r) ≤ bonus1Pairs L := by
  induction L with
  | nil => simp at hm
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    simp only [bonus1Pairs]
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact le_max_right _ _
    · exact le_trans (ih h) (le_max_left _ _)

private theorem leaf_large_bound {X : Finset ℕ} (hX : GoodX X) {n sp : ℕ}
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n))) :
    (P : ℚ) * ∑ q ∈ ((TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0)).filter (fun q => ¬ q ≤ B),
      TernaryPaths.mass X q ≤ (TernaryPaths.beyond P B (7 - sp) : ℚ) := by
  classical
  set G := ((TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0)).filter (fun q => ¬ q ≤ B)
  have hG {q} (hq : q ∈ G) : q ∈ TernaryPaths.bottoms X n ∧ TernaryPaths.bigChild q = 0 ∧ B < q := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hl
    exact ⟨hb, h0, by omega⟩
  have hdisj : Disjoint (X.filter (· ≤ n)) G :=
    Finset.disjoint_left.mpr (fun q hqK hqG => by
      have := (TernaryPaths.mem_bottoms (hG hqG).1).2.1
      have := (Finset.mem_filter.mp hqK).2
      omega)
  have hGsum : ∑ q ∈ G, (q + 1).factorization 3 ≤ 7 - sp := by
    have hsub : X.filter (· ≤ n) ∪ G ⊆ X := by
      refine Finset.union_subset (Finset.filter_subset _ _) (fun q hq => (TernaryPaths.mem_bottoms (hG hq).1).1)
    have h1 : TernarySupport.spent (X.filter (· ≤ n) ∪ G) ≤ TernarySupport.spent X :=
      Finset.sum_le_sum_of_subset hsub
    have h2 := TernaryPaths.spent_union hdisj
    have hbud := hX.budget
    omega
  have hGm := TernaryPaths.leaf_mass_le hX.support (N := B) (F := G)
    (fun q hq => (TernaryPaths.mem_bottoms (hG hq).1).1)
    (fun q hq => (hG hq).2.1)
    (fun q hq => (hG hq).2.2)
    hGsum
  calc (P : ℚ) * ∑ q ∈ G, TernaryPaths.mass X q
      ≤ P * (4 * (((7 - sp : ℕ) : ℚ) + 1) / ((B : ℚ) + 2)) :=
        mul_le_mul_of_nonneg_left hGm (by positivity)
    _ = ((4 * P * (7 - sp + 1) : ℕ) : ℚ) / ((B + 2 : ℕ) : ℚ) := by push_cast; ring
    _ ≤ TernaryPaths.beyond P B (7 - sp) := TernaryPaths.le_cdiv (by omega)

private theorem leaf0_sound {X : Finset ℕ} (hX : GoodX X) {n sp be : ℕ}
    (hn3061 : 3061 ≤ n) (_hnB : n ≤ B)
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    (hbe : TernaryPaths.beyond P B (7 - sp) = be)
    (hzero : ∀ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0 ∧ q ≤ B),
      chainCostB X q = 0) :
    (P : ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0),
      TernaryPaths.mass X q ≤ (leafAt (specTab0 be L0_list).1 (specTab0 be L0_list).2 n : ℚ) := by
  classical
  set Lf := (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  have hGq := leaf_large_bound hX hsp
  rw [hbe] at hGq
  have hL0_pw : L0_list.Pairwise (· < ·) := by decide
  rw [leafAt_specTab0 be n L0_list hL0_pw]
  have hSsub : ∀ q ∈ S, q ∈ L0_list.filter (fun r => decide (n < r)) := by
    intro q hq
    obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hl
    obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hb
    have hz : chainCostB X q = 0 := hzero q (Finset.mem_filter.mpr ⟨hb, h0, hqB⟩)
    have hq3 : (q + 1).factorization 3 = 0 := by have := chainCostB_eq hqX hqB; omega
    have hmem := mem_enumLeaves hX hqX (by omega) hqB h0 hq3
    rw [enumLeaves0_eq] at hmem
    exact List.mem_filter.mpr ⟨hmem, decide_eq_true hnq⟩
  have hSbound : (P : ℚ) * ∑ q ∈ S, TernaryPaths.mass X q ≤ (sum0L (L0_list.filter (fun r => decide (n < r))) : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P : ℚ) * TernaryPaths.mass X q
        ≤ ∑ q ∈ S, (pm0D2 q : ℚ) := Finset.sum_le_sum (fun q hq => by
          obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hq
          obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hl
          obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hb
          have hz : chainCostB X q = 0 := hzero q (Finset.mem_filter.mpr ⟨hb, h0, hqB⟩)
          have hanc : ancCostB X q = 0 := by have := chainCostB_eq hqX hqB; omega
          exact pm0D2_sound hX hqX (by omega) hqB hanc)
      _ = ((∑ q ∈ S, pm0D2 q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast sum_le_sum0L ((hL0_pw.imp (fun h => ne_of_lt h)).filter _) hSsub
  push_cast
  linarith

private theorem leaf1_sound {X : Finset ℕ} (hX : GoodX X) {n : ℕ}
    (hn3061 : 3061 ≤ n) (_hnB : n ≤ B)
    (hsp : 5 ≤ TernarySupport.spent (X.filter (· ≤ n)))
    (hbud : ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0 ∧ q ≤ B),
      chainCostB X q ≤ 1) :
    (P : ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0),
      TernaryPaths.mass X q ≤ (leafAt tab11.1 tab11.2 n : ℚ) := by
  classical
  set Lf := (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  have hGq := leaf_large_bound hX hsp
  have hbe2 : TernaryPaths.beyond P B (7 - 5) = 786432 := beyond2_eq
  rw [hbe2] at hGq
  have hL1_pw : (L1_list.map Prod.fst).Pairwise (· < ·) := by decide
  rw [← tab11_eq, leafAt_specTab11 786432 n L1_list hL1_pw]
  set F := L1_list.filter (fun x => decide (n < x.1))
  have hF_nd : (F.map Prod.fst).Nodup := by
    have hsub : (F.map Prod.fst).Sublist (L1_list.map Prod.fst) := (List.filter_sublist).map Prod.fst
    exact (hL1_pw.imp (fun h => ne_of_lt h)).sublist hsub
  have hL0_in : ∀ q ∈ L0_list, (q, 0) ∈ L1_list := by decide
  have hL1_in : ∀ q ∈ L1_only, (q, 1) ∈ L1_list := by decide
  set F0 := ((F.filter (fun x => decide (x.2 = 0))).map Prod.fst).toFinset
  have hsum0 : sum0Pairs F = ∑ q ∈ F0, pm0D2 q := sum0Pairs_eq hF_nd
  have hmemF0 : ∀ q ∈ S, (q + 1).factorization 3 = 0 → q ∈ F0 := by
    intro q hq h3
    obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hl
    obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hb
    have hmem := mem_enumLeaves hX hqX (by omega) hqB h0 h3
    rw [enumLeaves0_eq] at hmem
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(q, 0), List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hL0_in q hmem, decide_eq_true hnq⟩, rfl⟩, rfl⟩
  have hSbound : (P : ℚ) * ∑ q ∈ S, TernaryPaths.mass X q ≤ ((sum0Pairs F + bonus1Pairs F : ℕ) : ℚ) := by
    by_cases hex : ∃ q ∈ S, 1 ≤ chainCostB X q
    · obtain ⟨q0, hq0S, hq0c⟩ := hex
      have hSeq : S = (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0 ∧ q ≤ B) := by
        ext x; simp [S, Lf, and_assoc]
      have hsumS : ∑ q ∈ S, chainCostB X q ≤ 1 := by rwa [hSeq]
      have hq0eq : chainCostB X q0 = 1 := by
        have := Finset.single_le_sum (f := chainCostB X) (fun _ _ => Nat.zero_le _) hq0S
        omega
      have hrest0 : ∀ q ∈ S.erase q0, chainCostB X q = 0 := by
        intro q hq
        have h1 := Finset.sum_erase_add S (chainCostB X) hq0S
        have h2 := Finset.single_le_sum (f := chainCostB X) (fun _ _ => Nat.zero_le _) hq
        omega
      obtain ⟨hl0, hq0B⟩ := Finset.mem_filter.mp hq0S
      obtain ⟨hb0, h00⟩ := Finset.mem_filter.mp hl0
      obtain ⟨hq0X, hnq0, -⟩ := TernaryPaths.mem_bottoms hb0
      have hq0split := chainCostB_eq hq0X hq0B
      have hrest_sub : S.erase q0 ⊆ F0 := fun q hq =>
        hmemF0 q (Finset.mem_of_mem_erase hq) (by
          have hqS := Finset.mem_of_mem_erase hq
          have hqB := (Finset.mem_filter.mp hqS).2
          have hqX := (TernaryPaths.mem_bottoms (Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1).1).1
          have := chainCostB_eq hqX hqB
          have := hrest0 q hq
          omega)
      have hrest_bound : (P : ℚ) * ∑ q ∈ S.erase q0, TernaryPaths.mass X q ≤
          ((∑ q ∈ S.erase q0, pm0D2 q : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqS := Finset.mem_of_mem_erase hq
        obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hqS
        obtain ⟨hb, _⟩ := Finset.mem_filter.mp hl
        obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hb
        have := chainCostB_eq hqX hqB
        have := hrest0 q hq
        exact pm0D2_sound hX hqX (by omega) hqB (by omega)
      rw [← Finset.add_sum_erase S _ hq0S, mul_add]
      by_cases hq03 : (q0 + 1).factorization 3 = 0
      · -- Subcase: v3(q0+1) = 0, ancCostB q0 = 1
        have hq0F0 : q0 ∈ F0 := hmemF0 q0 hq0S hq03
        have hq0F : (q0, 0) ∈ F := by
          have hmem := mem_enumLeaves hX hq0X (by omega) hq0B h00 hq03
          rw [enumLeaves0_eq] at hmem
          exact List.mem_filter.mpr ⟨hL0_in q0 hmem, decide_eq_true hnq0⟩
        have hbon : pm1D1 q0 - pm0D2 q0 ≤ bonus1Pairs F := by
          simpa using bonus1Pairs_ge hq0F
        have hpm1 : (P : ℚ) * TernaryPaths.mass X q0 ≤ pm1D1 q0 :=
          pm1D1_sound hX hq0X (by omega) hq0B (by omega)
        have hsub' : S.erase q0 ⊆ F0.erase q0 := fun q hq =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hrest_sub hq⟩
        have hsum_er : ∑ q ∈ S.erase q0, pm0D2 q + pm0D2 q0 ≤ ∑ q ∈ F0, pm0D2 q := by
          have h1 := Finset.sum_le_sum_of_subset (f := pm0D2) hsub'
          have h2 := Finset.sum_erase_add F0 pm0D2 hq0F0
          omega
        have hnat : pm1D1 q0 + ∑ q ∈ S.erase q0, pm0D2 q ≤ sum0Pairs F + bonus1Pairs F := by
          rw [hsum0]; omega
        have hqnat : (pm1D1 q0 : ℚ) + ((∑ q ∈ S.erase q0, pm0D2 q : ℕ) : ℚ) ≤
            ((sum0Pairs F + bonus1Pairs F : ℕ) : ℚ) := by exact_mod_cast hnat
        linarith
      · -- Subcase: v3(q0+1) = 1, ancCostB q0 = 0
        have hq03_1 : (q0 + 1).factorization 3 = 1 := by omega
        have hq0F : (q0, 1) ∈ F := by
          have hmem := mem_enumLeaves hX hq0X (by omega) hq0B h00 hq03_1
          rw [enumLeaves1_eq] at hmem
          exact List.mem_filter.mpr ⟨hL1_in q0 hmem, decide_eq_true hnq0⟩
        have hbon : pm0D2 q0 ≤ bonus1Pairs F := by
          simpa using bonus1Pairs_ge hq0F
        have hpm0 : (P : ℚ) * TernaryPaths.mass X q0 ≤ pm0D2 q0 :=
          pm0D2_sound hX hq0X (by omega) hq0B (by omega)
        have hsum_er : ∑ q ∈ S.erase q0, pm0D2 q ≤ ∑ q ∈ F0, pm0D2 q :=
          Finset.sum_le_sum_of_subset hrest_sub
        have hnat : pm0D2 q0 + ∑ q ∈ S.erase q0, pm0D2 q ≤ sum0Pairs F + bonus1Pairs F := by
          rw [hsum0]; omega
        have hqnat : (pm0D2 q0 : ℚ) + ((∑ q ∈ S.erase q0, pm0D2 q : ℕ) : ℚ) ≤
            ((sum0Pairs F + bonus1Pairs F : ℕ) : ℚ) := by exact_mod_cast hnat
        linarith
    · -- All q ∈ S have chainCostB X q = 0
      push Not at hex
      have hSsub : S ⊆ F0 := fun q hq =>
        hmemF0 q hq (by
          have hqB := (Finset.mem_filter.mp hq).2
          have hqX := (TernaryPaths.mem_bottoms (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
          have := chainCostB_eq hqX hqB
          have := hex q hq
          omega)
      rw [Finset.mul_sum]
      calc ∑ q ∈ S, (P : ℚ) * TernaryPaths.mass X q
          ≤ ∑ q ∈ S, (pm0D2 q : ℚ) := Finset.sum_le_sum (fun q hq => by
            obtain ⟨hl, hqB⟩ := Finset.mem_filter.mp hq
            obtain ⟨hb, _⟩ := Finset.mem_filter.mp hl
            obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hb
            have := chainCostB_eq hqX hqB
            have := hex q hq
            exact pm0D2_sound hX hqX (by omega) hqB (by omega))
        _ = ((∑ q ∈ S, pm0D2 q : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ((sum0Pairs F + bonus1Pairs F : ℕ) : ℚ) := by
            have := Finset.sum_le_sum_of_subset (f := pm0D2) hSsub
            rw [hsum0]
            exact_mod_cast le_trans this (Nat.le_add_right _ _)
  have hGq' : (P : ℚ) * ∑ q ∈ G, TernaryPaths.mass X q ≤ (786432 : ℚ) := by
    simpa [G, Lf] using hGq
  push_cast at hSbound ⊢
  linarith

/- Section 5: Attachment bounds (best0Top, best1Top, attachSum0, attachSum1, checkCut) -/

private theorem startW_spec {D1 w0 : ℕ} (hw : 1 ≤ w0) :
    ∃ s : ℕ, startW D1 w0 = w0 * 2 ^ s ∧ D1 < startW D1 w0 ∧ ∀ i, D1 < w0 * 2 ^ i → s ≤ i := by
  rw [startW_eq]
  set q := D1 / w0
  set k := Nat.log2 q
  rw [sel_eq]
  by_cases hle : w0 * 2 ^ k ≤ D1
  · rw [if_pos (TernaryCheck.ble_iff.mpr hle)]
    refine ⟨k + 1, by rw [pow_succ]; ring, ?_, ?_⟩
    · have hq0 : q ≠ 0 := by
        intro h0
        have : D1 < w0 := (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hlt : q < 2 ^ (k + 1) := (Nat.log2_lt hq0).mp (Nat.lt_succ_self k)
      have hdiv : w0 * q + D1 % w0 = D1 := Nat.div_add_mod D1 w0
      have hmod : D1 % w0 < w0 := Nat.mod_lt D1 (by omega)
      have h1 : w0 * (q + 1) ≤ w0 * 2 ^ (k + 1) := Nat.mul_le_mul_left w0 hlt
      rw [pow_succ] at h1
      nlinarith
    · intro i hi
      by_contra hlt
      push Not at hlt
      have h1 : w0 * 2 ^ i ≤ w0 * 2 ^ k := Nat.mul_le_mul_left w0 (Nat.pow_le_pow_right (by omega) (by omega))
      omega
  · rw [if_neg (by rw [TernaryCheck.ble_false hle]; decide)]
    refine ⟨k, rfl, by omega, ?_⟩
    intro i _
    have hq0 : q = 0 := by
      by_contra hqne
      have hle2 : 2 ^ k ≤ q := Nat.log2_self_le hqne
      have : w0 * q ≤ D1 := Nat.mul_div_le D1 w0
      have : w0 * 2 ^ k ≤ w0 * q := Nat.mul_le_mul_left w0 hle2
      omega
    have hk0 : k = 0 := by simp [k, hq0]
    omega

private theorem mod3_stride {q ws j : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hws3 : ¬ 3 ∣ ws) (heq : q + 1 = ws * 2 ^ j) :
    if ws % 3 = 1 then ∃ r, q + 1 = (2 * ws) * 4 ^ r else ∃ r, q + 1 = ws * 4 ^ r := by
  have hqmod : q % 3 ≠ 0 := by
    intro h0
    rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h4mod : ∀ r, (4 ^ r) % 3 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3nd : (q + 1) % 3 ≠ 0 := by
    intro h0
    have h3d : 3 ∣ ws * 2 ^ j := heq ▸ Nat.dvd_of_mod_eq_zero h0
    rcases Nat.prime_three.dvd_mul.mp h3d with h | h
    · exact hws3 h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
  have hq1mod : (q + 1) % 3 = 2 := by omega
  set r := j / 2
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · have hj : j = 2 * r := by omega
    have hpow : 2 ^ j = 4 ^ r := by rw [hj, pow_mul]; norm_num
    rw [hpow] at heq
    have hmod : (q + 1) % 3 = ws % 3 := by
      rw [heq, Nat.mul_mod, h4mod r, mul_one, Nat.mod_mod]
    have hws_ne1 : ws % 3 ≠ 1 := by omega
    rw [if_neg hws_ne1]
    exact ⟨r, heq⟩
  · have hj : j = 2 * r + 1 := by omega
    have hpow : 2 ^ j = 2 * 4 ^ r := by rw [hj, pow_add, pow_mul]; norm_num; ring
    rw [hpow] at heq
    have hmod : (q + 1) % 3 = (2 * (ws % 3)) % 3 := by
      have h1 : q + 1 = (2 * ws) * 4 ^ r := by rw [heq]; ring
      rw [h1, Nat.mul_mod, h4mod r, mul_one, Nat.mod_mod, Nat.mul_mod]
    have hws_eq1 : ws % 3 = 1 := by
      have : ws % 3 ≠ 0 := fun h => hws3 (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [if_pos hws_eq1]
    exact ⟨r, by rw [heq]; ring⟩

private def InvN (X : Finset ℕ) (PE best Ncur : ℕ) : Prop :=
  Ncur ≤ PE ∧ ∀ q ∈ X, Ncur < q → (P : ℚ) * TernaryPaths.mass X q ≤ best

private theorem InvN_init {X : Finset ℕ} (c : TernaryPaths.Support X) (PE : ℕ) :
    InvN X PE (cdivF P2 (PE + 2)) PE := by
  refine ⟨le_rfl, fun q hq hPE => ?_⟩
  rw [P2_eq, cdivF_eq]
  exact TernaryPaths.mass_le_free c hq hPE

private theorem InvN_upd {X : Finset ℕ} (c : TernaryPaths.Support X) {PE best Ncur v : ℕ}
    (hI : InvN X PE best Ncur) (hbv : best < v) :
    InvN X PE v (min Ncur (P2 / v)) := by
  refine ⟨le_trans (min_le_left _ _) hI.1, fun q hq hlt => ?_⟩
  rcases lt_or_ge Ncur q with h1 | h1
  · exact (hI.2 q hq h1).trans (by exact_mod_cast hbv.le)
  · have h2 : P2 / v < q := by
      by_contra h
      have : min Ncur (P2 / v) ≥ q := le_min h1 (by omega)
      omega
    have hv0 : 0 < v := by omega
    have hdiv := Nat.div_add_mod P2 v
    have hmod := Nat.mod_lt P2 hv0
    have hmul : 2 * P < v * (q + 1) := by
      rw [← P2_eq]
      nlinarith
    have h2m := TernaryPaths.mass_le_two c q (by have := (TernaryPaths.Support.prime c q hq).2; omega)
    calc (P : ℚ) * TernaryPaths.mass X q
        ≤ P * (2 / ((q : ℚ) + 1)) := mul_le_mul_of_nonneg_left h2m (by positivity)
      _ = ((2 * P : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ (v : ℚ) := by
          rw [div_le_iff₀ (by positivity)]
          exact_mod_cast hmul.le

private theorem scan0W_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE : ℕ) :
    ∀ f w best Ncur, InvN X PE best Ncur →
      best ≤ (scan0W f w best Ncur).1 ∧ (scan0W f w best Ncur).2 ≤ Ncur ∧
        InvN X PE (scan0W f w best Ncur).1 (scan0W f w best Ncur).2 := by
  intro f
  induction f with
  | zero => intro w best Ncur hI; exact ⟨le_rfl, le_rfl, hI⟩
  | succ f ih =>
    intro w best Ncur hI
    rw [scan0W_succ, sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, hI⟩
    · cases keepLit (w - 1)
      · exact ih (4 * w) best Ncur hI
      · rw [sel_true, sel_eq]
        split_ifs with h2
        · have hbv : best < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
          have hI' := InvN_upd c hI hbv
          rw [sel_eq]
          split_ifs with h3
          · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
            obtain ⟨a, b, d⟩ := ih (4 * w) (pm0Lit (w - 1)) Ncur hI'
            exact ⟨le_trans hbv.le a, b, d⟩
          · have hlt : P2 / pm0Lit (w - 1) ≤ Ncur := by
              have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
            rw [min_eq_right hlt] at hI'
            obtain ⟨a, b, d⟩ := ih (4 * w) (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) hI'
            exact ⟨le_trans hbv.le a, le_trans b hlt, d⟩
        · exact ih (4 * w) best Ncur hI

private theorem scan0W_hits {X : Finset ℕ} (hX : GoodX X) {PE : ℕ} (hPE : PE ≤ Bm1) :
    ∀ f w best Ncur, InvN X PE best Ncur →
      ∀ q i, q ∈ X → 3061 < q → ancCostB X q = 0 → i < f → q + 1 = w * 4 ^ i →
        (P : ℚ) * TernaryPaths.mass X q ≤ (scan0W f w best Ncur).1 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ i _ _ _ hi; omega
  | succ f ih =>
    intro w best Ncur hI q i hqX hq3061 hanc hi hq
    rw [scan0W_succ, sel_eq]
    split_ifs with h1
    · have hlt : Ncur + 1 < w := TernaryCheck.blt_iff.mp h1
      have hge : w ≤ w * 4 ^ i := Nat.le_mul_of_pos_right w (by positivity)
      exact hI.2 q hqX (by omega)
    · have hwle : w ≤ Ncur + 1 := by
        have := TernaryCheck.blt_iff.not.mp (by simpa using h1); omega
      rcases i with _ | i
      · have hqw : w - 1 = q := by simp at hq; omega
        have hqB : q ≤ B := by have := hI.1; rw [Bm1_eq] at hPE; omega
        have hk : keepLit (w - 1) = true := by
          rw [hqw, keepLit_eq (by omega)]
          exact keepBig_of_prime (hX.prime q hqX).1 (by omega) hqB
        have hpm : (P : ℚ) * TernaryPaths.mass X q ≤ pm0Lit (w - 1) := by
          rw [hqw, pm0Lit_eq (by omega)]
          exact pm0D2_sound hX hqX hq3061 hqB hanc
        rw [hk, sel_true, sel_eq]
        split_ifs with h2
        · have hbv : best < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
          have hI' := InvN_upd hX.support hI hbv
          rw [sel_eq]
          split_ifs with h3
          · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
            exact hpm.trans (by exact_mod_cast (scan0W_inv hX.support PE f (4 * w) _ _ hI').1)
          · have hlt : P2 / pm0Lit (w - 1) ≤ Ncur := by
              have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
            rw [min_eq_right hlt] at hI'
            exact hpm.trans (by exact_mod_cast (scan0W_inv hX.support PE f (4 * w) _ _ hI').1)
        · have hle : pm0Lit (w - 1) ≤ best := by
            have := TernaryCheck.blt_iff.not.mp (by simpa using h2); omega
          exact hpm.trans (by exact_mod_cast le_trans hle (scan0W_inv hX.support PE f (4 * w) _ _ hI).1)
      · have hq' : q + 1 = (4 * w) * 4 ^ i := by rw [hq, pow_succ]; ring
        cases keepLit (w - 1)
        · exact ih (4 * w) best Ncur hI q i hqX hq3061 hanc (by omega) hq'
        · rw [sel_true, sel_eq]
          split_ifs with h2
          · have hbv : best < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
            have hI' := InvN_upd hX.support hI hbv
            rw [sel_eq]
            split_ifs with h3
            · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
              exact ih (4 * w) _ _ hI' q i hqX hq3061 hanc (by omega) hq'
            · have hlt : P2 / pm0Lit (w - 1) ≤ Ncur := by
                have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
              rw [min_eq_right hlt] at hI'
              exact ih (4 * w) _ _ hI' q i hqX hq3061 hanc (by omega) hq'
          · exact ih (4 * w) best Ncur hI q i hqX hq3061 hanc (by omega) hq'

private theorem scan0M_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE n1 m best Ncur : ℕ)
    (hI : InvN X PE best Ncur) :
    best ≤ (scan0M n1 m best Ncur).1 ∧ (scan0M n1 m best Ncur).2 ≤ Ncur ∧
      InvN X PE (scan0M n1 m best Ncur).1 (scan0M n1 m best Ncur).2 := by
  rw [scan0M_eq, sel_eq]
  split_ifs with h1
  · exact ⟨le_rfl, le_rfl, hI⟩
  · rw [sel_eq]
    split_ifs
    · exact scan0W_inv c PE 48 _ best Ncur hI
    · exact scan0W_inv c PE 48 _ best Ncur hI

private theorem scan0M_hits {X : Finset ℕ} (hX : GoodX X) {PE n m best Ncur q a : ℕ}
    (hPE : PE ≤ Bm1) (hI : InvN X PE best Ncur)
    (hm : 1 ≤ m) (hm3 : ¬ 3 ∣ m) (hqX : q ∈ X) (hq3061 : 3061 < q) (hnq : n < q)
    (hanc : ancCostB X q = 0) (ha : 1 ≤ a) (hq : q + 1 = 2 ^ a * m) :
    (P : ℚ) * TernaryPaths.mass X q ≤ (scan0M (n + 1) m best Ncur).1 := by
  by_cases hqN : Ncur < q
  · exact (hI.2 q hqX hqN).trans (by exact_mod_cast (scan0M_inv hX.support PE (n + 1) m best Ncur hI).1)
  · push Not at hqN
    have hqB : q ≤ B := by have := hI.1; rw [Bm1_eq] at hPE; omega
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    have hq' : q + 1 = (2 * m) * 2 ^ i := by rw [hq, pow_succ]; ring
    have hw0_le : 2 * m ≤ Ncur + 1 := by
      have : 2 * m ≤ (2 * m) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [scan0M_eq, TernaryCheck.blt_false (by omega), sel_false]
    obtain ⟨s, hsw, hgt, hmin⟩ := startW_spec (D1 := n + 1) (w0 := 2 * m) (by omega)
    have hsi : s ≤ i := hmin i (by omega)
    set ws := startW (n + 1) (2 * m)
    have hws_pos : 1 ≤ ws := by
      have : 1 ≤ (2 * m) * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
      omega
    have hws3 : ¬ 3 ∣ ws := by
      rw [hsw]
      intro h3
      rcases Nat.prime_three.dvd_mul.mp h3 with h3a | h3b
      · rcases Nat.prime_three.dvd_mul.mp h3a with h | h
        · omega
        · exact hm3 h
      · have := Nat.prime_three.dvd_of_dvd_pow h3b; omega
    have hqws : q + 1 = ws * 2 ^ (i - s) := by
      rw [hq', hsw]
      calc (2 * m) * 2 ^ i = (2 * m) * (2 ^ s * 2 ^ (i - s)) := by rw [← pow_add, Nat.add_sub_of_le hsi]
        _ = (2 * m * 2 ^ s) * 2 ^ (i - s) := by ring
    have hms := mod3_stride (hX.prime q hqX).1 (hX.prime q hqX).2 hws3 hqws
    have hr48 : ∀ r w, 1 ≤ w → q + 1 = w * 4 ^ r → r < 48 := by
      intro r w hw heq
      by_contra h
      push Not at h
      have h1 : 4 ^ 48 ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) h
      have h2 : 4 ^ r ≤ w * 4 ^ r := Nat.le_mul_of_pos_left _ hw
      have h3 : B + 1 < 4 ^ 48 := by decide
      omega
    rw [sel_eq]
    by_cases hmod1 : ws % 3 = 1
    · rw [if_pos (by simp [hmod1])]
      rw [if_pos hmod1] at hms
      obtain ⟨r, hr⟩ := hms
      exact scan0W_hits hX hPE 48 (2 * ws) best Ncur hI q r hqX hq3061 hanc
        (hr48 r (2 * ws) (by omega) hr) hr
    · rw [if_neg (by rw [TernaryCheck.beq_false hmod1]; decide)]
      rw [if_neg hmod1] at hms
      obtain ⟨r, hr⟩ := hms
      exact scan0W_hits hX hPE 48 ws best Ncur hI q r hqX hq3061 hanc
        (hr48 r ws hws_pos hr) hr

private theorem dfs0Loop_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE n1 : ℕ) :
    ∀ ts m best Ncur, InvN X PE best Ncur →
      best ≤ (dfs0Loop n1 ts m best Ncur).1 ∧ (dfs0Loop n1 ts m best Ncur).2 ≤ Ncur ∧
        InvN X PE (dfs0Loop n1 ts m best Ncur).1 (dfs0Loop n1 ts m best Ncur).2 := by
  intro ts
  induction ts with
  | nil => intro m best Ncur hI; exact ⟨le_rfl, le_rfl, hI⟩
  | cons x rest ih =>
    intro m best Ncur hI
    rw [dfs0Loop_cons, sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, hI⟩
    · dsimp only
      obtain ⟨a1, b1, hI1⟩ := scan0M_inv c PE n1 (m * x) best Ncur hI
      obtain ⟨a2, b2, hI2⟩ := ih (m * x) _ _ hI1
      obtain ⟨a3, b3, hI3⟩ := ih m _ _ hI2
      exact ⟨le_trans a1 (le_trans a2 a3), le_trans b3 (le_trans b2 b1), hI3⟩

private theorem prod_ge_min {U : Finset ℕ} {x : ℕ} (hne : U.Nonempty) (hle : ∀ u ∈ U, x ≤ u)
    (hx : 1 ≤ x) : x ≤ ∏ u ∈ U, u := by
  obtain ⟨u0, hu0⟩ := hne
  have h1 : u0 ≤ ∏ u ∈ U, u := by
    rw [← Finset.mul_prod_erase U (fun u => u) hu0]
    have hpos : 1 ≤ ∏ u ∈ U.erase u0, u :=
      Finset.one_le_prod' (fun u hu => le_trans hx (hle u (Finset.mem_of_mem_erase hu)))
    exact Nat.le_mul_of_pos_right u0 hpos
  exact le_trans (hle u0 hu0) h1

private theorem dfs0Loop_hits {X : Finset ℕ} (hX : GoodX X) {PE n : ℕ} (hPE : PE ≤ Bm1) :
    ∀ ts, ts.Pairwise (· < ·) → (∀ x ∈ ts, 1 ≤ x ∧ ¬ 3 ∣ x) →
      ∀ m best Ncur, InvN X PE best Ncur → 1 ≤ m → ¬ 3 ∣ m →
        ∀ (U : Finset ℕ), U.Nonempty → U ⊆ ts.toFinset →
          ∀ q a, q ∈ X → 3061 < q → n < q → ancCostB X q = 0 → 1 ≤ a →
            q + 1 = 2 ^ a * (m * ∏ u ∈ U, u) →
            (P : ℚ) * TernaryPaths.mass X q ≤ (dfs0Loop (n + 1) ts m best Ncur).1 := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ _ _ _ _ _ U hne hU
    obtain ⟨u, hu⟩ := hne
    have := hU hu; simp at this
  | cons x rest ih =>
    intro hpw hts m best Ncur hI hm hm3 U hne hU q a hqX hq3061 hnq hanc ha hq
    obtain ⟨hx_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx1, hx3⟩ := hts x List.mem_cons_self
    have hrest : ∀ y ∈ rest, 1 ≤ y ∧ ¬ 3 ∣ y := fun y hy => hts y (List.mem_cons_of_mem _ hy)
    rw [dfs0Loop_cons, sel_eq]
    split_ifs with h1
    · have hlt : Ncur + 1 < 2 * (m * x) := TernaryCheck.blt_iff.mp h1
      have hUge : ∀ u ∈ U, x ≤ u := by
        intro u hu
        rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
        · exact le_rfl
        · exact (hx_lt u h).le
      have hpx := prod_ge_min hne hUge hx1
      have h2a : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      have hqbig : 2 * (m * x) ≤ q + 1 := by
        rw [hq]
        calc 2 * (m * x) ≤ 2 * (m * ∏ u ∈ U, u) := by gcongr
          _ ≤ 2 ^ a * (m * ∏ u ∈ U, u) := by gcongr
      exact hI.2 q hqX (by omega)
    · dsimp only
      set s1 := scan0M (n + 1) (m * x) best Ncur
      obtain ⟨_, _, hI1⟩ := scan0M_inv hX.support PE (n + 1) (m * x) best Ncur hI
      set s2 := dfs0Loop (n + 1) rest (m * x) s1.1 s1.2
      obtain ⟨a2, _, hI2⟩ := dfs0Loop_inv hX.support PE (n + 1) rest (m * x) s1.1 s1.2 hI1
      obtain ⟨a3, _, _⟩ := dfs0Loop_inv hX.support PE (n + 1) rest m s2.1 s2.2 hI2
      have hmx3 : ¬ 3 ∣ m * x := fun h => (Nat.prime_three.dvd_mul.mp h).elim hm3 hx3
      by_cases hxU : x ∈ U
      · set U' := U.erase x
        have hq' : q + 1 = 2 ^ a * ((m * x) * ∏ u ∈ U', u) := by
          rw [hq, ← Finset.mul_prod_erase U (fun u => u) hxU]; ring
        by_cases hU' : U'.Nonempty
        · have hU'sub : U' ⊆ rest.toFinset := by
            intro u hu
            obtain ⟨hux, huU⟩ := Finset.mem_erase.mp hu
            rcases List.mem_cons.mp (List.mem_toFinset.mp (hU huU)) with rfl | h
            · exact absurd rfl hux
            · exact List.mem_toFinset.mpr h
          have hhit := ih hpw' hrest (m * x) s1.1 s1.2 hI1 (Nat.mul_pos hm hx1) hmx3
            U' hU' hU'sub q a hqX hq3061 hnq hanc ha hq'
          exact hhit.trans (by exact_mod_cast a3)
        · rw [Finset.not_nonempty_iff_eq_empty] at hU'
          rw [hU', Finset.prod_empty, mul_one] at hq'
          have hhit := scan0M_hits hX hPE hI (Nat.mul_pos hm hx1) hmx3 hqX hq3061 hnq hanc ha hq'
          exact hhit.trans (by exact_mod_cast le_trans a2 a3)
      · have hUsub : U ⊆ rest.toFinset := by
          intro u hu
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
          · exact absurd hu hxU
          · exact List.mem_toFinset.mpr h
        exact ih hpw' hrest m s2.1 s2.2 hI2 hm hm3 U hne hUsub q a hqX hq3061 hnq hanc ha hq

private theorem best0Top_sound {X : Finset ℕ} (hX : GoodX X) {n PE t : ℕ}
    {smaller : List ℕ} (hn3061 : 3061 ≤ n) (hPE : PE ≤ Bm1)
    (hpw : smaller.Pairwise (· < ·)) (hsm : ∀ x ∈ smaller, 1 ≤ x ∧ ¬ 3 ∣ x)
    (ht1 : 1 ≤ t) (ht3 : ¬ 3 ∣ t)
    {q : ℕ} (hq : q ∈ TernaryPaths.bottoms X n) (hbt : TernaryPaths.bigChild q = t)
    (hsub : (TernaryPaths.odd3 (q + 1)).erase t ⊆ smaller.toFinset)
    (hcost0 : q ≤ B → chainCostB X q = 0) :
    (P : ℚ) * TernaryPaths.mass X q ≤ best0Top (n + 1) t PE smaller := by
  obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hq
  have hI0 := InvN_init hX.support PE
  obtain ⟨a1, _, hI1⟩ := scan0M_inv hX.support PE (n + 1) t _ PE hI0
  obtain ⟨a2, _, _⟩ := dfs0Loop_inv hX.support PE (n + 1) smaller t _ _ hI1
  rw [best0Top_eq]; dsimp only
  by_cases hqPE : PE < q
  · have hfree := hI0.2 q hqX hqPE
    exact hfree.trans (by exact_mod_cast le_trans a1 a2)
  · push Not at hqPE
    have hqB : q ≤ B := by rw [Bm1_eq] at hPE; omega
    have h0 : TernaryPaths.bigChild q ≠ 0 := by omega
    have hat := TernaryPaths.bottom_attach hX.support hq h0
    have hz := hcost0 hqB
    have hsplit := chainCostB_eq hqX hqB
    have hq3 : (q + 1).factorization 3 = 0 := by omega
    have hanc : ancCostB X q = 0 := by omega
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp (((hX.prime q hqX).1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    have hsh := hat.2.2.2
    rw [hq3, pow_zero, mul_one] at hsh
    have htmem : t ∈ TernaryPaths.odd3 (q + 1) := hbt ▸ hat.1
    rw [← Finset.mul_prod_erase _ _ htmem] at hsh
    set U := (TernaryPaths.odd3 (q + 1)).erase t
    by_cases hU : U.Nonempty
    · exact dfs0Loop_hits hX hPE smaller hpw hsm t _ _ hI1 ht1 ht3 U hU hsub
        q _ hqX (by omega) hnq hanc ha hsh
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      rw [hU, Finset.prod_empty, mul_one] at hsh
      have hhit := scan0M_hits hX hPE hI0 ht1 ht3 hqX (by omega) hnq hanc ha hsh
      exact hhit.trans (by exact_mod_cast a2)

private def InvN1 (X : Finset ℕ) (PE : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Prop :=
  InvN X PE s.1 s.2.1 ∧ InvN X PE s.2.2.1 s.2.2.2

private theorem upd1_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE w b0 N0 b1 N1 : ℕ)
    (hI : InvN1 X PE (b0, N0, b1, N1)) :
    b0 ≤ (upd1 w b0 N0 b1 N1).1 ∧ (upd1 w b0 N0 b1 N1).2.1 ≤ N0 ∧
      b1 ≤ (upd1 w b0 N0 b1 N1).2.2.1 ∧ (upd1 w b0 N0 b1 N1).2.2.2 ≤ N1 ∧
      InvN1 X PE (upd1 w b0 N0 b1 N1) := by
  rw [upd1_eq, sel_eq]
  split_ifs with h1
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
  · rw [sel_eq]
    split_ifs with h2
    · have hbv : b1 < pm1Lit (w - 1) := TernaryCheck.blt_iff.mp h2
      have hI1' := InvN_upd c hI.2 hbv
      rw [sel_eq]
      split_ifs with h3
      · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI1'
        exact ⟨le_rfl, le_rfl, hbv.le, le_rfl, hI.1, hI1'⟩
      · have hlt : P2 / pm1Lit (w - 1) ≤ N1 := by
          have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
        rw [min_eq_right hlt] at hI1'
        exact ⟨le_rfl, le_rfl, hbv.le, hlt, hI.1, hI1'⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩

private theorem scan1W0_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE : ℕ) :
    ∀ f w b0 N0 b1 N1, InvN1 X PE (b0, N0, b1, N1) →
      let r := scan1W0 f w b0 N0 b1 N1
      b0 ≤ r.1 ∧ r.2.1 ≤ N0 ∧ b1 ≤ r.2.2.1 ∧ r.2.2.2 ≤ N1 ∧ InvN1 X PE r := by
  intro f
  induction f with
  | zero => intro w b0 N0 b1 N1 hI; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
  | succ f ih =>
    intro w b0 N0 b1 N1 hI
    rw [scan1W0_succ, sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
    · cases keepLit (w - 1)
      · exact ih (4 * w) b0 N0 b1 N1 hI
      · rw [sel_true]
        dsimp only
        set s := sel (Nat.blt (N0 + 1) w) (upd1 w b0 N0 b1 N1)
          (sel (Nat.blt b0 (pm0Lit (w - 1)))
            (sel (Nat.ble N0 (P2 / pm0Lit (w - 1)))
              (upd1 w (pm0Lit (w - 1)) N0 b1 N1)
              (upd1 w (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) b1 N1))
            (upd1 w b0 N0 b1 N1))
        have hs : b0 ≤ s.1 ∧ s.2.1 ≤ N0 ∧ b1 ≤ s.2.2.1 ∧ s.2.2.2 ≤ N1 ∧ InvN1 X PE s := by
          dsimp only [s]; rw [sel_eq]
          split_ifs with h2
          · exact upd1_inv c PE w b0 N0 b1 N1 hI
          · rw [sel_eq]
            split_ifs with h3
            · have hbv : b0 < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h3
              have hI0' := InvN_upd c hI.1 hbv
              rw [sel_eq]
              split_ifs with h4
              · rw [min_eq_left (TernaryCheck.ble_iff.mp h4)] at hI0'
                obtain ⟨a, b, e, d, hIu⟩ := upd1_inv c PE w (pm0Lit (w - 1)) N0 b1 N1 ⟨hI0', hI.2⟩
                exact ⟨le_trans hbv.le a, b, e, d, hIu⟩
              · have hlt : P2 / pm0Lit (w - 1) ≤ N0 := by
                  have := TernaryCheck.ble_iff.not.mp (by simpa using h4); omega
                rw [min_eq_right hlt] at hI0'
                obtain ⟨a, b, e, d, hIu⟩ := upd1_inv c PE w (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) b1 N1 ⟨hI0', hI.2⟩
                exact ⟨le_trans hbv.le a, le_trans b hlt, e, d, hIu⟩
            · exact upd1_inv c PE w b0 N0 b1 N1 hI
        obtain ⟨ha, hb, hc, hd, hIs⟩ := hs
        obtain ⟨a', b', c', d', hI'⟩ := ih (4 * w) s.1 s.2.1 s.2.2.1 s.2.2.2 hIs
        exact ⟨le_trans ha a', le_trans b' hb, le_trans hc c', le_trans d' hd, hI'⟩

private theorem scan1W0_hits {X : Finset ℕ} (hX : GoodX X) {PE : ℕ} (hPE : PE ≤ Bm1) :
    ∀ f w b0 N0 b1 N1, InvN1 X PE (b0, N0, b1, N1) →
      ∀ q i, q ∈ X → 3061 < q → i < f → q + 1 = w * 4 ^ i →
        (ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ (scan1W0 f w b0 N0 b1 N1).1) ∧
        (ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ (scan1W0 f w b0 N0 b1 N1).2.2.1) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ i _ _ hi; omega
  | succ f ih =>
    intro w b0 N0 b1 N1 hI q i hqX hq3061 hi hq
    rw [scan1W0_succ, sel_eq]
    split_ifs with h1
    · have hlt : max N0 N1 + 1 < w := by rw [← maxF_eq]; exact TernaryCheck.blt_iff.mp h1
      have hge : w ≤ w * 4 ^ i := Nat.le_mul_of_pos_right w (by positivity)
      have hN0m : N0 ≤ max N0 N1 := le_max_left _ _
      have hN1m : N1 ≤ max N0 N1 := le_max_right _ _
      obtain ⟨hI0, hI1⟩ := hI
      dsimp only at hI0 hI1
      exact ⟨fun _ => hI0.2 q hqX (by omega), fun _ => hI1.2 q hqX (by omega)⟩
    · have hwle : w ≤ max N0 N1 + 1 := by
        have := TernaryCheck.blt_iff.not.mp (by simpa using h1); rw [maxF_eq] at this; omega
      rcases i with _ | i
      · have hqw : w - 1 = q := by simp at hq; omega
        have hqB : q ≤ B := by
          have := hI.1.1; have := hI.2.1; have : max N0 N1 ≤ PE := max_le hI.1.1 hI.2.1
          rw [Bm1_eq] at hPE; omega
        have hk : keepLit (w - 1) = true := by
          rw [hqw, keepLit_eq (by omega)]
          exact keepBig_of_prime (hX.prime q hqX).1 (by omega) hqB
        rw [hk, sel_true]
        dsimp only
        set s := sel (Nat.blt (N0 + 1) w) (upd1 w b0 N0 b1 N1)
          (sel (Nat.blt b0 (pm0Lit (w - 1)))
            (sel (Nat.ble N0 (P2 / pm0Lit (w - 1)))
              (upd1 w (pm0Lit (w - 1)) N0 b1 N1)
              (upd1 w (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) b1 N1))
            (upd1 w b0 N0 b1 N1))
        have hs_check : InvN1 X PE s ∧
            (ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ s.1) ∧
            (ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ s.2.2.1) := by
          have hupd1 : ∀ a0 n0, InvN X PE a0 n0 →
              InvN1 X PE (upd1 w a0 n0 b1 N1) ∧
              a0 ≤ (upd1 w a0 n0 b1 N1).1 ∧
              (ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ (upd1 w a0 n0 b1 N1).2.2.1) := by
            intro a0 n0 hIa0
            obtain ⟨ha, _, _, _, hIu⟩ := upd1_inv hX.support PE w a0 n0 b1 N1 ⟨hIa0, hI.2⟩
            refine ⟨hIu, ha, fun hanc1 => ?_⟩
            rw [upd1_eq, sel_eq]
            split_ifs with hN1
            · have : N1 < q := by have := TernaryCheck.blt_iff.mp hN1; omega
              exact hI.2.2 q hqX this
            · have hpm1 : (P : ℚ) * TernaryPaths.mass X q ≤ pm1Lit (w - 1) := by
                rw [hqw, pm1Lit_eq (by omega)]
                exact pm1D1_sound hX hqX hq3061 hqB hanc1
              rw [sel_eq]
              split_ifs with hb1
              · rw [sel_eq]; split_ifs <;> exact hpm1
              · have : pm1Lit (w - 1) ≤ b1 := by
                  have := TernaryCheck.blt_iff.not.mp (by simpa using hb1); omega
                exact hpm1.trans (by exact_mod_cast this)
          dsimp only [s]
          rw [sel_eq]
          split_ifs with hN0
          · obtain ⟨hIu, ha, h1b⟩ := hupd1 b0 N0 hI.1
            have : N0 < q := by have := TernaryCheck.blt_iff.mp hN0; omega
            exact ⟨hIu, fun _ => (hI.1.2 q hqX this).trans (by exact_mod_cast ha), h1b⟩
          · have hpm0 : ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ pm0Lit (w - 1) := fun hanc0 => by
              rw [hqw, pm0Lit_eq (by omega)]
              exact pm0D2_sound hX hqX hq3061 hqB hanc0
            rw [sel_eq]
            split_ifs with hb0
            · have hbv : b0 < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp hb0
              have hI0' := InvN_upd hX.support hI.1 hbv
              rw [sel_eq]
              split_ifs with hq0
              · rw [min_eq_left (TernaryCheck.ble_iff.mp hq0)] at hI0'
                obtain ⟨hIu, ha, h1b⟩ := hupd1 (pm0Lit (w - 1)) N0 hI0'
                exact ⟨hIu, fun h0 => (hpm0 h0).trans (by exact_mod_cast ha), h1b⟩
              · have hlt : P2 / pm0Lit (w - 1) ≤ N0 := by
                  have := TernaryCheck.ble_iff.not.mp (by simpa using hq0); omega
                rw [min_eq_right hlt] at hI0'
                obtain ⟨hIu, ha, h1b⟩ := hupd1 (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) hI0'
                exact ⟨hIu, fun h0 => (hpm0 h0).trans (by exact_mod_cast ha), h1b⟩
            · have hle : pm0Lit (w - 1) ≤ b0 := by
                have := TernaryCheck.blt_iff.not.mp (by simpa using hb0); omega
              obtain ⟨hIu, ha, h1b⟩ := hupd1 b0 N0 hI.1
              exact ⟨hIu, fun h0 => (hpm0 h0).trans (by exact_mod_cast le_trans hle ha), h1b⟩
        obtain ⟨hIs, hs0, hs1⟩ := hs_check
        obtain ⟨a1, _, a2, _, _⟩ := scan1W0_inv hX.support PE f (4 * w) s.1 s.2.1 s.2.2.1 s.2.2.2 hIs
        exact ⟨fun h0 => (hs0 h0).trans (by exact_mod_cast a1),
               fun h1 => (hs1 h1).trans (by exact_mod_cast a2)⟩
      · have hq' : q + 1 = (4 * w) * 4 ^ i := by rw [hq, pow_succ]; ring
        cases keepLit (w - 1)
        · exact ih (4 * w) b0 N0 b1 N1 hI q i hqX hq3061 (by omega) hq'
        · rw [sel_true]; dsimp only
          set s := sel (Nat.blt (N0 + 1) w) (upd1 w b0 N0 b1 N1)
            (sel (Nat.blt b0 (pm0Lit (w - 1)))
              (sel (Nat.ble N0 (P2 / pm0Lit (w - 1)))
                (upd1 w (pm0Lit (w - 1)) N0 b1 N1)
                (upd1 w (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) b1 N1))
              (upd1 w b0 N0 b1 N1))
          have hIs : InvN1 X PE s := by
            dsimp only [s]; rw [sel_eq]
            split_ifs with hN0
            · exact (upd1_inv hX.support PE w b0 N0 b1 N1 hI).2.2.2.2
            · rw [sel_eq]
              split_ifs with hb0
              · have hI0' := InvN_upd hX.support hI.1 (TernaryCheck.blt_iff.mp hb0)
                rw [sel_eq]
                split_ifs with hq0
                · rw [min_eq_left (TernaryCheck.ble_iff.mp hq0)] at hI0'
                  exact (upd1_inv hX.support PE w _ N0 b1 N1 ⟨hI0', hI.2⟩).2.2.2.2
                · have hlt : P2 / pm0Lit (w - 1) ≤ N0 := by
                    have := TernaryCheck.ble_iff.not.mp (by simpa using hq0); omega
                  rw [min_eq_right hlt] at hI0'
                  exact (upd1_inv hX.support PE w _ _ b1 N1 ⟨hI0', hI.2⟩).2.2.2.2
              · exact (upd1_inv hX.support PE w b0 N0 b1 N1 hI).2.2.2.2
          exact ih (4 * w) s.1 s.2.1 s.2.2.1 s.2.2.2 hIs q i hqX hq3061 (by omega) hq'

private theorem scan1W1_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE : ℕ) :
    ∀ f w b1 N1, InvN X PE b1 N1 →
      b1 ≤ (scan1W1 f w b1 N1).1 ∧ (scan1W1 f w b1 N1).2 ≤ N1 ∧
        InvN X PE (scan1W1 f w b1 N1).1 (scan1W1 f w b1 N1).2 := by
  intro f
  induction f with
  | zero => intro w b1 N1 hI; exact ⟨le_rfl, le_rfl, hI⟩
  | succ f ih =>
    intro w b1 N1 hI
    rw [scan1W1_succ, sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, hI⟩
    · cases keepLit (w - 1)
      · exact ih (2 * w) b1 N1 hI
      · rw [sel_true, sel_eq]
        split_ifs with h2
        · have hbv : b1 < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
          have hI' := InvN_upd c hI hbv
          rw [sel_eq]
          split_ifs with h3
          · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
            obtain ⟨a, b, d⟩ := ih (2 * w) (pm0Lit (w - 1)) N1 hI'
            exact ⟨le_trans hbv.le a, b, d⟩
          · have hlt : P2 / pm0Lit (w - 1) ≤ N1 := by
              have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
            rw [min_eq_right hlt] at hI'
            obtain ⟨a, b, d⟩ := ih (2 * w) (pm0Lit (w - 1)) (P2 / pm0Lit (w - 1)) hI'
            exact ⟨le_trans hbv.le a, le_trans b hlt, d⟩
        · exact ih (2 * w) b1 N1 hI

private theorem scan1W1_hits {X : Finset ℕ} (hX : GoodX X) {PE : ℕ} (hPE : PE ≤ Bm1) :
    ∀ f w b1 N1, InvN X PE b1 N1 →
      ∀ q i, q ∈ X → 3061 < q → ancCostB X q = 0 → i < f → q + 1 = w * 2 ^ i →
        (P : ℚ) * TernaryPaths.mass X q ≤ (scan1W1 f w b1 N1).1 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ i _ _ _ hi; omega
  | succ f ih =>
    intro w b1 N1 hI q i hqX hq3061 hanc hi hq
    rw [scan1W1_succ, sel_eq]
    split_ifs with h1
    · have hlt : N1 + 1 < w := TernaryCheck.blt_iff.mp h1
      have hge : w ≤ w * 2 ^ i := Nat.le_mul_of_pos_right w (by positivity)
      exact hI.2 q hqX (by omega)
    · have hwle : w ≤ N1 + 1 := by
        have := TernaryCheck.blt_iff.not.mp (by simpa using h1); omega
      rcases i with _ | i
      · have hqw : w - 1 = q := by simp at hq; omega
        have hqB : q ≤ B := by have := hI.1; rw [Bm1_eq] at hPE; omega
        have hk : keepLit (w - 1) = true := by
          rw [hqw, keepLit_eq (by omega)]
          exact keepBig_of_prime (hX.prime q hqX).1 (by omega) hqB
        have hpm : (P : ℚ) * TernaryPaths.mass X q ≤ pm0Lit (w - 1) := by
          rw [hqw, pm0Lit_eq (by omega)]
          exact pm0D2_sound hX hqX hq3061 hqB hanc
        rw [hk, sel_true, sel_eq]
        split_ifs with h2
        · have hbv : b1 < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
          have hI' := InvN_upd hX.support hI hbv
          rw [sel_eq]
          split_ifs with h3
          · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
            exact hpm.trans (by exact_mod_cast (scan1W1_inv hX.support PE f (2 * w) _ _ hI').1)
          · have hlt : P2 / pm0Lit (w - 1) ≤ N1 := by
              have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
            rw [min_eq_right hlt] at hI'
            exact hpm.trans (by exact_mod_cast (scan1W1_inv hX.support PE f (2 * w) _ _ hI').1)
        · have hle : pm0Lit (w - 1) ≤ b1 := by
            have := TernaryCheck.blt_iff.not.mp (by simpa using h2); omega
          exact hpm.trans (by exact_mod_cast le_trans hle (scan1W1_inv hX.support PE f (2 * w) _ _ hI).1)
      · have hq' : q + 1 = (2 * w) * 2 ^ i := by rw [hq, pow_succ]; ring
        cases keepLit (w - 1)
        · exact ih (2 * w) b1 N1 hI q i hqX hq3061 hanc (by omega) hq'
        · rw [sel_true, sel_eq]
          split_ifs with h2
          · have hbv : b1 < pm0Lit (w - 1) := TernaryCheck.blt_iff.mp h2
            have hI' := InvN_upd hX.support hI hbv
            rw [sel_eq]
            split_ifs with h3
            · rw [min_eq_left (TernaryCheck.ble_iff.mp h3)] at hI'
              exact ih (2 * w) _ _ hI' q i hqX hq3061 hanc (by omega) hq'
            · have hlt : P2 / pm0Lit (w - 1) ≤ N1 := by
                have := TernaryCheck.ble_iff.not.mp (by simpa using h3); omega
              rw [min_eq_right hlt] at hI'
              exact ih (2 * w) _ _ hI' q i hqX hq3061 hanc (by omega) hq'
          · exact ih (2 * w) b1 N1 hI q i hqX hq3061 hanc (by omega) hq'

private theorem scan1M_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE n1 m b0 N0 b1 N1 : ℕ)
    (hI : InvN1 X PE (b0, N0, b1, N1)) :
    let r := scan1M n1 m b0 N0 b1 N1
    b0 ≤ r.1 ∧ r.2.1 ≤ N0 ∧ b1 ≤ r.2.2.1 ∧ r.2.2.2 ≤ N1 ∧ InvN1 X PE r := by
  rw [scan1M_eq]; dsimp only
  set s0 := sel (Nat.blt (maxF N0 N1 + 1) (2 * m)) (b0, N0, b1, N1)
    (sel (Nat.beq (startW n1 (2 * m) % 3) 1)
      (scan1W0 48 (2 * startW n1 (2 * m)) b0 N0 b1 N1)
      (scan1W0 48 (startW n1 (2 * m)) b0 N0 b1 N1))
  have hs0 : b0 ≤ s0.1 ∧ s0.2.1 ≤ N0 ∧ b1 ≤ s0.2.2.1 ∧ s0.2.2.2 ≤ N1 ∧ InvN1 X PE s0 := by
    dsimp only [s0]; rw [sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
    · rw [sel_eq]; split_ifs <;> exact scan1W0_inv c PE 48 _ b0 N0 b1 N1 hI
  obtain ⟨a0, b0', c0, d0, hIs0⟩ := hs0
  rw [sel_eq]
  split_ifs with h2
  · exact ⟨a0, b0', c0, d0, hIs0⟩
  · obtain ⟨c1, d1, hI1⟩ := scan1W1_inv c PE 96 (startW n1 (6 * m)) s0.2.2.1 s0.2.2.2 hIs0.2
    exact ⟨a0, b0', le_trans c0 c1, le_trans d1 d0, hIs0.1, hI1⟩

private theorem scan1M_hits {X : Finset ℕ} (hX : GoodX X) {PE n m b0 N0 b1 N1 q a e : ℕ}
    (hPE : PE ≤ Bm1) (hI : InvN1 X PE (b0, N0, b1, N1))
    (hm : 1 ≤ m) (hm3 : ¬ 3 ∣ m) (hqX : q ∈ X) (hq3061 : 3061 < q) (hnq : n < q)
    (ha : 1 ≤ a) (hq : q + 1 = 2 ^ a * 3 ^ e * m) :
    (e = 0 → ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ (scan1M (n + 1) m b0 N0 b1 N1).1) ∧
    (e + ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ (scan1M (n + 1) m b0 N0 b1 N1).2.2.1) := by
  set s0 := sel (Nat.blt (maxF N0 N1 + 1) (2 * m)) (b0, N0, b1, N1)
    (sel (Nat.beq (startW (n + 1) (2 * m) % 3) 1)
      (scan1W0 48 (2 * startW (n + 1) (2 * m)) b0 N0 b1 N1)
      (scan1W0 48 (startW (n + 1) (2 * m)) b0 N0 b1 N1))
  have hs0_inv : b0 ≤ s0.1 ∧ s0.2.1 ≤ N0 ∧ b1 ≤ s0.2.2.1 ∧ s0.2.2.2 ≤ N1 ∧ InvN1 X PE s0 := by
    dsimp only [s0]; rw [sel_eq]; split_ifs
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
    · rw [sel_eq]; split_ifs <;> exact scan1W0_inv hX.support PE 48 _ b0 N0 b1 N1 hI
  have hres_ge : s0.1 = (scan1M (n + 1) m b0 N0 b1 N1).1 ∧ s0.2.2.1 ≤ (scan1M (n + 1) m b0 N0 b1 N1).2.2.1 := by
    rw [scan1M_eq]
    change s0.1 = (sel (Nat.blt (s0.2.2.2 + 1) (6 * m)) s0
        (let s1 := scan1W1 96 (startW (n + 1) (6 * m)) s0.2.2.1 s0.2.2.2
         (s0.1, s0.2.1, s1.1, s1.2))).1 ∧
      s0.2.2.1 ≤ (sel (Nat.blt (s0.2.2.2 + 1) (6 * m)) s0
        (let s1 := scan1W1 96 (startW (n + 1) (6 * m)) s0.2.2.1 s0.2.2.2
         (s0.1, s0.2.1, s1.1, s1.2))).2.2.1
    rw [sel_eq]; split_ifs
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, (scan1W1_inv hX.support PE 96 _ s0.2.2.1 s0.2.2.2 hs0_inv.2.2.2.2.2).1⟩
  have he0 : e = 0 →
      (ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ s0.1) ∧
      (ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ s0.2.2.1) := by
    intro he
    subst he
    simp only [pow_zero, mul_one] at hq
    have ⟨hI0, hI1⟩ := hI
    dsimp only at hI0 hI1
    by_cases hqM : max N0 N1 < q
    · have hN0m : N0 ≤ max N0 N1 := le_max_left _ _
      have hN1m : N1 ≤ max N0 N1 := le_max_right _ _
      exact ⟨fun _ => (hI0.2 q hqX (by omega)).trans (by exact_mod_cast hs0_inv.1),
             fun _ => (hI1.2 q hqX (by omega)).trans (by exact_mod_cast hs0_inv.2.2.1)⟩
    · push Not at hqM
      have hqB : q ≤ B := by
        have := hI0.1; have := hI1.1; have : max N0 N1 ≤ PE := max_le hI0.1 hI1.1
        rw [Bm1_eq] at hPE; omega
      obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      have hq' : q + 1 = (2 * m) * 2 ^ i := by rw [hq, pow_succ]; ring
      have hw0_le : 2 * m ≤ max N0 N1 + 1 := by
        have : 2 * m ≤ (2 * m) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      dsimp only [s0]
      rw [maxF_eq, TernaryCheck.blt_false (by omega), sel_false]
      obtain ⟨s, hsw, hgt, hmin⟩ := startW_spec (D1 := n + 1) (w0 := 2 * m) (by omega)
      have hsi : s ≤ i := hmin i (by omega)
      set ws := startW (n + 1) (2 * m)
      have hws_pos : 1 ≤ ws := by
        have : 1 ≤ (2 * m) * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
        omega
      have hws3 : ¬ 3 ∣ ws := by
        rw [hsw]
        intro h3
        rcases Nat.prime_three.dvd_mul.mp h3 with h3a | h3b
        · rcases Nat.prime_three.dvd_mul.mp h3a with h | h
          · omega
          · exact hm3 h
        · have := Nat.prime_three.dvd_of_dvd_pow h3b; omega
      have hqws : q + 1 = ws * 2 ^ (i - s) := by
        rw [hq', hsw]
        calc (2 * m) * 2 ^ i = (2 * m) * (2 ^ s * 2 ^ (i - s)) := by rw [← pow_add, Nat.add_sub_of_le hsi]
          _ = (2 * m * 2 ^ s) * 2 ^ (i - s) := by ring
      have hms := mod3_stride (hX.prime q hqX).1 (hX.prime q hqX).2 hws3 hqws
      have hr48 : ∀ r w, 1 ≤ w → q + 1 = w * 4 ^ r → r < 48 := by
        intro r w hw heq
        by_contra h; push Not at h
        have h1 : 4 ^ 48 ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) h
        have h2 : 4 ^ r ≤ w * 4 ^ r := Nat.le_mul_of_pos_left _ hw
        have h3 : B + 1 < 4 ^ 48 := by decide
        omega
      rw [sel_eq]
      by_cases hmod1 : ws % 3 = 1
      · rw [if_pos (by simp [hmod1])]
        rw [if_pos hmod1] at hms
        obtain ⟨r, hr⟩ := hms
        exact scan1W0_hits hX hPE 48 (2 * ws) b0 N0 b1 N1 hI q r hqX hq3061 (hr48 r _ (by omega) hr) hr
      · rw [if_neg (by rw [TernaryCheck.beq_false hmod1]; decide)]
        rw [if_neg hmod1] at hms
        obtain ⟨r, hr⟩ := hms
        exact scan1W0_hits hX hPE 48 ws b0 N0 b1 N1 hI q r hqX hq3061 (hr48 r _ hws_pos hr) hr
  constructor
  · intro he hanc0
    rw [← hres_ge.1]
    exact (he0 he).1 hanc0
  · intro hsum1
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · exact ((he0 rfl).2 (by omega)).trans (by exact_mod_cast hres_ge.2)
    · have he1 : e = 1 := by omega
      have hanc0 : ancCostB X q = 0 := by omega
      subst he1
      rw [scan1M_eq]
      change (P : ℚ) * TernaryPaths.mass X q ≤
        (sel (Nat.blt (s0.2.2.2 + 1) (6 * m)) s0
          (let s1 := scan1W1 96 (startW (n + 1) (6 * m)) s0.2.2.1 s0.2.2.2
           (s0.1, s0.2.1, s1.1, s1.2))).2.2.1
      rw [sel_eq]
      split_ifs with h2
      · have hlt : s0.2.2.2 + 1 < 6 * m := TernaryCheck.blt_iff.mp h2
        have hqbig : 6 * m ≤ q + 1 := by
          rw [hq, pow_one]
          have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
          nlinarith
        exact hs0_inv.2.2.2.2.2.2 q hqX (by omega)
      · by_cases hqN1 : s0.2.2.2 < q
        · exact (hs0_inv.2.2.2.2.2.2 q hqX hqN1).trans
            (by exact_mod_cast (scan1W1_inv hX.support PE 96 _ s0.2.2.1 s0.2.2.2 hs0_inv.2.2.2.2.2).1)
        · push Not at hqN1
          have hqB : q ≤ B := by have := hs0_inv.2.2.2.2.2.1; rw [Bm1_eq] at hPE; omega
          obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
          have hq' : q + 1 = (6 * m) * 2 ^ i := by rw [hq, pow_succ, pow_one]; ring
          obtain ⟨s, hsw, hgt, hmin⟩ := startW_spec (D1 := n + 1) (w0 := 6 * m) (by omega)
          have hsi : s ≤ i := hmin i (by omega)
          have hsw_pos : 1 ≤ startW (n + 1) (6 * m) := by
            have : 1 ≤ (6 * m) * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
            omega
          have hqws : q + 1 = startW (n + 1) (6 * m) * 2 ^ (i - s) := by
            rw [hq', hsw]
            calc (6 * m) * 2 ^ i = (6 * m) * (2 ^ s * 2 ^ (i - s)) := by rw [← pow_add, Nat.add_sub_of_le hsi]
              _ = (6 * m * 2 ^ s) * 2 ^ (i - s) := by ring
          have hj96 : i - s < 96 := by
            by_contra h; push Not at h
            have h1 : 2 ^ 96 ≤ 2 ^ (i - s) := Nat.pow_le_pow_right (by omega) h
            have h2 : 2 ^ (i - s) ≤ startW (n + 1) (6 * m) * 2 ^ (i - s) :=
              Nat.le_mul_of_pos_left _ hsw_pos
            have h3 : B + 1 < 2 ^ 96 := by decide
            omega
          exact scan1W1_hits hX hPE 96 (startW (n + 1) (6 * m)) s0.2.2.1 s0.2.2.2
            hs0_inv.2.2.2.2.2 q (i - s) hqX hq3061 hanc0 hj96 hqws

private theorem dfs1Loop_inv {X : Finset ℕ} (c : TernaryPaths.Support X) (PE n1 : ℕ) :
    ∀ ts m b0 N0 b1 N1, InvN1 X PE (b0, N0, b1, N1) →
      let r := dfs1Loop n1 ts m b0 N0 b1 N1
      b0 ≤ r.1 ∧ r.2.1 ≤ N0 ∧ b1 ≤ r.2.2.1 ∧ r.2.2.2 ≤ N1 ∧ InvN1 X PE r := by
  intro ts
  induction ts with
  | nil => intro m b0 N0 b1 N1 hI; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
  | cons x rest ih =>
    intro m b0 N0 b1 N1 hI
    rw [dfs1Loop_cons, sel_eq]
    split_ifs with h1
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hI⟩
    · dsimp only
      obtain ⟨a1, b1', c1, d1, hI1⟩ := scan1M_inv c PE n1 (m * x) b0 N0 b1 N1 hI
      obtain ⟨a2, b2', c2, d2, hI2⟩ := ih (m * x) _ _ _ _ hI1
      obtain ⟨a3, b3', c3, d3, hI3⟩ := ih m _ _ _ _ hI2
      exact ⟨le_trans a1 (le_trans a2 a3), le_trans b3' (le_trans b2' b1'),
             le_trans c1 (le_trans c2 c3), le_trans d3 (le_trans d2 d1), hI3⟩

private theorem dfs1Loop_hits {X : Finset ℕ} (hX : GoodX X) {PE n : ℕ} (hPE : PE ≤ Bm1) :
    ∀ ts, ts.Pairwise (· < ·) → (∀ x ∈ ts, 1 ≤ x ∧ ¬ 3 ∣ x) →
      ∀ m b0 N0 b1 N1, InvN1 X PE (b0, N0, b1, N1) → 1 ≤ m → ¬ 3 ∣ m →
        ∀ (U : Finset ℕ), U.Nonempty → U ⊆ ts.toFinset →
          ∀ q a e, q ∈ X → 3061 < q → n < q → 1 ≤ a →
            q + 1 = 2 ^ a * 3 ^ e * (m * ∏ u ∈ U, u) →
            (e = 0 → ancCostB X q = 0 → (P : ℚ) * TernaryPaths.mass X q ≤ (dfs1Loop (n + 1) ts m b0 N0 b1 N1).1) ∧
            (e + ancCostB X q ≤ 1 → (P : ℚ) * TernaryPaths.mass X q ≤ (dfs1Loop (n + 1) ts m b0 N0 b1 N1).2.2.1) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ U hne hU
    obtain ⟨u, hu⟩ := hne
    have := hU hu; simp at this
  | cons x rest ih =>
    intro hpw hts m b0 N0 b1 N1 hI hm hm3 U hne hU q a e hqX hq3061 hnq ha hq
    obtain ⟨hx_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx1, hx3⟩ := hts x List.mem_cons_self
    have hrest : ∀ y ∈ rest, 1 ≤ y ∧ ¬ 3 ∣ y := fun y hy => hts y (List.mem_cons_of_mem _ hy)
    rw [dfs1Loop_cons, sel_eq]
    split_ifs with h1
    · have hlt : max N0 N1 + 1 < 2 * (m * x) := by rw [← maxF_eq]; exact TernaryCheck.blt_iff.mp h1
      have hUge : ∀ u ∈ U, x ≤ u := by
        intro u hu
        rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
        · exact le_rfl
        · exact (hx_lt u h).le
      have hpx := prod_ge_min hne hUge hx1
      have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      have h3e : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by omega)
      have hqbig : 2 * (m * x) ≤ q + 1 := by
        rw [hq]
        calc 2 * (m * x) ≤ 2 * (m * ∏ u ∈ U, u) := by gcongr
          _ = 2 * 1 * (m * ∏ u ∈ U, u) := by ring
          _ ≤ 2 ^ a * 3 ^ e * (m * ∏ u ∈ U, u) := by gcongr
      have hN0m : N0 ≤ max N0 N1 := le_max_left _ _
      have hN1m : N1 ≤ max N0 N1 := le_max_right _ _
      obtain ⟨hI0, hI1⟩ := hI
      dsimp only at hI0 hI1
      exact ⟨fun _ _ => hI0.2 q hqX (by omega), fun _ => hI1.2 q hqX (by omega)⟩
    · dsimp only
      set s1 := scan1M (n + 1) (m * x) b0 N0 b1 N1
      obtain ⟨_, _, _, _, hI1⟩ := scan1M_inv hX.support PE (n + 1) (m * x) b0 N0 b1 N1 hI
      set s2 := dfs1Loop (n + 1) rest (m * x) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
      obtain ⟨a2, _, c2, _, hI2⟩ := dfs1Loop_inv hX.support PE (n + 1) rest (m * x) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hI1
      obtain ⟨a3, _, c3, _, _⟩ := dfs1Loop_inv hX.support PE (n + 1) rest m s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 hI2
      have hmx3 : ¬ 3 ∣ m * x := fun h => (Nat.prime_three.dvd_mul.mp h).elim hm3 hx3
      by_cases hxU : x ∈ U
      · set U' := U.erase x
        have hq' : q + 1 = 2 ^ a * 3 ^ e * ((m * x) * ∏ u ∈ U', u) := by
          rw [hq, ← Finset.mul_prod_erase U (fun u => u) hxU]; ring
        by_cases hU' : U'.Nonempty
        · have hU'sub : U' ⊆ rest.toFinset := by
            intro u hu
            obtain ⟨hux, huU⟩ := Finset.mem_erase.mp hu
            rcases List.mem_cons.mp (List.mem_toFinset.mp (hU huU)) with rfl | h
            · exact absurd rfl hux
            · exact List.mem_toFinset.mpr h
          have hhit := ih hpw' hrest (m * x) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hI1 (Nat.mul_pos hm hx1) hmx3
            U' hU' hU'sub q a e hqX hq3061 hnq ha hq'
          exact ⟨fun he ha0 => (hhit.1 he ha0).trans (by exact_mod_cast a3),
                 fun hsum => (hhit.2 hsum).trans (by exact_mod_cast c3)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hU'
          rw [hU', Finset.prod_empty, mul_one] at hq'
          have hhit := scan1M_hits hX hPE hI (Nat.mul_pos hm hx1) hmx3 hqX hq3061 hnq ha hq'
          exact ⟨fun he ha0 => (hhit.1 he ha0).trans (by exact_mod_cast le_trans a2 a3),
                 fun hsum => (hhit.2 hsum).trans (by exact_mod_cast le_trans c2 c3)⟩
      · have hUsub : U ⊆ rest.toFinset := by
          intro u hu
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
          · exact absurd hu hxU
          · exact List.mem_toFinset.mpr h
        exact ih hpw' hrest m s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 hI2 hm hm3 U hne hUsub q a e hqX hq3061 hnq ha hq

private theorem best1Top_sound {X : Finset ℕ} (hX : GoodX X) {n PE t : ℕ}
    {smaller : List ℕ} (hn3061 : 3061 ≤ n) (hPE : PE ≤ Bm1)
    (hpw : smaller.Pairwise (· < ·)) (hsm : ∀ x ∈ smaller, 1 ≤ x ∧ ¬ 3 ∣ x)
    (ht1 : 1 ≤ t) (ht3 : ¬ 3 ∣ t)
    {q : ℕ} (hq : q ∈ TernaryPaths.bottoms X n) (hbt : TernaryPaths.bigChild q = t)
    (hsub : (TernaryPaths.odd3 (q + 1)).erase t ⊆ smaller.toFinset) :
    ((q ≤ B → chainCostB X q = 0) → (P : ℚ) * TernaryPaths.mass X q ≤ (best1Top (n + 1) t PE smaller).1) ∧
    ((q ≤ B → chainCostB X q ≤ 1) → (P : ℚ) * TernaryPaths.mass X q ≤ (best1Top (n + 1) t PE smaller).2) := by
  obtain ⟨hqX, hnq, -⟩ := TernaryPaths.mem_bottoms hq
  have hI0 : InvN1 X PE (cdivF P2 (PE + 2), PE, cdivF P2 (PE + 2), PE) :=
    ⟨InvN_init hX.support PE, InvN_init hX.support PE⟩
  obtain ⟨a1, _, c1, _, hI1⟩ := scan1M_inv hX.support PE (n + 1) t _ PE _ PE hI0
  obtain ⟨a2, _, c2, _, _⟩ := dfs1Loop_inv hX.support PE (n + 1) smaller t _ _ _ _ hI1
  rw [best1Top_eq]; dsimp only
  by_cases hqPE : PE < q
  · have hfree := hI0.1.2 q hqX hqPE
    exact ⟨fun _ => hfree.trans (by exact_mod_cast le_trans a1 a2),
           fun _ => hfree.trans (by exact_mod_cast le_trans c1 c2)⟩
  · push Not at hqPE
    have hqB : q ≤ B := by rw [Bm1_eq] at hPE; omega
    have h0 : TernaryPaths.bigChild q ≠ 0 := by omega
    have hat := TernaryPaths.bottom_attach hX.support hq h0
    have hsplit := chainCostB_eq hqX hqB
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp (((hX.prime q hqX).1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    have hsh := hat.2.2.2
    have htmem : t ∈ TernaryPaths.odd3 (q + 1) := hbt ▸ hat.1
    rw [← Finset.mul_prod_erase _ _ htmem] at hsh
    set U := (TernaryPaths.odd3 (q + 1)).erase t
    by_cases hU : U.Nonempty
    · have hhit := dfs1Loop_hits hX hPE smaller hpw hsm t _ _ _ _ hI1 ht1 ht3 U hU hsub
        q _ _ hqX (by omega) hnq ha hsh
      exact ⟨fun hc0 => hhit.1 (by have := hc0 hqB; omega) (by have := hc0 hqB; omega),
             fun hc1 => hhit.2 (by have := hc1 hqB; omega)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      rw [hU, Finset.prod_empty, mul_one] at hsh
      have hhit := scan1M_hits hX hPE hI0 ht1 ht3 hqX (by omega) hnq ha hsh
      exact ⟨fun hc0 => (hhit.1 (by have := hc0 hqB; omega) (by have := hc0 hqB; omega)).trans (by exact_mod_cast a2),
             fun hc1 => (hhit.2 (by have := hc1 hqB; omega)).trans (by exact_mod_cast c2)⟩

private theorem snoc_eq (l : List ℕ) (x : ℕ) : snoc l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons h t ih => change h :: snoc t x = h :: (t ++ [x]); rw [ih]

private theorem attachSum0_spec (n1 PE : ℕ) :
    ∀ ts pref acc,
      (pref ++ ts).Pairwise (· < ·) →
      attachSum0 n1 PE ts pref acc =
        acc + ∑ t ∈ ts.toFinset, best0Top n1 t PE ((pref ++ ts).filter (· < t)) := by
  intro ts
  induction ts with
  | nil => intro pref acc _; simp [attachSum0]
  | cons t rest ih =>
    intro pref acc hpw
    have hpw' : (pref ++ [t] ++ rest).Pairwise (· < ·) := by simpa [List.append_assoc] using hpw
    have hfilt : (pref ++ t :: rest).filter (· < t) = pref := by
      have hpw_app := List.pairwise_append.mp hpw
      have h1 : pref.filter (· < t) = pref :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hpw_app.2.2 x hx t List.mem_cons_self))
      have h2 : (t :: rest).filter (· < t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw_app.2.1).1 x hx').le
      rw [List.filter_append, h1, h2, List.append_nil]
    have htnot : t ∉ rest.toFinset := by
      rw [List.mem_toFinset]
      have hpw_app := List.pairwise_append.mp hpw
      intro hm
      have := (List.pairwise_cons.mp hpw_app.2.1).1 t hm
      omega
    change attachSum0 n1 PE rest (snoc pref t) (acc + best0Top n1 t PE pref) = _
    rw [snoc_eq, ih (pref ++ [t]) (acc + best0Top n1 t PE pref) hpw']
    simp only [List.append_assoc, List.singleton_append, List.toFinset_cons]
    rw [Finset.sum_insert htnot, hfilt]
    omega

private theorem attachSum1_spec (n1 PE : ℕ) :
    ∀ ts pref base bonus,
      (pref ++ ts).Pairwise (· < ·) →
      (base + ∑ t ∈ ts.toFinset, (best1Top n1 t PE ((pref ++ ts).filter (· < t))).1) + bonus ≤
        attachSum1 n1 PE ts pref base bonus ∧
      ∀ t ∈ ts,
        base + (∑ u ∈ ts.toFinset.erase t, (best1Top n1 u PE ((pref ++ ts).filter (· < u))).1) +
          (best1Top n1 t PE ((pref ++ ts).filter (· < t))).2 ≤
          attachSum1 n1 PE ts pref base bonus := by
  intro ts
  induction ts with
  | nil =>
    intro pref base bonus _
    simp [attachSum1]
  | cons t rest ih =>
    intro pref base bonus hpw
    have hpw' : (pref ++ [t] ++ rest).Pairwise (· < ·) := by simpa [List.append_assoc] using hpw
    have hfilt : (pref ++ t :: rest).filter (· < t) = pref := by
      have hpw_app := List.pairwise_append.mp hpw
      have h1 : pref.filter (· < t) = pref :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hpw_app.2.2 x hx t List.mem_cons_self))
      have h2 : (t :: rest).filter (· < t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw_app.2.1).1 x hx').le
      rw [List.filter_append, h1, h2, List.append_nil]
    have htnot : t ∉ rest.toFinset := by
      rw [List.mem_toFinset]
      have hpw_app := List.pairwise_append.mp hpw
      intro hm
      have := (List.pairwise_cons.mp hpw_app.2.1).1 t hm
      omega
    set b := best1Top n1 t PE pref
    set d := b.2 - b.1
    set bonus' := max bonus d
    have hstep : attachSum1 n1 PE (t :: rest) pref base bonus =
        attachSum1 n1 PE rest (pref ++ [t]) (base + b.1) bonus' := by
      change sel (Nat.ble bonus d) (attachSum1 n1 PE rest (snoc pref t) (base + b.1) d)
        (attachSum1 n1 PE rest (snoc pref t) (base + b.1) bonus) = _
      rw [snoc_eq, sel_eq]
      by_cases hbd : bonus ≤ d
      · rw [if_pos (TernaryCheck.ble_iff.mpr hbd), show bonus' = d from max_eq_right hbd]
      · rw [if_neg (by rw [TernaryCheck.ble_false hbd]; decide), show bonus' = bonus from max_eq_left (by omega)]
    rw [hstep]
    obtain ⟨ih1, ih2⟩ := ih (pref ++ [t]) (base + b.1) bonus' hpw'
    simp only [List.append_assoc, List.singleton_append] at ih1 ih2
    constructor
    · rw [List.toFinset_cons, Finset.sum_insert htnot, hfilt]
      change (base + (b.1 + _)) + bonus ≤ _
      have : bonus ≤ bonus' := le_max_left _ _
      omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hurest
      · rw [List.toFinset_cons, Finset.erase_insert htnot, hfilt]
        change base + _ + b.2 ≤ _
        have : d ≤ bonus' := le_max_right _ _
        have hd : b.2 ≤ b.1 + d := by dsimp only [d]; omega
        omega
      · have hut : u ≠ t := fun heq => htnot (List.mem_toFinset.mpr (heq ▸ hurest))
        have hsum_er : ∑ v ∈ (t :: rest).toFinset.erase u,
            (best1Top n1 v PE ((pref ++ t :: rest).filter (· < v))).1 =
            b.1 + ∑ v ∈ rest.toFinset.erase u,
              (best1Top n1 v PE ((pref ++ t :: rest).filter (· < v))).1 := by
          rw [List.toFinset_cons, Finset.erase_insert_of_ne hut.symm,
              Finset.sum_insert (fun hm => htnot (Finset.mem_of_mem_erase hm)), hfilt]
        rw [hsum_er]
        have := ih2 u hurest
        omega

private theorem checkCut_sound {X : Finset ℕ} (hX : GoodX X)
    {num den sp n PE : ℕ} {tops : List ℕ}
    (hden : 0 < den) (hw : (num : ℚ) / den = TernarySupport.weight (X.filter (· ≤ n)))
    (hpw : tops.Pairwise (· < ·)) (hts : tops.toFinset = TernarySupport.tops (X.filter (· ≤ n)))
    (hsp : sp = TernarySupport.spent (X.filter (· ≤ n)))
    (hsp56 : sp = 5 ∨ sp = 6)
    (hn3061 : 3061 ≤ n) (hnB : n ≤ Bm1) (hPE : PE ≤ Bm1)
    (hcut : checkCut num den sp n PE tops = true) : False := by
  classical
  have hnB' : n ≤ B := by rw [Bm1_eq] at hnB; omega
  have hts_props : ∀ x ∈ tops, 1 ≤ x ∧ ¬ 3 ∣ x := by
    intro x hx
    have hm : x ∈ TernarySupport.tops (X.filter (· ≤ n)) := hts ▸ List.mem_toFinset.mpr hx
    have hxX : x ∈ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hxo := hX.prime x hxX
    refine ⟨by omega, fun h3 => ?_⟩
    rcases hxo.1.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hfilt_sub : ∀ q ∈ TernaryPaths.bottoms X n, TernaryPaths.bigChild q ≠ 0 →
      (TernaryPaths.odd3 (q + 1)).erase (TernaryPaths.bigChild q) ⊆
        (tops.filter (· < TernaryPaths.bigChild q)).toFinset := by
    intro q hq h0 u hu
    obtain ⟨hub, huo⟩ := Finset.mem_erase.mp hu
    have hat := TernaryPaths.bottom_attach hX.support hq h0
    have hut : u ∈ tops := List.mem_toFinset.mp (hts ▸ hat.2.2.1 huo)
    have hult : u < TernaryPaths.bigChild q := lt_of_le_of_ne (hat.2.1 u huo) hub
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hut, decide_eq_true hult⟩)
  set tot := sel (Nat.beq sp 6)
    (attachSum0 (n + 1) PE tops [] (leafAt tab0.1 tab0.2 n))
    ((fun l0 l1 => attachSum1 (n + 1) PE tops [] l0 (l1 - l0))
      (leafAt tab10.1 tab10.2 n) (leafAt tab11.1 tab11.2 n))
  have htot_lt : tot < P := by
    unfold checkCut at hcut
    change sel (Nat.blt tot P) _ false = true at hcut
    rw [sel_eq] at hcut
    split_ifs at hcut with h
    exact TernaryCheck.blt_iff.mp h
  have hineq : num * PLDEN < den * LNUM * (P - tot) := by
    unfold checkCut at hcut
    change sel (Nat.blt tot P) (Nat.blt (num * PLDEN) (den * LNUM * (P - tot))) false = true at hcut
    rw [TernaryCheck.blt_iff.mpr htot_lt, sel_true] at hcut
    exact TernaryCheck.blt_iff.mp hcut
  have hsum_cost := sum_chainCostB_le hX hnB'
  have hbound : (P : ℚ) * ∑ q ∈ TernaryPaths.bottoms X n, TernaryPaths.mass X q ≤ (tot : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (TernaryPaths.bottoms X n) (fun q => TernaryPaths.bigChild q ≠ 0),
        mul_add]
    have hLf_eq : (TernaryPaths.bottoms X n).filter (fun q => ¬ TernaryPaths.bigChild q ≠ 0) =
        (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0) := by
      ext q; simp
    rw [hLf_eq]
    rcases hsp56 with rfl | rfl
    · -- sp = 5: exact 1-unit knapsack across leaves and attachments
      have htot_eq : tot = attachSum1 (n + 1) PE tops [] (leafAt tab10.1 tab10.2 n)
          (leafAt tab11.1 tab11.2 n - leafAt tab10.1 tab10.2 n) := rfl
      rw [htot_eq]
      obtain ⟨hA1_base, hA1_top⟩ := attachSum1_spec (n + 1) PE tops []
        (leafAt tab10.1 tab10.2 n) (leafAt tab11.1 tab11.2 n - leafAt tab10.1 tab10.2 n) (by simpa using hpw)
      simp only [List.nil_append] at hA1_base hA1_top
      have hcost_tot : ∑ q ∈ (TernaryPaths.bottoms X n).filter (· ≤ B), chainCostB X q ≤ 1 := by omega
      set A := (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q ≠ 0)
      set Lf := (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0)
      have hA_cost0 : (∀ q ∈ A, q ≤ B → chainCostB X q = 0) →
          (P : ℚ) * ∑ q ∈ A, TernaryPaths.mass X q ≤
            ((∑ t ∈ tops.toFinset, (best1Top (n + 1) t PE (tops.filter (· < t))).1 : ℕ) : ℚ) := by
        intro hc0
        rw [Finset.mul_sum]
        have := TernaryPaths.attach_sum_le hX.support n
          (f := fun q => (P : ℚ) * TernaryPaths.mass X q)
          (M := fun t => ((best1Top (n + 1) t PE (tops.filter (· < t))).1 : ℚ))
          (fun _ => by positivity)
          (fun q hq h0 => by
            have htmem : TernaryPaths.bigChild q ∈ tops :=
              List.mem_toFinset.mp (hts ▸ (TernaryPaths.bottom_attach hX.support hq h0).2.2.1
                (TernaryPaths.bottom_attach hX.support hq h0).1)
            obtain ⟨ht1, ht3⟩ := hts_props _ htmem
            exact (best1Top_sound hX hn3061 hPE (hpw.filter _)
              (fun x hx => hts_props x (List.mem_of_mem_filter hx)) ht1 ht3 hq rfl
              (hfilt_sub q hq h0)).1 (hc0 q (Finset.mem_filter.mpr ⟨hq, h0⟩)))
        rw [← hts] at this
        simpa using this
      by_cases hexA : ∃ q ∈ A, q ≤ B ∧ 1 ≤ chainCostB X q
      · -- Unique cost-1 bottom is an attachment q0 ∈ A
        obtain ⟨q0, hq0A, hq0B, hq0c⟩ := hexA
        have hq0U : q0 ∈ (TernaryPaths.bottoms X n).filter (· ≤ B) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq0A).1, hq0B⟩
        have hq0eq : chainCostB X q0 = 1 := by
          have := Finset.single_le_sum (f := chainCostB X) (fun _ _ => Nat.zero_le _) hq0U
          omega
        have hother0 : ∀ q ∈ (TernaryPaths.bottoms X n).filter (· ≤ B), q ≠ q0 → chainCostB X q = 0 := by
          intro q hq hne
          have h1 := Finset.sum_erase_add ((TernaryPaths.bottoms X n).filter (· ≤ B)) (chainCostB X) hq0U
          have h2 := Finset.single_le_sum (f := chainCostB X) (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne, hq⟩)
          omega
        -- Leaves all have cost 0!
        have hLf_bound : (P : ℚ) * ∑ q ∈ Lf, TernaryPaths.mass X q ≤ (leafAt tab10.1 tab10.2 n : ℚ) := by
          rw [← tab10_eq]
          exact leaf0_sound (sp := 5) hX hn3061 hnB' (by omega) beyond2_eq (fun q hq => by
            obtain ⟨hb, h0, hqB⟩ := Finset.mem_filter.mp hq
            have hne : q ≠ q0 := fun heq => (Finset.mem_filter.mp hq0A).2 (heq ▸ h0)
            exact hother0 q (Finset.mem_filter.mpr ⟨hb, hqB⟩) hne)
        -- Attachments: q0 has cost 1 at t0 = bigChild q0, all other attachments have cost 0!
        set t0 := TernaryPaths.bigChild q0
        have hq0b := (Finset.mem_filter.mp hq0A).1
        have hq0_0 := (Finset.mem_filter.mp hq0A).2
        have ht0mem : t0 ∈ tops :=
          List.mem_toFinset.mp (hts ▸ (TernaryPaths.bottom_attach hX.support hq0b hq0_0).2.2.1
            (TernaryPaths.bottom_attach hX.support hq0b hq0_0).1)
        have hA_bound : (P : ℚ) * ∑ q ∈ A, TernaryPaths.mass X q ≤
            ((∑ u ∈ tops.toFinset.erase t0, (best1Top (n + 1) u PE (tops.filter (· < u))).1 +
              (best1Top (n + 1) t0 PE (tops.filter (· < t0))).2 : ℕ) : ℚ) := by
          rw [Finset.mul_sum]
          set M : ℕ → ℚ := fun t =>
            if t = t0 then ((best1Top (n + 1) t0 PE (tops.filter (· < t0))).2 : ℚ)
            else ((best1Top (n + 1) t PE (tops.filter (· < t))).1 : ℚ)
          have hAtt := TernaryPaths.attach_sum_le hX.support n
            (f := fun q => (P : ℚ) * TernaryPaths.mass X q) (M := M)
            (fun t => by dsimp only [M]; split_ifs <;> positivity)
            (fun q hq h0 => by
              have htmem : TernaryPaths.bigChild q ∈ tops :=
                List.mem_toFinset.mp (hts ▸ (TernaryPaths.bottom_attach hX.support hq h0).2.2.1
                  (TernaryPaths.bottom_attach hX.support hq h0).1)
              obtain ⟨ht1, ht3⟩ := hts_props _ htmem
              have hbt := best1Top_sound hX hn3061 hPE (hpw.filter _)
                (fun x hx => hts_props x (List.mem_of_mem_filter hx)) ht1 ht3 hq rfl (hfilt_sub q hq h0)
              dsimp only [M]
              split_ifs with heqt
              · have hqq0 : q = q0 :=
                  TernaryPaths.bigChild_inj hX.support (TernaryPaths.mem_bottoms hq).1
                    (TernaryPaths.mem_bottoms hq0b).1 h0 heqt
                subst hqq0
                exact hbt.2 (fun _ => hq0eq.le)
              · exact hbt.1 (fun hqB => hother0 q (Finset.mem_filter.mpr ⟨hq, hqB⟩)
                  (fun hqq0 => heqt (by rw [hqq0]))))
          rw [← hts] at hAtt
          refine hAtt.trans (le_of_eq ?_)
          rw [← Finset.add_sum_erase tops.toFinset M (List.mem_toFinset.mpr ht0mem)]
          have h1 : M t0 = ((best1Top (n + 1) t0 PE (tops.filter (· < t0))).2 : ℚ) := by simp [M]
          have h2 : ∑ x ∈ tops.toFinset.erase t0, M x =
              ∑ x ∈ tops.toFinset.erase t0, ((best1Top (n + 1) x PE (tops.filter (· < x))).1 : ℚ) :=
            Finset.sum_congr rfl (fun x hx => by simp [M, (Finset.mem_erase.mp hx).1])
          rw [h1, h2]
          push_cast
          ring
        have htop_le := hA1_top t0 ht0mem
        have hqle : (leafAt tab10.1 tab10.2 n : ℚ) +
            ((∑ u ∈ tops.toFinset.erase t0, (best1Top (n + 1) u PE (tops.filter (· < u))).1 +
              (best1Top (n + 1) t0 PE (tops.filter (· < t0))).2 : ℕ) : ℚ) ≤
            (attachSum1 (n + 1) PE tops [] (leafAt tab10.1 tab10.2 n)
              (leafAt tab11.1 tab11.2 n - leafAt tab10.1 tab10.2 n) : ℚ) := by
          exact_mod_cast (show leafAt tab10.1 tab10.2 n +
            (∑ u ∈ tops.toFinset.erase t0, (best1Top (n + 1) u PE (tops.filter (· < u))).1 +
              (best1Top (n + 1) t0 PE (tops.filter (· < t0))).2) ≤ _ by omega)
        linarith
      · -- No attachment has cost ≥ 1; leaves have total cost ≤ 1
        push Not at hexA
        have hA_b := hA_cost0 (fun q hq hqB => by have := hexA q hq hqB; omega)
        have hLf_b : (P : ℚ) * ∑ q ∈ Lf, TernaryPaths.mass X q ≤ (leafAt tab11.1 tab11.2 n : ℚ) := by
          refine leaf1_sound hX hn3061 hnB' (by omega) ?_
          exact le_trans (Finset.sum_le_sum_of_subset (fun q hq => by
            obtain ⟨hb, _, hqB⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨hb, hqB⟩)) hcost_tot
        have hnat : leafAt tab11.1 tab11.2 n +
            ∑ t ∈ tops.toFinset, (best1Top (n + 1) t PE (tops.filter (· < t))).1 ≤
            attachSum1 (n + 1) PE tops [] (leafAt tab10.1 tab10.2 n)
              (leafAt tab11.1 tab11.2 n - leafAt tab10.1 tab10.2 n) := by omega
        have hqle : (leafAt tab11.1 tab11.2 n : ℚ) +
            ((∑ t ∈ tops.toFinset, (best1Top (n + 1) t PE (tops.filter (· < t))).1 : ℕ) : ℚ) ≤
            (attachSum1 (n + 1) PE tops [] (leafAt tab10.1 tab10.2 n)
              (leafAt tab11.1 tab11.2 n - leafAt tab10.1 tab10.2 n) : ℚ) := by
          exact_mod_cast hnat
        linarith
    · -- sp = 6: zero 3-adic budget below B
      have htot_eq : tot = attachSum0 (n + 1) PE tops [] (leafAt tab0.1 tab0.2 n) := rfl
      rw [htot_eq, attachSum0_spec (n + 1) PE tops [] (leafAt tab0.1 tab0.2 n) (by simpa using hpw)]
      simp only [List.nil_append]
      have hall0 : ∀ q ∈ (TernaryPaths.bottoms X n).filter (· ≤ B), chainCostB X q = 0 := by
        intro q hq
        have := Finset.single_le_sum (f := chainCostB X) (fun _ _ => Nat.zero_le _) hq
        omega
      have hLf_b : (P : ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q = 0),
          TernaryPaths.mass X q ≤ (leafAt tab0.1 tab0.2 n : ℚ) := by
        rw [← tab0_eq]
        exact leaf0_sound (sp := 6) hX hn3061 hnB' (by omega) beyond1_eq (fun q hq => by
          obtain ⟨hb, _, hqB⟩ := Finset.mem_filter.mp hq
          exact hall0 q (Finset.mem_filter.mpr ⟨hb, hqB⟩))
      have hA_b : (P : ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q ≠ 0),
          TernaryPaths.mass X q ≤
          ((∑ t ∈ tops.toFinset, best0Top (n + 1) t PE (tops.filter (· < t)) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        have := TernaryPaths.attach_sum_le hX.support n
          (f := fun q => (P : ℚ) * TernaryPaths.mass X q)
          (M := fun t => (best0Top (n + 1) t PE (tops.filter (· < t)) : ℚ))
          (fun _ => by positivity)
          (fun q hq h0 => by
            have htmem : TernaryPaths.bigChild q ∈ tops :=
              List.mem_toFinset.mp (hts ▸ (TernaryPaths.bottom_attach hX.support hq h0).2.2.1
                (TernaryPaths.bottom_attach hX.support hq h0).1)
            obtain ⟨ht1, ht3⟩ := hts_props _ htmem
            exact best0Top_sound hX hn3061 hPE (hpw.filter _)
              (fun x hx => hts_props x (List.mem_of_mem_filter hx)) ht1 ht3 hq rfl
              (hfilt_sub q hq h0) (fun hqB => hall0 q (Finset.mem_filter.mpr ⟨hq, hqB⟩)))
        rw [← hts] at this
        simpa using this
      push_cast at hA_b ⊢
      linarith
  -- Apply TernaryPaths.refute_additive!
  have hP' : (0 : ℚ) < P := by exact_mod_cast P_pos
  have hM : ∑ q ∈ TernaryPaths.bottoms X n, TernaryPaths.mass X q ≤ (tot : ℚ) / P := by
    rw [le_div_iff₀ hP']; linarith
  have hM1 : (tot : ℚ) / P < 1 := by
    rw [div_lt_one hP']; exact_mod_cast htot_lt
  refine TernaryPaths.refute_additive hX.support hX.window.1 hM hM1 ?_
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hineqq : ((num * PLDEN : ℕ) : ℚ) < ((den * LNUM * (P - tot) : ℕ) : ℚ) := by
    exact_mod_cast hineq
  rw [PLDEN_eq, LNUM_eq, LDEN_eq, ← B_eq] at hineqq
  push_cast [Nat.cast_sub htot_lt.le] at hineqq
  rw [← hw, BalanceProfile.target]
  have h212 : (0 : ℚ) < 2 ^ 12 := by positivity
  have hdiv : ((B : ℚ) + 1) * ((num : ℚ) / den) ≤ (B : ℚ) * ((3 : ℚ) ^ 8 / 2 ^ 12) * (1 - (tot : ℚ) / P) := by
    have hmul : ((B : ℚ) + 1) * ((num : ℚ) / den) * (den * 2 ^ 12 * P) ≤
        (B : ℚ) * ((3 : ℚ) ^ 8 / 2 ^ 12) * (1 - (tot : ℚ) / P) * (den * 2 ^ 12 * P) := by
      have e1 : ((B : ℚ) + 1) * ((num : ℚ) / den) * (den * 2 ^ 12 * P) =
          (num : ℚ) * ((P : ℚ) * (2 ^ 12 * ((B : ℚ) + 1))) := by field_simp
      have e2 : (B : ℚ) * ((3 : ℚ) ^ 8 / 2 ^ 12) * (1 - (tot : ℚ) / P) * (den * 2 ^ 12 * P) =
          (den : ℚ) * ((3 : ℚ) ^ 8 * (B : ℚ)) * ((P : ℚ) - (tot : ℚ)) := by field_simp
      rw [e1, e2]
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  exact hdiv

/- Section 6: Candidate enumeration, verifier soundness, and Refuted -/

private theorem emitW4_acc (N1 : ℕ) (g : List ℕ) (x : Cand) :
    ∀ f w acc, x ∈ acc → x ∈ emitW4 N1 g f w acc := by
  intro f
  induction f with
  | zero => intro _ acc hx; exact hx
  | succ f ih =>
    intro w acc hx
    rw [emitW4_succ, sel_eq]
    split_ifs
    · exact hx
    · cases keepLit (w - 1)
      · exact ih _ _ hx
      · exact ih _ _ (List.mem_cons_of_mem _ hx)

private theorem emitW4_mem (N1 : ℕ) (g : List ℕ) :
    ∀ f w acc i, i < f → w * 4 ^ i ≤ N1 → keepLit (w * 4 ^ i - 1) = true →
      (w * 4 ^ i - 1, g, 0) ∈ emitW4 N1 g f w acc := by
  intro f
  induction f with
  | zero => intro _ _ i hi; omega
  | succ f ih =>
    intro w acc i hi hle hk
    have hw : w ≤ N1 := le_trans (Nat.le_mul_of_pos_right w (by positivity)) hle
    rw [emitW4_succ, TernaryCheck.blt_false (by omega), sel_false]
    rcases i with _ | i
    · simp only [pow_zero, mul_one] at hk ⊢
      rw [hk, sel_true]
      exact emitW4_acc N1 g _ f (4 * w) _ List.mem_cons_self
    · have h4 : w * 4 ^ (i + 1) = (4 * w) * 4 ^ i := by rw [pow_succ]; ring
      rw [h4] at hle hk ⊢
      cases keepLit (w - 1)
      · exact ih (4 * w) acc i (by omega) hle hk
      · exact ih (4 * w) _ i (by omega) hle hk

private theorem emitW2_acc (N1 : ℕ) (g : List ℕ) (x : Cand) :
    ∀ f w acc, x ∈ acc → x ∈ emitW2 N1 g f w acc := by
  intro f
  induction f with
  | zero => intro _ acc hx; exact hx
  | succ f ih =>
    intro w acc hx
    rw [emitW2_succ, sel_eq]
    split_ifs
    · exact hx
    · cases keepLit (w - 1)
      · exact ih _ _ hx
      · exact ih _ _ (List.mem_cons_of_mem _ hx)

private theorem emitW2_mem (N1 : ℕ) (g : List ℕ) :
    ∀ f w acc i, i < f → w * 2 ^ i ≤ N1 → keepLit (w * 2 ^ i - 1) = true →
      (w * 2 ^ i - 1, g, 1) ∈ emitW2 N1 g f w acc := by
  intro f
  induction f with
  | zero => intro _ _ i hi; omega
  | succ f ih =>
    intro w acc i hi hle hk
    have hw : w ≤ N1 := le_trans (Nat.le_mul_of_pos_right w (by positivity)) hle
    rw [emitW2_succ, TernaryCheck.blt_false (by omega), sel_false]
    rcases i with _ | i
    · simp only [pow_zero, mul_one] at hk ⊢
      rw [hk, sel_true]
      exact emitW2_acc N1 g _ f (2 * w) _ List.mem_cons_self
    · have h2 : w * 2 ^ (i + 1) = (2 * w) * 2 ^ i := by rw [pow_succ]; ring
      rw [h2] at hle hk ⊢
      cases keepLit (w - 1)
      · exact ih (2 * w) acc i (by omega) hle hk
      · exact ih (2 * w) _ i (by omega) hle hk

private theorem emitV_acc (D1 N1 : ℕ) (g : List ℕ) (sp m : ℕ) (x : Cand) (acc : List Cand)
    (hx : x ∈ acc) : x ∈ emitV D1 N1 g sp m acc := by
  rw [emitV_eq]; dsimp only
  set acc0 := sel (Nat.blt N1 (2 * m)) acc
    (sel (Nat.beq (startW D1 (2 * m) % 3) 1)
      (emitW4 N1 g 48 (2 * startW D1 (2 * m)) acc)
      (emitW4 N1 g 48 (startW D1 (2 * m)) acc))
  have h0 : x ∈ acc0 := by
    dsimp only [acc0]; rw [sel_eq]; split_ifs
    · exact hx
    · rw [sel_eq]; split_ifs <;> exact emitW4_acc N1 g x 48 _ acc hx
  rw [sel_eq]; split_ifs
  · rw [sel_eq]; split_ifs
    · exact h0
    · exact emitW2_acc N1 g x 96 _ _ h0
  · exact h0

private theorem emitV_mem {D N sp m p a e : ℕ} {g : List ℕ} {acc : List Cand}
    (hp : p.Prime) (hp3 : 3 < p) (hm : 1 ≤ m) (hm3 : ¬ 3 ∣ m)
    (ha : 1 ≤ a) (he : e = 0 ∨ (e = 1 ∧ sp < 6))
    (hpD : D < p) (hpN : p ≤ N) (hNB : N ≤ B) (heq : p + 1 = 2 ^ a * 3 ^ e * m)
    (hk : keepLit p = true) : (p, g, e) ∈ emitV (D + 1) (N + 1) g sp m acc := by
  rw [emitV_eq]; dsimp only
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  rcases he with rfl | ⟨rfl, hsp6⟩
  · simp only [pow_zero, mul_one] at heq
    have hp' : p + 1 = (2 * m) * 2 ^ i := by rw [heq, pow_succ]; ring
    have hw0_le : 2 * m ≤ N + 1 := by
      have : 2 * m ≤ (2 * m) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    set acc0 := sel (Nat.blt (N + 1) (2 * m)) acc
      (sel (Nat.beq (startW (D + 1) (2 * m) % 3) 1)
        (emitW4 (N + 1) g 48 (2 * startW (D + 1) (2 * m)) acc)
        (emitW4 (N + 1) g 48 (startW (D + 1) (2 * m)) acc))
    have h0 : (p, g, 0) ∈ acc0 := by
      dsimp only [acc0]
      rw [TernaryCheck.blt_false (by omega), sel_false]
      obtain ⟨s, hsw, hgt, hmin⟩ := startW_spec (D1 := D + 1) (w0 := 2 * m) (by omega)
      have hsi : s ≤ i := hmin i (by omega)
      set ws := startW (D + 1) (2 * m)
      have hws_pos : 1 ≤ ws := by
        have : 1 ≤ (2 * m) * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
        omega
      have hws3 : ¬ 3 ∣ ws := by
        rw [hsw]; intro h3
        rcases Nat.prime_three.dvd_mul.mp h3 with h3a | h3b
        · rcases Nat.prime_three.dvd_mul.mp h3a with h | h
          · omega
          · exact hm3 h
        · have := Nat.prime_three.dvd_of_dvd_pow h3b; omega
      have hpws : p + 1 = ws * 2 ^ (i - s) := by
        rw [hp', hsw]
        calc (2 * m) * 2 ^ i = (2 * m) * (2 ^ s * 2 ^ (i - s)) := by rw [← pow_add, Nat.add_sub_of_le hsi]
          _ = (2 * m * 2 ^ s) * 2 ^ (i - s) := by ring
      have hms := mod3_stride hp hp3 hws3 hpws
      have hr48 : ∀ r w, 1 ≤ w → p + 1 = w * 4 ^ r → r < 48 := by
        intro r w hw h
        by_contra hc; push Not at hc
        have h1 : 4 ^ 48 ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) hc
        have h2 : 4 ^ r ≤ w * 4 ^ r := Nat.le_mul_of_pos_left _ hw
        have h3 : B + 1 < 4 ^ 48 := by decide
        omega
      rw [sel_eq]
      by_cases hmod1 : ws % 3 = 1
      · rw [if_pos (by simp [hmod1])]
        rw [if_pos hmod1] at hms
        obtain ⟨r, hr⟩ := hms
        have hpeq : (2 * ws) * 4 ^ r - 1 = p := by omega
        have := emitW4_mem (N + 1) g 48 (2 * ws) acc r (hr48 r _ (by omega) hr) (by omega) (by rw [hpeq]; exact hk)
        rwa [hpeq] at this
      · rw [if_neg (by rw [TernaryCheck.beq_false hmod1]; decide)]
        rw [if_neg hmod1] at hms
        obtain ⟨r, hr⟩ := hms
        have hpeq : ws * 4 ^ r - 1 = p := by omega
        have := emitW4_mem (N + 1) g 48 ws acc r (hr48 r _ hws_pos hr) (by omega) (by rw [hpeq]; exact hk)
        rwa [hpeq] at this
    rw [sel_eq]; split_ifs
    · rw [sel_eq]; split_ifs
      · exact h0
      · exact emitW2_acc (N + 1) g _ 96 _ _ h0
    · exact h0
  · rw [TernaryCheck.blt_iff.mpr hsp6, sel_true]
    have hp' : p + 1 = (6 * m) * 2 ^ i := by rw [heq, pow_succ, pow_one]; ring
    have hw1_le : 6 * m ≤ N + 1 := by
      have : 6 * m ≤ (6 * m) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [TernaryCheck.blt_false (by omega), sel_false]
    obtain ⟨s, hsw, hgt, hmin⟩ := startW_spec (D1 := D + 1) (w0 := 6 * m) (by omega)
    have hsi : s ≤ i := hmin i (by omega)
    have hsw_pos : 1 ≤ startW (D + 1) (6 * m) := by
      have : 1 ≤ (6 * m) * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
      omega
    have hpws : p + 1 = startW (D + 1) (6 * m) * 2 ^ (i - s) := by
      rw [hp', hsw]
      calc (6 * m) * 2 ^ i = (6 * m) * (2 ^ s * 2 ^ (i - s)) := by rw [← pow_add, Nat.add_sub_of_le hsi]
        _ = (6 * m * 2 ^ s) * 2 ^ (i - s) := by ring
    have hj96 : i - s < 96 := by
      by_contra hc; push Not at hc
      have h1 : 2 ^ 96 ≤ 2 ^ (i - s) := Nat.pow_le_pow_right (by omega) hc
      have h2 : 2 ^ (i - s) ≤ startW (D + 1) (6 * m) * 2 ^ (i - s) := Nat.le_mul_of_pos_left _ hsw_pos
      have h3 : B + 1 < 2 ^ 96 := by decide
      omega
    have hpeq : startW (D + 1) (6 * m) * 2 ^ (i - s) - 1 = p := by omega
    set acc0 := sel (Nat.blt (N + 1) (2 * m)) acc
      (sel (Nat.beq (startW (D + 1) (2 * m) % 3) 1)
        (emitW4 (N + 1) g 48 (2 * startW (D + 1) (2 * m)) acc)
        (emitW4 (N + 1) g 48 (startW (D + 1) (2 * m)) acc))
    have := emitW2_mem (N + 1) g 96 (startW (D + 1) (6 * m)) acc0 (i - s) hj96 (by omega) (by rw [hpeq]; exact hk)
    rwa [hpeq] at this

private theorem subsEnum_acc (D1 N1 sp : ℕ) (x : Cand) :
    ∀ ts m g acc, x ∈ acc → x ∈ subsEnum D1 N1 sp ts m g acc := by
  intro ts
  induction ts with
  | nil => intro _ _ acc hx; exact hx
  | cons t rest ih =>
    intro m g acc hx
    rw [subsEnum_cons, sel_eq]; split_ifs
    · exact hx
    · exact ih m g _ (ih (m * t) (t :: g) _ (emitV_acc D1 N1 (t :: g) sp (m * t) x acc hx))

private theorem subsEnum_mem {D N sp : ℕ} (hNB : N ≤ B) :
    ∀ ts, ts.Pairwise (· < ·) → (∀ x ∈ ts, 1 ≤ x ∧ ¬ 3 ∣ x) →
      ∀ m g acc, 1 ≤ m → ¬ 3 ∣ m →
        ∀ (U : Finset ℕ), U.Nonempty → U ⊆ ts.toFinset →
          ∀ p a e, p.Prime → 3 < p → 1 ≤ a → (e = 0 ∨ (e = 1 ∧ sp < 6)) →
            D < p → p ≤ N → p + 1 = 2 ^ a * 3 ^ e * (m * ∏ u ∈ U, u) → keepLit p = true →
            ∃ g' : List ℕ, (p, g', e) ∈ subsEnum (D + 1) (N + 1) sp ts m g acc ∧
              (∀ u, u ∈ g' ↔ u ∈ g ∨ u ∈ U) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ _ _ _ _ U hne hU
    obtain ⟨u, hu⟩ := hne
    have := hU hu; simp at this
  | cons t rest ih =>
    intro hpw hts m g acc hm hm3 U hne hU p a e hp hp3 ha he hpD hpN hpeq hk
    obtain ⟨ht_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨ht1, ht3⟩ := hts t List.mem_cons_self
    have hrest : ∀ y ∈ rest, 1 ≤ y ∧ ¬ 3 ∣ y := fun y hy => hts y (List.mem_cons_of_mem _ hy)
    have hUge : ∀ u ∈ U, t ≤ u := by
      intro u hu
      rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
      · exact le_rfl
      · exact (ht_lt u h).le
    have hpt := prod_ge_min hne hUge ht1
    have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    have h3e : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by omega)
    have hmt_le : 2 * (m * t) ≤ N + 1 := by
      have h1 : 2 * (m * t) ≤ p + 1 := by
        rw [hpeq]
        calc 2 * (m * t) ≤ 2 * (m * ∏ u ∈ U, u) := by gcongr
          _ = 2 * 1 * (m * ∏ u ∈ U, u) := by ring
          _ ≤ 2 ^ a * 3 ^ e * (m * ∏ u ∈ U, u) := by gcongr
      omega
    have hmt3 : ¬ 3 ∣ m * t := fun h => (Nat.prime_three.dvd_mul.mp h).elim hm3 ht3
    rw [subsEnum_cons, TernaryCheck.blt_false (by omega), sel_false]
    by_cases htU : t ∈ U
    · set U' := U.erase t
      have hp' : p + 1 = 2 ^ a * 3 ^ e * ((m * t) * ∏ u ∈ U', u) := by
        rw [hpeq, ← Finset.mul_prod_erase U (fun u => u) htU]; ring
      by_cases hU' : U'.Nonempty
      · have hU'sub : U' ⊆ rest.toFinset := by
          intro u hu
          obtain ⟨hut, huU⟩ := Finset.mem_erase.mp hu
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hU huU)) with rfl | h
          · exact absurd rfl hut
          · exact List.mem_toFinset.mpr h
        obtain ⟨g', hmem, hiff⟩ := ih hpw' hrest (m * t) (t :: g)
          (emitV (D + 1) (N + 1) (t :: g) sp (m * t) acc) (Nat.mul_pos hm ht1) hmt3
          U' hU' hU'sub p a e hp hp3 ha he hpD hpN hp' hk
        refine ⟨g', subsEnum_acc _ _ _ _ rest m g _ hmem, fun u => ?_⟩
        rw [hiff]
        simp only [List.mem_cons, U', Finset.mem_erase]
        constructor
        · rintro ((rfl | hg) | ⟨_, huU⟩)
          · exact Or.inr htU
          · exact Or.inl hg
          · exact Or.inr huU
        · rintro (hg | huU)
          · exact Or.inl (Or.inr hg)
          · by_cases hut : u = t
            · exact Or.inl (Or.inl hut)
            · exact Or.inr ⟨hut, huU⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hU'
        rw [hU', Finset.prod_empty, mul_one] at hp'
        have hmem := emitV_mem (acc := acc) (g := t :: g) hp hp3 (Nat.mul_pos hm ht1) hmt3
          ha he hpD hpN hNB hp' hk
        refine ⟨t :: g, subsEnum_acc _ _ _ _ rest m g _ (subsEnum_acc _ _ _ _ rest (m * t) (t :: g) _ hmem), fun u => ?_⟩
        have hUeq : U = {t} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have : x ∈ U' := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hU'] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact htU
        simp [hUeq, or_comm]
    · have hUsub : U ⊆ rest.toFinset := by
        intro u hu
        rcases List.mem_cons.mp (List.mem_toFinset.mp (hU hu)) with rfl | h
        · exact absurd hu htU
        · exact List.mem_toFinset.mpr h
      exact ih hpw' hrest m g _ hm hm3 U hne hUsub p a e hp hp3 ha he hpD hpN hpeq hk

private theorem memNat_iff (g : List ℕ) (t : ℕ) : memNat g t = true ↔ t ∈ g := by
  induction g with
  | nil => simp [memNat]
  | cons x rest ih =>
    change sel (Nat.beq x t) true (memNat rest t) = true ↔ _
    rw [sel_eq]
    by_cases hxt : x = t
    · subst hxt; simp
    · rw [if_neg (by rw [TernaryCheck.beq_false hxt]; decide), ih]
      simp [Ne.symm hxt]

private theorem updateAsc_spec (tops g : List ℕ) (p : ℕ) :
    (∀ t, t ∈ updateAsc tops g p ↔ t = p ∨ (t ∈ tops ∧ t ∉ g)) ∧
    (tops.Pairwise (· < ·) → (∀ t ∈ tops, t < p) → (updateAsc tops g p).Pairwise (· < ·)) := by
  induction tops with
  | nil =>
    simp [updateAsc]
  | cons x rest ih =>
    rw [updateAsc_cons, sel_eq]
    split_ifs with hgx
    · have hxm : x ∈ g := (memNat_iff g x).mp hgx
      refine ⟨fun t => ?_, fun hpw hlt => ih.2 (List.pairwise_cons.mp hpw).2
        (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
      rw [ih.1 t]
      constructor
      · rintro (rfl | ⟨hr, hng⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem _ hr, hng⟩
      · rintro (rfl | ⟨hcr, hng⟩)
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hcr with rfl | hr
          · exact absurd hxm hng
          · exact Or.inr ⟨hr, hng⟩
    · have hxnm : x ∉ g := fun hm => hgx ((memNat_iff g x).mpr hm)
      refine ⟨fun t => ?_, fun hpw hlt => ?_⟩
      · rw [List.mem_cons, ih.1 t]
        constructor
        · rintro (rfl | rfl | ⟨hr, hng⟩)
          · exact Or.inr ⟨List.mem_cons_self, hxnm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_cons_of_mem _ hr, hng⟩
        · rintro (rfl | ⟨hcr, hng⟩)
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_cons.mp hcr with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hr, hng⟩)
      · obtain ⟨hxlt, hpw'⟩ := List.pairwise_cons.mp hpw
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih.2 hpw' (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
        rcases (ih.1 y).mp hy with rfl | ⟨hy', _⟩
        · exact hlt x List.mem_cons_self
        · exact hxlt y hy'

private theorem eqList_iff : ∀ a b : List ℕ, eqList a b = true ↔ a = b := by
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [eqList]
  | cons x xs ih =>
    intro b
    cases b with
    | nil => simp [eqList]
    | cons y ys =>
      change sel (Nat.beq x y) (eqList xs ys) false = true ↔ _
      rw [sel_eq]
      by_cases hxy : x = y
      · subst hxy; simp [ih ys]
      · rw [if_neg (by rw [TernaryCheck.beq_false hxy]; decide)]; simp [hxy]

private theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  unfold eqState
  simp only [sel_eq, Prod.mk.injEq]
  by_cases h1 : a1 = b1
  · subst h1; simp only [Nat.beq_refl, if_true, true_and]
    by_cases h2 : a2 = b2
    · subst h2; simp only [Nat.beq_refl, if_true, true_and]
      by_cases h4 : a4 = b4
      · subst h4; simp only [Nat.beq_refl, if_true, true_and]
        by_cases h5 : a5 = b5
        · subst h5; simp only [Nat.beq_refl, if_true, eqList_iff, and_true]
        · rw [if_neg (by rw [TernaryCheck.beq_false h5]; decide)]; simp [h5]
      · rw [if_neg (by rw [TernaryCheck.beq_false h4]; decide)]; simp [h4]
    · rw [if_neg (by rw [TernaryCheck.beq_false h2]; decide)]; simp [h2]
  · rw [if_neg (by rw [TernaryCheck.beq_false h1]; decide)]; simp [h1]

private theorem memState_iff (fr : List State) (st : State) : memState fr st = true ↔ st ∈ fr := by
  induction fr with
  | nil => simp [memState]
  | cons x rest ih =>
    change sel (eqState x st) true (memState rest st) = true ↔ _
    rw [sel_eq]
    by_cases h : x = st
    · subst h; rw [if_pos ((eqState_iff x x).mpr rfl)]; simp
    · have hne : eqState x st ≠ true := fun he => h ((eqState_iff x st).mp he)
      rw [if_neg hne, ih]
      simp [Ne.symm h]

private theorem runList_mem (rec : ℕ → ℕ → List ℕ → ℕ → ℕ → Stream → Option Stream)
    (num den sp : ℕ) (tops : List ℕ) :
    ∀ cs st, (runList rec num den sp tops cs st).isSome = true →
      ∀ c ∈ cs, ∃ st',
        let pg := prodL c.2.1
        let canCancel : Bool := sel (Nat.beq ((c.1 + 1) % pg) 0) (Nat.beq (den % pg) 0) false
        (rec (cond canCancel (num * ((c.1 + 1) / pg)) (num * (c.1 + 1)))
             (cond canCancel ((den / pg) * c.1) (den * c.1))
             (updateAsc tops c.2.1 c.1) c.1 (sp + c.2.2) st').isSome = true := by
  intro cs
  induction cs with
  | nil => intro _ _ c hc; simp at hc
  | cons c0 rest ih =>
    intro st hsome c hc
    set pg := prodL c0.2.1
    set canCancel : Bool := sel (Nat.beq ((c0.1 + 1) % pg) 0) (Nat.beq (den % pg) 0) false
    set num' := cond canCancel (num * ((c0.1 + 1) / pg)) (num * (c0.1 + 1))
    set den' := cond canCancel ((den / pg) * c0.1) (den * c0.1)
    have hstep : runList rec num den sp tops (c0 :: rest) st =
        Option.rec (motive := fun _ => Option Stream) none (runList rec num den sp tops rest)
          (rec num' den' (updateAsc tops c0.2.1 c0.1) c0.1 (sp + c0.2.2) st) := by
      change sel canCancel
        (Option.rec (motive := fun _ => Option Stream) none (runList rec num den sp tops rest)
          (rec (num * ((c0.1 + 1) / pg)) ((den / pg) * c0.1) (updateAsc tops c0.2.1 c0.1) c0.1 (sp + c0.2.2) st))
        (Option.rec (motive := fun _ => Option Stream) none (runList rec num den sp tops rest)
          (rec (num * (c0.1 + 1)) (den * c0.1) (updateAsc tops c0.2.1 c0.1) c0.1 (sp + c0.2.2) st)) = _
      cases hcc : canCancel
      · simp only [num', den', hcc, cond_false]
      · simp only [num', den', hcc, cond_true]
    rw [hstep] at hsome
    cases hr : rec num' den' (updateAsc tops c0.2.1 c0.1) c0.1 (sp + c0.2.2) st with
    | none => rw [hr] at hsome; simp at hsome
    | some st1 =>
      rw [hr] at hsome
      rcases List.mem_cons.mp hc with rfl | hcr
      · refine ⟨st, ?_⟩
        change (rec num' den' (updateAsc tops c.2.1 c.1) c.1 (sp + c.2.2) st).isSome = true
        rw [hr]; rfl
      · exact ih st1 hsome c hcr

private def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = TernarySupport.weight (X.filter (· ≤ H)) ∧
    ts.Pairwise (· < ·) ∧ ts.toFinset = TernarySupport.tops (X.filter (· ≤ H)) ∧
    sp = TernarySupport.spent (X.filter (· ≤ H)) ∧ 3061 ≤ H ∧ H ≤ Bm1

private def Refuted (st : State) : Prop :=
  ∀ X : Finset ℕ, GoodX X → Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

private theorem refuted_of_rat_eq {num den num' den' H sp : ℕ} {ts : List ℕ}
    (hden' : 0 < den') (heq : num * den' = num' * den)
    (href : Refuted (num', den', ts, H, sp)) :
    Refuted (num, den, ts, H, sp) := by
  intro X hX ⟨hden, hw, hpw, hts, hsp, h3061, hB⟩
  refine href X hX ⟨hden', ?_, hpw, hts, hsp, h3061, hB⟩
  rw [← hw]
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  have hd' : (den' : ℚ) ≠ 0 := by exact_mod_cast hden'.ne'
  have hq : (num : ℚ) * den' = (num' : ℚ) * den := by exact_mod_cast heq
  field_simp
  linarith

private theorem fac3_eq (n k m : ℕ) (hm : m % 3 ≠ 0) (heq : n = 3 ^ k * m) :
    n.factorization 3 = k := by
  have hm0 : m ≠ 0 := by omega
  rw [heq, Nat.factorization_mul (by positivity) hm0, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hm (Nat.mod_eq_zero_of_dvd h)), add_zero]

private theorem spent_K0_eq : TernarySupport.spent K0 = 5 := by
  unfold TernarySupport.spent K0
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  rw [fac3_eq 6 1 2 (by decide) rfl,
      fac3_eq 12 1 4 (by decide) rfl,
      fac3_eq 20 0 20 (by decide) rfl,
      fac3_eq 32 0 32 (by decide) rfl,
      fac3_eq 38 0 38 (by decide) rfl,
      fac3_eq 44 0 44 (by decide) rfl,
      fac3_eq 48 1 16 (by decide) rfl,
      fac3_eq 62 0 62 (by decide) rfl,
      fac3_eq 74 0 74 (by decide) rfl,
      fac3_eq 128 0 128 (by decide) rfl,
      fac3_eq 192 1 64 (by decide) rfl,
      fac3_eq 384 1 128 (by decide) rfl,
      fac3_eq 752 0 752 (by decide) rfl,
      fac3_eq 1532 0 1532 (by decide) rfl,
      fac3_eq 3062 0 3062 (by decide) rfl]
  rfl

private theorem node_eq (fr : List State)
    (rec : ℕ → ℕ → List ℕ → ℕ → ℕ → Stream → Option Stream)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) (st : Stream) :
    node fr rec num den tops H sp st =
      sel (memState fr (num, den, tops, H, sp)) (some st)
      (sel (Nat.ble (TNUM * den) (num * TDEN)) (some st)
        (sel (Nat.ble (LNUM * den) (num * LDEN)) none
          (Option.rec (motive := fun _ => Option Stream) none
            (fun pair =>
              let idx := Nat.land pair.1 31
              let peIdx := Nat.shiftRight pair.1 5
              let D_gap := (num * TDEN) / (TNUM * den - num * TDEN)
              let D := maxF H D_gap
              let n_cut := minF Bm1 ((D * multNum idx) / 32)
              let PE := minF Bm1 (maxF n_cut (peMult peIdx * ((lenL tops + 1) * (D_gap + 1))))
              sel (checkCut num den sp n_cut PE tops)
                (sel (Nat.ble n_cut D) (some pair.2)
                  (runList rec num den sp tops
                    (subsEnum (D + 1) (n_cut + 1) sp tops 1 []
                      (emitV (D + 1) (n_cut + 1) [] sp 1 []))
                    pair.2))
                none)
            (nextCode st)))) := rfl

private theorem verify_sound {X : Finset ℕ} (hX : GoodX X) (fr : List State)
    (hfr : ∀ s ∈ fr, Inv X s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 → False) :
    ∀ f num den ts H sp st, (verify fr f num den ts H sp st).isSome = true →
      Inv X num den ts H sp → False := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [verify] at h
  | succ f ih =>
    intro num den ts H sp st hsome hI
    classical
    obtain ⟨hden, hw, hpw, hts, hsp, hH3061, hHB⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h212 : (0 : ℚ) < 2 ^ 12 := by positivity
    have hupper : TernarySupport.weight X < (3 : ℚ) ^ 8 / 2 ^ 12 := hX.window.2
    have hHB' : H ≤ B := by rw [Bm1_eq] at hHB; omega
    have hsp56 : sp = 5 ∨ sp = 6 := by
      have hsub1 : K0 ⊆ K := by
        rw [← hX.2]
        intro x hx
        obtain ⟨hxX, hx3061⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxX, le_trans hx3061 hH3061⟩
      have hsub2 : K ⊆ X.filter (· ≤ B) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 hHB'⟩
      have h1 : TernarySupport.spent K0 ≤ sp := hsp ▸ Finset.sum_le_sum_of_subset hsub1
      have h2 : sp ≤ TernarySupport.spent (X.filter (· ≤ B)) := hsp ▸ Finset.sum_le_sum_of_subset hsub2
      have hK0sp : TernarySupport.spent K0 = 5 := spent_K0_eq
      have hcap := hX.cap
      omega
    change (node fr (verify fr f) num den ts H sp st).isSome = true at hsome
    rw [node_eq] at hsome
    -- 1. Frontier check
    by_cases h0 : memState fr (num, den, ts, H, sp) = true
    · exact hfr _ ((memState_iff fr _).mp h0) ⟨hden, hw, hpw, hts, hsp, hH3061, hHB⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, sel_false] at hsome
    -- 2. Prefix already >= target
    by_cases h1 : TNUM * den ≤ num * TDEN
    · rw [TNUM_eq, TDEN_eq] at h1
      have h1q : ((3 ^ 8 * den : ℕ) : ℚ) ≤ ((num * 2 ^ 12 : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ 8 / 2 ^ 12 ≤ TernarySupport.weight K := by
        rw [← hw, div_le_div_iff₀ h212 hdq]; linarith
      have hwm : TernarySupport.weight K ≤ TernarySupport.weight X := TernarySound.weight_mono hKX
      linarith
    rw [TernaryCheck.ble_false h1, sel_false] at hsome
    -- 3. Prefix in window
    by_cases h2 : LNUM * den ≤ num * LDEN
    · rw [TernaryCheck.ble_iff.mpr h2, sel_true] at hsome; simp at hsome
    rw [TernaryCheck.ble_false h2, sel_false] at hsome
    -- 4. Decode witness
    cases hnc : nextCode st with
    | none => rw [hnc] at hsome; simp at hsome
    | some pair =>
      rw [hnc] at hsome
      dsimp only at hsome
      set idx := Nat.land pair.1 31
      set peIdx := Nat.shiftRight pair.1 5
      set D_gap := (num * TDEN) / (TNUM * den - num * TDEN)
      set D := maxF H D_gap
      set n_cut := minF Bm1 ((D * multNum idx) / 32)
      set PE := minF Bm1 (maxF n_cut (peMult peIdx * ((lenL ts + 1) * (D_gap + 1))))
      have hD_ge_H : H ≤ D := by dsimp only [D]; rw [maxF_eq]; exact le_max_left _ _
      have hncut_le_Bm1 : n_cut ≤ Bm1 := by dsimp only [n_cut]; rw [minF_eq]; exact min_le_left _ _
      have hPE_le_Bm1 : PE ≤ Bm1 := by dsimp only [PE]; rw [minF_eq]; exact min_le_left _ _
      have hH_le_ncut : H ≤ n_cut := by
        dsimp only [n_cut]; rw [minF_eq]
        refine le_min hHB ?_
        have hm32 : 32 ≤ multNum idx := multNum_ge_32 idx
        have h1 : D * 32 ≤ D * multNum idx := Nat.mul_le_mul_left D hm32
        have h2 : D ≤ (D * multNum idx) / 32 := by
          rw [Nat.le_div_iff_mul_le (by omega)]; linarith
        exact le_trans hD_ge_H h2
      -- 5. Check checkCut
      cases hcc : checkCut num den sp n_cut PE ts with
      | false => rw [hcc, sel_false] at hsome; simp at hsome
      | true =>
        rw [hcc, sel_true] at hsome
        -- Any unseen prime exceeds D
        have hgtD : ∀ p ∈ X, H < p → D < p := by
          intro p hpX hHp
          have hpK : p ∉ K := fun hm => by have := (Finset.mem_filter.mp hm).2; omega
          dsimp only [D]; rw [maxF_eq]
          refine max_lt hHp ?_
          by_contra hle
          push Not at hle
          have hmul : p * (TNUM * den - num * TDEN) ≤ num * TDEN :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * TDEN ≤ TNUM * den := by omega
          have hmq : (p : ℚ) * (3 ^ 8 * den - num * 2 ^ 12) ≤ num * 2 ^ 12 := by
            have : ((p * (TNUM * den - num * TDEN) : ℕ) : ℚ) ≤ ((num * TDEN : ℕ) : ℚ) := by
              exact_mod_cast hmul
            push_cast [Nat.cast_sub hle2] at this
            rw [TNUM_eq, TDEN_eq] at this
            push_cast at this
            linarith
          have hins : TernarySupport.weight (insert p K) ≤ TernarySupport.weight X :=
            TernarySound.weight_mono (Finset.insert_subset hpX hKX)
          have hwi : TernarySupport.weight (insert p K) = (1 + 1 / (p : ℚ)) * TernarySupport.weight K :=
            TernarySound.weight_insert hpK
          rw [hwi, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ 8 / 2 ^ 12 ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
                div_le_div_iff₀ h212 (by positivity)]
            nlinarith
          linarith
        -- If every unseen prime exceeds n_cut, checkCut gives False directly!
        have hcut_false : (∀ p ∈ X, H < p → n_cut < p) → False := by
          intro hmiss
          have hKeq : X.filter (· ≤ n_cut) = K := SharpCheck.filter_shift hH_le_ncut hmiss
          exact checkCut_sound hX hden (by rw [hKeq]; exact hw) hpw (by rw [hKeq]; exact hts)
            (by rw [hKeq]; exact hsp) hsp56 (le_trans hH3061 hH_le_ncut) hncut_le_Bm1 hPE_le_Bm1 hcc
        by_cases hleD : n_cut ≤ D
        · exact hcut_false (fun p hpX hHp => lt_of_le_of_lt hleD (hgtD p hpX hHp))
        · rw [TernaryCheck.ble_false hleD, sel_false] at hsome
          by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ n_cut
          · have hne : (X.filter (fun x => H < x)).Nonempty :=
              let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
            obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
            have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
            have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
              hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
            obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
            have hpN : p ≤ n_cut := let ⟨r, hr, hHr, hrN⟩ := hex; (hpmin r hr hHr).trans hrN
            have hpK : p ∉ K := fun hm => by have := (Finset.mem_filter.mp hm).2; omega
            have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
            have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
              obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
              exact hpmin t htX (by by_contra h; exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))
            have hpD : D < p := hgtD p hpX hHp
            obtain ⟨a, ha, U, hU, hshift⟩ :=
              hX.1.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
            set e := (p + 1).factorization 3
            have hpB : p ≤ B := by rw [Bm1_eq] at hncut_le_Bm1; omega
            have he_ok : e = 0 ∨ (e = 1 ∧ sp < 6) := by
              have hsub : insert p K ⊆ X.filter (· ≤ B) :=
                Finset.insert_subset (Finset.mem_filter.mpr ⟨hpX, hpB⟩) (fun t ht =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, le_trans (Finset.mem_filter.mp ht).2 hHB'⟩)
              have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r + 1).factorization 3) hsub).trans hX.cap
              rw [Finset.sum_insert hpK] at hle
              change e + TernarySupport.spent K ≤ 6 at hle
              omega
            have hpo := hX.prime p hpX
            have hk : keepLit p = true := by
              rw [keepLit_eq (by omega)]
              exact keepBig_of_prime hpo.1 (by omega) hpB
            have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
            have hts_props : ∀ x ∈ ts, 1 ≤ x ∧ ¬ 3 ∣ x := by
              intro x hx
              have hm : x ∈ TernarySupport.tops K := hts ▸ List.mem_toFinset.mpr hx
              have hxX : x ∈ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
              have hxo := hX.prime x hxX
              refine ⟨by omega, fun h3 => ?_⟩
              rcases hxo.1.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
            have hcs_mem : ∃ g : List ℕ,
                (p, g, e) ∈ subsEnum (D + 1) (n_cut + 1) sp ts 1 []
                  (emitV (D + 1) (n_cut + 1) [] sp 1 []) ∧
                (∀ u, u ∈ g ↔ u ∈ U) := by
              by_cases hUne : U.Nonempty
              · have hsh1 : p + 1 = 2 ^ a * 3 ^ e * (1 * ∏ u ∈ U, u) := by rw [one_mul]; exact hshift
                obtain ⟨g, hmem, hiff⟩ := subsEnum_mem (by rw [Bm1_eq] at hncut_le_Bm1; omega)
                  ts hpw hts_props 1 [] _ le_rfl (by decide) U hUne hUts p a e hpo.1 hpo.2
                  ha he_ok hpD hpN hsh1 hk
                exact ⟨g, hmem, fun u => by simpa using hiff u⟩
              · rw [Finset.not_nonempty_iff_eq_empty] at hUne
                rw [hUne, Finset.prod_empty] at hshift
                have hmem := emitV_mem (acc := []) (g := []) hpo.1 hpo.2 le_rfl (by decide)
                  ha he_ok hpD hpN (by rw [Bm1_eq] at hncut_le_Bm1; omega) hshift hk
                exact ⟨[], subsEnum_acc _ _ _ _ ts 1 [] _ hmem, fun u => by simp [hUne]⟩
            obtain ⟨g, hgmem, hgU⟩ := hcs_mem
            obtain ⟨st', hrec⟩ := runList_mem (verify fr f) num den sp ts _ pair.2 hsome (p, g, e) hgmem
            set pg := prodL g
            set canCancel : Bool := sel (Nat.beq ((p + 1) % pg) 0) (Nat.beq (den % pg) 0) false
            set num' := cond canCancel (num * ((p + 1) / pg)) (num * (p + 1))
            set den' := cond canCancel ((den / pg) * p) (den * p)
            have hK' : X.filter (· ≤ p) = insert p K := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
              constructor
              · rintro ⟨hxX, hxp⟩
                by_cases hxH : x ≤ H
                · exact Or.inr ⟨hxX, hxH⟩
                · left; have := hpmin x hxX (by omega); omega
              · rintro (rfl | ⟨hxX, hxH⟩)
                · exact ⟨hpX, le_rfl⟩
                · exact ⟨hxX, by omega⟩
            have hden'_pos : 0 < den' := by
              dsimp only [den']
              cases hcc : canCancel
              · exact Nat.mul_pos hden (by omega)
              · have hdiv_d : pg ∣ den := by
                  dsimp only [canCancel] at hcc
                  rw [sel_eq] at hcc
                  split_ifs at hcc
                  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hcc)
                have hpg_pos : 0 < pg := Nat.pos_of_dvd_of_pos hdiv_d hden
                have hdp_pos : 0 < den / pg := Nat.div_pos (Nat.le_of_dvd hden hdiv_d) hpg_pos
                exact Nat.mul_pos hdp_pos (by omega)
            have hw' : (num' : ℚ) / den' = TernarySupport.weight (X.filter (· ≤ p)) := by
              have hwi : TernarySupport.weight (insert p K) = (1 + 1 / (p : ℚ)) * TernarySupport.weight K :=
                TernarySound.weight_insert hpK
              rw [hK', hwi, ← hw]
              have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
              dsimp only [num', den']
              cases hcc : canCancel
              · simp only [cond_false]; push_cast; field_simp
              · simp only [cond_true]
                have hdiv_p : pg ∣ p + 1 := by
                  dsimp only [canCancel] at hcc
                  rw [sel_eq] at hcc
                  split_ifs at hcc with h1
                  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1)
                have hdiv_d : pg ∣ den := by
                  dsimp only [canCancel] at hcc
                  rw [sel_eq] at hcc
                  split_ifs at hcc
                  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hcc)
                have hpg_pos : 0 < pg := Nat.pos_of_dvd_of_pos hdiv_d hden
                have hqp : (((p + 1) / pg : ℕ) : ℚ) * pg = (p : ℚ) + 1 := by
                  exact_mod_cast Nat.div_mul_cancel hdiv_p
                have hqd : ((den / pg : ℕ) : ℚ) * pg = (den : ℚ) := by
                  exact_mod_cast Nat.div_mul_cancel hdiv_d
                have hdpq : ((den / pg : ℕ) : ℚ) ≠ 0 := by
                  intro h0; rw [h0, zero_mul] at hqd; exact hdq.ne' hqd.symm
                push_cast
                field_simp
                rw [← hqp, ← hqd]
                ring
            have hsteps : TernaryData.Steps 12 8 88 X := by
              have hc' : BalanceProfile.Data 12 8 (2 ^ 88) X := by rw [← B_eq]; exact hX.1
              exact BalanceProfile.steps (bits := 88) (by decide) hc'
            have hts' : (updateAsc ts g p).toFinset = TernarySupport.tops (X.filter (· ≤ p)) := by
              rw [hK']
              have hti := TernarySound.tops_insert hsteps hKX hpX hpK hlt hU hshift
              change TernarySupport.tops (insert p K) = insert p ((TernarySupport.tops K).filter (· ∉ U)) at hti
              rw [hti]
              ext t
              simp only [List.mem_toFinset, (updateAsc_spec ts g p).1, Finset.mem_insert,
                Finset.mem_filter, hgU]
              have hm : t ∈ ts ↔ t ∈ TernarySupport.tops K := by
                rw [← List.mem_toFinset, hts]
              simp only [hm]
            have hpw' : (updateAsc ts g p).Pairwise (· < ·) :=
              (updateAsc_spec ts g p).2 hpw (fun t ht => hlt t (Finset.mem_filter.mp (hts ▸ List.mem_toFinset.mpr ht)).1)
            have hsp' : sp + e = TernarySupport.spent (X.filter (· ≤ p)) := by
              rw [hK']; unfold TernarySupport.spent at hsp ⊢; rw [Finset.sum_insert hpK]; omega
            exact ih num' den' (updateAsc ts g p) p (sp + e) st' hrec
              ⟨hden'_pos, hw', hpw', hts', hsp', by omega, le_trans hpN hncut_le_Bm1⟩
          · push Not at hex
            exact hcut_false (fun p hpX hHp => hex p hpX hHp)

private theorem refuted_of_verify {fr : List State} (hfr : ∀ s ∈ fr, Refuted s)
    {num den H sp : ℕ} {ts : List ℕ} {st : Stream}
    (h : (verify fr 64 num den ts H sp st).isSome = true) :
    Refuted (num, den, ts, H, sp) :=
  fun X hX hI => verify_sound hX fr (fun s hs => hfr s hs X hX) 64 num den ts H sp st h hI

private theorem K0_inv {X : Finset ℕ} (hX : GoodX X) :
    Inv X 17099604835172352 10677301481343533 [43, 61, 73, 127, 191, 751, 3061] 3061 5 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, le_rfl, by decide⟩
  · rw [hX.2]
    unfold TernarySupport.weight K0
    norm_num
  · rw [hX.2]
    decide
  · rw [hX.2, spent_K0_eq]

private theorem H2_of_refuted
    (hroot : Refuted (17099604835172352, 10677301481343533, [43, 61, 73, 127, 191, 751, 3061], 3061, 5)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro p hp h400 hp3 hfar T hT hbal W hW hwin
  have hWeq : W = (3061, K0) := by
    simpa [K0] using hW
  subst hWeq
  have hbal' : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 12) * 3 ^ 8 * (∏ r ∈ T, r) := by
    simpa [show (9 : ℕ) ^ 4 = 3 ^ 8 by decide] using hbal
  have hBfar : B < p := by rw [B_eq]; exact hfar
  have hdata : BalanceProfile.Data 12 8 B T :=
    BalanceProfile.extract hp h400 hp3 (by omega) hBfar hT hbal'
  exact hroot T ⟨hdata, hwin⟩ (K0_inv ⟨hdata, hwin⟩)


private def wit0 : List Nat := [
  0x60e22838b4456034, 0x344000001c8800f, 0x2050b46601034000, 0x2d00246091211008, 0x29002102452d0020, 0x665bc400400c700, 0x2188172000ad034, 0x40130002e0020000,
  0x2a1ab144b52d0014, 0x401a1170f22bc000, 0x940146601204000, 0x2056d3a8cc00018d, 0x2d4099b604260022, 0x4000a50800301628, 0x40610070c00b000d, 0x4e0001580d1bd80c,
  0x110e3802f00001cc, 0x20180040d0088981, 0x2000081c10605, 0x2c912f0080001000, 0xc00b600404c4680, 0x6f40016081115700, 0x1800c083400e, 0x4ead7800097560,
  0x60003064064d0045, 0x2200b3051402c880, 0x744ad128ec010af, 0xb00001401085930, 0x50002180080, 0x13000002c5521124, 0xc912002b40ae521, 0x5b45b601a2e885,
  0x803468b0081000, 0x9003d0200537891, 0x10210660049660, 0x2000210001a00408, 0x4040d12c1270198b, 0x120042f6705002, 0xc2c0822c18009, 0x404e0100d4001020,
  0x808202c2888820, 0x20008102b00804a0, 0x4800002040ac020, 0x80042170081100, 0x986c002c4000135, 0x2250dd0000a04027, 0xd1425124000914b, 0x2e04b47911e02029,
  0x2d40000210b44002, 0x90a0001d41380, 0x9003d0005922420, 0x41400b00f1281440, 0x403100004b588f, 0x2d188102e0083040, 0x1500000c6488860, 0x85a013a95e48000,
  0x111688a000e3d400, 0x1520302f009a66a, 0x5329903000028f, 0x46418000b1418020, 0x711c2488044be060, 0xe083a8b1010030b, 0x1c01c30ba348005, 0xac2801080300,
  0xf008004b4051000, 0x8cbbb0400190300, 0x2040c87006224980, 0x51452214099333, 0x14132c04841381a8, 0x98c022d11425660, 0x20004100e004046b, 0x5203c7c96439020,
  0x40140168a95427a0, 0x2560407d040a5040, 0xe1895780412c5c0, 0x718b8009008538c, 0x209dc15000600530, 0x2b42515a9643804c, 0x5284a2b6081000, 0x1208051400190009,
  0x1580
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : Refuted (13132496513412366336, 8198659959732943873, [43, 61, 73, 191, 751, 6121, 48767], 48767, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 13132496513412366336 8198659959732943873 [43, 61, 73, 191, 751, 6121, 48767] 48767 6 (0, 0, wit0)).isSome = true)

private def wit1 : List Nat := [
  0x1a61a5a20000ab7, 0x421dc98a7240040e, 0x98000341800c003, 0x2000300805400502, 0x3080ac60081017a0, 0x2c11809095224064, 0x1340414e71d01062, 0x501a0300b9a00020,
  0x4300000020434093, 0x404d4800908013c4, 0x32135005c037040, 0xfa681780800a004, 0x35c810001226980, 0x6e18b20000ab8884, 0x4000090204135300, 0x3000b93c854b1060,
  0x4140810000515200, 0xb1201080001e280, 0x46a88a55e00607, 0x88400946a8826, 0x29128558044ab495, 0x5018509c0246a0, 0x304a4580211f00a, 0x1c276514521000,
  0x2943001a8c100000, 0xe1ab804bc01c543, 0xf5240020002008c, 0x27400240a13b402e, 0x6002ac52a120000e, 0x8002c0801fc3028, 0x290101009401d007, 0x8000005420d120,
  0x10a20322058c8940, 0x5a400204100002, 0x4c8172b16009b0, 0xf00015000400380, 0x20078c124d120, 0x182c60005a430d, 0x9c3c02080380, 0x6010000015c0068f,
  0x2080b23c0ae00612, 0x111c000054242a80, 0x2058005c0002f068, 0x271e1088542bc920, 0x3009f06000004a0, 0x2a06002055400020, 0x2001c83c95114000, 0x920880000c41000,
  0x5e013c900c4180, 0xd0000000400000c, 0x68e, 0x800c000789, 0x4018bda8084025b5, 0x205c1858f200000d, 0x4052212a0d0bc008, 0x101c1202ee500000,
  0x11000580203430f, 0xb602f0111c0000f, 0x1c0025a00743, 0x2c65026005a00792, 0x23c00000ec000000, 0x2000383800000007, 0xc4b138056d4020, 0xf44506ae28d8000,
  0x2280052ad0028027, 0x201a330120081040, 0x19811e04b00460, 0x6200010020034724, 0xc08011540c8900, 0x2240487ad280100d, 0xe1ea06a048d03a0, 0x95e013ae0403040,
  0x8db1598b40b0432, 0x2d41b1860045e500, 0x2bc5b506b0118000, 0xe46015001a02000, 0x4b5080281400160b, 0x44400c00565c5020, 0x29a8830320080989, 0x4c8000300c60108b,
  0xc56880332d00026, 0x2000802405a3d8b0, 0x52016e70c155a0, 0x800834b0447048, 0x2c00a39001cc13d0, 0x4e1e3da309401069, 0x916004c0c09800c, 0x81ab06a88230400,
  0x80a4188a80003a4, 0xf203c02b0600000, 0x33000c02dc300014, 0x9180038f403c00d, 0x20000028c123c80b, 0x3200a92c02430645, 0x2b44265f14b29, 0x8019400103c388,
  0xc103060f1a30023, 0x2622c0075c00005, 0x4e84023ad5402007, 0x57314a0298d820, 0x4400106ae1838320, 0x20142502d62b3060, 0x2f00a00005505600, 0xb12cc000118086c,
  0x2a5c8038cd88030c, 0xb648102c1845000, 0x2016a5a10922d029, 0xc52828205820021, 0x34081003903200a, 0x3e0242d00e, 0xb65814aba41e031, 0x42805b242a55c0,
  0x600400000c, 0x1250ad90b1e0002d, 0x205ca84505e2c02e, 0xf5200a954001026, 0x601681022400902f, 0x3603c7918035810, 0x321c159204080020, 0xf00423800185788,
  0x510324122e00012, 0x20008038c401c120, 0x8800311008218a8, 0x300040010000903, 0x2000004000021000, 0xc2a02007801862c, 0x80001280024282, 0x1e090000100433,
  0x2d640030f1cc2000, 0x4095220024080912, 0xd522c8a7d2a1040, 0x818b00610002100, 0x52ac84000006e7, 0x60428000f00a400b, 0xea4040284960e, 0x853506c0c12d080,
  0x1f2e10f26b406c, 0x42259e054a47e0, 0x1201a05c0380a0, 0xf811c0404004681, 0x53a20000016135, 0x315ea0ab080004a0, 0xc0b14340004788, 0x110052b6020,
  0x15e210015e2192f, 0x6042bc920002d096, 0x4756810b1d048029, 0xb020088c4e21780, 0x40000d6930f9c000, 0x312c80020008f02d, 0x1000402d5890002, 0x3200ac600000362e,
  0x40c10000eb0000, 0x3521250200e03000, 0x2000d060040d84cd, 0x5122012bd020, 0x2001806200004002, 0x208314204c98620, 0x4b01055800080780, 0x2000015805848820,
  0xc002002f1a21911, 0x1e390144000005, 0xc40ae04a0438980, 0xc010060f9d180, 0x7408012f408002b, 0xe043e04056be080, 0x204083445c040020
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : Refuted (34199209670344704, 21351114788403713, [43, 61, 73, 127, 191, 751, 6121], 6121, 5) := by
  refine refuted_of_verify (fr := [(13132496513412366336, 8198659959732943873, [43, 61, 73, 191, 751, 6121, 48767], 48767, 6)]) ?_ (by decide +kernel : (verify [(13132496513412366336, 8198659959732943873, [43, 61, 73, 191, 751, 6121, 48767], 48767, 6)] 64 34199209670344704 21351114788403713 [43, 61, 73, 127, 191, 751, 6121] 6121 5 (0, 0, wit1)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk0

private def wit2 : List Nat := [
  0x85e04600881f0ab, 0x4d0f0144dc0057f2, 0xad0006008068c, 0xdcbc0200000780, 0x2000b000e1b2998c, 0x604602008148244c, 0x4560252001b86c9, 0x2290d47494280580,
  0x2004011335241029, 0x2059d9015008106a, 0xc18241129c00005, 0x81a896a50180000, 0x358001acc180010, 0x228000000038700, 0x20c0000e00080080, 0x40006085d41132,
  0x2cdf8002c4081091, 0x1262206f000002c, 0x1590a5600485, 0x501400789400002a, 0x4c1c8000996c85c5, 0x4766947e02803104, 0x60001400010bc033, 0x20001832d4cd062f,
  0x2090350061c00686, 0xc1b800226384011, 0x1002d0360380002, 0xe22bc00f5382693, 0x100e9e056b19ac, 0x2004833298001600, 0x210089682d81478d, 0xd40304e00749210,
  0x72003178060327a0, 0x200035005560020a, 0xe307235800389, 0xf508148340241c0, 0x249810112820, 0x2157564ec0081582, 0x1c00478b0d39788, 0x2031c962d1848040,
  0x2000815005a014b1, 0x6000084a08f44029, 0x1082100002d500, 0x4d408178341241ed, 0x605b0160052c7011, 0x40802274884100, 0x5c0032f2a839a0, 0x3300b9000580c08c,
  0x401004e7130414f, 0x8000269c52060, 0x600013082c000026, 0x108000005673da80, 0x200a00004a003000, 0x24c081480069d320, 0x4001000ac2800227, 0xaaf0a00130581,
  0x489c02746d3040, 0x10523700022007c9, 0x315d0200000a1780, 0x9144402d1226096, 0x10109f2420180040, 0x6020213e40000460, 0xb8108028a8040, 0xd0034364dc00680,
  0x2013806601831620, 0x6d010100f12208c0, 0xc180610a6096, 0x60000000c0001604, 0x3281004801304a22, 0x201c0302782ce60c, 0x608a500056ad882, 0x3451306b20a03300,
  0x2c221e46000a5030, 0x52c00091b24028, 0x2113014804001500, 0xa81129351c81029, 0x6400000674001200, 0x5468002442255a0, 0x2910c87880002302, 0xcd834900408108b,
  0xb00800028000887, 0x800004a06015500, 0x3158020404080600, 0x72ee3ca8000216e0, 0x2e1a81400490678b, 0x55a4528040306ad, 0x8020020012b4030, 0x244a816aed880023,
  0xa121520054b4003, 0x280cbf031ce80060, 0x15e2c14440a006b, 0x2a09392666d8200b, 0xf208018012366a0, 0x605300334520184f, 0x2f23802604000026, 0xf62000801d3c1a5,
  0x2fcac00284419005, 0x55c8306012ad923, 0x62de216134ab86a0, 0x20c0087880002200, 0x440e27015824d580, 0x14abf20700002a7, 0x25a1004ae4101100, 0x81c0030f121a000,
  0x19789800502c, 0x5480207865a3c88d, 0x800119cd086, 0x2000011204200800, 0x33458040c104040f, 0x29200022c000149, 0x18bcc00a0302280, 0x19ad7af1901022,
  0x49408000118a1494, 0x900499b60100420, 0x601600220042788e, 0x2c80001ab1881000, 0x2400ba0009e42a, 0x6012060409680449, 0xd8029067528296d, 0x6902005a91202580,
  0x3d2028ce0e2802c, 0x201ed84c05434600, 0x2120d43a0c135b8f, 0x324080687084a4c0, 0x21130002040343a4, 0x3068320274181529, 0x203003001128064b, 0x601e013925881024,
  0x2000002262a41024, 0xc1a01611408f74d, 0x19300c10d6000, 0x2000015890881624, 0x601e454b168210e0, 0x400001a098240310, 0x294280a010281008, 0x12800096218790,
  0xa80400e81428
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : Refuted (4590140221349295147712512, 2865616302934465935657769, [61, 73, 751, 3061, 5503, 131071, 388111], 388111, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 4590140221349295147712512 2865616302934465935657769 [61, 73, 751, 3061, 5503, 131071, 388111] 388111 5 (0, 0, wit2)).isSome = true)

private def wit3 : List Nat := [
  0xe16806ad0028a4a, 0x2d413583126bd024, 0x48aa8100000097a2, 0xe003c02481802c2, 0xc12020f25c1da07, 0x4000240404000001, 0xd000300f4180030, 0xe008002a1e3d680,
  0x30010a04d4100080, 0xe084acc101a82, 0x110dc002089, 0x2d1251a800024108, 0x4ba300c00409512d, 0x404ca00400e11589, 0x916246a04095280, 0x800af00b5c807e0,
  0xe001058500011a7, 0x4d0119640c0166a0, 0x290e000005ac1807, 0x4d0119aa0472000a, 0x14060020f, 0x240bc9050000000, 0x679a005a002802a0, 0x28012504040576a0,
  0x5001400210b2289, 0x40000295c83006, 0x122c48b4491002, 0x60a6c478f1f012a2, 0xc0802f000038c, 0x60082d00b6501000, 0x2011400014ebc788, 0x20009c02754c5900,
  0x604cada065a013b5, 0x149e0000080028, 0x32c02450680957f2, 0x3040023e1000002d, 0x20411000000b58ae, 0x5ac16a0001f2ee, 0x350ecd9a0408058a, 0x160000000a9025,
  0x26968190c54d1025, 0xd2340005b0d000, 0xc03c8804530750, 0x2d043c440c03d78e, 0x2040a80896b394a0, 0x54be0201e80286, 0x204190080c09c700, 0xc141923161036a0,
  0x4081a58804e00580, 0xc20334d100940a0, 0x40400892e5e80060, 0x2840d10010000280, 0x2084480121c00102, 0x3492400800110040, 0x64101481129d026, 0x2008044a80001583,
  0xc02000220e94540, 0x83000
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : Refuted (440653461249532334180401152, 275098463649518509050573319, [61, 73, 191, 751, 3061, 5503, 131071, 195071], 195071, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 440653461249532334180401152 275098463649518509050573319 [61, 73, 191, 751, 3061, 5503, 131071, 195071] 195071 6 (0, 0, wit3)).isSome = true)

private def wit4 : List Nat := [
  0xe592570760507f2, 0x2800302800800c, 0x50804c6ded0440, 0x10903500082bd7a0, 0xd800d680001174f, 0x3200000601602008, 0x32834069c001, 0xe51a60400003580,
  0xc12800a5e30002, 0x900805a90020028, 0x990004a400971a9, 0x120e0160e0010024, 0x162500200a2003, 0x6408493061825ac, 0x30db807a08100100, 0x6004a000056c8025,
  0x10000c1801c3c708, 0x9e002001cb58e0, 0x80000420b0048, 0x3258013ae88c86e0, 0x433702e5b31940, 0x540014120b807a0, 0x67484d0450400220, 0x9f04ec024700,
  0x8492800046bd78e, 0x300e09a2b44e, 0x73260002a52d8020, 0x404d8262d1250690, 0xe0d6d2008806e, 0xe1c2090d0000140, 0x115949020002c002, 0x204000300001c480,
  0x8ebd02c929d617, 0x510102c931c004, 0x2400b165100c0000, 0x39c04000007, 0x120000009c1212b6, 0x1640800200004021, 0x2040546e91f03028, 0x2009005800017,
  0x1646805e00180000, 0x2c0023010033000, 0x100080460200000, 0x980250080000, 0xc2416b14cad4c5, 0xe4901002230040f, 0x4024007440001600, 0x2450930a03001,
  0xd386805c80000, 0x335ba560056a4480, 0x151e8002118b7032, 0x2118010041e3e4a1, 0x2025016139e81000, 0x130b8000002000c1, 0x32224150080080a0, 0x60201c8204044220,
  0x2042808401040060, 0x20a2c90c1c19006, 0x28009e0c00080047, 0x4d2c48d1300000, 0x810068344b48a0, 0x2008d21028552, 0x4043010014024001, 0x2d003002000b0740,
  0x12008108000005a2, 0x34143a7b10181020, 0x4040090a002004cd, 0x3c0e040046b4, 0x350201aa6061, 0x14468100f420000d, 0x2900000290000701, 0x86203212083a00,
  0xd043c88d1eb9020, 0x20c0280800200804, 0x674000001004c481, 0x204080180dc3e7b4, 0x40c025003002280f, 0x60104802d0854aa0, 0x2040006000016008, 0x1044bc420080000c,
  0x2052059b00280029, 0x2b1c00020003418b, 0x6008a98306350040, 0x8d217005e3066f, 0x40b21072080713, 0x2c00a400f000032e, 0x681024720001c6c0, 0x2040023029803860,
  0x3110a40000a0882d, 0xe1239002000904c, 0x14418050c1ebc007, 0xc0081003003100c, 0x6012800030ec8620, 0x421198cd8a5008, 0x20011270f20bc980, 0x245a087885c34047,
  0x9002466f622c02c, 0x4085bd0600100800, 0x2f41001821a10096, 0x20448078ec080007, 0x40a1a8e49005d4, 0x23c00c6004c0058f, 0x3440168800e015b0, 0x1c0040030028,
  0x314031063089d040, 0x8005815a81026, 0x101dc11a96501024, 0x60019c380003d060, 0x3100025204109012, 0x2e009402563c93af, 0x20108e0000008628, 0x2c9c390402215a2f,
  0x500000060d4000, 0x94aa30200025020, 0x3002a6080060, 0x864247009a21022, 0x34009460c400340e, 0x1065823800c95020, 0x40142d5ec448d, 0x2f8e016a00180520,
  0x29e22060011c091, 0x30a857a4e6005a1, 0x20000942f1a80021, 0x1000b00042b1920, 0x60660050091b5092, 0xd400018242bd0e3, 0x339e000275b81020, 0x1003a00081004
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : Refuted (4590140221349295147712512, 2865610841169754771747327, [61, 127, 751, 3061, 5503, 131071, 223087], 223087, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 4590140221349295147712512 2865610841169754771747327 [61, 127, 751, 3061, 5503, 131071, 223087] 223087 5 (0, 0, wit4)).isSome = true)

private def wit5 : List Nat := [
  0x50000320a152b17, 0x2e00020230101030, 0x193500800b6020, 0xd542c28800015a6, 0x200c002a05628280, 0x19800274831007, 0x60240160c219f020, 0x101cd006081a5040,
  0x2f27808ae1e8002d, 0x2040910168001788, 0x50c02000a0001402, 0x2c4e4d0000430787, 0x20401c680453d581, 0x15002902f0c00540, 0x204880c31524d02d, 0x40004689bd09a0,
  0x4d1c2d8804100060, 0x2b00609001653, 0x54026012cc1400, 0x4d40800209ad2000, 0x5100802812401000, 0x60218082e17109ed, 0x4684a950056817a0, 0x60208979152b8000,
  0x2040b87a01f00001, 0x16220163168419a7, 0x809f2800001026, 0x5c596b4009d004, 0x614016a04e0002d, 0x40000e001468e, 0x588b0400031680, 0x86120280c03660,
  0xe1c300002992e, 0x36710000c6a9, 0x1d0330001e82680, 0x2d418078f1eb83a0, 0xc00b012f1424607, 0x1c080089221d7a4, 0xd00af01012030e0, 0x95e3800c003260a,
  0x1062023c900a0680, 0x40d4807918045010, 0x4010156204480791, 0x4040400001885180, 0x880b66b6168002a, 0x8900f44b5000, 0x2760006252118025, 0x100280c0248e0,
  0x1580810200c34180, 0x289807f5409f036, 0x5440800254a88060, 0xa81800e041045, 0x60160c28042c0000, 0xd0c000200001620, 0x4016aa00056ba7ab, 0x2d1e026a7001140d,
  0x80b50256880028, 0x4018183860000005, 0x2c1e822b40015100, 0x67abd20082000000, 0x866100001700, 0x204f338000081000, 0x2d400c78c0230025, 0x20400058a5001045,
  0x15540400080000, 0x4198400001080000, 0xf4c000204000000, 0x999404d8080000, 0x2101329a601003, 0xf5d0032d011862d, 0xf10ad3804a8978f, 0x200118449800042c,
  0x4000000255ac8432, 0x10010000720bf02d, 0x46a91a31800007, 0x12c0a439262012e0, 0x4d08000e00080760, 0x780100200e3d007, 0x401a09420583c00c, 0x201610032c680251,
  0x608000724317e0, 0x800085808194a13, 0x125100c0000ae, 0x6408188e1901020, 0xd400300122c512d, 0x852815b70001682, 0x6e60060031da932f, 0x3200800001b0138b,
  0x2b04014a946a5baf, 0x33000078c6041029, 0x74c0004b000c590, 0xc0343a40098009, 0x1040014300d80046, 0x50003f062011c028, 0x6962250000488008, 0x6e80200a45e000e0,
  0x2000b00031735709, 0x200a8020521c094, 0x40433c2a0029102e, 0xcbc00018c1800, 0x6c00017200000421, 0x800004f0008078d, 0x30208028148bc000, 0x2956527345c0122f,
  0xa083368600016a4, 0x40200000e0010a, 0xda0bc7e02b02815, 0x4001340001a98a40, 0x69440002a0080010, 0xa512f0c51000, 0x27d20000cd0a5060, 0x51c3c48b00b5000,
  0x4bd6030015081980, 0x295c300210a01000, 0x2b904e00a582f, 0x266482140203e046, 0xad0000020410, 0x3501088004000016, 0x80008ac5a0300a, 0x2006aa5d044a0000,
  0x208010aa00002002, 0x24640000b58cb032, 0x13000005635640, 0x2027000031653, 0x31558042d41834c0, 0x6002b49478a01000, 0x8401c620ce80780, 0x920030cc10204b,
  0x204acc70e6601520, 0x3860200000c2020, 0x800004c6401060, 0x801200900149a3, 0xf042d68e1780920, 0x2a01350204f8204e, 0x6040056800021040, 0x201002633a49c00c,
  0x1c00164a0ca1027, 0x9408051463258b4, 0x400005026411f003, 0xd0e800296238311, 0x20009a04b08ac48f, 0x1000017254128005, 0xd4038500802158f, 0xbc0200000001,
  0x623a94204ea9aa0, 0xc585032080033ac, 0x919800071803007, 0x6400100a1281002, 0x1460c16006a0, 0x2054350000802700, 0x4d12bf00a4037024, 0x3224a8492028d7a7,
  0x35020482108c, 0x4000805c0803400c, 0x16a6c54a00a4a48e, 0x5804100680, 0x311c80b360000088, 0x2120d000000b0006, 0x408002118001a7, 0x6026800274201394,
  0xc80000800802d, 0xe2a0675118a91, 0xb5c3a00d26003b0, 0x440c835605e80280, 0x2640992af642900e, 0x950310070e4200e, 0x44e6000080253012, 0x1ac0000062002d,
  0xb2404229583f000, 0x2f8094000d48132f, 0x368bb5a0f1248063, 0x47528000d008514f, 0x548412800a1000, 0x19c000003402b, 0x1900293405000004, 0x2ce835492801e020,
  0x800489589110a, 0x205d340001791700, 0x740584890a3c020, 0x401a8000d043020c, 0xd1eb34864a80000, 0x100011120fb4000, 0x1002917af1321000, 0x9428e0cc8808,
  0x26a44100ac01860f, 0xd4d48000520150a, 0x2c01805ac1a82040, 0x20183050f803e750, 0x502004413a0, 0x8282800e8100900, 0x20400300c0e2334c, 0x10640168040ac7e0,
  0x1424a40265e80001, 0x1483802004014400, 0x3281802004014400, 0x404cbc500400412f, 0x291c000004c91700, 0x31c08080f64127af, 0x140130b10c481025, 0x2400a90601400646,
  0x5184680400142e, 0x2b01310a22d41000, 0x405b3932f4001020, 0x6048cd00000a0109, 0x101e080000080131, 0x2a41c320400c38c, 0x36000030c0629000, 0x68008002a1b01690,
  0x2200c020e8214b3, 0xa4c000000200000, 0xc80002000600483, 0x80248340f256ea, 0x20c4454924100480, 0x40b900408b8aa0, 0x4096001850a012a0, 0x4400007808f37100,
  0x848a5793168002c, 0x2c1e2532c980132c, 0xa45b01e20229, 0x202d9380d9826749, 0xe1e51023018000d, 0x1e002ac6501480, 0x820401f0c000, 0x481cc052ad8bc4a9,
  0x2b514c027c00000e, 0x18c0038fb000a, 0x4e008d7000000040, 0x6001a48c0101e609, 0x800810000128492, 0x452b07899280000, 0x701327400f1c02c, 0x201219280
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk5 : Refuted (286883763834330946732032, 179101480401950318855303, [61, 73, 127, 191, 751, 3061, 5503, 131071], 131071, 5) := by
  refine refuted_of_verify (fr := [(4590140221349295147712512, 2865616302934465935657769, [61, 73, 751, 3061, 5503, 131071, 388111], 388111, 5), (440653461249532334180401152, 275098463649518509050573319, [61, 73, 191, 751, 3061, 5503, 131071, 195071], 195071, 6), (4590140221349295147712512, 2865610841169754771747327, [61, 127, 751, 3061, 5503, 131071, 223087], 223087, 5)]) ?_ (by decide +kernel : (verify [(4590140221349295147712512, 2865616302934465935657769, [61, 73, 751, 3061, 5503, 131071, 388111], 388111, 5), (440653461249532334180401152, 275098463649518509050573319, [61, 73, 191, 751, 3061, 5503, 131071, 195071], 195071, 6), (4590140221349295147712512, 2865610841169754771747327, [61, 127, 751, 3061, 5503, 131071, 223087], 223087, 5)] 64 286883763834330946732032 179101480401950318855303 [61, 73, 127, 191, 751, 3061, 5503, 131071] 131071 5 (0, 0, wit5)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact chunk2
  · exact chunk3
  · exact chunk4

private def wit6 : List Nat := [
  0xc800c6101a4c38e, 0x601c5100000b0060, 0x601e008402a35005, 0x80802111a18007, 0x2b00824075d00507, 0x12101a8015975d0, 0x8018c01ac003, 0x205cbf64f70d9008,
  0x20b85a68095632, 0x200099850010a78f, 0x2600232800000665, 0x6080cc380c002001, 0x356012a1a15174c, 0x2000011800001533, 0x20028000000a8000, 0xf1f800014f94067,
  0xa01900004100000, 0x73010900700a0000, 0x204a080000fac374, 0x1851a82614, 0x20488891028b9051, 0x2ad381203c790, 0x2b6059aa00084800, 0x40010102004d19a0,
  0x200c010200a3006e, 0x2f043702f810102b, 0x2f002d0402600590, 0x31418160842304af, 0x44009100c1f82009, 0x6000002804b80680, 0x2210d500c00823ae, 0x20009d60f21033af,
  0xe1e830405684b2b, 0x1440824a10100614, 0x7380003a540015a1, 0x3200809af805572f, 0x7001d1001084652, 0x40004c0000009000, 0x4120a80012806f, 0x86a02460180368c,
  0x4000011008240600, 0x340eb36a00200240, 0x1102004020042c, 0x13830040200400, 0xd1c800084250400, 0x52a90065e00027, 0x40800224283380, 0x2580b300b4dd000d,
  0x3116016319c4eb00, 0x2c6a9162092a5112, 0x4e00040002c3af, 0x429e3d111000002a, 0x28d4a46a2260300d, 0x31102d6330002440, 0xa04c80030501007, 0x2c5e8364040105c0,
  0x4eb17e0c034024, 0xf00a902a1c0056a, 0x11307e0540040c, 0x900000071437500, 0x7018190d4d80909, 0xa1001000443168b, 0xe02015a9222412a, 0x900015a902c048c,
  0xb702f66c7014, 0x2000a28a0aa00000, 0x20401c9ad, 0x11ac006a00001380, 0x4da0012511e35026, 0xb5221000000d70d, 0x90515081331014, 0xa402e0010002600,
  0x254c8214b9254002, 0x4cc02190d5d41030, 0xd623d0204099000, 0x81256a66601060, 0x10000362d40bd728, 0x481001601800008, 0x408f4e02d66813e0, 0xb00c1048e401380,
  0x2010b5713410030b, 0xb1aae0509e068a0, 0x800258044020c0, 0x2b9ab40080181032, 0x40623800a0f3460e, 0xa80019c0c0c8009, 0x81687010340d
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : Refuted (881306922499064668360802304, 550197567202534986524878549, [43, 61, 73, 127, 191, 751, 3061, 131071, 393143], 393143, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 881306922499064668360802304 550197567202534986524878549 [43, 61, 73, 127, 191, 751, 3061, 131071, 393143] 393143 6 (0, 0, wit6)).isSome = true)

private def wit7 : List Nat := [
  0xa1440a166481098, 0x1200004184220, 0xd00121ee68bd952, 0x51800158e4100420, 0x200d4694c0005ee, 0x2980d000a54010a0, 0xc5c81000c10000a, 0x19458690081000,
  0x8244020620000a, 0x58a40200104000, 0x9003120018af700, 0x141c000a59d81220, 0x946820004c8d12b, 0x66cc9208081000, 0x26801138c8088880, 0x439cd80200000000,
  0x2da4800400520048, 0x514c95804000020, 0x449800400140, 0x3503c3510000680, 0x40a1631802c2a0, 0xb5a800005a00000, 0x1000b26025001400, 0x2f40ad02b8081080,
  0x2b6a00128000032c, 0xc0a118000a8028, 0xd740800c026060, 0x286008a8004a15b3, 0x216603120568142b, 0x18082000444006d, 0xb40bd8f00000501, 0xc257948000180,
  0x2d642d02b0084026, 0xe8b4c4806181000, 0xd00800490004200, 0x37280338080003af, 0x6602068996c3060, 0x4c8200ad6c001480, 0x28038f1e01405, 0x11c2c02c68d0000,
  0x4000000005a20790, 0x2040012602800000, 0x91031460000c010, 0x1200805821401602, 0xa80205dd4001, 0x19c00040ba000, 0x18c000000004a5, 0x807100001300,
  0x2c18f1abd031, 0x3c00019c2000, 0x30e080000130040f, 0x4050006c01c81016, 0x285f000310083380, 0x2098010200e2a2f0, 0x6e00030201045100, 0x200040000000040d,
  0x1100803040a6000, 0xc56800061880000, 0x1000030401835000, 0x3181b02c, 0x20400146520000a7, 0x8900000020002e, 0x2081457804400010, 0xeb70001f4c900,
  0x600a247b294c0800, 0x23c0040021007100, 0x2044800680181000, 0x40016004028000, 0x6000ae1c09881020, 0x2f20b10010000009, 0x40015004200309, 0x32002d80cd800113,
  0x2dd4030005a3702a, 0x280270cbc028, 0x201cc3900088e9ae, 0x2046820000044850, 0x113100b19ad, 0x6c4016c04c000, 0x9828d0200e84724, 0x444c0170080000,
  0x5c1051a04000028, 0x65010c42c1b03014, 0x4e0802750b0420, 0x2b44204c082af018, 0x251a006250a3002, 0x20b5020c2304e0, 0x60180002f1800689, 0x4290af009900300b,
  0x2801800241ba684b, 0x4f16c42a09483000, 0x12d8e01ca1068, 0x20003048d00344a0, 0x2c5e08007202c488, 0x8000018320357a1, 0x308000040011172a, 0x2b4125a254801660,
  0x556bc8808b3c385, 0x2f20012246402380, 0x88000440104118f, 0x10003201c24000, 0x200a0172b56000ed, 0x2b0001632c0316a0, 0xd1ed00200600629, 0x2d4000200063c582,
  0x2e2600140441d132, 0x200820282000868f, 0x21403a8000082112, 0xb52260601a896a5, 0x142080000c008080, 0x652038620009d78f, 0x20800006020206ce, 0x9f300006438220,
  0x2552d9b8f0118048, 0x2010b47a0, 0x2000c468e4181aad, 0x1a0098c4101a80, 0x2f01200005fc3000, 0x94045000400f, 0xc40b102b50c078f, 0xc000000e088080e,
  0xf1039871a68344f, 0x10022094023, 0xd410302601034a0, 0xeb603700ac02e, 0x60c0000210084094, 0x810004080030
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk7 : Refuted (4813110872741558508807794982912, 3004806201499457529781302429859, [43, 73, 751, 3061, 16381, 131071, 388111, 499711], 499711, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 4813110872741558508807794982912 3004806201499457529781302429859 [43, 73, 751, 3061, 16381, 131071, 388111, 499711] 499711 5 (0, 0, wit7)).isSome = true)

private def wit8 : List Nat := [
  0x95f1f03180c3a38, 0x200000095b4d006, 0x902096b30000060, 0x202276b60000040, 0x6140a40000008029, 0xb56b000059a67d3, 0x2040003809801021, 0x2e572d72001845b2,
  0xb200000b628b000, 0x68844b0000600, 0x702825a0968c003, 0x200000be200000, 0x800000b04000600, 0x568c0240091100, 0x1000200402b, 0x210582000800026b,
  0x240044e0000000d, 0x53020205800000, 0x48402c0490003640, 0x28119c0820000148, 0x4188000029080000, 0x2e01016a05881800, 0x100094d0610, 0x1403021c00122a,
  0x18cb1204280900, 0x320014005172c000, 0x500145eb000000c, 0x2100272c00040500, 0x601cdd00018382a1, 0x7141000000d38002, 0x102360000001090, 0xd800100d4000000,
  0x800006af0c00000, 0x1004033c8e4baaa0, 0x235e4900740a18c0, 0x28409c00746cc008, 0x2016004894147820, 0x21400a04d8000021, 0x10402851820, 0x2a001900f4240ba5,
  0x401a8800c22c000c, 0x40403060e000252d, 0x20200002002092a0, 0x240340000044082, 0x640007211800000, 0x110c000300080000, 0x20c01468e0008007, 0x74c0000a4015920,
  0x566010015a03013, 0x710913800020000, 0x178c400100d, 0x209a9d9c02015900, 0x28b16bb60003060, 0x80374210514000, 0xc2b40244131020, 0x11c002c0bc000,
  0x141c0000b00005a8, 0xf20046800000600, 0x1100350052724008, 0xe0274b4193021, 0x180150c0c00002, 0x10802689500040, 0x6201043200008026, 0x4000841600120280,
  0x480880000a2c4, 0x6000030011234000, 0x1c0274a0c002082, 0x755f820410c03060, 0x47810064000054f2, 0x500218ae6600301, 0x34b026ab0000000, 0xf00b06804101400,
  0x42d00f018d4ae, 0xa14003a040b18c0, 0x52409400864bc00d, 0x2c003190000012a9, 0x2868ca0620026009, 0x1390000032a80, 0x2552cc0021680780, 0xc000000117c6000,
  0x60d4010200100000, 0x204000020022692d, 0x2f04a75d548bc040, 0x90bd782000242f, 0x42251800001580, 0xc48c30570100220, 0x261ebc040, 0x6cb140401890000,
  0x4bc0060002100000, 0x9c0003659000040, 0xc833a10000009, 0x408200b0219020, 0x36628000042020af, 0x64ab36208ebc92b, 0xc0000012a0000, 0x2354b50000026400,
  0x20dbb10004602700, 0x2570000604041600, 0x2400008c7000, 0x2c6835040c11c02b, 0x31c0064a64044a8, 0x5262010200031500, 0x200194030c01174c, 0x2e40040678880020,
  0x3300ab42c408006d, 0x210b050004b0068, 0x4066c50080100500, 0x301814811283020, 0x4080005040680203, 0x8a21178000260c8, 0x8a20038c1481100, 0xe000482e0011100,
  0x800005800e30500, 0x60e50576b0000480, 0x6100812000083040, 0x2e44005af2281006, 0x48000400e10013, 0x11221800001c04e, 0x42392aec082080, 0x255e2de3c5a0,
  0x20112d880000000b, 0x20c00000ee201a60, 0x2a40804a00000029, 0x27400000963acb60, 0x5bc9520802d020, 0x11c1000090000480, 0x1a0000691297af, 0x534c015822500002,
  0x22420048000c4089, 0x4020ba0805780000, 0x20122e0250000605, 0x2bc00484dca3e000, 0x1380800004e00000, 0x4001820105c150a0, 0x10220c1000000006, 0xe000e0034402001,
  0x214009020048d0a0, 0x200000094050800, 0x2809800000060, 0xd24020121e00006, 0x8200c00c0000
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk8 : Refuted (157716017077995389216613826000060416, 98461349759514556679000262384429469, [43, 61, 73, 751, 3061, 16381, 1048573, 3104887, 4194271], 4194271, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 157716017077995389216613826000060416 98461349759514556679000262384429469 [43, 61, 73, 751, 3061, 16381, 1048573, 3104887, 4194271] 4194271 5 (0, 0, wit8)).isSome = true)

private def wit9 : List Nat := [
  0x6085be7a081a0b8b, 0x2044441204ab9a0c, 0x1200049680, 0x25000002e03bc028, 0x6600013a0801d900, 0xc40804910ec8020, 0x6081015008004000, 0x605b01a008035820,
  0x583c02c1e393eb, 0xe40158a24048400, 0xd40006902701351, 0x2d58cc0001134080, 0x801a2c08c8e0, 0x1200000a92a002e, 0x440c47cd4080000, 0x2a801c09366c9aa0,
  0xc55490605400000, 0x1000001a02040, 0x2c00400d250040c, 0x57816000000000, 0x400634409570b021, 0x40002018d10a8020, 0x2840000001a0280c, 0x14810201a0100d,
  0x2d1a1924600212d6, 0x183a0275e21987, 0xc1d013af10cc004, 0x6390d07402600200, 0x101420500d520, 0x2d01005a25ebf073, 0x20c7a2a209c81000, 0x2400335400f8080f,
  0x10508f00c410d000, 0x4050003800800080, 0x11c58060008014f, 0x2008000646d060d, 0x119000002402020, 0x206a000166200040, 0x61c9a000600200c, 0xb983d0001c38600,
  0x60a0008205b805c0, 0x20c2801404080021, 0xb66bd3a0502b227, 0x105da24200081021, 0x2400200f408000e, 0x20120048d1499080, 0x3219a5600042c481, 0x13211acc0888ce,
  0xe140070a31780, 0xa146804081188, 0x201c804e01839012, 0x29400000cc038612, 0x4ac4030629, 0x32220112fd880128, 0x4c2c1ec41098ee, 0xc0ba9800031780,
  0x6012000601c25300, 0xd4003020000d400, 0x1241804a02180005, 0x60000010653bd634, 0x200f0150000a59cd, 0x4b000290031820, 0x3168002c4080012, 0x4f0102a000d3d800,
  0x1340803800082006, 0x941d28808e812ae, 0x582340001c03001, 0x4cc848f1e42020, 0x8584d6800005440, 0x40005a140ac080, 0x128039040400300d, 0xc400000b4ec570c,
  0x9c0a86224000, 0xc14d0620453d5d5, 0x4dc000100011832c, 0x1a04008228000d, 0x3e7c46721000, 0x5356a46a00082015, 0x410c0321436034, 0x899bc08600168,
  0x67440282c6681033, 0xb4ece0204038780, 0x10cc800400021000, 0x22485200a8c02e, 0x4058b10490081680, 0xc0b45001202487, 0x60028018b1a2d811, 0xc80017881a00660,
  0x2f58024008f0b5a9, 0xe0066c98b0002, 0x20dea58300136680, 0x764002400420300a, 0x1240b27cc00097b4, 0xc4280900012b00a, 0xe81021404c000, 0xa5c8070c5c81000,
  0x6f40000066538000, 0x3340000206a81132, 0x200000dc980c, 0xa0f8152f0000680, 0x8000068a0a0000d, 0x401ab280002256a0, 0x4c4eb206d40020e0, 0x403152f0000180,
  0x2f1a0000016c2620, 0x6202910949c00009, 0x204001580408060a, 0x4255349000000c, 0x2082c0000000484, 0x44804493000, 0xf83210215783020, 0x60043c06020a0960,
  0x3d39296a45a6, 0x449c0602481784, 0x2000b000000035f2, 0x408024000401f5f2, 0xf58010c01e01600, 0xb698200318198ae, 0xcc0a40004c1d2a9, 0x291880000180c2a9,
  0x20480178000301a5, 0x3200487a88b07016, 0x20002aa6b8300320, 0x5970b0059709024, 0x22018009108025e0, 0x52a22c200a4425, 0x29508004068915a5, 0x20
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk9 : Refuted (40375300371966819639453139456015466496, 25206107450992450934097218120530538029, [43, 61, 73, 3061, 16381, 131071, 1048573, 3104887, 6152191], 6152191, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 40375300371966819639453139456015466496 25206107450992450934097218120530538029 [43, 61, 73, 3061, 16381, 131071, 1048573, 3104887, 6152191] 6152191 5 (0, 0, wit9)).isSome = true)

private def wit10 : List Nat := [
  0x104a8500ecc4440f, 0x2054a0201003a060, 0x30a50401d1c000, 0x101e2c0800481220, 0x272550bc040826a5, 0x222a5056f5133460, 0x2f008160258303ef, 0x27800102000a4607,
  0xf5e3900f1681121, 0x200f8268f0120226, 0x30500002cc000020, 0x2c0a01040168200b, 0x4e4ebd78d8029788, 0x600009acd0200792, 0x2c00804e9120012a, 0x20c0d478f9b003a0,
  0x24014abc001015, 0x88c61481a22, 0x25e000278ac0027, 0x60423042800b0700, 0x110260858a27a0, 0x6c1f230272c81608, 0xd549780c1953c8, 0x91314335a3800b,
  0x63143304031a9, 0x5756002a054a5003, 0x40189c00b80c252e, 0x4001620003800f, 0x2840946cd0095480, 0x21a308881a0000b, 0x3010812b32001100, 0x2d1c00632000238c,
  0x324a83033818100c, 0x2c00285a90025791, 0x30430079254c944c, 0xb1a8162e4526020, 0x20122d4c0460168f, 0x2000813d00080186, 0x65001900a00a9928, 0x40102c40d1a01008,
  0x40c09004340a5109, 0x2f1a014a25e21605, 0x90000590551614f, 0x2e190098606a8800, 0x2c0004305c0346a8, 0x6252b53a9c082580, 0x601e3f432c048002, 0x20149404400ac0ae,
  0x33000078f4a00189, 0xe4a80000518092e, 0x605aca6c058234e0, 0x940028800b442c, 0x609e3243356816af, 0xf1a000125a001b1, 0x2ba82c021c03c88d, 0x1593002291003a0,
  0x18459609c00140, 0x4018205258120525, 0x42000801e4a700, 0x2460000098180021, 0x24453f00e000048d, 0x1601050625e0300c, 0x22660986f5131440, 0x404128000a4029,
  0x400eb6013c8b1bc8, 0x600b31127c400020, 0x800c08d84a21a0, 0x46641c6204a31680, 0x2b50857a04094000, 0x605c443250101820, 0x1000191c79e21648, 0x718350054ebc420,
  0xdd9002a0800118a, 0xb163b020222c00c, 0x42000801e4a700, 0x135f806800027001, 0x1380015c0c00400f, 0x80b002c1e59724, 0xd00100a34abc000, 0xc0340224a3c060,
  0x1096010205281481, 0x554bd44c800400f, 0x21003c94cd0014a0, 0x2f41005c0220300f, 0x2882db0405a00201, 0x5220000112044c, 0x7409d7a12802008, 0x455d008314002501,
  0x2a4a000001fbc308, 0xb002a6c021020, 0x1c0403cc42a22a1, 0xb4280300003c060, 0x250b01282808082f, 0x1251805f480b3060, 0x561601430cd01440, 0x3878080af82d,
  0x60c040069000000e, 0x4c1084460c00024c, 0x40047000035828, 0x60424b5a0000000e, 0x4e006080031460, 0x480000300001a0b2, 0x4e0000c900000c, 0x2250b0792510162f,
  0x200281410d00000f, 0xe01025b01b26280, 0x100180093000100d, 0x280009092d403060, 0xb0b2409802c, 0x5259210260001668, 0x2f22030215f008ae, 0x6160010215e81027,
  0x6000022e010bd011, 0x40400088010c6024, 0xc5b09880011, 0x75200011419d492, 0x22803800604290, 0x125083080003d780, 0x416e3404002413c0, 0x4000006005234208,
  0x40089582fc0000c2, 0x600d488ac48230b7, 0x100205850004430, 0x2600181800020585, 0xc0048225e21600, 0x3002024009001811, 0x4008940009003400, 0xf04c888c08220b7,
  0x300004000209a009, 0x94030200002, 0x2f02460606980a02, 0x60000000d0018700, 0x30002d0a004816d4, 0x2e808208020c538b, 0x51000172d4e2c000, 0x105e480608103413,
  0xce299000c300c0, 0xb8035016c0b0400, 0x2040848406431067, 0x8300c00010610, 0xa044101840880, 0xe40040084004008, 0x1c003800eb2080, 0x21010008010c4960,
  0x4008a709050b1788, 0xb018190120a0004, 0x2f1e000271820000, 0x3d4408084822, 0x2c1e220805503468, 0xc90000074804808, 0x2e19805a01a58000, 0x4122000075204860,
  0x6001800811a0122c, 0x6851b04210180091, 0x1c505406b01000, 0x2f200040a8a20201, 0x12a0102ed1d1001, 0x278ab8000000010f, 0x4a4a000010134201, 0x2700007af8010021,
  0x240151380201, 0x1134904000b5221, 0x856a12640000, 0x2f408c00012b1808, 0x4cc2000011cc442c, 0x21808221499049a0, 0x311895988008102c, 0xd4acd000d7818e0,
  0x209884a2c424d020, 0x68c3805105480020, 0xf848002a4290000, 0x2f69ba6884ad07e0, 0x2000004b20180082, 0x15025862801760, 0x60608002c0d0106f, 0x2a4c000000209000,
  0x80041401e84b10, 0xf00001005ea5000, 0x141c6800000120, 0x288164f0180588, 0x2040000000e047a1, 0xb07011e435a9, 0x14642d380560000c, 0x2040410a0c040002,
  0x11cb07c000000ac, 0x2c40004605a00002, 0x1060010215e42029, 0x3600080007c1, 0x42514cb108000b, 0x69221c2948080000, 0x2040112001243433, 0x3180c800002255a0,
  0x2002005a85244290, 0x212a1200916a59c0, 0x1fa50601b8044b, 0x360a38000003d000, 0x201b8012f10ac108, 0x2232f4080730, 0xb42801204000b0d, 0xa4abc02000016e3,
  0x250a55e9d020, 0x81004ad
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk10 : Refuted (19714502134749423652076728250007552, 12307672683906033973939621903883557, [43, 61, 73, 751, 3061, 16381, 388111, 1048573, 4194271], 4194271, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 19714502134749423652076728250007552 12307672683906033973939621903883557 [43, 61, 73, 751, 3061, 16381, 388111, 1048573, 4194271] 4194271 5 (0, 0, wit10)).isSome = true)

private def wit11 : List Nat := [
  0x40908d4b766d2892, 0x8940000290ad720, 0xf150000400000, 0xd10ae820c0a1180, 0x500818890082889, 0x91a235b00001500, 0xf01028891a02051, 0x2912cb148000000,
  0x6101002099481021, 0x45c0810828010000, 0x800203314183009, 0x2f400000b0000480, 0x2140409804e81480, 0x104a11c04081480, 0x5cbd0204100060, 0x917900204080480,
  0x2e675d980011a78f, 0x86d23780c0028c0, 0x249801200008002f, 0x2004001300000020, 0x348c938174003480, 0x40008300000100, 0xf8081030c0b6920, 0x12b9a808038080,
  0x89ecc00100b5020, 0x52100292480000, 0x75f0140000003af, 0xe5e000405a44000, 0xd206c6200000, 0x6043030280000002, 0x2066348800041229, 0x4136002007c0,
  0x44c0810118080011, 0x20404400800230, 0x204000830011d020, 0x41009d00f00318a1, 0x2200000079e0004c, 0x541002a49088e1, 0x42390202091000, 0xe403c0002092620,
  0x401000013b0000, 0x2000a1010c801024, 0x6200266c1533dba0, 0x4e900001a0000d, 0xc40442000ed1082, 0x6002094000800041, 0xee5016200000780, 0x4046800211294000,
  0x20408414f52cf029, 0xf1e0000d018080e, 0x20233c9b2011c001, 0x4122180808c0, 0x4012b00000031620, 0x4000a9650e000004, 0x2b933c00012c65b2, 0xb488102f1080000,
  0x940319964f80789, 0x1a44000011c700, 0x4d23814000000580, 0x60000100b011c600, 0x2066cb00412ac488, 0xc12100000820025, 0xd520128058cc020, 0x3048000260001300,
  0x2f1d04812c00100c, 0x6000130318000006, 0xdc1804ef6038024, 0x34009002d00114f3, 0x10c29209890a36, 0x351c39400000000, 0x294c000600000800, 0x43932540000251c9,
  0x40438032e24005e1, 0x20442d180442d1c7, 0x2120cb0044000007, 0x3541810e02280003, 0x64347b3, 0xc50000008001691, 0x2f22c48808030080, 0x20010560e0000024,
  0x4ecd0924000020, 0x4a4e8002a4e0070a, 0x442457606011000, 0xb00004afe039060, 0x2040844d31a80000, 0x20001026003810ab, 0x217800086493, 0x2e1f2d4888a89037,
  0x403446750bc026, 0xf11d4000c034400, 0x24e48149565a1027, 0x2440a5833811c026, 0x2b0001221c11c026, 0x6ba6008246080000, 0x60404220081806e0, 0x2e0e118331e16031,
  0x200245800230491, 0x401e3c2c09987000, 0x708000040a00205, 0x122c00118258ae, 0x271e370400e00282, 0x1480229a800a9428, 0xe0481b061981000, 0x18518010ad,
  0xc1e0000adf82b06, 0x2a4ea02c0001d9e0, 0x4c100126022ab011, 0x2d018008b54ad4a8, 0xc1004b0e6c815ca, 0x4f42540004000002, 0x2008000a2c022, 0x29000308b9000000,
  0x4b010a78000018a8, 0x88628012e400, 0xb010a7a12a80020, 0x480000000009c005, 0x2062a1480000028b, 0x680001880c5bd040, 0x40000210c5000031, 0x89a0044d9481093,
  0x2008210930249000, 0x7260000408000208, 0x1892001001089, 0x580c19088035000, 0x4e258c11c81180, 0x18192e4081640, 0x20423800892a9928, 0x129817f0de507a0,
  0x2a0a9009002c40f, 0x14c0bc0250001689, 0x5054804801620781, 0x71009d68041344a2, 0x9e2000080020009, 0x1004b10001000400, 0x31c00184180028c, 0xa17031c0040e,
  0x212446000c884902, 0x60009c5804e2d68f, 0x12410064443009c0, 0x6010801200484921, 0x2124014312283008, 0xc893936f0082024, 0x52040521c027, 0xc24048f12c4802,
  0x15ed164f25b43e0, 0x3166006a01a25960, 0x2113020401781660, 0x112200029d921020, 0x14380001438781, 0x349c030095e00000, 0x20d4000040224064, 0x1280
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk11 : Refuted (473148051233986167649841478000181248, 295384089189297302608364146127870639, [43, 61, 73, 751, 16381, 131071, 388111, 1048573, 2350847], 2350847, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 473148051233986167649841478000181248 295384089189297302608364146127870639 [43, 61, 73, 751, 16381, 131071, 388111, 1048573, 2350847] 2350847 6 (0, 0, wit11)).isSome = true)

private def wit12 : List Nat := [
  0x2c63822b4294a017, 0x40402a0001cc71c0, 0x600242600902630, 0x66d9a20e4458b1, 0x5802000040002a0, 0xc5a2c0000e31060, 0x95e31780249e711, 0x40816ac9a2d020,
  0x2c083256bd0b93c0, 0x9400002d50bc000, 0x408002ac020611, 0x17a0d2ac08041034, 0x250000000420000c, 0x2f600004755119a0, 0x5100000001e00009, 0x204000680d100249,
  0x1a01608df30020, 0x2e22b87420000607, 0x2eea34780, 0x2c0000000541c780, 0x401e017115cbb000, 0x9a10043200b300f, 0x2c60022099880000, 0x360c0477200000ad,
  0x218000000abc030, 0xc1d8200c1c11020, 0x2c400004400008c9, 0x946cc8b11a01160, 0x2000845b248c4000, 0x34000000024048aa, 0x50e0000a00004a9, 0x4380000094680820,
  0x309d8302000a4040, 0x47d99c98082b418c, 0x10997e25a98900, 0x2f1a990140002580, 0x282a548ea404726, 0x5c800001f00140, 0xdc054000100160f, 0x4008327ad201d78e,
  0xa419c7005c20a20, 0xe181066f9acf00c, 0x21a447c04fbd060, 0x2c50004856580000, 0xe41007301053008, 0x300006601829067, 0x201c2800d80b1060, 0x2a917200029120,
  0x23002d04a2db10c0, 0x208281040dc01080, 0x4e40823602801060, 0x20102020080126f, 0x600058000d830290, 0x50008002a0202ae, 0x1620200030ab4801, 0x6001c0020081000,
  0x80c010270001388, 0x20143c0800c00007, 0x2140090004280120, 0x4058408950050005, 0x655c0106001182a0, 0x6020400a148b8020, 0x1019090050040, 0x962ad52a6aa9000,
  0x20000064f99c8000, 0x42480009324089, 0x250000005820, 0x32000190b5c30025, 0x2900814840250000, 0x4840a31484082026, 0xc124c60a154e020, 0x402c0000254813e0,
  0x2100498205832621, 0x20008d0290105000, 0x4a00a03825ead000, 0x1100015a56881893, 0x2b04980208000008, 0x2c00ae2a0812d120, 0x2ce00000500a4000, 0x125302560018100b,
  0x130000601018070a, 0x1540b00600202023, 0x80080020000d, 0x901340209928620, 0x20c22d4884080600, 0x20680302400c0241, 0x2cc03d00000014a9, 0x254280b600001011,
  0x23682c00012c4207, 0xa01800319f1d640, 0x400000580003554e, 0x6c0959c0c0003c0, 0xd000032fc157020, 0x50a85010a08102e, 0x4e0e0222f0e39025, 0x21401a0000004353,
  0x29c04c6854280720, 0x2058000079fb1133, 0x120000b64014af, 0x4054099320080089, 0xd00ae8a04ed0800, 0x2012b50000e00001, 0x34809d7a05483040, 0x1300180008028086,
  0x20013b0001c0102c, 0x2e48507000018051, 0x4000a1360084c3b2, 0x4013000288d81213, 0x898bc78200004c0, 0x3b7ac5400000, 0x206a808952882180, 0x21000100940004a9,
  0x200d12a800080089, 0x2d1c012c24181020, 0x200001100423b951, 0x2081282012b80420, 0x442570208030600, 0x601e4218c1801000, 0x1825cf1182020, 0x24a46204a02500,
  0x335b800345cbc000, 0x12000020000007, 0x31000012c0008600, 0x20800200a038082e, 0x5980500c03490a, 0xd1601520002d080, 0xa000000f00006ab, 0x26108106dde00000,
  0x4ba03c3a14400009, 0x1003c8ce009522c, 0x917500824303000, 0x4080ae0a0433c80b, 0x115e010401681000, 0x28594e7900a85013, 0x5d800000025460, 0x325a38282000c004,
  0x2000044a0000002b, 0x2d1c151200005009, 0xc02500000005b3, 0x84045a850180009, 0x1b402156a5400, 0x12030096434700, 0x1e8006b4ac8060, 0x1a514604000700,
  0x20183d0084280040, 0x12b04334000002, 0x74a000020025660, 0x27603c428a83c000, 0x9408014b00004a8, 0xbe6000095094000, 0x1cae02a00a42a0, 0x9293d4208181000,
  0x401981829d78160b, 0x90fa100a1aa0004, 0x8a1bca000024000, 0xf1a0100b9b1c42c, 0x601e00009929d42c, 0x112d0a00002004f, 0x600002a500152b4, 0x10410200e80007,
  0x2f012244544bc008, 0x300036ec00ad2a9, 0x6ddc140000b38000, 0x952b1594000000c, 0x9408000118c8000, 0x2011560310000000, 0xc0008609c1c76a8, 0x401d007000438002,
  0x2710b0400d8bc785, 0x2ec1006005c517e0, 0x2c00b1412001c600, 0x20024e4a08025080, 0x958bc42c1084ba0, 0x54310005701821, 0x205cb10004a01280, 0x100440000200800,
  0x600000192010200d, 0x4600494452abc000, 0x94181880000078a, 0x2740011890020503, 0x4030014204f1c028, 0x114000260803c680, 0x12580112d4e3c435, 0x870f1e18386,
  0x60c034040120c501, 0x60025d00220cb78d, 0x8047208085000, 0x2040840000018800, 0x4002da19010, 0x4000006c000a4347, 0x26252300f10d7034, 0x425010001404003,
  0x500922e00180092, 0x419c0280100000, 0x36580003c700, 0x0
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk12 : Refuted (616078191710919489127397757812736, 384614863072092332373907213569157, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 1048573], 1048573, 5) := by
  refine refuted_of_verify (fr := [(157716017077995389216613826000060416, 98461349759514556679000262384429469, [43, 61, 73, 751, 3061, 16381, 1048573, 3104887, 4194271], 4194271, 5), (40375300371966819639453139456015466496, 25206107450992450934097218120530538029, [43, 61, 73, 3061, 16381, 131071, 1048573, 3104887, 6152191], 6152191, 5), (19714502134749423652076728250007552, 12307672683906033973939621903883557, [43, 61, 73, 751, 3061, 16381, 388111, 1048573, 4194271], 4194271, 5), (473148051233986167649841478000181248, 295384089189297302608364146127870639, [43, 61, 73, 751, 16381, 131071, 388111, 1048573, 2350847], 2350847, 6)]) ?_ (by decide +kernel : (verify [(157716017077995389216613826000060416, 98461349759514556679000262384429469, [43, 61, 73, 751, 3061, 16381, 1048573, 3104887, 4194271], 4194271, 5), (40375300371966819639453139456015466496, 25206107450992450934097218120530538029, [43, 61, 73, 3061, 16381, 131071, 1048573, 3104887, 6152191], 6152191, 5), (19714502134749423652076728250007552, 12307672683906033973939621903883557, [43, 61, 73, 751, 3061, 16381, 388111, 1048573, 4194271], 4194271, 5), (473148051233986167649841478000181248, 295384089189297302608364146127870639, [43, 61, 73, 751, 16381, 131071, 388111, 1048573, 2350847], 2350847, 6)] 64 616078191710919489127397757812736 384614863072092332373907213569157 [43, 61, 73, 751, 3061, 16381, 131071, 388111, 1048573] 1048573 5 (0, 0, wit12)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11

private def wit13 : List Nat := [
  0x694000532cabc018, 0x6046800021889720, 0x330000b470004a45, 0xf122d9000080327, 0x5c3c18c00cd004, 0x20010510004a0000, 0x91fc400a5122940, 0x600018645414802b,
  0x20000300da980504, 0x2f9c010486c00210, 0x6b409c00004011a0, 0x60c0080008, 0x28c0019400095040, 0x2f84002000000000, 0xa0000003000002e, 0xa10280001020,
  0x2c54bf025400042c, 0xc0140000c1e6a0, 0x4380004801380a23, 0x488c4089001, 0xc3528cc038000, 0x285024e03460, 0x2000897498084020, 0x2841a19b1ca9e003,
  0x601b003a29f41280, 0x1a173404115320, 0x4201497d0a781025, 0x12068010d001a2a9, 0x2c01246881a00080, 0x2c00b8023a700000, 0x2fdda402b52ab00c, 0x2d000002e2600000,
  0x40a80158005017e0, 0x6000b002028032ca, 0x2000000080000780, 0x40980000b40015a2, 0x2a0034023508c020, 0xa1e30a4018b090b, 0xd8810000604012, 0x568102e1e315a0,
  0x22604a2980551, 0x2d40800025689060, 0x4f2080028c001040, 0x17160205d80009, 0x2fe6b00144c8106b, 0x2500803634000000, 0x6016c53e04282004, 0x606b4f0404d030a2,
  0x4702a2000d2cb048, 0x600014b0662012a0, 0x8066d5a00883, 0xe16010030040000, 0xa04005a080b1a00, 0x40008d7350000700, 0xc00b102095c1040, 0x34950046b5400387,
  0x2240a84044b80108, 0x460ecd3400098021, 0x4053827215e01585, 0x900ac06c22021ad, 0x2601806ac5a0f000, 0x1aa00005f003d2, 0x8850c0200001632, 0xa00319800800087,
  0x20289c007061e080, 0xcc0430000305041, 0x260cb86934001990, 0x20008248f40a8000, 0x40800102056c050d, 0x61448204c0004a27, 0x2846b980f6180000, 0x109001480012f2a0,
  0x2b6028920008000e, 0x4052a12b31e24000, 0xd64cd0140004020, 0x2d8bba5e0c02c00c, 0x2c68802205d01024, 0x2b01258000020060, 0x2e5e0000c56a4009, 0x29008074065800ab,
  0x129380001c8011a9, 0x285021c0a8009, 0x268003320321c0, 0x40008300d01824e8, 0x20132182c008072d, 0x11162406b0081032, 0x204c800601280060, 0xe403070d4a85002,
  0x322c658d81150c0, 0x2545000000180100, 0x2c00b22c28199640, 0x2f65212a0400138c, 0x14003b00080800, 0x105e0300c008064b, 0x350c20208095000, 0x4001004a00004000,
  0xb52b494c17e0, 0x857c00002042, 0x275c0100e400182a, 0x240200120488000c, 0x1200807125c81003, 0x40803502352ad410, 0x2080010056e416a0, 0x27148010d009072d,
  0x20048300046286c0, 0x2e00b11d5c1012a1, 0x580184af2c0002c, 0x16280000e01533, 0x2000094cb4084280, 0x2e00010004420a11, 0x408b800200083032, 0x54017420012d62b,
  0x91e8108700b5040, 0x10a014000044085, 0x560000e9880047, 0x3580808600180100, 0x208004008425800b, 0x40300004083437, 0x802162f0000000, 0x204ed600c1e02020,
  0x33400102bda011ad, 0x986000c04008, 0xe400100fc105020, 0x2a0101640c02a060, 0x2f40815204f00000, 0x40161802c6498480, 0x28140001628040, 0x410000102080020,
  0x968648400001047, 0x12c0080601ab54a1, 0x41828004c0b8600, 0x81b00600003700e, 0x2600010202401040, 0x2041800000000000, 0x201c000325a1e620, 0xc6002615001180,
  0x40401e30090a51c0, 0x43c00050e91c46a0, 0x409800020508008c, 0xc02800050bea60, 0x3100001821abc840, 0x440009b1641da00, 0xa183d8090001000, 0x21598d04ec000004,
  0x2806ac1c39800, 0x7a01e00000, 0x36000002040ac70d, 0x44000455e80020, 0x664b19b00100480, 0x20000002c0000000, 0x20003378014c200d, 0x20000004f8000060,
  0x400000016b4000, 0x20000100f0000000, 0xf400100000c6000, 0x8c85104101020, 0x10150b06781000, 0x21801489a49900f, 0xb80800050000280, 0x4a0128020959c0,
  0x61c0285e036a0, 0x1100106294000280, 0x2d220102700a030d, 0x2c52004120030406, 0x204034400, 0x295e820441400587, 0x366110000031845, 0x6401102020c000c,
  0x6151010601a3c820, 0x4140a2060000d003, 0x3524812cc2280003, 0x6e40d068b00805ad, 0x20c40100046b47e0, 0x3800bd8200ad, 0x60652c041470002a, 0x14c00700100a502f,
  0xf9e01400d0c4788, 0x208100008d8206e0, 0x125003220040172c, 0x45e802b200012a7, 0x130c8004d0a00068, 0x270001160200040d, 0x2085811000889010, 0x483007204001607,
  0x4448002010cc68e, 0xd08880000e2c48d, 0x40a50040100589, 0xd31b0a004e034, 0x2a000000800b1004, 0x4840809004002080, 0x4b00bc0004288068, 0x50000000181580,
  0xe0d820809280292, 0x74cd1596c00140b, 0x20008102ec1c2b20, 0x3594030084e00000, 0x280016ab4080428, 0xb60c04022006, 0x6089005681427, 0x2290558200281000,
  0x1000096208025140, 0x80081020012940c, 0x6d4e8000000b1034, 0x1007
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk13 : Refuted (19714502134749423652076728250007552, 12307668565568969802764056741893013, [43, 61, 73, 751, 3061, 16381, 524287, 776221, 4194271], 4194271, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 19714502134749423652076728250007552 12307668565568969802764056741893013 [43, 61, 73, 751, 3061, 16381, 524287, 776221, 4194271] 4194271 5 (0, 0, wit13)).isSome = true)

private def wit14 : List Nat := [
  0x7025c00024400098, 0x33008046016a990f, 0x2fa38202000ac6c0, 0x583d7cdd001872, 0x6002488c0401c00c, 0x1c1110204180080, 0x2846804e04095900, 0x100b10200035280,
  0x2064110308001240, 0x40016af0091820, 0x275e2160d008202b, 0x3162b008d51804e9, 0x31110002000002a0, 0x40802c043988010d, 0x6dc2b60608f317d0, 0x4f00010020008032,
  0x2c010b06098000c8, 0xec0243ac1e4700d, 0xb648c0055645028, 0x309882023589d000, 0x60400000b40a990f, 0x234eb07b1c03628d, 0xfc1000404d036d0, 0x4418620008834c,
  0x7000b19f50110022, 0x2f413d048010152b, 0x6e40014800000903, 0x94760015003, 0x4001154804000145, 0x3100c10705f80289, 0x800222a3c008, 0x2c00016ac0080000,
  0x60cf3d12d9800a20, 0x50c0800088caf829, 0x2055bf10880825c0, 0x24443702a91ae020, 0x2740b032e1ca0020, 0x40008105200b19e0, 0x106b37740cfa5920, 0x42200031300000,
  0x44400000050cd88e, 0x1002b18181029, 0x200b012b140ca067, 0x870b00b1000, 0xc08028d10c4040, 0x20520256001c0690, 0x24000062c020, 0x23580020012b8020,
  0x60000528040cc800, 0x4298824b153831e9, 0x10006ce1eac000, 0xd0b1808008a6a0, 0x2d12337a0038000c, 0x95644511c000060, 0x20000e6004b3c928, 0x306a810294001668,
  0x101cc962cdd005c0, 0xc4892401000, 0x2000012060a3000a, 0x89f81020620002d, 0x3100820a240b532c, 0x11cf3d128582144c, 0x425ea3012001f010, 0x43003102a9280009,
  0x6c810008a5f0044c, 0x52813af9ea3012, 0xb201800d1c34000, 0x6200960091c03007, 0x27593c44fc0a300c, 0x86481047810402e, 0xc018068d8e4b027, 0x28d8c6b200180308,
  0x2c00800311a04993, 0x400c282008eb8027, 0xfa10889e0010b, 0x4002868c8b44701, 0x401b400004458d, 0x28001420b1a53, 0x20030008020c0001, 0x1010040000025940,
  0x100480201e200a0, 0x11c032b000004001, 0x2702d8000620, 0x140100208091600, 0xc09c0a02824009, 0x13180302052b8040, 0x2f18ac0200eb1143, 0x71c2c7884088408,
  0x2e009e7099a80028, 0x800c020834b5, 0x2840813af1085628, 0x2f110004048c1788, 0x2c009270380af42c, 0x2781010275e3d880, 0x400c02c5602010, 0x2160d5e3d8d0,
  0xcc0d0636008002d, 0x40000001409, 0x2d0e0000000013c0, 0x9e00d60c1020, 0x633c4126880180, 0x2f4045100c192021, 0xe40b700f8004008, 0x440241001234180,
  0x27401d7e01ebc780, 0x45c0ac5c04031580, 0x80b412e4082608, 0x31400358764b4080, 0x48000100e103232f, 0x809d02419cf012, 0x1500304c0000700, 0x13266a05080000,
  0x8009188be868, 0x204014143c6d2, 0xb103e0004c00000, 0xb2a004005500000, 0x1409805b0012978f, 0x714204a36b80406, 0x4454366a61e90002, 0x4806f3602c040,
  0x20562d828410114a, 0x9408039263407c0, 0x295301700808006b, 0x6098840140009720, 0x542000020a0480, 0x124101546262c000, 0x60105048b80182af, 0x20c0846004e02608,
  0xd4e04011543442b, 0x290038a0b5b20005, 0xcbb24be501020, 0x2f5e015290c80024, 0x1342d000059805aa, 0x180048024485, 0x2012140290001388, 0x800b45a040012c0,
  0x4013a162f002a4a4, 0x2053cc5ed1ca37f1, 0x406a414ab008c411, 0x10045a2044004b0, 0x1200000609618002, 0x2f60414711ca2020, 0xe100000f0cb9010, 0x271501029a080000,
  0x2980814b0e401000, 0x1740000405cad700, 0x20000050e0089120, 0x258042000a1, 0x204aa2880d600020, 0x20568004a4004400, 0x40211f4329f4002a, 0xc0406005c40220,
  0x2d40327a080cd000, 0x601cc00000031400, 0x406600200c03490c, 0x1150810002801400, 0x400088a00b14d0, 0x86213c06725600, 0x3306815801b80800, 0x2940210af6800281,
  0x8c0020ac0438688, 0xf51cc00400346a0, 0x2808aa1200482, 0x27443d00058a100c, 0x295a810280090480, 0x2d11337000033809, 0x2150001a8819c022, 0x82008
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk14 : Refuted (21168285481417739935129607579115436898254848, 13215257056960280490531689561242085825778007, [43, 73, 3061, 16381, 131071, 776221, 6152191, 7995391, 16777183], 16777183, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 21168285481417739935129607579115436898254848 13215257056960280490531689561242085825778007 [43, 73, 3061, 16381, 131071, 776221, 6152191, 7995391, 16777183] 16777183 5 (0, 0, wit14)).isSome = true)

private def wit15 : List Nat := [
  0x9139112048807b3, 0x6ec1012a2408040b, 0x22c04c001452f4b4, 0x71633020401e800, 0x27c0016ca98015c1, 0x1880026808033460, 0x2028020346131874, 0xad0005ac8039000,
  0x4844c70005404867, 0x500057218042060, 0x409a816200094000, 0x20500203152a5b20, 0x65e407004431b2f, 0x1009004000000, 0xd9ed38601208000, 0x23be0000600020,
  0x1120002008000100, 0x980450a0000002a, 0x4963400408100005, 0x65b80005818d020, 0x29400158920d000b, 0x40014b10000007, 0x600c26025c0249e0, 0x2e00000021a2508b,
  0x5451e020c000426, 0x2b4a8268e1b05680, 0x31613d000001d002, 0x2c588300040a8486, 0x28001d54f40847e0, 0x20d203621688302c, 0x6020048804052700, 0x2a9a580204801000,
  0x150bc60040b5060, 0x4300000000080, 0xe28320a200000, 0x2163a04abc025869, 0x52c44091881780, 0xc0816e0950028c, 0x4c00490400040388, 0x4814a08190420,
  0x6e01812806000140, 0xd132d0000200080, 0x600c900700a5880, 0x60d20020c0180180, 0x2080b40600700032, 0x6681100000c700, 0xf1e8036000a16d1, 0x3362000080080086,
  0x204180820008d04a, 0x2240100c1418040, 0x406401041c049040, 0x30420000a4fb812d, 0x110700080220e00b, 0x428012d4e80080, 0x2d62800255359990, 0x506a40000034740,
  0x6900810605400080, 0x2e040002d1c3a200, 0x700003c0003c782, 0x960000bc20102c, 0x62d8081444000, 0xba6400000789, 0x67003d7c04815040, 0x2048016c4648300d,
  0x3282004af1680834, 0x2900d1624c0a1001, 0x7003c060022c000, 0x2ed7312004080020, 0x1070a0000012c000, 0x28610700f8221001, 0x2200a10206000000, 0x2002220204e00080,
  0xe1e84420024c000, 0x1300000286000002, 0x99720563b012, 0x9100140b120400f, 0x800810960000480, 0xc1241800e00000, 0x22810200f2c00000, 0x580038e060400b,
  0x2f16808004080780, 0x2c5e810404000189, 0xb12398091e44028, 0x470035789009c800, 0x614004000190d720, 0x454bd10f242d488, 0x21018110256a75a0, 0x47648442040b0141,
  0x2f5ea092b928104b, 0x316c50000052027, 0xd409d78210b1000, 0x204ebd788a10032d, 0x225ea600580143ac, 0x580162e26be640, 0x2056360000082011, 0x29002201340246a0,
  0x2dde5b021c0490af, 0x200020488176e, 0x3c4401b8004f, 0x4518001240000252, 0x6e810000c5080042, 0x40000000c18c592d, 0x8800302be0804ab, 0x71c0058d11c8040,
  0x2811804349200020, 0xf80287e0400200f, 0x31422c48d8024060, 0xd1a040e0c088240, 0x58524a9010018d, 0x4000b0020a52c604, 0x155a0048d164a830, 0x29969660f8802002,
  0x4aa76540e20000, 0x2980014a04cc0880, 0x9000d9004181029, 0x2a6939007120030c, 0x40000008c400d4b2, 0x2158800050044590, 0x6058053c010ad060, 0x144015cc5e80400,
  0x24403958d17c4000, 0x70181014142360f, 0x9018c429648000d, 0x4c600000000387a8, 0x2b08810ac943502c, 0xb07a8a2d1043, 0x2006317924001100, 0x204e000004002631,
  0x4117030601a82007, 0x425ec00001301055, 0x330041700229d003, 0x2e94003185, 0x601d100114e0128c, 0x87000ebd7a0, 0x4080010025c003af, 0x44cd500456012ce,
  0x31813116b008048d, 0x241100200c03c445, 0x866839304f2e12f, 0x358030e3011c42c, 0x6000010044922000, 0x210b043016a50a8, 0xc003010e000c68e, 0x91300b008080023,
  0x2752c06306a8198b, 0x102280041200042f, 0xc02be0204e0100f, 0x2060016000001600, 0x698c10080100608, 0xe08440001418100, 0x2081000149c80002, 0x100805820101912,
  0x54a00b601001900, 0x380420800e007, 0x2003000204300600, 0x215ec00238080521, 0x6020c072800a070f, 0x2c01209a8801a009, 0x6b400078000296c0, 0x2e00054134082060,
  0x6d14800400118023, 0x49c01700056c53a0, 0xb12040021a24010, 0x5c1c44c2000001, 0x56c92000080484, 0xb52270050027060, 0x2e0e2261040801ae, 0x2400001000c00402,
  0x8c0b70054025040, 0xe1d0400e2c028, 0x205e4008b52222b6, 0x80218d3a600002, 0x20d141840400e44c, 0x3d16d633804e, 0x2c49bc0000021031, 0x67994162c000100d,
  0x705e000000f02600, 0x22010018d200002d, 0xc40817abc09f140, 0x49e40100000b682f, 0xc84cd4902181220, 0x2c8031600589c006, 0x6240005830023, 0x45c81600c057020,
  0x200899b00018b040, 0x229ea102c08128c0, 0x710080607d104024, 0x204e80180c00a012, 0xb60890022424007, 0x2910b18ae8080000, 0x2c80141202328029, 0x2ec1819205abb00c,
  0x654809e0862d02d, 0x215ead2a01284040, 0x20800002e48ac004, 0x2bc0206115c00220, 0x813978116a4440, 0x2b000121242bd5a6, 0x69201b1013, 0x200000720268000a,
  0x8001c2310181b2b, 0x2901ac04b6201047, 0x5142bc0600090514, 0xf009e0059eac004, 0x200a022328004682, 0x4012003001315060, 0x4900b402e5eb0042, 0x2f58830401cbd4a9,
  0xb1ea54c900b402e, 0xb4e816805cbd040, 0x880a002e00805a9, 0x2b4e0000a0c045a9, 0x400aa04804ea55c9, 0xc9e316ab80a002e, 0x2016a50006339720, 0x116a44409001700,
  0x6
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk15 : Refuted (5046912546495852454931642432001933312, 3150763391855243823983919973881588133, [43, 61, 73, 3061, 16381, 131071, 524287, 776221, 6152191], 6152191, 5) := by
  refine refuted_of_verify (fr := [(21168285481417739935129607579115436898254848, 13215257056960280490531689561242085825778007, [43, 73, 3061, 16381, 131071, 776221, 6152191, 7995391, 16777183], 16777183, 5)]) ?_ (by decide +kernel : (verify [(21168285481417739935129607579115436898254848, 13215257056960280490531689561242085825778007, [43, 73, 3061, 16381, 131071, 776221, 6152191, 7995391, 16777183], 16777183, 5)] 64 5046912546495852454931642432001933312 3150763391855243823983919973881588133 [43, 61, 73, 3061, 16381, 131071, 524287, 776221, 6152191] 6152191 5 (0, 0, wit15)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk14

private def wit16 : List Nat := [
  0x4d00b5044eadda15, 0x4056a9a00001402b, 0xb48bc84022cb002, 0x2c80833ae7081680, 0x102f4000020, 0x20c0332a04431060, 0x4e3d02016bc040, 0x208b0c4e0a635000,
  0x1900400cac9835, 0x44024906b80100, 0x401ab00000002000, 0x2024030504024000, 0x604c000001921632, 0xe1e000004a801a5, 0x2c2001b202200003, 0x6000090094681020,
  0x60408254069b8020, 0x16c0815300000064, 0x22d10309880011, 0x26804080a00, 0x142000a10032, 0x30405a4d906, 0x4000d67a7401f060, 0x817802629000,
  0x5568b902542807b8, 0x9560040a94a9, 0x40403c6344000a45, 0xc000000d0029660, 0x171c010200280012, 0x140002d41026b2, 0x88d0080000, 0x100180406882220,
  0x2c081002818174f, 0x1308b90606f04005, 0x85438000412000, 0xa0002b808000a, 0x40c2031000b00025, 0x6012c7221800902d, 0xd8057005951933, 0x29660000d2219000,
  0x2003b06b800002d, 0x34003460000b2020, 0x29c6000010380493, 0x112800000bc000, 0x4602a9a20c0a8000, 0x340a29200180000, 0x92040d1780, 0x28001800880c99d1,
  0x2d008038a0032000, 0x2088bc0000a1400e, 0xe40033d152cf080, 0x4c0490e00044047, 0xf14c0a604134580, 0x6a018048d160000f, 0x81812a040b4020, 0x204000816001068f,
  0x85e04a400003013, 0x3040815404083000, 0x6012cc8204080024, 0x2f00b002c1600028, 0x200e140200088896, 0xa8028a4000285, 0x65829920001202f, 0x2e40c00405951000,
  0x4f10a33a8ee60000, 0x24dc930085201322, 0x6b000098c00007b3, 0x7a2a30264600005, 0x30008f00880014ad, 0x604025009000078a, 0xad5315ea3420, 0xb1c0f60040ac028,
  0xd90b146c5e48000, 0x4e0548040aa02a, 0x1a304291804ab, 0x2c5c100ab00a18ae, 0x57410400ac080392, 0xf5e1172481813a8, 0x1181e60800b8620, 0x12410202960012a0,
  0x6784000a9589d62f, 0x22980608050b4700, 0x2354a160f08d002d, 0x2651b00005390400, 0x21400902d0080000, 0x205a4c00618b5004, 0x2d4a45880453ea37, 0x95e2000040b4325,
  0x2e6a800008eac02a, 0x4f664da0000246c0, 0x2041018004102406, 0x2000016359a25600, 0x200480800010000e, 0x2000a20405930315, 0x280c56000101280, 0x104a2100002b0001,
  0x205c446ae4003004, 0x48bcc6ae9a19920, 0xb0e022d200b4001, 0x601f806a580a4004, 0x2400c70201a19648, 0x4710c78a0c4c0b00, 0x6e48002831808428, 0x6014bd4200033124,
  0x20c0003110009180, 0xca2991c0c4bd448, 0x299a212b4c0cc780, 0x8009d6625e48000, 0x60400022052bc000, 0x110148655a801600, 0x6b98ba1804100035, 0x212b3000dc000000,
  0x80803007003c608, 0x498198b4000008, 0x6f813988858a300b, 0x64000c061356ef, 0x251881005e0004a5, 0x140956920ab7000, 0x4004912b7008294e, 0x5014401082200c,
  0x25c00020469c04f, 0x400b12254880000, 0x2563812b1513022e, 0xedcd0809c1806c4, 0xc0a000001600000, 0x24400016ec014200, 0x29550000052862d3, 0xf5100435000c000,
  0x558013cf9181782, 0x314bd00f5f20aaa, 0x208024122403d020, 0x2f81206ead680480, 0x2e00bc000034100f, 0x1c00009c0620, 0x204b34020400458d, 0x2c49b820000a8007,
  0x530a000344a924e9, 0x8c18206d009302c, 0x6c56a91045c93027, 0x600158a344a004c, 0x208000682503b02c, 0x4085808075889792, 0x2040004005880648, 0x40248106300214af,
  0x9260d2c052c9184, 0x1226109508001400, 0x4c91810200d36000, 0x60033406a4036080, 0x4a942b44bc235, 0x225e01420c0b5208, 0x2c00816b05a0644b, 0x70000127de00100,
  0x56257c04800000, 0x6c0001364110002b, 0x3108b848000a97a8, 0xe0082940103c6a0, 0x40172202a5e3c8ce, 0xd32d8000a1570b, 0xf013838000d4390, 0x26c0950602800000,
  0x85689784632d48b, 0x60188c0005a31a83, 0x28d803208000104b, 0x1c8b4da5000b, 0x49a2816aa1180420, 0x428101020c100001, 0x21c058004268146b, 0x264ab42f0d80112f,
  0x2000254804ebc420, 0x401fb400717398d5, 0x6d1e830028898a0f, 0xd00940008c273b3, 0xdaa1700009892a, 0x4001095e01780930, 0xc0314011f00069, 0x28a46d4408a7cb,
  0xd20b40200044000, 0x583200580000e0, 0x2052c0015684d820, 0x8262c06740a5820, 0xb04940250014240, 0x400102000b0828, 0xe182a286a90200c, 0x55a140208000500,
  0x20011d00040395e0, 0x118081a8d0c8040e, 0x2c83805891080021, 0x32c03a5cc4039001, 0x2040922b0c0ac240, 0x28408162c0000200, 0x2b02008e05821a20, 0x21c0968270000200,
  0x205b1e220
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk16 : Refuted (242251802231800917836718836736092798976, 151236669921127223533970817198650495273, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287, 786431], 786431, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 242251802231800917836718836736092798976 151236669921127223533970817198650495273 [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287, 786431] 786431 6 (0, 0, wit16)).isSome = true)

private def wit17 : List Nat := [
  0x40048500b9225018, 0x800102a00a0040, 0x2084339b46b00020, 0x12620004040b2104, 0x33000000008b8608, 0x200c2584a5301054, 0x861c90004400528, 0x143000388c86a0,
  0x3201c8835c080014, 0x4800011800114002, 0x81119800cbc6a2, 0x9a42c5049023, 0xd1a880044ac05b1, 0x275810ac010000ad, 0x170004816ab, 0x6080cd4b31821000,
  0x2900020004f32402, 0x20650202c0004010, 0x3180012b10080080, 0x25642000474a025, 0x4084150801845520, 0x205a1370050c3809, 0x5121340200030630, 0x2d40006b20000028,
  0x31940162e5780000, 0x605ca582940005c5, 0x304ef61b5029, 0xa1010704a601009, 0x22d6a99ae00a10e0, 0xa12c800c0005820, 0x2242bda408e80024, 0x26a0bd640072c600,
  0x2d00002804741800, 0x601508025d828044, 0x4a400100002a1888, 0x40163700664b9630, 0x2fc00142c24ba00d, 0x40804ab400e92f, 0x897090602202509, 0x4fc09d3511225a20,
  0x101200207ae, 0xd1e002006801687, 0x940000496584960, 0xa162703100a1b40, 0x2d8194589003b020, 0x229cbb690c028028, 0x20800066016b8020, 0x60122e00051305b2,
  0x60c4b00000018001, 0x20123c7000012528, 0x2e5c010000c98990, 0x6a858003b0490, 0x4c00029920000640, 0x6c306e80000020, 0x4f42800084081002, 0x35680a004000230,
  0x115bc00001e08007, 0x800201855051, 0x9002d00b5900, 0x400000201948000, 0x6401d4b6c001020, 0x400040020418030f, 0x920c40000000300, 0x3100806e000a8100,
  0xc18234000a0020, 0x6c0083080464b005, 0x480001480ccc56c1, 0x969839000a25072, 0x40819114000000, 0x100000021c080029, 0x420081140b0060, 0x2a21031310000000,
  0x48800024c0700e, 0xbc4291eb1020, 0x2b122190001813c0, 0x50592580f0031420, 0xe002200680a2009, 0xf9f000061c36760, 0x48a0440e60e00040, 0x409981620c001420,
  0xf1c800231cc7400, 0xec00164c6581069, 0x2e408b04800b9a60, 0x2f4082020402e400, 0x860c0000803962d, 0x40a0000290030160, 0x169f0000200829, 0x10240180880,
  0x459e2402a18255ab, 0x219789534b047, 0xd401c740400c62f, 0x29680166a00a24c0, 0x328014b6009819e4, 0x2096ab033124a04a, 0x220012502a248aa, 0x28401d2e0103c02a,
  0x1cc450d0091580, 0x6100023c74eac00d, 0xa580c1b8050a, 0x2f80b300302c5580, 0x40e140606000000, 0x4600303ae5c80a80, 0x601e017101e2d320, 0x4056950c05401380,
  0x205a1a8005085006, 0x2e418158e00852ae, 0x100000007004, 0x10460104218ce72e, 0x69b82000949d060, 0x40268512f0945590, 0x8c0470259f884c0, 0x308015835003400c,
  0x4081414e7412c068, 0x60cb8402956a598d, 0x2d0c01020182d012, 0x3212348ad000b012, 0x5c0958000020589, 0x4e047625e455af, 0x1ca43cc1cbe00e, 0x601c8026c400010c,
  0x4b410302e10b08b2, 0xc018068d56346ac, 0x4b00364ad0d30880, 0x670000000142452c, 0x94897a42abc300, 0x270a80700401c609, 0x2e44bd2159f02000, 0x485d2822004b26ab,
  0x34eb140003894a0, 0xe802480dc182000, 0xfe680048cb06005, 0x20001e68044457ad, 0x62802400086af, 0x3140030115e2c804, 0x53072c29f3d8cb, 0x43001c02019bc26e,
  0x18c079000a2780, 0x4102b1900c100608, 0xe14f0404080007, 0x4139c012008094f, 0x8022802c0400180, 0xb0f010202294001, 0x40394b15c9d3c0, 0xe00000201948062,
  0x3380ac02b0001600, 0x31180010c1a36050, 0x48c25a0008500c, 0x601c8046940386a0, 0x4b5c8000f213a6a0, 0x4d1a400205c01680, 0x40c00400000109ab, 0x12063000100401ac,
  0x202009031800080, 0x40003300ea5420, 0x872664047004ac, 0x5b813ed408d007, 0x31945402f9e00047, 0x4000b9610c0b1024, 0x32a24a02240b5234, 0x3000207c0c009560,
  0x2044a00001b3f4b2, 0x30142f800052e, 0xd4f02451124802a, 0xc0002490009000b, 0x824701081825d0, 0x509d7cf22ac820, 0x6a012944c220002a, 0x608000222408078e,
  0x40982513400ba750, 0x12dc01240000158c, 0x2c66805a101a1020, 0x46598162444bf000, 0x7588d5a998bd480, 0x6bc000025070c, 0x2d061c78700b4009, 0x2481380005700028,
  0x601e800665e01250, 0x286339000560e02e, 0x2016a304b000e010, 0x2d4430700470232c, 0x2256a44a040ad009, 0x6042807821e220a0, 0x2000b97c04830a27, 0x7c03868002c06a0,
  0x1602d0a05a1d02d, 0x6010250409a38680, 0x20004972a40087b2, 0x21402d48e0000780, 0x31400104141008a4, 0xe012564012ca9af, 0x4540160004e00020, 0x61d8a0000c01432,
  0x201d11aa2a681000, 0x12000562f2000281, 0x2040b4320c095961, 0xf800204a0082092, 0x40401c1804b3f8c0, 0x20008700f6c002ae, 0x21403a06016c4586, 0x40012d649624d000,
  0x6000010110081823, 0x40b5009
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk17 : Refuted (308039095855459744563698878906368, 192307614935229185438990600826583, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287], 524287, 5) := by
  refine refuted_of_verify (fr := [(616078191710919489127397757812736, 384614863072092332373907213569157, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 1048573], 1048573, 5), (19714502134749423652076728250007552, 12307668565568969802764056741893013, [43, 61, 73, 751, 3061, 16381, 524287, 776221, 4194271], 4194271, 5), (5046912546495852454931642432001933312, 3150763391855243823983919973881588133, [43, 61, 73, 3061, 16381, 131071, 524287, 776221, 6152191], 6152191, 5), (242251802231800917836718836736092798976, 151236669921127223533970817198650495273, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287, 786431], 786431, 6)]) ?_ (by decide +kernel : (verify [(616078191710919489127397757812736, 384614863072092332373907213569157, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 1048573], 1048573, 5), (19714502134749423652076728250007552, 12307668565568969802764056741893013, [43, 61, 73, 751, 3061, 16381, 524287, 776221, 4194271], 4194271, 5), (5046912546495852454931642432001933312, 3150763391855243823983919973881588133, [43, 61, 73, 3061, 16381, 131071, 524287, 776221, 6152191], 6152191, 5), (242251802231800917836718836736092798976, 151236669921127223533970817198650495273, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287, 786431], 786431, 6)] 64 308039095855459744563698878906368 192307614935229185438990600826583 [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287] 524287 5 (0, 0, wit17)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact chunk12
  · exact chunk13
  · exact chunk15
  · exact chunk16

private def wit18 : List Nat := [
  0xfea8002054de0af, 0x810262221640, 0xfe13d7a06e22027, 0x71c03c88081003af, 0x2780015800a8978f, 0x2dc0a39005606000, 0x4280219cb0f82007, 0x2900051000200014,
  0x143803a24280000, 0x81e584805082002, 0x601c4a005c01e896, 0x2940304000634781, 0x34280106142bf00f, 0x1029026126012, 0x22508978f160040b, 0x28008c02000b5980,
  0x2544bc7ad00085a2, 0x6022017000831920, 0x6055802e8002d5a5, 0x225e3c5adc182591, 0x2544bc78d0005128, 0x40982e00a812002c, 0x68c01512f1e35620, 0x6010d8020448000c,
  0x5c2380001622612, 0x435821612400060c, 0x411c0264080202, 0x8582d0299ac3580, 0xb9681560801092d, 0x20418058015816e0, 0x66594614f10b0454, 0x1800018646cd9c0,
  0xc44bc4602080880, 0x2f400170ec6b0009, 0xb008e82052814b1, 0x9000000f1f3c42c, 0xb008e88f4181888, 0x866010041a4002d, 0x108a00c4cb300c, 0x4c26000044011,
  0x8584b7800024008, 0x8584800b1698009, 0x1142404204e8212c, 0x20063442c230044c, 0x2180112cd803021, 0x1c2005400520, 0x241a43a00e8032f, 0x2756c55000003007,
  0x2b622a000402400b, 0x1100000051c0000f, 0x8002f033008160c, 0x8c01972d2144716, 0x4cc02d04010b4002, 0x805ec000100b, 0x2c09298000ea4124, 0x691a8032a1f80780,
  0x4fc0307a0142400f, 0x33c0a0027584142e, 0x6816821a21608, 0x6a008a42e43a9901, 0x40186004420721, 0x2040000801c14687, 0x201c0000032c9480, 0x94850130884080,
  0x2000013024209040, 0x242800004c89082, 0x2e44a18af0098120, 0xc20a84404000002, 0x2d58c40020284006, 0xa0000d403d600, 0xc1a040800008024, 0x161e000400d06012,
  0xe80001204031020, 0x40808020022c0733, 0x2898360404e014ad, 0xc4c810200429652, 0x404024800088e, 0x621aa03894024389, 0x62b8100400, 0x6d9e9172e1ecf060,
  0x51b002c009800d, 0x5010b06800006011, 0x465c098af1a03447, 0x520002d4480a00, 0x261028701400a501, 0x4063b472d0122280, 0xb5c4440d1380689, 0x31000166f1e10a00,
  0x8c1020001280089, 0xd5e8206116a4a17, 0x2a003178d40183a0, 0x6e10813314003091, 0x4048088604114050, 0x4700016c0201528c, 0x275a8002a4aad061, 0x6015a1008019a840,
  0x25018008b1221280, 0x1144be790422d48b, 0x2e00003000cbe1a0, 0x122a4000103172d, 0x4e0000a1a38060, 0x60122206ddc227ab, 0x2584bd21257245a6, 0x858010e0500302e,
  0x425e128801037002, 0x2f48495c91600027, 0x463020004015022, 0x275800610268112f, 0x24d6800a020be2ae, 0x44cbd041c0bc7a0, 0x4513026a25e10ac0, 0x27c0b202c1a01231,
  0x2d51020021e04013, 0xe0219711143c780, 0x210218a384bc00c, 0x619e2c8871c08003, 0x10101060089c000, 0x20418060b5205016, 0x4901b160922af4ab, 0x31000b22918a8020,
  0x4058012b02020022, 0x301f035ae1b81680, 0x3116a45800c00629, 0x20400002018b190c, 0x58018aa80ac00a, 0xc191002d5849011, 0xc593d8094114583, 0x205a00009001822e,
  0x16a44200e3c7c0, 0x6000801cc1024500, 0x0
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk18 : Refuted (587537948332709778907201536, 366798366038504073988084009, [43, 61, 73, 751, 3061, 16381, 131071, 388111], 388111, 5) := by
  refine refuted_of_verify (fr := [(4813110872741558508807794982912, 3004806201499457529781302429859, [43, 73, 751, 3061, 16381, 131071, 388111, 499711], 499711, 5), (308039095855459744563698878906368, 192307614935229185438990600826583, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287], 524287, 5)]) ?_ (by decide +kernel : (verify [(4813110872741558508807794982912, 3004806201499457529781302429859, [43, 73, 751, 3061, 16381, 131071, 388111, 499711], 499711, 5), (308039095855459744563698878906368, 192307614935229185438990600826583, [43, 61, 73, 751, 3061, 16381, 131071, 388111, 524287], 524287, 5)] 64 587537948332709778907201536 366798366038504073988084009 [43, 61, 73, 751, 3061, 16381, 131071, 388111] 388111 5 (0, 0, wit18)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact chunk7
  · exact chunk17

private def wit19 : List Nat := [
  0xa510282a3c38e, 0x24b2020008200d, 0x60c0006a0011d608, 0x738100320870700b, 0x84ad8140448900f, 0x200e00630522d360, 0x64080d0620, 0xc00080105e31494,
  0x4096c00008000060, 0x14300008230660, 0x6cc0a804000020, 0x600095b204024708, 0x20402400041ab005, 0x26523802012bc7b6, 0x204e00020123a000, 0x140405020000002c,
  0x8c02000116245aa, 0x400200e5858b20, 0xc0877b640d0980, 0x6850b14c0020ab, 0x1725920411906e, 0x20673200c2580900, 0x4065816801b30020, 0x40580274a5f000,
  0xd60000000015aa0, 0x3300010000182680, 0x6040080005dc600a, 0xe801008035771, 0x22515400006005a1, 0x1297c04401380, 0xf400352f408100d, 0x609e429ae4000000,
  0x2000194804000024, 0x20d2011c02681890, 0x1100000026, 0x21000098040b07a0, 0x8060fc001000, 0x1a980224080620, 0x4c02010045cc6980, 0x23808000c0402031,
  0x204084831184c000, 0x884341a4c620, 0xd024082041017a1, 0x1400000200000388, 0x8300126b38b0, 0x344099a0f10bd632, 0xbc88c0058006, 0x1a810521eac040,
  0x5e456202d80000, 0x1001a790f5602000, 0x58000001a81020, 0x2aa6000404239284, 0x30001c0014042005, 0x2b81059004e000a0, 0x40260060f00a4042, 0x72400060f0080021,
  0x432a02882c18ac, 0x1481cd7366eb1020, 0x340398022481020, 0x10604051000, 0x64003009c014880, 0x2300011145b02a80, 0x204051040569802c, 0xe01014800020020,
  0x9c900336200000, 0x6066156800001720, 0x2001814801294026, 0x2b003138120c1006, 0x1224d1020000e031, 0x204e0000702800af, 0xe830101d41124, 0x2f4080620194b001,
  0x6081856810085788, 0xc90205881672, 0x140488a00031500, 0x404e000006822007, 0x2fc08d8a0403e084, 0x22ab0615a05008, 0x2018a80010044001, 0x5809f00ca6d4020,
  0x555280080b802c0, 0x409d0605844000, 0x555290274180005, 0x4d810b06565bd000, 0x13808132c0001620, 0x2d80800025b000a2, 0x15801040009c042, 0x60000130e9f81910,
  0x51008060500a8182, 0xe1b807212799065, 0x867440008180433, 0x404034034604a0b3, 0x1c0c00000080005, 0x4257000805200731, 0x20183c4f4d8004a0, 0x4a00cc0a02501006,
  0x600000b00014ae, 0x6020490200d82496, 0x5300000251ace0a0, 0x40011a3000148e, 0x31a0014a01132, 0x255ec25212825009, 0x27408102b0000027, 0x3800090f800090f,
  0x945cfa0b0000586, 0x40a400819397a0, 0x12004c000ccca712, 0x2500ce0000a30180, 0xc9cbf02040b3000, 0x8b806ae40a4028, 0x6257800206385580, 0x256c46980520022e,
  0x2a00000200015180, 0x4f0000060eac402a, 0x50000700ce14006, 0x520002c552c067, 0x20802a9c180829b2, 0x401d4804cc47c0, 0xe277800124000, 0xdb024eb0002000,
  0x953d164167a0001, 0x601402440130d020, 0x36404900128112b, 0x20810060e12af00b, 0x126800201c84a68, 0x10482d0001008, 0x6f680188f4000020, 0x3296848ea000200c,
  0xe2c4000f80208, 0x1000000e0c81020, 0x21317218004011, 0x80000091281621, 0x502003004a875b2, 0x4022b4700000100f, 0x40022c10014000, 0x20598000e4380960,
  0x620812aca5023b6, 0x2000806332cb86a0, 0xb008040bd00c, 0x201d0004e28140, 0x26d70330044ac001, 0x30668158001310b6, 0x20018160000b402c, 0x9c0810ab8005807,
  0x656960021821048, 0x2a00bb0e00c80000, 0x18090265695025, 0x10601c78f1619000, 0x30c3c700f1780001, 0x218029940c000090, 0xb668002120c130b, 0x2005a19f41029,
  0x2041026005b48090, 0x104080680c005032, 0xd01800264401701, 0x854140604905020, 0x4240030002505094, 0x4031a8098d0b00, 0x112a1a88a200000, 0x2f184b5a10000003,
  0x4b82567274000089, 0xfc00a780520200a, 0x600807c00018020, 0x4000bc02601a5580, 0x818114a4001081, 0xfc251b92008a7f4, 0x6000162f0009000, 0x6122c0200c00020,
  0x2063011600018480, 0x20402d6304000007, 0x29d684b30408278a, 0x6181307a066210a0, 0x20405282f000c00a, 0x1e500081e0048b, 0x2000000000010640, 0x402b3d021400000a,
  0x1019b40208001610, 0x2f00890000000700, 0x81f8148b8080a70, 0x200401701003ca00, 0x2080000400010620, 0x5a45021408000a, 0x2cc22c0040080480, 0x25023300000010ae,
  0xc1ea36734000047, 0x3540814384e00000, 0x20002800080aa049, 0x520000018bd440, 0x108000009022d000, 0x1cd0020852, 0x20002183580b0000, 0x2f000004000801ed,
  0x205684b321e0004c, 0xf810802e103042c, 0x2e10b14000280069, 0x80202102100, 0x1400000002844020, 0xe180504f4001000, 0x2b0260600003c610, 0xecb50c4082000,
  0x4000140200e01000, 0x90030134725590, 0x601a155400a81000, 0x1440000004001720, 0x2c142f5a957bd90e, 0x620000068b980b, 0x6b520000d24022c1, 0x40803404cc03050b,
  0x246c8150e161c20c, 0x23a626011c000508, 0x100254b20014047, 0x6001060e1c43809, 0x6a80025a85e00080, 0xfc0438265ead900, 0x416110300080100, 0x2d000000ae2b27c0,
  0xf16020009044603, 0x4a00005235e81460, 0xb15802c0003c289, 0x96a00000200580, 0x2a46a560e8100520, 0xc50d804100197ab, 0xcde1c826402602d, 0x2000810041c44488,
  0x1d08b62ca6af, 0xcc0026200100680, 0x4c60c906012c870e, 0x301a000001880786, 0x330095000001d787, 0x40c09c0265ac4380, 0x754b74208e82020, 0x25a010004d35071,
  0x20401b6ac000002a, 0x20
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk19 : Refuted (225614572159760555100365389824, 140850559652935750274937210349, [43, 73, 127, 191, 751, 3061, 16381, 131071, 374783], 374783, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 225614572159760555100365389824 140850559652935750274937210349 [43, 73, 127, 191, 751, 3061, 16381, 131071, 374783] 374783 6 (0, 0, wit19)).isSome = true)

private def wit20 : List Nat := [
  0x48c0205c04ae29b5, 0x28680300bc02c148, 0x240001040010108c, 0x48678fc0855a2, 0x418010a90b0000, 0x989599040a562c, 0x2ec0004885f035ae, 0x25c03f000c018600,
  0x20400098c, 0x2b018200050813a8, 0xb9ab50255d98041, 0x2083806405600000, 0x2d809e6424800000, 0x8f2006012ae090, 0x4c00005014001011, 0x88000130802444a,
  0x20c001706001138c, 0x19808a8660188f, 0x4f6080000139c007, 0x3200820050023922, 0x1e328e05782029, 0xd2001200423000f, 0xb003c0201e00002, 0x1010000700ad840,
  0x4259a36a0c02194a, 0x518004085703028, 0x208081140c018400, 0x1162b8a00c12d200, 0x2e2f004a0148168c, 0x2180803200017780, 0x2901016726c00005, 0x20001a00081b402c,
  0x2c000302b4119a0e, 0x1580094d4080, 0x5101010200c80000, 0x4e0014629010122c, 0x2d80011800c80020, 0xce006e01844420, 0x2d81a5780400200a, 0x8430044f224080e,
  0x5404000fb8280, 0x8de4012f6481060, 0x122a420d140000, 0x27c0487c40105027, 0xc00100fc0d468e, 0x2d400000b50c902c, 0x2c00000a04100090, 0x4000b8300061c608,
  0x295e8004050b500f, 0x68908104b62815a0, 0x235a0008508c, 0x2790b2009003c020, 0x2006413200025880, 0x2d0bac0000c80022, 0x20050040b0280000, 0x2a04000005234060,
  0x2841195c18001500, 0x2b00810004204628, 0x20444332052bf128, 0x2000148d4000022, 0x4bab03008509402a, 0xd5a015b040cc5a0, 0x2c10001800008710, 0x8da3c02a08013a8,
  0x18b7d4008e04d, 0xc1004b20101000, 0x81a3f0209480004, 0xcb506008083a40, 0x2000110095f80432, 0x6b4001648a401428, 0x29188200017805a0, 0x4f669ca4e40950cb,
  0x22400000680a97a2, 0x21803c9000081300, 0x800001c812af
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk20 : Refuted (30281475278975114729589854592011599872, 18904586490303125380936885824537343321, [43, 73, 127, 191, 751, 16381, 131071, 499711, 524287, 587711], 587711, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 30281475278975114729589854592011599872 18904586490303125380936885824537343321 [43, 73, 127, 191, 751, 16381, 131071, 499711, 524287, 587711] 587711 6 (0, 0, wit20)).isSome = true)

private def wit21 : List Nat := [
  0x74eb522226d18b5, 0x200018858ac000c, 0x6004cc0245eb5880, 0x22412172f4101404, 0x6d008d0000618413, 0x225a9700018013a5, 0x58b42cf4c023a4, 0x14018010040045ce,
  0x18816c00e34280, 0x205a9cb004200020, 0x45400123427804a0, 0x618801af403c533, 0x2006bd92c4000520, 0xd217a05a06005, 0x4a012ace180781, 0x2094350304101300,
  0x1001a06015030c0, 0xfd83c00018b850a, 0x2d9a0000c0ea24a5, 0x58512ae8a80002, 0x4f40084945f80023, 0xa3400e40ba040, 0x200cc5805880005, 0x54ac8805134060,
  0x294b816005381780, 0x21410100014ac008, 0x600003a81a956a5, 0x26018028c5f3d0a0, 0xc008880049c00a, 0x41004e21eca000, 0x1600200489bc0061, 0x209cbd70001807cf,
  0x484e80000630032c, 0x2948880609f10000, 0x1b1020a73c060, 0x2c025400100040, 0x4540011421a95820, 0x901003ce009d7af, 0x21843400c5411020, 0x4801d6251e95020,
  0x300165a500c87a0, 0xf8d000001e00111, 0x16143f0005a1e025, 0x30081460101860e, 0x5019b16f602d280, 0x16143f0001000189, 0x40008951200180, 0x1c096023000018f,
  0x20030000680950a0, 0x180979218947a1, 0x111620000c2c1a99, 0x4019558f20116000, 0x2e068000000b810f, 0x47500978f803cb60, 0x20000c18e1400001, 0x6018820005a828af,
  0xd68808901e3c123, 0x344b5be74001040, 0x98010f1001020, 0x200c1c04181418b5, 0x254020a09e0000a, 0x4d10006274ccd060, 0x40189998000a7880, 0x154c40d4400140,
  0x2400000004e00000, 0x1384440311400829, 0x240006000056b0, 0xfe2bf3f10002000, 0x218d08a058011a0, 0xc00002b2511000, 0x403d0002e011a3, 0x23c0286a4580012d,
  0x2cc0019005c897c2, 0x808004013a0, 0x465ab312f0101002, 0x50825a04016bac, 0x85e006a05e2c5d1, 0x8011c6689820006, 0x455d0002004402c0, 0x251e8102b0412000,
  0x265e0038714c502a, 0x1040386f301203ad, 0x2d0001020288a6a0, 0x64cb52225a00045, 0xb4301a2001120a0, 0x222cce9000011700, 0x44428002d589d6a4, 0x12c00088f6000027,
  0x4017808014030, 0x4018c002003c12f, 0x75ebc000c0ca78d, 0xb35000c08304d, 0x51a950c00084060, 0xe54824a50030980, 0x6008000001eae00b, 0x80060051690200,
  0x0
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk21 : Refuted (630864068311981556866455304000241664, 393845535590576752722436272304378153, [43, 73, 127, 3061, 16381, 131071, 499711, 524287, 573763], 573763, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 630864068311981556866455304000241664 393845535590576752722436272304378153 [43, 73, 127, 3061, 16381, 131071, 499711, 524287, 573763] 573763 5 (0, 0, wit21)).isSome = true)

private def wit22 : List Nat := [
  0x229818971ebaa73, 0xdc00a4000e38080, 0x480002080006ae, 0x900017890000113, 0xca4c10200000020, 0x122346800200010, 0xcb446f0d00040, 0x9c0bc0c16c0010d,
  0xbc08700f6380010, 0x2021010602216040, 0xe5e8a560003c000, 0x48cc0074000000, 0x2000004e004ab040, 0x21ce315326cc1020, 0x18270f5eca800, 0x100004af6281000,
  0x80280040ba040, 0x85e3c6a04601880, 0x2111018892282101, 0x520000380121178e, 0x404542b02b512f, 0x4041007a104511a1, 0x60003d08ac062900, 0x22e1200105021,
  0x202f23021403c900, 0x40009458f19ba020, 0x420000000ac040, 0x80010084280780, 0x1c8178a01ac08b, 0x1148d02080bc000, 0x78025620c080000, 0x384848181092,
  0x20402102e5688bca, 0x27134278080bc000, 0xc00330400012020, 0x7c0013004101400, 0x60510274b0082000, 0x2f008502f0001020, 0x840b95804201008, 0x2402412217a4,
  0x160860080bc000, 0xd4000508c00400b, 0x6203878958b4000, 0x440000d0002020, 0x2b0000040c0d47ad, 0x20008570008318cc, 0x20c0007000080610, 0x60403c4ad5940000,
  0xd5ac00005934026, 0xc1c0048d0000040, 0x1189800135b8102c, 0x4000037804b9700c, 0x204a004afc0318cb, 0x1e0000f0424000, 0xc0000301003c080, 0x40830200c4cc2062,
  0x1000800e04008860, 0xd40810210039042, 0x2960053c105d002d, 0x3280810250001200, 0x2c17800936d30020, 0x20d0808b40001600, 0x2300016200045411, 0x1810060015108,
  0x35c010000003109, 0x28de3c0071001720, 0x210088f1c00700, 0x6001a02841a0660, 0x40c97310000300, 0x2060b48ac4100331, 0x4001060000012b, 0x544200200f2916d,
  0x32c0249094198480, 0x20173a0004003009, 0x124080060022b1a0, 0x4c865000181781, 0x74cc00000241700, 0x400000d4430000, 0x2f5c120601a08a0b, 0xd044e9004d80522,
  0x2a40800280d91804, 0x1300b27c70085020, 0x100000909d80522, 0xf2e003090080020, 0x6000080010000042, 0x1860008401780, 0x2b42ad48c1c2c700, 0x4400520000a1728,
  0x9164002a4ece40d, 0x20c04c6ce50ad7b0, 0x3094825a080b942b, 0x12f
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk22 : Refuted (10093825092991704909863284864003866624, 6301532490537173340014516190037325947, [43, 127, 751, 3061, 16381, 131071, 499711, 524287, 892351], 892351, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 10093825092991704909863284864003866624 6301532490537173340014516190037325947 [43, 127, 751, 3061, 16381, 131071, 499711, 524287, 892351] 892351 5 (0, 0, wit22)).isSome = true)

private def wit23 : List Nat := [
  0x160c012afe2d6ab7, 0x6442398b10181681, 0x100e010200082000, 0xc0800800cb8681, 0x20d802c005b08b57, 0x21420002000b5200, 0x140800295e825c0, 0x225cbd018dda402d,
  0x80000201800040, 0x1d1c2040a4000, 0x40804d12e0004aa0, 0x40000102c0000000, 0x2f6201c209a00020, 0x800480002828, 0x960082040a6680, 0x200091700001c101,
  0x400a44e5601300, 0x41080102f00009, 0x2a5001a00000, 0x512008805ac1880, 0x6080004ad80c6020, 0x404200006818262d, 0x4d812c0000181acc, 0x400e1e0030010002,
  0x2f04a39408034387, 0x148ac041221a0, 0x2000a980200c7a00, 0x6a80020480000f, 0x3100020200043a00, 0x480800271440100, 0xa540050a044c000, 0x2019cb00c02c080,
  0x3240000204000681, 0x4098810000681008, 0x225028a00028040, 0x4c001f000c1019c0, 0x32c0d4031c001789, 0x2c4a000065095b95, 0x81001258000025, 0x89e480401a44351,
  0x20003822e12c5180, 0x81aad7800001300, 0x2000a86a8040000c, 0x2c4c960a00a00009, 0x230aa08000005, 0x4714014b34440000, 0x2c0080583810068d, 0x2b4f806a056db831,
  0x4000831c08000380, 0x2100074866080000, 0x60401884055bc000, 0x11c0010025e010e0, 0x9802600052c008e, 0x401478d1680000, 0x923b06c05801628, 0x40d9808804180040,
  0x8ab800056ad032, 0x100b70009631002, 0x2800021283080024, 0x4000012ac4a00026, 0x2001010411903106, 0x2f628100658d5633, 0x294b3c9320102005, 0x201082021002068e,
  0x660002005dd258ae, 0x1300000405c04006, 0x8062f002104d, 0x200806081aad780, 0x900a102901006b2, 0x2f62802a04044600, 0x404004c6830022, 0x2002c2401000,
  0x2090c400d01a5780, 0x28800000052b4008, 0x60000800123c00c, 0xc0046280c81022, 0x558004854234000, 0x40c1010000014000, 0x60124932d0208b8f, 0x320084aed4425020,
  0x612a3e005000058b, 0x4d4280000562d900, 0xd042d0004000095, 0x129a030010180092, 0xd02031810003021, 0x8e0102140584e0, 0x2dad40200008567, 0x2f222400002428a0,
  0x124010001a2d601, 0x15e4800016c33a5, 0x40ad8674a01433, 0x20de018135004128, 0x1660000200000000, 0x141b810340000acf, 0x9564e00b6600000, 0xc4068a8000080,
  0x1595a880007, 0x6412802d28d1029, 0x400019681045c7e0, 0x2c000036d4425020, 0x69a840000db5001, 0x20420b6b50080000, 0x9002400812005af, 0x54101060420a400,
  0x2041387d040007d2, 0x881114b10000045, 0x2f5e9d0a09e00008, 0x2000824b55e03002, 0x2180014805e00408, 0x16bd02568d600b, 0x14693ca000024480, 0xa259000024a0d,
  0x2e000152840800a0, 0x2740004b49a81700, 0x23400000593c800a, 0x2002bd8b040a1ac0, 0x66970121480400, 0x2040230015e49500, 0x2fe0000200000000, 0x5a83000132b926,
  0x36c0004804cb7020, 0x2101805004eca028, 0xf0ebf02a410e760, 0x20134a0190100000, 0x100318089b3, 0x689004a08f00000, 0x4d61c96a00000180, 0x4d61804001e1c400,
  0x4502a0024586, 0x20001402700a16ce, 0x4b449416cc000, 0xa660100c0001000, 0xf5e3d0000080b40, 0x803c0012c80040, 0x1806ae20af00d, 0xc82cc0200d82380,
  0x4a80004c0608300e, 0x330180008024d023, 0x550002162011c0, 0x206081a13a483010, 0x26800268080a000a, 0x60000130002c8000, 0x2c00018004040040, 0x605e58a102414000,
  0xa920000d1a3040f, 0x8e9c1000e01483, 0xf00800080001581, 0x5120170965b4680, 0x52806c02001720, 0x20400200a18002a1, 0x3400201001684020, 0x201db24200031796,
  0xd1a3040f00004a5, 0x231524005140058b, 0x1000042705803a0, 0x14188202b900002b, 0x4f40800001248020, 0x45128270964486a0, 0x2094340092183700, 0x4014b0041400000b,
  0x348282060000038c, 0x4002433c000076, 0x45160052cc812, 0x14010200e02000, 0xe40002c0a0c08a0, 0x35000198e8014491, 0x4e40040201200028, 0xf1d380286a81073,
  0x601ac50090080360, 0x204880003401e000, 0x56c08400f0017001, 0x9000100d0003a8f, 0x260211603001, 0x58805e06601060, 0x43000054026ca, 0x24027424e000,
  0x73664c00004ac040, 0x20c00254858a75d1, 0xeb0025a44486c, 0x311e8162b00900a0, 0xc00068700ad12f, 0x7000011214a46c0, 0x81810000030045, 0xc50ac0000e0c6a2,
  0x3700818b05e01042, 0x201c0030058c1008, 0x7001962f0001580, 0x285002007523668a, 0x2000009a40008901, 0x118096615c100080, 0x22400008e1c20612, 0xf009d42c1081000,
  0x8043840808cf, 0x6e0000200019612, 0x1200e10111fac020, 0x22140040011c6, 0x4000200489abb000, 0x22
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk23 : Refuted (124032922742682069932400044408879513075712, 77433219556574952312191737617704386526701, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711, 524287, 786431], 786431, 6) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 124032922742682069932400044408879513075712 77433219556574952312191737617704386526701 [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711, 524287, 786431] 786431 6 (0, 0, wit23)).isSome = true)

private def wit24 : List Nat := [
  0xc0390204e013aa, 0xf00b878ca2412a5, 0x6052814800000534, 0x20002800014b402e, 0x44ad7349e82180, 0x400102145ad700, 0x51810395c80000, 0x4d52492000102980,
  0x44c84ad8710, 0x94340a00020, 0x36128004a4000502, 0x25148d84a1425, 0x15000000f1601000, 0xc10520170000236, 0xc00882f0001041, 0x6222bc0225aad32f,
  0x300d0021000, 0x29609c02c0101600, 0x101600433c7e0, 0x44000a1d745a11, 0x4024c3380001a7e0, 0x329f0006c00099e0, 0x2560f1a81628, 0x2022010208000100,
  0x2700b00001881060, 0x120038902bc880, 0x215a2c0005cb4000, 0x5cb600cc000620, 0x75c186285000368, 0x817040050c0030c, 0x618a1400000108c, 0x40060640318a9,
  0x18240af1f87006, 0x43d98060040814e0, 0x60003f9004011810, 0x332d440008000025, 0x21642c5f01b41b36, 0x495cca0008000000, 0x2c6081120002018e, 0xb9e00000,
  0x2741bd020044a000, 0x400000000401c020, 0x264000028122ea34, 0x2bc03060e991c000, 0xe00000c01e00000, 0xa904c4000513, 0xc583dae58083000, 0xd40800080004004,
  0x205699000008c08b, 0xa108043240022b2, 0x36001c0400230008, 0x4064350606430334, 0x652e01020118068b, 0x2c24012601820600, 0x200abe5a00100020, 0x826004c002a9,
  0x2000a5a944082660, 0x5a297b401206a0, 0x400078024cc000, 0x31d257360000000, 0x18890200f15008, 0xb9e0000058c2020, 0x598800001000000, 0x288106018ca002,
  0x201280700409d020, 0x2f04a19574080000, 0x1400011201211a0, 0x255896627681, 0x324439a808e83520, 0x408100b0105900, 0x5a00011d201981, 0x6456841484000012,
  0x40c0ac010c0020ae, 0x2a00818736750000, 0x4051000050226180, 0x4c000b20001340, 0x2020520286b03000, 0x3303017205828000, 0x40000800000a57e9, 0xe010104cd682440,
  0x9000000000005b1, 0x53ad5d048044d3, 0x4040080211600028, 0x2c9c010286a20640, 0x110e336489745018, 0x840305c04005032, 0xd101d00000a72d2, 0x702317a01237000,
  0x310e216285600001, 0x7000042618ad001, 0x3613b80415e00408, 0x45c0000020c49af2, 0x58216009100580, 0x2012a556e64012ab, 0x2c40241804b35700, 0xd00800234015908,
  0x60000030118bc009, 0x52c0810299b812a1, 0x2c10a306656dc589, 0x14ea1608a3804c2, 0x18910070010012, 0x118c903245b07a0, 0x2581402010a4831, 0x60498046056816a0,
  0x550c00882183c02e, 0x4000080400100d, 0x1900000009, 0x20623c00040006d4, 0x48d01910438000, 0x49817a001012a7, 0xc5e00685603c02e, 0x4420102a2803022,
  0x48000208c5e81007, 0x91d226e04cac047, 0x801810601c3d72f, 0x2d003000018bc220, 0x2c10a10602201490, 0x2d5f225c6000c4a2, 0x140be44b000402b, 0x1240800270a84a20,
  0x659f822c10014636, 0x118198822bd920, 0x101711c00302d, 0x9408081082b1031, 0x20c80204a5e8008e, 0x13a2984400172e, 0x80800048be001, 0x361e010004000029,
  0x1aa0000402406d, 0xd9800000, 0xa2801380000000d, 0x204800000, 0x2f41800601a4404d, 0x4000340200003011, 0x91cc46f0000020, 0x65c450280a804ad,
  0x6040010200080009, 0x20100168440b07a5, 0x6011165a92601720, 0x4010b50075e48a12, 0x807800027897, 0x40dacf0225094000, 0x21e03000008a400, 0x2000326a04e1042c,
  0xd74028040b67b6, 0xc0bc06ba0152a1, 0x435b0878d8b07580, 0x768c172f4116780, 0x429720b808021740, 0x2500a000093a5028, 0x2082cd4e00421128, 0x4fa800022900206d,
  0x274a011a1c137009, 0x3780b47004801880, 0x4c01004821089425, 0x400878d4001231, 0x2048b538302307a5, 0x6344a00440, 0xd600000070214f, 0xa58c10004b14000,
  0x33c014060143502e, 0xd5c1860018016a5, 0x2980001050000189, 0x1260003201c05e0, 0x5aae42250a12af, 0x250ad1285095589, 0x225fba2346400007, 0x401601600438200a,
  0x5498ad0004ac860c, 0xae007023244b, 0x480e010201a00651, 0x2bc00140006b3026, 0x480060f0180608, 0x21e028ad40a1600, 0x372280021000e504, 0x404ab500001087a5,
  0x356140b404b00020, 0x2213222c04626445, 0x60008200800a3580, 0x40413050000016b2, 0x2051000281880028, 0xb68200440000000, 0x64000002d64c0000, 0x1c0038bc231410,
  0x68c0003a05641060, 0x48000000001420, 0x20000284f0109009, 0x800016af4000030, 0x12f0000880007, 0x340b00079a05051, 0x255b000000015180, 0x5abe7e58201020,
  0x450041f48400, 0x2210b1e3e280, 0x2140544800880003, 0x204ab62a04ab602b, 0xe2202c41ac7b0, 0x20583c0404f01200, 0xb9a010278090060, 0x204434026c0005e0,
  0x4c080b2c9e3d300, 0x116478882006, 0x4f42000221e00022, 0x358014a200359a1, 0xb0c1164f0012180, 0x50ae815c64880006, 0x28569702004a1465, 0x568920040845a2,
  0x2060b01a042314e8, 0x658380040022d020, 0x62b438c112e2e0, 0xe003703049802b0, 0x21168b44b8d81006, 0xc1c850204414646, 0x25422d1285700027, 0xd1a0700e923d020,
  0x2616830ce1e08000, 0x658bd1204e8050d, 0x140552af40347ab, 0x14e341240004088, 0x601c215a10000680, 0x30800400d421580, 0x101040
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk24 : Refuted (300819429546347406800487186432, 187800871476903105812267761133, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711], 499711, 5) := by
  refine refuted_of_verify (fr := [(30281475278975114729589854592011599872, 18904586490303125380936885824537343321, [43, 73, 127, 191, 751, 16381, 131071, 499711, 524287, 587711], 587711, 6), (630864068311981556866455304000241664, 393845535590576752722436272304378153, [43, 73, 127, 3061, 16381, 131071, 499711, 524287, 573763], 573763, 5), (10093825092991704909863284864003866624, 6301532490537173340014516190037325947, [43, 127, 751, 3061, 16381, 131071, 499711, 524287, 892351], 892351, 5), (124032922742682069932400044408879513075712, 77433219556574952312191737617704386526701, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711, 524287, 786431], 786431, 6)]) ?_ (by decide +kernel : (verify [(30281475278975114729589854592011599872, 18904586490303125380936885824537343321, [43, 73, 127, 191, 751, 16381, 131071, 499711, 524287, 587711], 587711, 6), (630864068311981556866455304000241664, 393845535590576752722436272304378153, [43, 73, 127, 3061, 16381, 131071, 499711, 524287, 573763], 573763, 5), (10093825092991704909863284864003866624, 6301532490537173340014516190037325947, [43, 127, 751, 3061, 16381, 131071, 499711, 524287, 892351], 892351, 5), (124032922742682069932400044408879513075712, 77433219556574952312191737617704386526701, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711, 524287, 786431], 786431, 6)] 64 300819429546347406800487186432 187800871476903105812267761133 [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711] 499711 5 (0, 0, wit24)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23

private def wit25 : List Nat := [
  0x11805892626651, 0x901200054284003, 0x565c48040009402c, 0x61ba84e52000287, 0x200419700022c020, 0x28041010ee490880, 0x2a40010295600100, 0x850212c10000,
  0x370000000400002a, 0x84b38aa0169a025, 0x232c1502c282c000, 0x2866c002002210c0, 0x123c02c401a006, 0x4d08388af00b94af, 0x200a80020002b380, 0x21009573762d1005,
  0x20018504d2e00025, 0x5e81000000002b, 0x2ea201a2b0000000, 0x6064be02cc00304b, 0x2000006aa000100c, 0x2152ad8206a0002f, 0x2442c17005680012, 0x4094839e0238002d,
  0x520000900a0000, 0x4096b9000c02c087, 0x5e0002140010e0, 0x54810200049700, 0x21f568330035020, 0x51e0000f0018000, 0x4440d00060000100, 0x200803620000a620,
  0xec0004010cb6034, 0xca000801a00001, 0xd5500730, 0x6011e0464080480, 0x40800000000006c8, 0x6621449365b6000, 0xb01443800024000, 0x4740010001880001,
  0x110a48000c32c020, 0x5601480008c001, 0x600a4702016cd680, 0x204681080621d000, 0x700819009602420, 0x4b011d02046010b1, 0x3800014000000000, 0x42419400110b92,
  0x2c1eb002e1e190a0, 0x284020c2010ad, 0xf18010205ac0049, 0x55ac400100010a0, 0x3408130cc000400, 0x296882025c00030d, 0x663c00101018cb, 0xb0e8000000b1a80,
  0x281201020142f020, 0x6016370010003010, 0x2000b102008205b1, 0x4002000885a000af, 0xb12350202c812a1, 0x560008f9084988, 0x409741aa04080340, 0x60820531eb0680,
  0x81641020000c02b, 0x200d012a1803d12f, 0x459ec288002bc5a1, 0x1100020000a50280, 0x1252bf9c8008300c, 0xd073900000ac182, 0x2123412060a4580, 0x4002264004180580,
  0x254380b8b12a5000, 0x4000960c01fcc6a0, 0xb80246070042034, 0x204a81262004e000, 0x62010002068d0940, 0x9c0070300780, 0x5340815004801000, 0x9c80a0002803cd,
  0x5c000a840025ac, 0x403176000b00e0, 0x200ace9601c0058b, 0x8001400002212d0, 0x13001c0056502420, 0x580040601602027, 0x2f933c4ab8000340, 0x60120078a011d604,
  0x40
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk25 : Refuted (4700303586661678231257612288, 2934385749021998876035381703, [73, 127, 191, 751, 3061, 16381, 131071, 335743], 335743, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 4700303586661678231257612288 2934385749021998876035381703 [73, 127, 191, 751, 3061, 16381, 131071, 335743] 335743 5 (0, 0, wit25)).isSome = true)

private def wit26 : List Nat := [
  0x11110102c6a0368e, 0x2f6d8000018b59b4, 0x2c009002b4088021, 0x6000a97000621600, 0x397e0400300d, 0x65a8220009601034, 0x401200000014d, 0xea16000e21632,
  0x5ed802c6601500, 0x58022205400013, 0x60280904e000544c, 0x401002850a30000, 0x2d1c010006703780, 0x104048002401b000, 0x2022240202000011, 0x8013192000b1900,
  0x600e94b2000003ad, 0x214091806c09582f, 0x1700284b5c0283a0, 0xb144801611811, 0x120004d6e0, 0x4040008920844008, 0x2040000010041211, 0x6801862ec89d020,
  0x35764019c042, 0x4a0002332493928d, 0xe4126160000b0b3, 0x4080b602dc0c4684, 0x6440816a726b9680, 0x2e8388204032005, 0x104c46914103021, 0x2000381a9424c060,
  0x414010c0c0248a2, 0x2e00887208e35022, 0xd80810240024095, 0x2942557004439047, 0x2e4f000204014200, 0xc02588001b3624, 0x1001c0ac009d3a9, 0x2912b88ce4f00180,
  0x46008d4a12a00000, 0x2c9891720010c003, 0x3140a500052c8000, 0x200ad5874e04a32, 0x1a8000c1818006, 0xc02494004032800, 0x8921a00003, 0x40000162f01807a0,
  0x75f808046008024, 0x1cc44110080005, 0x40824202500041, 0x542417afe0802a2, 0x71880010130818b, 0x475cd0e815ad, 0x3400170057827ae, 0x2c080603004c181,
  0x504088346400002b, 0x440005380549c031, 0x800018c5f02452, 0x2400183805a3c4c0, 0x12a001801080008, 0x3240000601c01507, 0x300280800011808e, 0x200e0000007,
  0x201e000ab2634840, 0x11572d6455000, 0x681a386200118980, 0xe180400b8090406, 0x1600006949ad, 0x15a15982220800a, 0x30162d300243a080, 0xb00004050100090,
  0x2822c5a996c55ac0, 0x2e824180057a6800, 0x116a45400020002, 0x20c895b80000002a, 0xd02392aa01192b0, 0x4b2b000002282000, 0x205e04002140010a, 0x727010100b,
  0x22801402654818a0, 0x319e50001ccab020, 0x820000004648, 0x60cd41a106800000, 0x20000112002a9090, 0x20e28000016a5840, 0x2000800401205010, 0x111795a601500,
  0x2000028a6203000, 0x1046bca000a28000, 0xa012980d, 0x4a554ca2a00a9200, 0x408002273200070b, 0x245c0148f44014af, 0x291700523d001, 0x4895020400500d,
  0x5c2f50050bc024, 0x2d88e8100000, 0x1013a20004d, 0x41009d6012a300, 0x20000300da401000, 0x13a2cb0254301b80, 0x1800e00227001, 0x1b0200dd2b4880,
  0x25613c0004040000, 0x14400602680950a0, 0xc848486a82832, 0x4a4f8300018803c0, 0x47628658d1d018e0, 0x4d403a900001c620, 0xa1c007188004c, 0x310406b48000,
  0x40223601408c0020, 0xcd8013b502ae68e, 0x11009100000141ce, 0xf4080234c011a04, 0x208111028
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk26 : Refuted (77009773963864936140924719726592, 48076943815575766625246617766203, [43, 61, 73, 127, 3061, 16381, 131071, 524287, 573763], 573763, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 77009773963864936140924719726592 48076943815575766625246617766203 [43, 61, 73, 127, 3061, 16381, 131071, 524287, 573763] 573763 5 (0, 0, wit26)).isSome = true)

private def wit27 : List Nat := [
  0x282e4cb2600bc76d, 0x2c400090582bc780, 0x2b408004058000a0, 0xf20418320081668, 0x2104810201351020, 0x40802168e5a80026, 0x44bc4a94814064, 0x1363880225e25005,
  0x20400000b043d090, 0x4042bd6000a002a0, 0x1e04853640002c, 0x2c009c02000845a0, 0x504c40050094620, 0x1340a024002c0, 0x3408006018d078f, 0x543d00000265b2,
  0x2656a48af54a1040, 0x400ad8005288791, 0x2502407821e46680, 0xa620000c4e0000a, 0x15807200d24000, 0x2200a8b060080000, 0x6020a602e51c8025, 0x1428000010000800,
  0x2c4002009c1004ac, 0x3042c0014502000, 0x18a4020000d432, 0x100984801ab0000, 0x120001683002c5ab, 0x1652d5020c004720, 0xe002a58051a4044, 0xf0c26020c4c4060,
  0x14ad6808080029, 0x332a0264040802a0, 0x31010040d82cd025, 0x205a000000a14600, 0x2f22310204083000, 0x40400004602742, 0x7411400054d8345, 0x40c01000218bd720,
  0x2d54000ab1e444f2, 0x60000cd35a669, 0x1403c4931282000, 0xd50820408031380, 0x43400080112aea04, 0x48030020034127, 0x4012004a99684b00, 0x27001d38048cd940,
  0x9040300000a074c, 0x4000ad8491d00000, 0x98f4d490d0a68, 0x2007250034241bc0, 0x20c0844c001001a0, 0x2b42d80000181008, 0x4000a90810084009, 0x7408068c4002540,
  0xa022c3851e21617, 0x601035928100308a, 0x604089788584888b, 0x6025bc5a057a2011, 0x2101362a8c0b0a00, 0x218005614382009, 0x552ec06002941000, 0x44000004e01090,
  0x400800210521020, 0x48aa248000400000, 0x41c001004001082, 0x200e00188000142f, 0x60c00160d012820e, 0x2042005920200120, 0xb04015168000045, 0x1401800940e195a9,
  0x131a35480402d631, 0x4e1e3c060009d687, 0x2d0000090400002d, 0x3200004ad9c22429, 0x81a8202120bc788, 0x2040000044000005, 0x24d4dc7f55200000, 0x22808040b4280120,
  0x401148b2081160c0, 0xf23018d05a01320, 0x80015a042c112f, 0x20693d0250083344, 0x31013a72c6811704, 0x234020184002152f, 0x2a5a00000404070d, 0x3403000200021020,
  0x2000100266281006, 0xc008c04ad8bd1a3, 0x205287028020000c, 0x28652772d1b80229, 0x563560922c1023, 0x4146800801011, 0x5a80730cd35800, 0x2e800048d003028d,
  0xc19b18800000, 0x1a037008037009, 0x1e19910200d000, 0x20009d53424c5240, 0x2c003c0270880020, 0xf5c3040f001c780, 0x1080809ab1880020, 0x5621148042c178f,
  0x6089008e2de34060, 0x8c0b57849c11376, 0x48e81720000f0ae, 0xa800c0980920, 0x4a000001cbc02a, 0x88011a2008c578d, 0xc08239e00000604, 0x2014ca8214100000,
  0x100200cd0bc8000, 0x71348b0c4000008, 0x400e260000021520, 0x16a1018044a, 0x361800200491102b, 0x24088258000026a1, 0x4894bc0286c80000, 0x400a140255880720,
  0x2422a1aea0014080, 0x2f00800000004940, 0x2082440124090027, 0x40002d0246c34040, 0x342a60795000020c, 0x2058199c001885b0, 0x206a2d5b4c00300f, 0x2f67014004c88028,
  0x20c03d02c0c0222e, 0x2412824a9802d481, 0x2092001051040680, 0x605200400402564f, 0x40c083040c1a6040, 0x51808d6808ca198b, 0x45802c5891900026, 0x4a30202c5e01720,
  0xe023410f1601300, 0x2862240432000029, 0x2000a80319428980, 0x2980805a0003c681, 0x2f62016005180131, 0x4ead02745ae971, 0x4112002a4671f029, 0x10000085900009,
  0x110b10204225980, 0x9784400040002b, 0x4010810901a80000, 0x131c80000134300d, 0x241294b6a601040, 0x29ec84099a00080, 0x11c0d02d0780060, 0x200a93800009000,
  0x2a40b47001a0c080, 0x20000458604037b3, 0x2040cc5000005122, 0x60c0300090a01484, 0x2418b50008048000, 0x50110006418b4080, 0x2c003c00c0125830, 0xd4cbe8afc0245a0,
  0x400180713c0a578b, 0x401f2568e1f38004, 0x4b1a995a91700020, 0x28d6034a1a0d40a0, 0x15024296400580, 0xb1205520900102b, 0x225f007b29b80060, 0x400c01005020500f,
  0x3c7900a04080, 0x352a98000003d010, 0x15100190120d04d2, 0x5200000001000, 0x4e0a83000000a400, 0x12408018006001c0, 0xe89906403da87, 0x2020101200b06af,
  0x1c6859a45900, 0x2001d1001780011, 0x1000829003000, 0x12018064000404, 0x340801ce0a81900, 0x2004000120247060, 0x402e0010c0000020, 0x11019032b04a15a1,
  0x20921878b42800e0, 0x2c0e4828f1605002, 0x2201003010008001, 0x4100ac2ab428048b, 0x3000b582528187ab, 0x20018008000ac02d, 0x41e2c0490a3c5a1, 0x48023d8270000090,
  0x2c80c138c0000180, 0x1200000094240006, 0x4227721108500f, 0x6000358a760024d0, 0x20400460f2020049, 0x6000257911237726, 0x201f003801108008, 0x411281022a284421,
  0x6081800020000284, 0xb00005aecbbc020, 0xd00312c01648000, 0x6a6c1802f128300f, 0x201630020
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk27 : Refuted (19252443490966234035231179931648, 12019256901978697720996300038521, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071, 524287], 524287, 5) := by
  refine refuted_of_verify (fr := [(77009773963864936140924719726592, 48076943815575766625246617766203, [43, 61, 73, 127, 3061, 16381, 131071, 524287, 573763], 573763, 5)]) ?_ (by decide +kernel : (verify [(77009773963864936140924719726592, 48076943815575766625246617766203, [43, 61, 73, 127, 3061, 16381, 131071, 524287, 573763], 573763, 5)] 64 19252443490966234035231179931648 12019256901978697720996300038521 [43, 61, 73, 127, 191, 751, 3061, 16381, 131071, 524287] 524287 5 (0, 0, wit27)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk26

private def wit28 : List Nat := [
  0xe040021600b4a55, 0x2a682200040a9292, 0x140004a1278e000, 0x5853000003e020, 0x2a108166250628cd, 0x80298800080000, 0x204703006405a000, 0x2b30c95a00180420,
  0x40000012088012a1, 0x3140010204886002, 0x200101006c081012, 0x103010f24b1380, 0xa000160faf80185, 0x2d40bd8d66880020, 0x6c01018921e00660, 0x6b80006801400009,
  0x35020000000b, 0x1c807b04000787, 0x20048002b418002f, 0x6143502d6901281, 0x2f100000080b42aa, 0x89c002800420005, 0x2b40001ab00a02a0, 0x32ad4e2d023,
  0x600116b080000000, 0x44801802d94b2500, 0xb15000334ab6480, 0x135a020041929380, 0x1348074101060, 0x36c0826b4188300a, 0x31660200014001ac, 0x409a0488000b6817,
  0xd00000005a34000, 0x60001e2800004800, 0x2040ad48d5696081, 0x41006b24a822b0, 0x20214d0600001004, 0x954970330c95830, 0x20000950c700f, 0x400a4103280b7000,
  0x491a804af1e219c1, 0x300a3070f6502000, 0xe0180002, 0x2040020080015, 0x180001204000016, 0xc1a143a080010a0, 0x80040c02aa9003, 0x8183c480010300a,
  0x2026347004a85010, 0x4d4800a000018021, 0x140095d700810a0, 0x22814880f2680040, 0x5400816825e2e0e0, 0x14500216f1602053, 0x10c01600004806ee, 0x22201c4204cb99af,
  0x222003340600000, 0x206c8004b4500000, 0x10680112f16815ae, 0x2b1a0006020c09b0, 0x19017801e0000a, 0x2b400000b1a39800, 0x2824022000046020, 0xa002c08a588002c,
  0x20000c2a8c180589, 0x12bc0040a02628, 0x1a900080020009, 0x10400000e8c32600, 0x2f1e444000009032, 0x2006b13c02380802, 0x12b42c0e89000, 0x324a2d8b61641020,
  0x161600000a06a2, 0x60401883180c828b, 0x3463030401200585, 0x14648000b180104a, 0x900ac0416d8000d, 0x2500020286423013, 0x2880bb433008c000, 0x7100c020578000c,
  0x4e1cb80256423800, 0xd524d708818088a, 0xe0133000454170d, 0xc1aa40b50281020, 0x2bc0b16911a0140b, 0x420180008600432f, 0x8100d0128007, 0x59408a040317ca,
  0xc09202f0008000, 0x297d25446a40, 0x4d60346c0993c040, 0x8210000046b8066, 0x5800300163072d, 0x209ab4410000c48c, 0x31001c608163002d, 0x600009830003d6ef,
  0x400245a104028280, 0x6807851500022, 0x4888024452c040, 0x43413200a4031, 0x600a81a00523e06d, 0x40064706d, 0x4b0030021000002c, 0x856d10600096009,
  0x50148d1448660, 0xc03c78640b0709, 0x340201221611, 0x4181c0491c8a5cd, 0x5240214b9ac9000, 0x31120002bc029020, 0x6958b8020c0ac0a3, 0x2f409c6a90028020,
  0x3100244922280600, 0x270cc0040108d3a4, 0x22858a0626600, 0x31c04900c013c029, 0x2d80180000953c4, 0xcc03002ad380580, 0x30409c02e1043009, 0x6040c46201a01320,
  0xb003e78040b0005, 0x515682530019a6b1, 0x164ddb806c9, 0x45c1280200e14693, 0x81c080430011962, 0x4900ae6009a4e029, 0xb1a80580840002a, 0x60533470e8980004,
  0x274e801001e8d000, 0x225e3d7b08e011e8, 0xa090e808c020, 0x251240028c014000, 0x33009402116365c0, 0x180060092c0402, 0x4080d18a000b4a55, 0x1162b5020002e004,
  0x8c00151150108f, 0x1100940001aa190b, 0x1cb5a0915ce011, 0x2b40a15c05080380, 0x285acc48040a4000, 0x480d820310c014c0, 0x3400306020c0180, 0x90401010004,
  0x29693c700000034d, 0x49d7834a1803032b, 0x291abd90041245a0, 0x4d5a8204e1e41009, 0xd1c0018008ba788, 0x20543d0000a1d00e, 0x41400228656a45a2, 0x2163860656250d6,
  0xc02ad48b81a1080, 0x90055600120520, 0x284e9550a4000027, 0x9d0210005400, 0x202ed27205301880, 0xc40108000352ee, 0xd000000d14b8527, 0xa1e030008880000,
  0x2040090000084140, 0x201f806306837313, 0x205da26205b28000, 0x2a52c83a000b1089, 0x2d40018041120008, 0x6f0000180080118a, 0x60a012400800040e, 0x6c08038fa02c2a0,
  0x20409da00538000e, 0x2050b858540801eb, 0x83a022d100148, 0x4010ac0201201009, 0x4e00015305e48020, 0x6530285e18095a0f, 0x82a1c5e28000000, 0x9008000b800058f,
  0x5822a47169f00e, 0x3601d038b8024020, 0x100520400001008, 0x2a64010e020bc001, 0xb99871244300, 0x2005020330f02000, 0xb122d1000058002, 0x4a009c2af0001004,
  0x2d4a012b62000682, 0x2f68000424c306a0, 0x4b843c000012f06e, 0x742803404000000, 0x40003eb33005f033, 0xdc48000dc2002ae, 0x40360005a9e000, 0x2140090400090020,
  0x32c08500200b4025, 0x5a3d0490b0324f, 0x408802704bd851, 0x2060b5046c089ac8, 0x64012202e4cc5025, 0x460806434480000, 0x518a0500000e, 0x16154b41a01400,
  0x4360000600a37005, 0x10005e44084, 0x5500016a05c03673, 0x40253628083a5060, 0x30010034c000352a, 0x360c0002014889a0, 0x32a4d444008db004, 0x2d249f045018202c,
  0x6ccaf00f4019000, 0x42219902750a2008, 0x25532f8a0c099a00, 0xc64b4d00908, 0x605c3e0125ea0006, 0x74218023116246a0, 0xf48230350088200, 0xe25d9a04180060,
  0x980320a0cb1009, 0x452d6800120000, 0x852944a080014c0, 0x698024030c030402, 0x21a821881fa7000, 0x49695c0804f1700f, 0x2a4118000149962b, 0x1102e28001804ab,
  0x2f00ba2205d00300, 0xa82c4910080609, 0x40000870000001b0, 0x6643290041c02420, 0x43210c7001c386, 0x1000c020
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk28 : Refuted (36721121770794361181700096, 22924956945296560320962183, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071], 131071, 5) := by
  refine refuted_of_verify (fr := [(881306922499064668360802304, 550197567202534986524878549, [43, 61, 73, 127, 191, 751, 3061, 131071, 393143], 393143, 6), (587537948332709778907201536, 366798366038504073988084009, [43, 61, 73, 751, 3061, 16381, 131071, 388111], 388111, 5), (225614572159760555100365389824, 140850559652935750274937210349, [43, 73, 127, 191, 751, 3061, 16381, 131071, 374783], 374783, 6), (300819429546347406800487186432, 187800871476903105812267761133, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711], 499711, 5), (4700303586661678231257612288, 2934385749021998876035381703, [73, 127, 191, 751, 3061, 16381, 131071, 335743], 335743, 5), (19252443490966234035231179931648, 12019256901978697720996300038521, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071, 524287], 524287, 5)]) ?_ (by decide +kernel : (verify [(881306922499064668360802304, 550197567202534986524878549, [43, 61, 73, 127, 191, 751, 3061, 131071, 393143], 393143, 6), (587537948332709778907201536, 366798366038504073988084009, [43, 61, 73, 751, 3061, 16381, 131071, 388111], 388111, 5), (225614572159760555100365389824, 140850559652935750274937210349, [43, 73, 127, 191, 751, 3061, 16381, 131071, 374783], 374783, 6), (300819429546347406800487186432, 187800871476903105812267761133, [43, 73, 127, 191, 751, 3061, 16381, 131071, 499711], 499711, 5), (4700303586661678231257612288, 2934385749021998876035381703, [73, 127, 191, 751, 3061, 16381, 131071, 335743], 335743, 5), (19252443490966234035231179931648, 12019256901978697720996300038521, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071, 524287], 524287, 5)] 64 36721121770794361181700096 22924956945296560320962183 [43, 61, 73, 127, 191, 751, 3061, 16381, 131071] 131071 5 (0, 0, wit28)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk6
  · exact chunk18
  · exact chunk19
  · exact chunk24
  · exact chunk25
  · exact chunk27

private def wit29 : List Nat := [
  0x94a820485a81458, 0xe02b4109e4014ab, 0x200600000141b00d, 0xc5c809808400010, 0xe400041e2e007, 0x6a00004040ab0981, 0x20008506844b0000, 0x1000090002620780,
  0x20000214f408162e, 0xc81230004114002, 0x404a0064c0000309, 0x2e50cd7cd04c3960, 0x29c812008d37028, 0xd02016ad2081680, 0x2a00835d100b4960, 0xcc0020200411700,
  0x41e8b6e05138024, 0x6b0a1060000b0709, 0x1a0a7a08098600, 0x12a7010245811989, 0x113180288c03c6c0, 0x58810804000012, 0x2040957800008000, 0x8054c060c288020,
  0x265dc904022bd780, 0x2118b40000080000, 0x6200048a0010c6c0, 0x600024880008000d, 0x11c101001008204c, 0x4a0002a58a4780, 0x3342987a8c054002, 0x291c8000400803a3,
  0x208e800085a01285, 0x85a3a0200738865, 0x27603e0000080380, 0x40c0150345e24005, 0x112b16ab409050e, 0x2b58355c0000092f, 0x201aa560b0d80009, 0x57009c00060,
  0x6a00a98805281300, 0x109e005e0c1a4000, 0x98b8000021c001, 0x4100a11130002000, 0x80000600412868b, 0x4a0102080804802c, 0x1258022e96a81009, 0xfc0000205580415,
  0x20c0a9910510002f, 0x2e16313ee0095780, 0x2001140215e18040, 0x1200850a144d84f, 0x780ab10000000, 0x225e811296248000, 0x6010b0909263c028, 0xa52a902080003a0,
  0x175789480c0383b2, 0x2000a78200ab1022, 0x401e3e0001980780, 0x2c5f469001f3c020, 0xe04bc0115a013e0, 0x404005228680300e, 0x2128c400a0184063, 0x475b226200a20608,
  0x10b84200003020, 0xb0e016810024000, 0x7008500e48bc040, 0x35a2c4a0400e891, 0x5c0390021850000, 0x2b0e8100f141d205, 0x600200002c03000c, 0xa04000001a27089,
  0x605c1c0000000130, 0xf4000090084502e, 0x204e000038a17892, 0x400462f000560f, 0xf000106598215af, 0x241c7082829022, 0x26e82e0200a25881, 0x8002c42c0e8228a,
  0x3080aca0bc00242a, 0x401888030ce02811, 0x3172045c5000, 0x1003d00000c2100, 0x3056003031827033, 0x1400007b0560000f, 0x4e01488, 0x60001800468c96b4,
  0x8b490b80d4023, 0xb010000f000000f, 0x917810201348009, 0x20c080607c128020, 0x126d8200d0180090, 0x6020000001eba80c, 0x800281800021, 0x201e000a01f00880,
  0x24830000090001, 0x301e85580000c281, 0x16a030e5c21608, 0x98102008002d406, 0x2140540601e3c82e, 0xb440200064057ab, 0x15e2d10000200af, 0x2be0251600008,
  0x51cb408022a07aa, 0x2a10c8016000000c, 0x2f25025a00080000, 0x3242000000a115a1, 0xc628002b0000570, 0x11d4980001780060, 0x840807895400000, 0x161c3820000786,
  0x2b680200124368a0, 0x2000054004000780, 0x1201e580000e400, 0x20cb021e00100000, 0x311c889304c032ef, 0x30220000900b4005, 0x2012065b08008000, 0x71c40000002c00a,
  0x27405b8104180520, 0x23001d3805c814a3, 0x622081800c082048, 0xc04010285e00010, 0x4f108500f26814b0, 0x2000160801055c2, 0x71018060180007b0, 0xb6207000204544f,
  0x80170802bc060, 0xf80504600200740, 0x2200211005384000, 0x2d8300020008, 0x28168140b618000b, 0x40803c1002608000, 0x2a99a00b30181, 0x29058008002a8001,
  0x8800300024c9480, 0x405cbc5f103826ae, 0xf0a00020c008096, 0x2c1a380001830512, 0x23a5509600c95045, 0x4541c00200001000, 0xb5930040192868a, 0x268300d4002000,
  0x17020008000, 0x238f4d2805382560, 0x173216941812a0, 0xcb528f66b0600, 0x20402a6a080b5000, 0x1488054ad7b0, 0xaa204012403c640, 0x4396800294450420,
  0xc0356260000111, 0x5c307b30200809, 0x40400006c8000020, 0xb87820522000, 0x8662e00900a068f, 0x7000000940509c0, 0x40100090208000, 0x4f10cc0200301000,
  0x1c00802f67802a2, 0x6c0000002020082d, 0x65ebc00d80b7380, 0x2e4a00060153c430, 0x64008100001006ae, 0xa2412f251e3e0, 0x589d8c00600025, 0x503c9805a380e8,
  0xf5e010020140000, 0xd68200000a00000, 0x41c2c7a09b01480, 0x20541c0084000880, 0xa010200100025, 0x560406b2744b31, 0x849c01200060, 0x46a4000200004808,
  0x9c486001b760, 0x22c001613800008d, 0x1d88000012bc400, 0x270244700000060e, 0x40380126880060, 0x810000a022c026, 0x5aa07c04038380, 0x180042b0084880,
  0x80091012438f, 0x404000000003c00e, 0x21810090400025ee, 0x70c1002805301880, 0x2218048300ac109, 0x2d4401a609e80000, 0x1209c3206414300, 0x400000826820000,
  0x6000c40002200080, 0x51108500f1280b00, 0x850d00695e30042, 0x5500ad0004a10040, 0x74303580000040d, 0x8001d60e22022a0, 0x2140cd0515e00480, 0x41800205245688,
  0x80814282c4e020, 0x880010a0830, 0x18440015f30007, 0x44e810000039100, 0x1f32000003c640, 0x8610070f0120000, 0xc01a388e4180009, 0x2010b902054d0000,
  0x2000b27a72802011, 0x235a25000403c02b, 0x24246812729480, 0x4300090603001, 0xc3160090ac700, 0x6d56950100000, 0x2014526cec0813eb, 0x20008002000006af,
  0xc00340005c3d180, 0x4099830000200007, 0x22736040001d048, 0xe00080100200b, 0x18000cd0000380, 0x2d807a8010d00d, 0x4190046b003680e, 0x81c020000832020,
  0x2411454a05035005, 0x352600b001400000, 0x7008140c80823c2, 0x5230000443200c, 0x2c1c810114703000, 0x8094000c08e680
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk29 : Refuted (280159925619463815168, 174904875565888414073, [43, 61, 73, 127, 191, 751, 3061, 16381], 16381, 5) := by
  refine refuted_of_verify (fr := [(36721121770794361181700096, 22924956945296560320962183, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071], 131071, 5)]) ?_ (by decide +kernel : (verify [(36721121770794361181700096, 22924956945296560320962183, [43, 61, 73, 127, 191, 751, 3061, 16381, 131071], 131071, 5)] 64 280159925619463815168 174904875565888414073 [43, 61, 73, 127, 191, 751, 3061, 16381] 16381 5 (0, 0, wit29)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk28

private def wit30 : List Nat := [
  0x401a1d64a5449b33, 0x601e000b11504820, 0x5425a3000001891, 0x2900006ab4001620, 0x2002003e00824687, 0x2008801051981441, 0xc040000a24960, 0x2a00010475c01409,
  0x284e8200d0e314a3, 0x31248000140c6540, 0x4b0380c05c2ae, 0x2268000074000000, 0x712b5709c0003aa, 0x40019d0000618480, 0x2a8e000051034709, 0x1001890205c2d78b,
  0x240158ae4100080, 0xcc0b802d, 0x8131700420160a, 0x2c20957452200288, 0x305c83080c080000, 0x561100314022a0, 0x2c0015701c180003, 0x281e310006403505,
  0x4159820091736200, 0x2c0c840451280900, 0x410159112d0000, 0xa40b87930184b00, 0x10840000e80280, 0x60200848b4256040, 0x5cc47004400913, 0xe380434021700,
  0x209f81044c000130, 0x1810008000007, 0x20012c68e4081680, 0x29ec132e1c00020, 0x2ba08306000cb020, 0x2e95b40008103008, 0x3218b80600aa8a0c, 0xb164a045948102d,
  0xf403e7254000007, 0x6008000200d00040, 0x48024580050a7004, 0xb5a3802d200402f, 0x36000d00c4100000, 0x30c0a80070803010, 0x4c1c3c0258024891, 0x2a64900010e9450e,
  0x700800040084025, 0x19d410e0000042, 0x92c98600000, 0x40014130a30616, 0xc0e024000038220, 0x40810201223003, 0x6055b048fe02d234, 0xc200068f0000180,
  0x2862ad0091a24008, 0x105e002af1c94005, 0x3184c860428040f, 0x474a8300e18d1060, 0x20582190e10bc028, 0x95e197a8e63c021, 0x2d012062700204a7, 0x245e0400f4080004,
  0x6f803802010a1781, 0xf80087e01b00825, 0xa1a24009184000d, 0x2d483200404ca940, 0x11412030c1c383af, 0x3c00120002bc000, 0x20463050010bd88e, 0x558a50a000184d0,
  0xe00004800881620, 0x240490162847881, 0x6028300400208000, 0x8110080d0d0018e, 0x284ab90200c25085, 0x280c802a012b9080, 0xd1e840284ab8800, 0x6c1006e01c0012f,
  0x5805010620902d, 0x2760b50686b0994d, 0x21400800f000040b, 0x2d22c40200431000, 0x2002013529c026b3, 0xe00152800014280, 0x2000820200e02006, 0x413588b33a1,
  0x14040002000800d, 0x8807001a43304c, 0x4000003810086052, 0x27180022d911008a, 0x9248204d0a84834, 0x21048102000250c0, 0x515d032ce6239640, 0x2d5e307a8d8cd2ae,
  0x412f640000a, 0x8300080000000c, 0x1c8d0078ac868f, 0x14000810400b6608, 0x80405600c031222, 0x2b45397ce000168f, 0xd1c04732400158a, 0x11000000a4280990,
  0x60000006ba128, 0x60c0320000084011, 0x2400012ae42808a9, 0x2168147111c0f000, 0x2c030781120028f, 0x849398f0802c981, 0x6a570d912e900, 0x8c08100026a80aa,
  0x1a34353258304e, 0x2bc7054100320, 0x2b66a12ae008b020, 0x33201c000dbb6408, 0x622bf08c0103028, 0x208ab010a12ae, 0x41010800125860, 0x210000e5cc048b,
  0x600431c200001, 0x44c68d0030488, 0x11c0b80c00001000, 0x600200db01862, 0x3180372ce0081600, 0x1a15601069872e, 0xf0a01700402c00b, 0x4e28000e018260a0,
  0x91ec700f18bc8e8, 0x339e9e0000031460, 0x600003480010c021, 0x1400000f00004f2, 0x29411e4a049832ce, 0x116804849c09802b, 0x8e3d58644807ae, 0x48023168e0529980,
  0x5c012c96641000, 0x6d009d2e0122d980, 0x100080009000462e, 0x2ba5b6007d2385b0, 0x2f0181600100042c, 0x468d600d2c388b, 0x2f40212a916cc48f, 0x858c70005500630,
  0x2916029208980280, 0x63e4801ec1000, 0x18031290212c, 0x60182d4805534085, 0x9242c682008056b, 0x2f243502b10013c0, 0x75800492c0b040b, 0x140447805820000,
  0x2000152ae
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk30 : Refuted (280159925619463815168, 174906119389165282913, [43, 61, 191, 751, 3061, 8191, 18541], 18541, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 280159925619463815168 174906119389165282913 [43, 61, 191, 751, 3061, 8191, 18541] 18541 5 (0, 0, wit30)).isSome = true)

private def wit31 : List Nat := [
  0x5ac9cb1793, 0x6006024c044b2700, 0x6600830101201000, 0x200020000c125650, 0x15020003592f, 0x319e0000004a482a, 0x404e2290e0080008, 0x245300000021c068,
  0x60038502b5d81000, 0x33000112b6c81000, 0x2000818148119a50, 0xb16354800633031, 0x20582000000b8020, 0x80013cb0115180, 0x2000018800009000, 0x20040020614e735,
  0x27168000616c9000, 0x880801204018028, 0xf20b80005c24060, 0x101200000101c18e, 0xb410022056ca300, 0x41812c6890020100, 0x60c88058ec380900, 0x612370011842102,
  0x58b85c04080091, 0x16008e40d19942c0, 0x290107010662c5c0, 0x54c402192cc021, 0x855801ac3880, 0x4016000821c00382, 0x40018268d002c595, 0x2080992a116de000,
  0x1003060ac02c488, 0x40408548b4c8100c, 0x6001810060a8cb30, 0x11c5321700380, 0x2d0ea82091600786, 0x2b40515ce8c50000, 0x6648000000111b4, 0x1640030008c8158d,
  0x20460103160ca036, 0x4b64b872c2801020, 0x808152f20b5800, 0xa20060a38400, 0x318803881ea4020, 0x4b0d4a00d0001600, 0x900000c00e2f6a0, 0x235c3d5a08000000,
  0x2964b40000200489, 0x16c54c00000591, 0x20000600f1f8062c, 0x10045b00907, 0x20000018e1e36000, 0x204239c947081020, 0x3240001e160c2900, 0x16343b200013a4,
  0xf9e4f00c0e0050c, 0x2000003a0060000d, 0x201e000001e01623, 0x3080951202ab19c0, 0x4640d20c027, 0xc01064d1180334, 0x2288d1040123c4e1, 0x61022224ed0000,
  0x2d142c4a521800aa, 0x2014847805030600, 0x2000801810004a20, 0x2000816c01200205, 0x2040280008080095, 0x291a394800080a27, 0xd10849800a384a0, 0x100488144001000,
  0x20000f6418040000, 0x2b02000802002000, 0xa300820007482, 0x2d40380004001029, 0x2f1fac028c03c7a1, 0xb802450b4080089, 0x758390201b80010, 0x100260298024007,
  0x120402158815ae, 0x63c0275244581, 0x3758400000000000, 0x29100200117022b0, 0x8e2e0868081007, 0xd1c805e06883020, 0xc800104bc138008, 0x1528d74301087c0,
  0x2093a450b4000060, 0x980a40275e25900, 0x21c0346205231013, 0x15e3c80b120500b, 0x2e00000031e0010f, 0x1162408946003a3, 0xf008d7030000407, 0xc08204046285ee,
  0x5234720002d7c0, 0xc08270d14045c0, 0x4d960100046c0383, 0x18068f003878f, 0x295f3c02046857af, 0x1601021002c001, 0x5422d03000810a0, 0x90003121c02c040,
  0x381809088081080, 0x101052180009160, 0x800d10006802000, 0x2a80003c04201020, 0x405080000c080000, 0x200035351688106a, 0x604001001003b2c0, 0x160100040c195318,
  0x926b58809939001, 0x2010015e01924000, 0xc88838e0408000a, 0x2064001a0001800e, 0x520000010, 0x101cb40001300020, 0x4d80804400000101, 0x80204a00031610,
  0x20000908d4085000, 0x235e8152c5f0302c, 0xf0209b8a8b39000, 0x255800801481489, 0xa000440c5e2c48f, 0x4f002c5049e0048f, 0x2360ba0412c00049, 0x1118246201000680,
  0x6a00800001801000, 0x605c8202f2480180, 0x601e116b15481100, 0x40b40092200000, 0x60410040f08bd8a0, 0x960b402c5c81000, 0x20523c040803c40d, 0x1a3d1009202020,
  0xb22c904d4c81120, 0x2000c803264015e0, 0x25f410000000040, 0x200401520218030b, 0x60522c4ad808c02d, 0x2cc00168d46803a9, 0x205b0402782807e0, 0x6098414a9c2a0000,
  0x5c010004015a6a, 0x4e000004d5e80004, 0x6040284a01424000, 0x2e44c00004e14483, 0x2606810064001500, 0x4cd6850091600040, 0x2152800001e803a2, 0xf1e001895939034,
  0x2c56244b44092007, 0xec0010008101ae0, 0x47400000d5180780, 0xe10800495e05020, 0x2d1b38020011470d, 0x34408002c4081661, 0x60cbd78d6181635, 0x400701000d0b1025,
  0x410144e810178f, 0x3040001b10e2c6ab, 0x1e8000702026ad, 0x901810200005608, 0x4041106c0220002d, 0x308a622968a682f, 0x4000029009c000, 0xdce013008bad8b5,
  0x1cc0158000a812a, 0x656a510204aba000, 0x3140810320ead020, 0x8423900e0428ae, 0x148000820d802600, 0x401cb4780c040100, 0xc62260400183008, 0x312200091294060,
  0x517001600003c386, 0x5060095296040, 0x28a60208882804a8, 0x205280780928c040, 0x2e1e9c02c4c82021, 0x12a418e06b902d, 0x3440014800081001, 0x31f003a96400095,
  0x7003402b5200600, 0x28c00520003c780, 0x52800099c24000, 0x2765bf880cc822b5, 0x162400004294c0, 0x3812d800029904c, 0x2d00099a0, 0x2040570250100022,
  0x6640000200036040, 0xc00000001d28060, 0x52000000013020, 0x6f0025300ac000, 0x604d818b30000067, 0x404e3d3809002470, 0x1005718fcc004, 0x13002ebc000802,
  0x20c0005000000, 0x800048d00302ab, 0x40122402e2c01060, 0xf12a4000103c48d, 0xc18303810e00002, 0x2b5624023020000c, 0x6c60a11a0c000060, 0x880004900c003c0,
  0x3156001028a0, 0x701c023d619c3009, 0x90010000021492, 0x4ebc7e082b8048, 0x2106a40204001621, 0x61481000010100d, 0x2005040445c3d180, 0x135698000853824c,
  0x57844804638661, 0x41a2c48b40008a0, 0x256c402326c8980, 0x622010200000043, 0x158d0000000, 0xb4c8170a5cac027, 0x299e0f02d000800f, 0x4d00011af6aa5000,
  0x205030000060d02d, 0x1000
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk31 : Refuted (36721121770794361181700096, 22924876737325137478167947, [43, 73, 191, 751, 3061, 8191, 15493, 131071], 131071, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 36721121770794361181700096 22924876737325137478167947 [43, 73, 191, 751, 3061, 8191, 15493, 131071] 131071 5 (0, 0, wit31)).isSome = true)

private def wit32 : List Nat := [
  0x2042d044120b9a74, 0x7000000e80000c0, 0x432e0000000044b2, 0xd4080aa758c8000, 0xb00006cd0100000, 0x1a3a0000038300, 0x4a004295a02020, 0x2900b40600280005,
  0x6748cc4805ab802c, 0x204e003c14a80020, 0x3200025a42000300, 0x2300016201050524, 0x25c0840070103180, 0x2e41061c00021787, 0xe1e005a99a200ef, 0x366ea1780012d000,
  0xecc4800000024, 0x2b00800970101400, 0x401460880097a1, 0x1e1d0615b3e000, 0xeb060e1780900, 0x2013b20410181580, 0x8b018b4601006, 0x9060004e06a5088,
  0x200e8504d0001000, 0x6c00b1a205c03010, 0x61b010e040b6080, 0x1422217200034108, 0x200000a890001000, 0x2080802184024840, 0x1001947b600d2780, 0x4a40200080048,
  0x2009000340c25580, 0x400e8133140b2b15, 0x1640003430001300, 0x8300058ac02c, 0x6b00200024489000, 0x28698000001ac002, 0xc6810000089280, 0x4e40000228131870,
  0x2d21b80005000051, 0x20c08700c2080020, 0x752817000001630, 0x7010214981000, 0x202a8004a4100040, 0x418078700006a0, 0x300119222502033, 0x200234b60001320,
  0x901002ae019e220, 0x2000006809311380, 0x131c80040c10304d, 0x3600000001883040, 0x641e0104704bc5f1, 0x98c3009171a000, 0xc1ab5005413202e, 0x7800049120a6635,
  0x1a0228000b2735, 0xe000002f28e1480, 0x320094000009c600, 0x41baac00000029, 0xbb0092200009, 0x41b2051ce00000, 0x84080027660446a, 0x95dc81800030189,
  0x30c02068a0097000, 0xce00661c10148d, 0x454c3056b80a4820, 0xd0f906804000180, 0x12410064000820e0, 0x2a80a40200281004, 0x2022800301650420, 0xee14a420680004b,
  0x2ee18400f800b00b, 0x40800425a857a7, 0x2d80002c0058058e, 0x4f644402d08c2760, 0x401408e0000001, 0x48cd00010b4000, 0x2f23cd0005b0188f, 0xc541c590143c5e0,
  0x2016480af5d94045, 0x4b2aba7e0400020c, 0x24001172f001072f, 0x25033d4e056bb2e0, 0x112002015ed4003, 0x6000205b3498080f, 0x495a0150e9280000, 0x2640ac0000000693,
  0x4600000668800cf, 0xc02bc4af40a000c, 0x58885c05053000, 0x58a10001e2c040, 0xb1f459808200744, 0x202e248e70082194, 0x60041d16b65c0080, 0x80a0510080a4016,
  0x2747020c01820600, 0x60010000fc200300, 0x208080020ce2c08c, 0x211095797163c892, 0x2000854af0200a0e, 0x1400200285e84980, 0x225d800091a3100e, 0x6001807c09637040,
  0x49242c08b120458e, 0x10b2980000102b, 0x20282e48b6002040, 0x40803182d0405a20, 0xe60020829740980, 0x2811950084000, 0x49c00025504800, 0xb40800604080011,
  0x5023282c00f, 0x20008302d019da20, 0x200c2048e15bba13, 0x9000302d002c025, 0x401e013c042002a4, 0x1674d6a03020, 0xb58825294001061, 0x20009d74d0018604,
  0x3381802120108006, 0x31163602a0cb8023, 0x1316382215e807c0, 0x682c850400d0a0, 0x2a60e00016448b7, 0x310e815b28000000, 0x4e40023000000009, 0x402a9f0e02484025,
  0xf42010800200781, 0x6024180010000400, 0x58500342098020, 0x2000062124a4007, 0x20865058f8081020, 0xc0820181247380, 0xf3144118ca9a1, 0x5d03020c208067,
  0x20584c01600a500d, 0x80b0000c718000, 0x41808000c1033040, 0xcc00300cf3000f, 0x2c019800598a1000, 0x71b304038080041, 0x85b832ac20002b, 0x2085805910cab0a0,
  0x66001806798007c1, 0x28400140d5c80000, 0x1140800274030000, 0x6040840c040840a0, 0xcdec85ab66214c0, 0x23a10400104765, 0x20208800016a1040, 0x3000011102006a0,
  0x2c0c1a0648020000, 0x6000b8000109c02e, 0xa038002c02149a8, 0x2046000510014063, 0x10070048286, 0x2656a49a95e3c300, 0x2240007c10c018, 0x1404e04c0182020,
  0x100031001a0300d, 0x100289885c0300d, 0x160244000000802a, 0x20030004000a4680, 0x6001000a20000501, 0x21000022c6049a40, 0x4040001008002130, 0x6002007810004010,
  0x6800810000200082, 0x9018010040004d4, 0x2f24927295e3f00d, 0x604280b4f0020220, 0x60003738656a4980, 0xc01d69168a402e, 0x609e8000f4028402
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk32 : Refuted (71720940958582736683008, 44776947800006761473713, [43, 73, 127, 191, 751, 3061, 8191, 31231], 31231, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 71720940958582736683008 44776947800006761473713 [43, 73, 127, 191, 751, 3061, 8191, 31231] 31231 5 (0, 0, wit32)).isSome = true)

private def wit33 : List Nat := [
  0x48035168040d5810, 0xc30a8000016ee, 0x605180600009c26c, 0x47002d00d5d43001, 0x20204078b243ca20, 0x2b50bc080453d888, 0x501c010603c600, 0x2810820106401281,
  0x522101041b4080, 0x409c020001282681, 0x2d800104040855a0, 0x1c3c00a5e41782, 0x1419215b3ded0001, 0x31e3c6a00821627, 0x11c40104e4201540, 0x1300b200092816ce,
  0xc00c0791000060a, 0x4eb00014002833, 0x20c10004f8083012, 0x235e0000b2030000, 0xd0620729c03c003, 0xb80344a04c94006, 0xa0002c5c2c210, 0xba600000174d000,
  0x510ac00f2e00000, 0x6021829b2402c420, 0x20181c60824bc5c0, 0x41e2060d40103a1, 0x42c0049cc5aba060, 0x2c4000130000048a, 0x1002c0808000003, 0x244801e8170f,
  0x2f401468f56340c1, 0x118b076bc04004d, 0x2462008804004600, 0x80600f418060e, 0x4e00015004001000, 0x71821a08400042f, 0x40149c6008e306e0, 0xa10c404a009778d,
  0x12a3249004b80200, 0x2d40ad6080086007, 0x1020138040ad46c, 0x101e205a04a0b000, 0x2084807c0224178b, 0x310003000513c12f, 0x405a816605e0252e, 0x479cb8408d600c50,
  0x4d2cc40001e4088e, 0xe010292600000, 0x4503c02753c4009, 0x6b1000380, 0x1300001a51020, 0x640a490f00006a1, 0x201c00380, 0x20d8048af60a06c0,
  0x4841990001ebc780, 0x2b584aa0b4011020, 0xd58000281804000, 0x118a110018421850, 0x461808e50900440, 0xd00d50290880029, 0x4000202410001008, 0x1044bd380008000f,
  0x1e0000e5082021, 0x10400108020c0680, 0x40040054280021, 0xba4840e042000e0, 0xcc382011403c0af, 0x9620000f68807ab, 0xb06008010400, 0x2ca200044d28142c,
  0x500af6aa5b00aa0, 0xc4f8178804c3014, 0x900c57459400004, 0x9001c1896223000, 0x744008004ea594f, 0x8e880090049a80, 0x601c214870021012, 0x90049a800e023c4,
  0xb89010011d100, 0x1023019b41080028, 0x8d1002852ce628, 0x761034008d2d001, 0x33c00000f0248780, 0x4800ac0298030027, 0x530020cc031020, 0x1ec4201005802b,
  0x141808085800001, 0xb510000af4b2, 0x4059005a82880000, 0x4e012004094ce000, 0x460942a11241a67, 0x3414843c00e21600, 0x21c1014711180108, 0x2900a902352190cb,
  0x20cf804a0128022e, 0x4818b80410021620, 0x501061892820045, 0x840b198000ad100, 0x1a295a040000ce, 0x12022a089bd000, 0x392ab0080280, 0x600ca16000000110,
  0xc40a19128100041, 0x480002082003af, 0x10f010211282080, 0x4b40814808885000, 0x4d2a3801137880, 0x514080000d600280, 0x6013840440002260, 0x901004c0131e780,
  0x2002002881845020, 0x90008473131e7a0, 0x4040804a00008473, 0xf4a015804e95892, 0xa4c3c08c5f00008, 0x7009d2cb0000003, 0x34620a20020d, 0x62930f02327c0,
  0x14180021c84000, 0x200c802450024412, 0xd002c00b12b102e, 0x309004a0b12c8400, 0x60424c66000b002b, 0x404a1400080342c0, 0xd424d00b81bc00f, 0x4de9000005d8050d,
  0x2040381050034a0d, 0x1441801050034000, 0x3c0950001781, 0x205000021253ca80, 0x15c0000604102009, 0x252200780400000a, 0x661010090003000, 0x503e3800027000,
  0x503d0029a00000, 0x1207809600000, 0x9c6204001000, 0x16b1760100cb00, 0x522e820405648000, 0x40815c0800a06c, 0x12013b2400102b, 0x6540080201280100,
  0xf421c0200a01740, 0x6010b62418000000, 0x100046800034040, 0x1ab47601882060, 0x155c254b24087000, 0x12210000087, 0x20112d07a0, 0x40810098181040,
  0x80b4020aa01020, 0x400f1ecfa35, 0x208e0068c00a4003, 0x5a00001028078c, 0x94060005400800, 0xac038783002c800, 0x4010350000600004, 0x545a02040003cc,
  0x6019b810018806ee, 0xb424f0125ed1047, 0x2125890000000112, 0x31183a2800025020, 0x2518952008ea5005, 0x444af008c103720, 0x435b800600280080, 0x2856cd9d4c180810,
  0x29aa660c09ca0c, 0x1241300009800423, 0x6484833cc4000100, 0xc144c0005ab3010, 0xf228100c5101500, 0x500217038e30010, 0x20000074062d4000, 0x5400b300b5a8180f,
  0x4f813c12f108004a, 0x813c9018006020
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk33 : Refuted (9400607173323356462515224576, 5868774277388994468471114947, [61, 127, 191, 751, 3061, 50221, 131071, 262111], 262111, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 9400607173323356462515224576 5868774277388994468471114947 [61, 127, 191, 751, 3061, 50221, 131071, 262111] 262111 5 (0, 0, wit33)).isSome = true)

private def wit34 : List Nat := [
  0x2f1e084a098317d2, 0x125148000100089, 0x248c8000001200b, 0xa1e0070f012e6c0, 0x2e000700023ac005, 0x1188a4600380011, 0x1004c0a0c00b200, 0x31e002831ea0001,
  0x20000174a5480005, 0x21248000c5880709, 0x4160d100f86d9000, 0xb50900090000, 0x2000910890008600, 0x441cc00002257a2, 0x10a078046c6040, 0xbd808403600a,
  0x2040017805e00285, 0x20202c80f203002a, 0x202480b000380021, 0x4081ac0400000388, 0x4840ca060103c0a1, 0x15ec10400000007, 0x20508d8cc0009000, 0x4400140030a016cc,
  0xe105401712009, 0x2326001e3008800a, 0x60400008000456a8, 0x94350cfc0282cb, 0x5000c18500b5000, 0xbc800389c800180, 0x52040212512000, 0x55c0480080400300,
  0x6481812220000795, 0x2026250404804003, 0x940010b34001080, 0x6f42830005d01050, 0x30e8000014080089, 0x8830418082005, 0x2000000460204128, 0x200e000010000111,
  0x210520000c020105, 0x2062810214025040, 0x2444814602a80009, 0x2c00050220abf080, 0x9009108000000ab, 0x4b58020c000034ac, 0x40428200650b0480, 0xc6b1027800018c,
  0x118040403d020, 0x400000c1900024, 0x210001112948002d, 0x251817c29721000, 0x40000424060, 0x600800004c28892a, 0x20000029e483000, 0x28c0c05ad81010c1,
  0x100140000a884e0, 0x4910826a80005, 0x9000001168a0, 0x2900001a12840044, 0x40895e80000, 0x14000008250bc7c9, 0x52b0041040040d, 0x7001c00512004e0,
  0x4800000001d3c000, 0x4561d10354001082, 0x402460000880020, 0x140801110111020, 0x600180c021020, 0x314100002a204128, 0x26495020120000c, 0x2000021202001,
  0x1500800600208880, 0x22881222c0a8023, 0x44910a0c900002, 0xa0034c5827049, 0xb00057804b005a0, 0xb5ab30401507000, 0x29000000900b1000, 0x4e01010418102112,
  0x40000444023, 0xf22250004f45a69, 0x15e3c88006380af, 0xf00804b02a001ae, 0x2083bc780400000f, 0x2010011a10000101, 0x244400000043878f, 0x390260004031,
  0x2b1031008180d4cc, 0x4000050006250000, 0xd4900a04d01020, 0x40000006a80bc029, 0x200e30080104d4c0, 0xe1e040140092020, 0x2088a54081020, 0x1c380826801000,
  0x20008500900bd040, 0x4801803d915, 0x8380af2400080, 0x11e88014c0302e0, 0x2808034749000, 0x2e133c0cf0007008, 0x480f180045d3402d, 0x20582002b0034000,
  0x2c4081023c095140, 0x7820108003bc7ef, 0x10003400e1e00000, 0x833c0af0000222, 0x4442800011e88014, 0x5100006811e88015, 0x1835400005032b, 0xad88e1e3d06b,
  0xe1e3c04885bf020, 0x3298270205040003, 0x10b57012001022, 0x41c0319000801027, 0xc030020c028692, 0x2f2631000980002c, 0x104004a01205781, 0x3398015a09282007,
  0x942bc090418f00c, 0x400f20004a0, 0x2141003810400001, 0x2080215a0080300f, 0x400000070a454a0, 0xb1410003098058a, 0x1148222126b79e0, 0x1202270404e80040,
  0x601e442134181040, 0x2f1e44240003472f, 0x41001802c9549ae0, 0x204009201402387, 0x200021080524c000, 0xa016200089451, 0xa22030090f04026, 0x71aa9000160038d,
  0x40000018c0200980, 0x20809d000170802a, 0xa401d90000044a1, 0x2a80020000000600, 0x48804080600, 0x113830004a28001, 0x2f2482272ac02004, 0x3015020230001160,
  0x324180040000480f, 0x270a057a022010aa, 0x2040000af2030000, 0x6c00860015e4078c, 0x21400200b0240031, 0x52cc3c0008012c, 0x20015e3d800, 0xd00000015e81010,
  0x21128400052cc3c0, 0x32800000b000460e, 0x2bc03c00b608102a, 0xf180000856b0000, 0x4f400c30518b1020, 0x28b104010006ae, 0x1c48092000047a2, 0x20c0071202401508,
  0x422b14404080646, 0x600801000cc286e0, 0x41408962004b2112, 0x4a18014b3800048d, 0x80408b000000093, 0x14050800083020, 0x58110013001a8, 0x84488b00578c000,
  0x616350004180020, 0xa430502000004a0, 0x2200260035180680, 0x511a2200000160, 0x40402000047a0016, 0x200250009c05080, 0x298d806000121028, 0x126ad8c04400400,
  0x4de800004c02402d, 0x2044bc000128012a, 0x281680000060e, 0x4110454040815c0, 0x801310004cb3000, 0x70e011005214900, 0x8c3002e0a00000, 0x1584800003d113,
  0xc000041
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk34 : Refuted (40375300371966819639453139456015466496, 25206102252231100371572556316998257203, [751, 3061, 8191, 50221, 131071, 388111, 499711, 1048573], 1048573, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 40375300371966819639453139456015466496 25206102252231100371572556316998257203 [751, 3061, 8191, 50221, 131071, 388111, 499711, 1048573] 1048573 5 (0, 0, wit34)).isSome = true)

private def wit35 : List Nat := [
  0xc18b45548017, 0x1200a848c0004302, 0x474136359040, 0xc10006c4283000, 0x55e8200000445a0, 0x1eac00000342a0, 0x300234080020, 0x117800601c00040,
  0x300021870031603, 0xa63810204000000, 0x20180004500b002d, 0x20c102b0001520, 0x59806000c01802, 0x20020002d0300080, 0x18000025082060, 0x2092824e04100021,
  0x9d520010062a, 0xb00000001783520, 0x40d3034e04100021, 0xc0b98e0004300a, 0x20403102c00b4520, 0x2f40ad0005a0170b, 0x75e016000089012, 0xf0012b85a3000,
  0x902804890280007, 0x560000700c0000, 0x114000009f4d0, 0xc2890100000300, 0xc1015140009080, 0x58c012b4001080, 0xc200400160307a0, 0x2000880255580012,
  0x430122280002d, 0x139600000081c020, 0x200a81041002c100, 0x504534028520a011, 0x4f408100041026c4, 0x5f226e04e87047, 0x2550ad10000b0002, 0x10513402856a1080,
  0x200100304010062, 0x2b508e0600091230, 0x295f390605054029, 0x2900056000608000, 0x4015949201c81a20, 0x3800140082020, 0x2dc1560005a016e0, 0x2040000290c02012,
  0x12180006022620, 0x7008100600016c0, 0xd00803a0c180589, 0x6080823a9008954c, 0x278000880db8100d, 0xb00880228000008, 0x26010000139620, 0x109502000000a0,
  0x4856a5022408a000, 0x4000016260b8022, 0x60800012400c2002, 0xd018002552ad540, 0x41004f2928001000, 0x40c401080404c020, 0x280500042809c0, 0x1381a606900000a0,
  0xc09e0274002080, 0xc032a00f8001000, 0xea0001a900a9080, 0x52bf00c0020000, 0x1562d5000008010f, 0x2adc08026c0b95a7, 0x6000007a95181000, 0x758ba6abc00300c,
  0x219ec8040808b780, 0x8100300c0e08612, 0x60400c78a0c4b013, 0x61418090f8454640, 0x29a6000001424026, 0x20002d0020032060, 0x25680061404a001, 0x2246820018081024,
  0x2c54a940040ae180, 0x17008a8e41b01000, 0xc0080058a01250, 0xb2202760020cf, 0x4fa6a01344181100, 0x28002000a1288027, 0x642041394a8, 0x21c06020b9515,
  0x6583b0604180114, 0x882c10408c0, 0xc881700060998d, 0x10a083002200882d, 0x28140000b2009, 0x522478d0441791, 0x5e011600a4c400, 0x2f3b4c003010,
  0x6b610202016c1722, 0x2c000156006ba2c0, 0xf680122d4091400, 0x6081820401094000, 0xf1c02000492e04f, 0x2f98240405e3c114, 0x20942d44a6281400, 0x401ec9003000024c,
  0x18f70052bf04d, 0x6f001060b0011800, 0x601e30413000100d, 0x459a024028434700, 0x4f4ac0020561c003, 0xe1faa90016c0491, 0xabc38a1aab00c, 0x2ca12011040803ec,
  0x16a14284083480, 0x40528d4c06338000, 0x102506e003000b, 0x2b4045020001e002, 0x841814801220195, 0x1ea57afc4b1a60, 0x20509d6070103600, 0x204aa5900513178d,
  0x2d9b81040d43c4af, 0x12a4900200004489, 0x2c000128c44a53ac, 0x2840ad32a0421632, 0x700204aec08114d, 0x3240880405709380, 0x392830e0589e600, 0x685a317e0c081026,
  0x4f808000022396a8, 0x28011c0225003040, 0x285cae892d98302c, 0x60c0285804038000, 0x608080300802d862, 0x2000061a24099013, 0x1452022e70800005, 0xf5e08008009d7a6,
  0x632028aa84003040, 0x45c004014620028d, 0x609a0142b0023000, 0x80180120001008a, 0x4f393a218a2ae0, 0x601c0158b12b6000, 0x6010ac0600006000, 0x4d56810001ec5408,
  0xc002552040a46b3, 0x4011a8460c044100, 0x6cde0300000286ae, 0x1210442209001320, 0x1685001c003060, 0xa00350001e9e0a1, 0x4e89993a080004, 0x2e9a2265166cf440,
  0xd971c0008028000, 0x2218b402040a8001, 0x18b500b453d6a7, 0xc00002874480800, 0x1140003a008b0000, 0x1d25040b63ac, 0x5100803aac0036ad, 0x2d18c178884b1468,
  0xe0902c40b0001, 0x758893804a38600, 0x2a18b410f5100900, 0x5150010201f03520, 0x2f9b0223200ab220, 0xc238070bc098061, 0x40810008004003
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk35 : Refuted (630864068311981556866455304000241664, 393845628403690712616918796619881609, [61, 751, 3061, 50221, 131071, 524287, 776221, 1048447], 1048447, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 630864068311981556866455304000241664 393845628403690712616918796619881609 [61, 751, 3061, 50221, 131071, 524287, 776221, 1048447] 1048447 5 (0, 0, wit35)).isSome = true)

private def wit36 : List Nat := [
  0x2120544089600b8a, 0x21408106100284b0, 0x214030381023190f, 0x1f040a14080007, 0x47444c1c98008681, 0x3022000a8000, 0x44453c14030380, 0x166020000a0400f,
  0xcc0be0125d006e0, 0x548042803a6, 0x60401c62a9780189, 0x742806070204612, 0x1796010200003101, 0xa510124ae694, 0x2f01850309b00060, 0x4e440132f420002a,
  0xe560069124020c3, 0x2000a86a256c002d, 0x2c00256b4c11d608, 0x2000b07284a00080, 0x80181607428500c, 0x4784b2694c020080, 0x200a3002540003af, 0x100080095800820,
  0x2000a9688000042f, 0xb008050d4e84628, 0x6018443c75a21100, 0x4700ac0001ac5028, 0x5c3c0001e3c84d, 0xc5008008e0000f, 0xc0e0408c2f80048, 0x14281060449e0a0,
  0x3020012a842807e1, 0x3081808801b03580, 0x2b2008440181d04b, 0x900282901000522, 0x2b200000108315c0, 0xc8040060000068e, 0x5680008403d461, 0x2f2081421403d020,
  0x10001e500142c02b, 0x2281837a7420042c, 0x2c9c830a063387a8, 0x92840135f82007, 0x70c809804801500, 0x1003e006c048040, 0x471c3c46018895e0, 0xf00a0400023992c,
  0x2a12001881b2d029, 0x4c1c099b04e81400, 0x899802c7984c065, 0x4015070c01f00380, 0x14c008014009f520, 0x10202060418a044, 0x528020e52a1781, 0x14008100000b002e,
  0x910bd0400c25781, 0xf5f0200f20a4062, 0xe1e3c0001a0000e, 0x200240f4280792, 0x95a8598f4000028, 0xa00858805400400, 0x8b09e01a395a0, 0x910bc080428500f,
  0xb1c308804601430, 0x1004109d920, 0x1640b172b02000a0, 0x100000081634020, 0x4f8e04080402c601, 0x718395e0163b020, 0x40581c50c011d000, 0x408028a29454d800,
  0x4980024c0c9902, 0x4386000025230, 0x80000009480000d, 0x61c2413ec1f45a33, 0x60003400bd943000, 0x20805805a0000d, 0x4041805412400002, 0x2d0100041038092f,
  0x404083000002c481, 0x4c2c9f00818b602f, 0x180000004681020, 0xf230004080001c1, 0x2f408158742413cc, 0x6dc010204206012, 0x1180018000c00300, 0x244259020408492c,
  0x6c41020001b21028, 0x2c51a28801800629, 0x2b60bc440cfb1128, 0x40803802b4080780, 0x4c441d0004241640, 0x1200196800cb4227, 0x400e3a64e58bd440, 0x1201c000870038e,
  0x48016b29003004, 0x60808b0806601240, 0x8501203c84d, 0x1e300001a00422, 0x700000909802400, 0x102000812804004, 0x408100040800a0, 0x5266b40604855980,
  0x2c220d0808202430, 0x700b00005ec4000, 0x204e01180c147040, 0x20000068bc081953, 0x2c813cf04bd027, 0x2e40000031939953, 0x8008072056ac021, 0x8f0038fa200100,
  0x344029522d5022a2, 0xf00040109900011, 0x400581960c00052d, 0x205580140540000e, 0xa0102e8030147, 0x75e04853400070b, 0x2f04810200049400, 0x3d4831009949028,
  0x2824ac0204ebe020, 0x2866cb0000e08000, 0x2ac0880091a08000, 0x2000000080c08903, 0x10c210200ea940d, 0x115100060282a000, 0x6c002d58200046a1, 0x2e002b68b9ac9020,
  0x225ea16329e2c024, 0x686402380caa402b, 0x6040910280001780, 0x2900a144056897a7, 0x18097a75849800, 0xe00b878d0004008, 0x2f01ad3cc10b1a00, 0x2c0e8006b80084af,
  0x3300a562f1a01627, 0xa12bc06600042a9, 0xf0ac8100401b040, 0x2d9b8086018a700e, 0x94250808000e02a, 0x1025a8425808b, 0x1eb40021ab4732, 0x4fc0057a00084980,
  0x2751014a00832430, 0xac0384104000489, 0x813e02a5000000, 0x28594a08b1284a00, 0x46013e80017522, 0x4504440e1e89380, 0x2ad2c97010082000, 0xb5b809a9408102c,
  0xf5a380af62b80e0, 0x50049ac5500000, 0xb40aa6ee0199040, 0x60
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk36 : Refuted (4928625533687355913019182062501888, 3076921906643474230977037335328777, [61, 751, 3061, 8191, 50221, 131071, 524287, 776221], 776221, 5) := by
  refine refuted_of_verify (fr := [(630864068311981556866455304000241664, 393845628403690712616918796619881609, [61, 751, 3061, 50221, 131071, 524287, 776221, 1048447], 1048447, 5)]) ?_ (by decide +kernel : (verify [(630864068311981556866455304000241664, 393845628403690712616918796619881609, [61, 751, 3061, 50221, 131071, 524287, 776221, 1048447], 1048447, 5)] 64 4928625533687355913019182062501888 3076921906643474230977037335328777 [61, 751, 3061, 8191, 50221, 131071, 524287, 776221] 776221 5 (0, 0, wit36)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk35

private def wit37 : List Nat := [
  0xb003d4ab5e8110f, 0x4081000, 0x842805e9520002a, 0x2f00015405a2d810, 0x3100bd42f9849a0b, 0x2400900290030807, 0x2418b00800300680, 0x310051b0040b5760,
  0x5b01009a00d631, 0x1000464727007a7, 0x540002000808026, 0x322410402001601, 0x40800260401020, 0x1861c001061c6d4, 0x200000688892c004, 0x4040ac4ad64c5089,
  0xb403c0001a15000, 0xe1b090000084005, 0x6001c32b4019060, 0x21403d8b2804a00b, 0x6c52010800084011, 0x21008500f6238043, 0x20125a55000, 0x20001550d5dbb680,
  0x4c00030601e00023, 0x401c4b60048791, 0x526681020001d027, 0x70000020c03b2ed, 0xf00800088025700, 0x20010000a9800421, 0x28400102800a108f, 0x2008016005101005,
  0x20424700f222478c, 0x2824285cc8002020, 0x42240061400233, 0x161e00200c0bd5a0, 0x23941000c103c040, 0x2c5cb00005844001, 0x142bc0969aaf000, 0x229ec0088012942f,
  0x803000e30000, 0x1100128142bc096, 0x1425d9a04000046, 0x34101004c12f, 0x2c5328080106, 0x86200002c003, 0x1088026a0460062e, 0x105e2c0004004000,
  0xd4eb13a218220a0, 0x60001000018a0000, 0xf40010905e21440, 0xc1f8302f2007060, 0x601982020008c092, 0x4800857800090092, 0xf00100041ebb040, 0x13008152f140258a,
  0x2c242d0001409021, 0xd801e00635727, 0xd41e04082405a0, 0x40220202c000242e, 0x2c45030210004014, 0x1000ad42f0285794, 0x128100b583984f, 0x4100004e0260b780,
  0x57370c00000008, 0x1e409601a0002b, 0xb18400001c850a0, 0x99f0200a00a802a, 0xac00016bc000, 0x204b85828448100f, 0x913c80000310e0, 0x100000381001f013,
  0x3040006600035802, 0x605c30040403102b, 0x12140d060c030620, 0x2f03806a85e80110, 0xe3062d1000008, 0xb418160056b5007, 0x6100cd3821921097, 0x651110964181022,
  0xc0398604c29000, 0x140300e6001482, 0x1051250208109082, 0xc41023a0c082088, 0x20403c0000241647, 0x120303809288648, 0x9685d0160020000, 0x2402004600e3d028,
  0x200e0038868c1008, 0x204e0038868011a0, 0x2f4180003c0258a0, 0x3420000f0002430, 0x20003504e000000d, 0x3420000f0082450, 0x201225d26e00020, 0x12992a00050b8000,
  0x20808410006a2221, 0x214000020c81c9a0, 0x40001522200103a4, 0x20c00401340002a4, 0x514031020128900a, 0x22400000e012290c, 0x6001844f210ad000, 0x20000600000054d0,
  0x162042b403c040, 0x84081280002c400, 0x32408204bc10258b, 0xc104978b8180094, 0xd00007274280607, 0x88101000424142c, 0x2016040009021068, 0x1e807810000020,
  0xd140158d14256ea, 0x2d92006890a0002b, 0x6052841005482500, 0x3020ac6810000029, 0x1249780028100e, 0x301a470200110080, 0x2a131290050c0008, 0x205a2302a40b4460,
  0x46a59b052036ac, 0x2966c000400344e9, 0xe03000001134023, 0x10024042f001c007, 0x601a380001c84060, 0x306392e05e04a20, 0xe00020011e81800, 0x702080014ab0040,
  0x26400132380a4092, 0x40801c0600040583, 0x94020200000001, 0x28a82100010be700, 0x812c4121243038c, 0x201a084165ab5040, 0x104800001eb4100, 0x2718013b00000008,
  0x31c0011205817090, 0x60449c020002e634, 0x5298020410032c, 0x40005cc6983040, 0xd144e8c96581127, 0x4d000170000b800e, 0x28c1b80286001430, 0x9080108012108ac,
  0x221ab9460043d680, 0x80088a20100111, 0x102810095800006, 0xbc09c160400c492, 0x40224882f1640788, 0x2f01231401e02001, 0x1000ac02b93a0902, 0xc522d7800181060,
  0x4c605804641b0705, 0x401c0910199735, 0x1440030480000002, 0x201f4ba601ec8440, 0x61c0030012200003, 0x2000310201ab2400, 0xe4e003665923628, 0x2d0205120000,
  0x4c0001e9d627, 0xf12049810080081, 0x20002d4800000000, 0x60c0007802e58020, 0x104180001820b009, 0xb00000295a035c1, 0x2f4080090aa02060, 0x105a10200008000,
  0x4ca00210241000, 0x188100000104a6, 0x1110c0aac618008e, 0x20009e0075901000, 0x10119c2204452d, 0x40c0a502012004c0, 0x28c0a15c89e00402, 0xf000012d1480182,
  0x2800180065d3e00f, 0x32019e7c765d34b2, 0x60222864840005a8, 0x2410e5000208, 0x27c2a102344a1628, 0x404e0000100b172c, 0x8024c0e05117127, 0x55e217975200040,
  0x61228302b5b31680, 0x8902054c3412, 0xd0601447401902a, 0x61a9804601039000, 0x1306836405ea1790, 0x1400000010200080, 0x57805803001, 0x2c40810a020296a8,
  0xc1c170111804902, 0x1a0102d183902d, 0x42010018184020, 0x2080805a0, 0x4f60030111c44b80, 0x22076012b574c, 0xf000123200a57a0, 0x195501278068c,
  0x48c17008081021, 0x200a22100013550f, 0x229e820001484230, 0xd19350229e217a0, 0x6000a90208130020, 0x7993d808000000c, 0x1009c2455c09780, 0x21804c7e18000230,
  0x1030401700063, 0x0
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk37 : Refuted (2464312766843677956509591031250944, 1538462935310054001706638878942707, [61, 751, 3061, 8191, 50221, 131071, 388111, 524287], 524287, 5) := by
  refine refuted_of_verify (fr := [(4928625533687355913019182062501888, 3076921906643474230977037335328777, [61, 751, 3061, 8191, 50221, 131071, 524287, 776221], 776221, 5)]) ?_ (by decide +kernel : (verify [(4928625533687355913019182062501888, 3076921906643474230977037335328777, [61, 751, 3061, 8191, 50221, 131071, 524287, 776221], 776221, 5)] 64 2464312766843677956509591031250944 1538462935310054001706638878942707 [61, 751, 3061, 8191, 50221, 131071, 388111, 524287] 524287 5 (0, 0, wit37)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact chunk36

private def wit38 : List Nat := [
  0x2900035301e250af, 0xd1c3f1721e51789, 0x4000000011a0010e, 0x1416449892001020, 0x1ab97a00103582, 0xec0290200731252, 0x1480ac0000001282, 0x40004022253021,
  0x500000100ab00c, 0x58040084246000, 0x3c2815800380, 0x100000689c002000, 0x51000000010c4420, 0x6440b80004481092, 0x3202800924000380, 0xf12000299e82069,
  0x4918c40200440000, 0x2516020010200a80, 0x800b502a0881700, 0x40c0a86200008380, 0x2256cc00b16118a0, 0x2741ad44bc029000, 0x4501400201800007, 0x816540801602009,
  0x2a5a0042f1e2008c, 0x2151046686a28000, 0x922997a00000607, 0x50106400002e590, 0xc005b0284018607, 0x10020212c0094131, 0x121820160009c000, 0xd00055804102222,
  0xc00295000038112, 0x284001846593c800, 0x20005098c5180000, 0x210580001e8800f, 0x710ec04e05e3040b, 0xd00041201e808ac, 0x42327808ba400e, 0x401f010030ab18e0,
  0x3b20000af331, 0xb406024b4042, 0x2e003c0e01c4000f, 0x30003d4a02881027, 0xf020132f56bc78e, 0x42480001cb470f, 0x64009d3e1504f020, 0x20055681000004c,
  0x17004080001, 0xaa8681000148d, 0xf40012285e84a00, 0x2e50a082140011a8, 0xb41007a0803e780, 0x34d82208bac0602b, 0x112c17a00ea7791, 0x2040808200e01500,
  0x80005002c0c4021, 0x85e00231401c630, 0x8123143200ac590, 0x15f808601380080, 0x200088860600400f, 0x24508500f0227001, 0xb1a390afe48002d, 0xb111580043b99e0,
  0x401c014824000580, 0x2018c4002412d048, 0x4b00046200130000, 0x2004d6400180080, 0x20c40000698b0406, 0x12c016ab5e2a02b, 0xa10c940854a0, 0x295a013af5e3c016,
  0xfc20108010bc800, 0x20101c50dda8000f, 0x95f81806a703680, 0xb5ab57200085240, 0x2900006801681580, 0x4800bd00719a86a0, 0xc5d002100006342, 0xec0150200080090,
  0xc26849535081020, 0x6100000e00086ad, 0x6006099890004000, 0x46a22e00600b04c4, 0x564014870080600, 0x605d3620016a400d, 0x1548140d4000608, 0x100013014440007,
  0x2f14800a8de8400f, 0xb5e8100b40096ab, 0x401e8db605ec8060, 0xe418000a5f01734, 0xf45820004c00640, 0x13c00da60124d020, 0x1c1040091400080, 0x10028204800014a0,
  0x23e8004100200008, 0x4016324202600328, 0x200cac588000040c, 0x2b8180029000700c, 0x1f0000810845b3, 0x52813a1400002b, 0x30a9c5b1408802e, 0x3140800c012b0000,
  0x4712b0000061538b, 0x34403d0a000b0080, 0x102827c00002110, 0x2f44012229001327, 0x2a568802729c4028, 0x1053023800000600, 0x309200300130802e, 0x20c00002b6242028,
  0x2508148013036b4, 0x284080442de033ab, 0x60182582000315a2, 0x2041500486201609, 0x26009800018c35c2, 0x4000035125000, 0x2402012a4020, 0x29000010004a3480,
  0x35b016a04025002, 0xb16455000100001, 0xcd081000043c008, 0x60c0be160c0be0c0, 0x2ac10000080057af, 0xec90004011112, 0xf59b40264888000, 0x2900900a264bd020,
  0x30938200040a4000, 0x4f60000034008002, 0xeb8620003f00c, 0x244cc7c0403c049, 0x4a178000a4000, 0xd54307008e39480, 0x83c400582298b, 0x401a2004138050d,
  0x605e8002086cb00c, 0x205003780512d7ac, 0x2cc020b2000b5260, 0x325802200011182a, 0x2000a49209000288, 0x104510004e1e007, 0x2a58bd6800080020, 0x1805c08c031a0
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk38 : Refuted (4700303586661678231257612288, 2934390773202566536470747661, [61, 751, 3061, 8191, 50221, 131071, 388111], 388111, 5) := by
  refine refuted_of_verify (fr := [(40375300371966819639453139456015466496, 25206102252231100371572556316998257203, [751, 3061, 8191, 50221, 131071, 388111, 499711, 1048573], 1048573, 5), (2464312766843677956509591031250944, 1538462935310054001706638878942707, [61, 751, 3061, 8191, 50221, 131071, 388111, 524287], 524287, 5)]) ?_ (by decide +kernel : (verify [(40375300371966819639453139456015466496, 25206102252231100371572556316998257203, [751, 3061, 8191, 50221, 131071, 388111, 499711, 1048573], 1048573, 5), (2464312766843677956509591031250944, 1538462935310054001706638878942707, [61, 751, 3061, 8191, 50221, 131071, 388111, 524287], 524287, 5)] 64 4700303586661678231257612288 2934390773202566536470747661 [61, 751, 3061, 8191, 50221, 131071, 388111] 388111 5 (0, 0, wit38)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact chunk34
  · exact chunk37

private def wit39 : List Nat := [
  0x800145f4c4b6, 0x301a823f25a0000b, 0x20400004b001c329, 0x6b5049500da3ca54, 0x4f1c4d9a04000006, 0xa50c9640164338c, 0x20c01005200000, 0x200000081800d000,
  0xb1c35028a1004b2, 0xf4001010000000b, 0x3159d00400800020, 0x6000004400009, 0x60001c60045000c1, 0x216421600000488c, 0x6018000028084a80, 0x858012881a82022,
  0x44004401ed4760, 0x1114250000080020, 0x49c00018016018c8, 0x224eb0a63a60002a, 0x221b8002e002562f, 0x27584c06012013b2, 0x704527428062f, 0xd850680428300f,
  0xf56cd9805285000, 0x53816476832001, 0x1262015e020b7027, 0xec0806400029720, 0x201e0150b0400000, 0x4055b002b44344a1, 0x31800568e1e46100, 0xa260000d5980020,
  0x8008400f212400c, 0x101d80481003c88c, 0x101e440001234705, 0x20603f000004c600, 0x310e80500163554d, 0x1580bc12f108000a, 0x405e480a00300020, 0x6c0eb09700cb5700,
  0x508002b9a35047, 0x6a148088031b2, 0x800a978052c0630, 0x20400a6005c2c009, 0x601e1d940263caa0, 0x80105034000016, 0x2b660000000ae000, 0x40004801a02351,
  0x6b8021000583904a, 0x35000022f6001000, 0x2c598090c224a613, 0x2540c80000881780, 0x234448608200006a, 0x24418111050c1000, 0x1c804805e34000, 0x20160028a1a30400,
  0x440017d0dc059af, 0x2ea08002f40a8027, 0x2005117a00028060, 0x201e84a400010600, 0x20009a6206403141, 0x3323937a04081020, 0x40020902e59014, 0x2a014e2218000e,
  0x6045000020401040, 0x120eb0000423d134, 0x1180090a052010af, 0xc00520208001100, 0x8a0401903140, 0x332b2f78010b2062, 0x2860004ed0038120, 0xd42f00002ae,
  0x6006215bbd028, 0x215680029d03d080, 0x2012031a05245008, 0xe448400f2602010, 0x1185014aa4402002, 0x40008f009008c026, 0x49620401316cd52f, 0x180046c2600001,
  0x2a14009490200021, 0x2024034934200022, 0x1e8200c04009a1, 0x4742560600035121, 0x20008000f00014ac, 0x7ce8992a50a0020, 0x7ce000af6501802, 0x3140000401000802,
  0x471f2098f00015b3, 0x413e0031625040, 0x205c95780002c88c, 0x1257806082640028, 0x404e9500044ad8a1, 0xccb07175c40991, 0x40046295642040, 0x238802095b700c,
  0x2c00005900000002, 0x63c58000b8631, 0xc31603804d020, 0x606188009001d780, 0xb8a0b9e02442, 0x848082040006b0, 0x2c00447808a01790, 0x20008102d2480008,
  0xb60383880002066, 0x16250201a1904a, 0x25f003ee1f0000b, 0x94c2791c03a046, 0x10ccb03ac1ac8291, 0x8400008000015b1, 0x2f020078e6201040, 0x402002519a4008,
  0x2b5d809b140015b1, 0x206c8172f204d980, 0x40dc030019a4200c, 0x4122b850086d3000, 0x4103552f590000a, 0x424801320800002d, 0x304e00b4000, 0xc18000100486e3,
  0x275e503804800125, 0x2200030200000aa0, 0x60c0210a01e04b2b, 0x5001450e8082061, 0x2c000052d5100600, 0x4c19817a041b1020, 0xc2d8038c10d08a0, 0x2712203a140313a1,
  0x2000a46240095500, 0xc0345469e0168d, 0xba1bc9400e313b3, 0x2000507930000000, 0x40040028052105a2, 0x12cb00818202c, 0x1040ad9906040000, 0x643460f41017e0,
  0x85e3c60e1c01060, 0xb5ead0246a57000, 0x4180000528490c, 0x2b64015a85ec6100, 0x1055058600014029, 0x2944831500000120, 0x9004c5884980, 0x56800212481061,
  0x56821478e8002e, 0x3311257825c82023, 0x4e453d400009d020, 0x424c0001cb472b, 0x21c00599600aa0a0, 0x10042e12859495a9, 0x60008400f400132f, 0x121e007a659093c0,
  0x28c021a8040813af, 0x298000008600858d, 0x40d520120d181989, 0x4010012a042807b0, 0x20000800d4d5600, 0x2140001085980000, 0x2f00004ad5104a0f, 0x131e040075821047,
  0xd14b406558250c0, 0x115580020000044b, 0xf16010801eae7a0, 0x29560202d643c789, 0x2052000040ec4009, 0x2ac70f5e00500, 0xc02406a5ab042d, 0x1120000566b4820,
  0x42600280c03d000, 0x2a42807812a29800, 0x20cc2406900a9100, 0x12344064038047, 0x6f04d25200019600, 0x208b800640026730, 0x29c03c82042031ad, 0x2100a84ab002102f,
  0x1408004a000c014f, 0x2a66810005000422, 0x9190b78220ac490, 0x2b50400000a46400, 0x6f00022229e84022, 0xe200118a1884830, 0x6120800209101760, 0x400c6a01a0700c,
  0x6080b8001002d494, 0xd00000af0044620, 0x204ad4200e000af, 0x28028578142cc480, 0x50628400f40080ab, 0x11433c5aa670080b, 0xf50bc009001132d, 0x2e808002120c8000,
  0x3022119870e800ca, 0x6b00800218a28, 0x2a1a0000008344a0, 0x130b282001500, 0x2124a900047a9080, 0x6000020a000307f1, 0x2e5800041400062f, 0x600451700000c062,
  0x302f3d020000c000, 0x2fc18050f400002f, 0x2907040001e80000, 0x9448c60801450c, 0x1280090ea5000, 0x20070068e002302c, 0xf400c0000b0d4a3, 0x404104800002560e,
  0x30084d3e0c03968e, 0x8d2200021395410, 0x21e0018a1a39000, 0x2048bd0a01f81280, 0x110eb87801d836c0, 0x20093174dc02090d, 0x1c8172f000800b, 0x60102772f1e4d020,
  0x2d132260010b1400, 0x401d812a24300016, 0x28802a493c0c86ce, 0xc8164017001ad, 0x2998110ca06a7, 0x2040947cf21822af, 0xc90232ae1e00720, 0x980030121e41007,
  0x2318347065c917a0, 0x2100b04000910980, 0x2f402502c4103709, 0x4081ac6c79e1d724, 0x655a012ae9abb032, 0xf003b4a04901680, 0xd08c06401c00590, 0x80816a000007b2,
  0x209a00080780, 0x2001a40000003480, 0x2f6311908a684009, 0x800488f40807a2, 0x1252f0000a28024, 0x100280001600020, 0x30002a9a10024007, 0x1c002180c998,
  0x474e801a10008603, 0x1116a362000123e0, 0xac0200008721, 0x20
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk39 : Refuted (293768974166354889453600768, 183399895868900022094635107, [61, 127, 191, 751, 3061, 8191, 50221, 131071], 131071, 5) := by
  refine refuted_of_verify (fr := [(9400607173323356462515224576, 5868774277388994468471114947, [61, 127, 191, 751, 3061, 50221, 131071, 262111], 262111, 5), (4700303586661678231257612288, 2934390773202566536470747661, [61, 751, 3061, 8191, 50221, 131071, 388111], 388111, 5)]) ?_ (by decide +kernel : (verify [(9400607173323356462515224576, 5868774277388994468471114947, [61, 127, 191, 751, 3061, 50221, 131071, 262111], 262111, 5), (4700303586661678231257612288, 2934390773202566536470747661, [61, 751, 3061, 8191, 50221, 131071, 388111], 388111, 5)] 64 293768974166354889453600768 183399895868900022094635107 [61, 127, 191, 751, 3061, 8191, 50221, 131071] 131071 5 (0, 0, wit39)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact chunk33
  · exact chunk38

private def wit40 : List Nat := [
  0x4b02255aec099657, 0x50b400e5201024, 0x2f66044a048067ef, 0x32010161546bc4a0, 0xb4804000003c480, 0x235401023542a000, 0x20001d2a12a81020, 0x4f58016edde01108,
  0x60409c5820500011, 0x205a00413c02d48c, 0x19249e0203c48b, 0x201e3c0005a48600, 0x95ead00d4d816a0, 0x10034a20d15532e, 0x5200813a04ea000d, 0x2c14300051816351,
  0x1024820005200481, 0x16a45af4000590, 0xc00216e0501c601, 0x2005a9401102e, 0x2c1cbc7c7408e7ae, 0x12b288fc001510, 0x45801802b16a98ae, 0x602c8010958c9002,
  0xf602224fc280780, 0x208c80000139000c, 0x3118320401224605, 0xf8008000000010f, 0x40048000000002, 0x2913804a90180094, 0x4d2b832a0028840d, 0x2b840922b500e,
  0x8138040c5b44880, 0xc05080e8b800ae, 0x44400200428d6044, 0x1003c314010400e, 0xe0001626121032d, 0x5080007ced401620, 0x529eb1612c08204c, 0x2c00a9045,
  0xe50016430011020, 0x400302c4c0008d, 0xf808032d1e001a0, 0xec00000d0ac5433, 0x348004041e3a00f, 0x20498100b0030400, 0x65a800010200761, 0x2d1c21a600080201,
  0x5c0419cd22bc006, 0x96480b302380720, 0x6004003a0da0d300, 0x4026480400098541, 0x469ac458e4102140, 0x2928b4325a349000, 0x6000158e00b04a4, 0x2e802c40d0c94040,
  0x115b9b000003428d, 0xe58300000009008, 0x40000820e061402a, 0x50a1b800853864d1, 0x232000529462e, 0x11580004940806b0, 0x30e992b40108389, 0x20242c8804100000,
  0xf0e357528044027, 0xe010a85d40060, 0x409c02c4c31700, 0x6000024e00004620, 0x464ad00260e248d2, 0x2718998a00000388, 0x400ca800b5300140, 0x20011040e484c040,
  0xd3500a540c28d, 0xec0545201642781, 0x316061045080, 0xb00208c0403c00c, 0xa1cb05860039012, 0x71c2c0001e243e0, 0x508ca3e10185600, 0x12000070000060,
  0x40000164d16c08a1, 0x2042264ab403e628, 0x29018220112014cb, 0x21dea40401a067c0, 0x205fb25a0400300e, 0x11c0100048057c0, 0x4a5282300043022f, 0x60410300b124c820,
  0xf623904118044a0, 0xf633c0c02480200, 0x28c0012b01b0000d, 0x56be1cc50ce6a0, 0xd54364a0c1003ad, 0x279e343c000b1932, 0x3040040092c00000, 0x92c24880021402c,
  0x54e810801a48400, 0xa0ac80006028600, 0x45a0a0000401c029, 0x2558a20128001620, 0x2d00006002000280, 0x52d86890124300, 0x2a809e02a5140001, 0x2800417e008a07a0,
  0xf54a00245c0122e, 0x4152161200a1612, 0x40011047009d600, 0x1424bc0246124000, 0x29200002c011d6e0, 0x4760096a092a2728, 0x2a0e0c2098082091, 0x130c01740c128380,
  0xf002904b604100b, 0xb58a14901640780, 0x16825b0000400d, 0x3258002f398877a8, 0x1d3f02f60382a6, 0x2f16b29800000404, 0x800d4182406, 0x3540250265f43460,
  0x40230418056a5960, 0x601c81023c0b000c, 0x41300cf4d02320, 0x2048c7682693f025, 0x304a040cd700, 0x31db026005c38603, 0x1181817100000024, 0xe652f0400403029,
  0x460183516b1060, 0x160012a009f025, 0x200a3b080003e780, 0xce155a09b80280, 0x219a9687028c59c0, 0x2000af00e0124612, 0x2252d50000003010, 0x20422c000142f08b,
  0xd42c64b6c000040, 0x7560000d1c240e0, 0x2b009068600bb500, 0x200180a059001c0, 0x2041166000004900, 0x4c101701212d82f, 0x121000001a0000d, 0x88e440085985015,
  0x30000052f40ae00c, 0x40163a04084009, 0x621808862041020, 0x2f0000600000c420, 0x6000003800022780, 0x840349209502232, 0x664bb00b4007000, 0x40c000007000006b,
  0x256044300c0956a0, 0x804610102020, 0x351725280000100f, 0x5b801c006014cd, 0x2c00ad0248000020, 0x404001087000f221, 0x94c023a04001736, 0x8c319308080281,
  0x615e2e0000604001, 0x1224000908002e, 0x7e0222ca1ace780, 0x5a3a32f00a4000, 0x29528000001be408, 0x40500488058bc808, 0x609c0000c1280000, 0x6f62a4001180148e,
  0xd00b141200b0040, 0x60c031380461d02d, 0x60873c82d12857c0, 0x912c47805a26480, 0x921816305bb63e0, 0x2b000078f602402c, 0x4006860204002, 0x89a04000c03c820,
  0x2f5a0000f8001020, 0x2c40820212329332, 0xca00d090018080a, 0x3240810064091009, 0x9400008080b4093, 0x14c3bd0200ea4009, 0x21209d0208018221, 0x24a0200004023,
  0x1566000010a04680, 0x940000011380080, 0x280001408460, 0x2ab008c020749, 0x26c80008d6880000, 0x41327800115031, 0x2054bd0231a016a0, 0x1a387a60116050,
  0xd164060900013b2, 0x201ea65d1401d020, 0x3016002cc0280330, 0xc65060000a19229, 0x800b002e55b5060, 0x299a2d620419d02b, 0x4b1838001000000a, 0x2e9e816801aba040,
  0x3156b14331680048, 0x27001f00501854b0, 0x606824791044f800, 0xc0c57000004220, 0x11018088a5246000, 0x663320400402001, 0x2c418173240198a0, 0x29de011b000c1a8b,
  0xd280102b9fad000, 0x20000008d4a01060, 0x2c000070000390af, 0x85d18871409f006, 0x1e830210021700, 0xccc2abc014000, 0xb12260005c80280, 0x205a154ac50cc080,
  0x60143040066007b1, 0x15409e62010b4080, 0x135b0100418bb7a7, 0x1200142ece81021, 0xe5f9d0001624000, 0x105e3b02c003418c, 0x81a426e0009b030, 0x40800000314908,
  0xe8110009124a4d0, 0x959bd8280037000, 0x7000860e4a00003, 0x5c386210024000, 0x48c76c1002604c, 0x4000100afc0be000, 0x2800a14e0dc04700, 0x2d24a66211280000,
  0xc1a815b04081120, 0x75e080075e08314, 0x20065104d8003000, 0x205ca404802005a9, 0x9138222040a8687, 0x81e264e002004ab, 0x160058f0000007, 0x3092015a0808088f,
  0xf008002e001c284, 0xe16011
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk40 : Refuted (1120639702477855260672, 699628868817388414763, [73, 127, 191, 751, 3061, 8191, 20983], 20983, 5) :=
  refuted_of_verify (fr := []) (by simp) (by decide +kernel : (verify [] 64 1120639702477855260672 699628868817388414763 [73, 127, 191, 751, 3061, 8191, 20983] 20983 5 (0, 0, wit40)).isSome = true)

private def wit41 : List Nat := [
  0x88241724549e938, 0x20c11002a5400100, 0x11001300824bcb64, 0xd5c9c060110000f, 0x120038a324014009, 0x2650389880022000, 0x29008122f1e00029, 0xc42be90860a500f,
  0x4f0010f0180887, 0x100802604012, 0x201a456c010c0003, 0xe4e0300880007e0, 0x41c0c478b4c0050d, 0x600355c7128018c, 0x134010518c080029, 0x4978d1a8052b,
  0xf408f000c942020, 0x3033658080c57c0, 0x900c164000206c0, 0x2027b8020454c000, 0xc06917a60001069, 0x43e48d0941008000, 0x31000160e1635020, 0x206000589d001,
  0x5c0189204ad868e, 0x932f840c01a020, 0x4d010070f5659900, 0x4a80370060000000, 0x6c1b490101e0100d, 0xf60c498000023a0, 0xb6f450600c0300e, 0x2bc78170f6200000,
  0x5102240050c80000, 0x2016cd62f000002d, 0x440e31329c031620, 0x2712013a00000093, 0x200b0038640b5060, 0x11c034201001968e, 0xf0cbc090243440a, 0x300c5838090,
  0x40cbc82d1a01703, 0x20c02460b8cb3000, 0x54881a0d80285c0, 0x410a35000002662d, 0x503068b00c8004, 0x1003c0000189212, 0x20003c00ec0085a8, 0x6150af2438682,
  0x2c140003d00f, 0x33402800c1884009, 0x611e38000003c720, 0x5b800000c2000d, 0xf12806001d31700, 0x14528ce9c81120, 0x30012c01000, 0x2a96a45a0001500a,
  0xc0040101481520, 0x180321835689, 0x20922402f8101000, 0x164100680163e96e, 0x274781090648202b, 0x6900000204100000, 0x2f40810000881027, 0x31670000240b1a60,
  0x114000582d1c0, 0x2f010202056a4580, 0x49520002f803c004, 0x30220103300a4920, 0x262682080e082049, 0x4480781003e000, 0xc80098200104006, 0x300e1404096,
  0x5481803b6c080004, 0x331a844add7017d7, 0xe0eb09304c00008, 0xa1e5700b810028e, 0x22000002f0021020, 0xb400038c002d00c, 0x1040004a0825580, 0x95884148000022f,
  0x2040a208c105450c, 0x1003c809c021010, 0xf009c38688b400e, 0x56044a28000027, 0x4f01801125300480, 0x100204368282601, 0x41040038c0029007, 0x1648067a94002640,
  0x3112408000808000, 0x600a420071635608, 0x4e261b40091000, 0x650003274001409, 0x301800100000680, 0x6180007801980406, 0x1400c0200400020, 0x20c0c8250c0817b1,
  0x200020a125e440cf, 0xb40020020019020, 0x4018023ad049d135, 0x100020200184040, 0x20960200928bd50d, 0x12819c03020, 0x2a5b00054c0004d1, 0x2044b90624007910,
  0x2a014a09100003, 0x2d00001844582696, 0x285e0172005801ac, 0x101256805d34232, 0x35611888003c003, 0x2000057008400180, 0x100347601e289cf, 0x1500006c000b062c,
  0x8163800094a5b0e, 0x880000e094bc000, 0x326c814a96400040, 0x281f450000f417b1, 0x2001200220100000, 0x3800c02a9882012, 0xf018008c40003c0, 0x1040805b31a85689,
  0x25e0010f0181807, 0x2a424c000803c000, 0x2040000480000600, 0xd1a4100016cc6a0, 0x1260052f8000080, 0x20000002800b002a, 0x8dbe70a1882024, 0x41000915082240,
  0x402c3d020003d580, 0x71c806a86489787, 0x341e810011000060, 0x9800042c2888787, 0x4016a7020000102c, 0x305e0200856b8020, 0x42df2200007804e0, 0xb20c50801e88000,
  0x2300a0872df906a0, 0x2240605000000, 0x840a54a0028000b, 0xc0219010044986, 0x10080925000000a, 0x1b98005582f035, 0x2058150130c00000, 0x1f265af0200704,
  0x4a022546540bd520, 0x20009438014a078a, 0x20130300bd62b8e0, 0x900033924025009, 0xb26ca4409a2704c, 0x4000001001cd0000, 0x315881040003104e, 0x803100e1ca67e0,
  0x201a00060188070e, 0x140003802497880, 0xc5170229b00505, 0xa90001f24100, 0xd400056e2150000, 0x1e2406010c450c, 0x1008020d6020009, 0x2048067a0488052f,
  0x803389a04094089, 0x9800d2800087, 0xa00600169b060, 0xb5e0084040205b2, 0x21003d004600000d, 0xf800e096120604d, 0x40e0000808082020, 0x3420bc02c5e39045,
  0x20cbc834acc9005, 0x614810210090020, 0x6000044290031620, 0x80280205f02040, 0x100c004002630000, 0x1680b2026c13d980, 0x1d3e000002660f, 0x40073a3ef6681600,
  0x3001191a0404d100, 0x600000300001d800, 0x2027e303000
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk41 : Refuted (140079962809731907584, 87457776433684878803, [43, 61, 73, 127, 191, 751, 3061, 8191], 8191, 5) := by
  refine refuted_of_verify (fr := [(280159925619463815168, 174904875565888414073, [43, 61, 73, 127, 191, 751, 3061, 16381], 16381, 5), (280159925619463815168, 174906119389165282913, [43, 61, 191, 751, 3061, 8191, 18541], 18541, 5), (36721121770794361181700096, 22924876737325137478167947, [43, 73, 191, 751, 3061, 8191, 15493, 131071], 131071, 5), (71720940958582736683008, 44776947800006761473713, [43, 73, 127, 191, 751, 3061, 8191, 31231], 31231, 5), (293768974166354889453600768, 183399895868900022094635107, [61, 127, 191, 751, 3061, 8191, 50221, 131071], 131071, 5), (1120639702477855260672, 699628868817388414763, [73, 127, 191, 751, 3061, 8191, 20983], 20983, 5)]) ?_ (by decide +kernel : (verify [(280159925619463815168, 174904875565888414073, [43, 61, 73, 127, 191, 751, 3061, 16381], 16381, 5), (280159925619463815168, 174906119389165282913, [43, 61, 191, 751, 3061, 8191, 18541], 18541, 5), (36721121770794361181700096, 22924876737325137478167947, [43, 73, 191, 751, 3061, 8191, 15493, 131071], 131071, 5), (71720940958582736683008, 44776947800006761473713, [43, 73, 127, 191, 751, 3061, 8191, 31231], 31231, 5), (293768974166354889453600768, 183399895868900022094635107, [61, 127, 191, 751, 3061, 8191, 50221, 131071], 131071, 5), (1120639702477855260672, 699628868817388414763, [73, 127, 191, 751, 3061, 8191, 20983], 20983, 5)] 64 140079962809731907584 87457776433684878803 [43, 61, 73, 127, 191, 751, 3061, 8191] 8191 5 (0, 0, wit41)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk39
  · exact chunk40

private def wit42 : List Nat := [
  0x235e3c8086601856, 0x4964393a04a0002c, 0x11cd9033001004b, 0x103c3965200000, 0x265e0200055b6700, 0x60000366050bc00c, 0xf1a187920e8102e, 0x6023c40005215020,
  0x1428cc0201a01008, 0x30004e88027, 0x804390100001032, 0x6080b142d6e40000, 0x2dc00802c1a80004, 0x1000980000894040, 0x660080400580056d, 0x1826825ec458a,
  0x81a800b1b0302d, 0x5a8568004215e0, 0x4fb058060c099800, 0xe573904702a12c1, 0x2000a15b38600000, 0x180178c00b1066, 0x2c5c2b0111c04300, 0x28e801070500000,
  0x57800265709000, 0x41270306c0021280, 0x30209cc0005, 0x20400434040b43aa, 0x96260a93a7804a0, 0x2018359000c82000, 0x201201200528000f, 0x2f80000001635348,
  0x429f3c8204080020, 0x2000000401615631, 0x2f4300048a003320, 0x12c0b85684045460, 0x2c6dd50070008000, 0xc03792fa400000, 0x58380004100a20, 0x41c440200080111,
  0x60c03c0002003040, 0x4022000310000015, 0x1003c0005898020, 0x46980000c1303011, 0x27408c36b00a5420, 0x403c4a88a00020, 0x2006004021c3906c, 0x20811112f8082090,
  0x86015830cc3380, 0x8e4b90078048684, 0x2300202ac1e5860d, 0x22003d000c0ac02a, 0x2640d293400006a7, 0x1140000065c80029, 0x808068200867ce, 0x40097c01029095,
  0x9302120c0000, 0xc1036ee1e32090, 0xc03864b1a3a82f, 0x764010a014b5720, 0x1688980008b80e, 0x8102d58ac005, 0x14a1448d1e19480, 0x334000580dab1000,
  0x204a8702b043c00f, 0xd68d704212515a8, 0x818470020480888, 0x2c2280000c04060e, 0xf4000400424d687, 0x20028141092322a0, 0x1300b40a000057b0, 0x4040090005b396a5,
  0x1e4c02005000ab, 0x3090c402080207af, 0x816a4480001912f, 0xf0580791058010f, 0x3200c50004000091, 0x2500949600ac128, 0x40024418458321e0, 0x250d49890034020,
  0x8000000b5600, 0xc61040003c731, 0x1000002c05821a00, 0x4000020404e00686, 0xe01900000152d, 0x208e4092000999e0, 0x20848004a0bc000, 0x424a00040204a000,
  0x2f44522095609432, 0x811000003c5ac, 0x2a52497094a02000, 0x2ec04100b1e02200, 0x941805316680020, 0x5232047453300b, 0x712103040580060a, 0x45c102071a2b8288,
  0x321640500c430006, 0x802000c1285ae, 0x25152688a8f4d040, 0x609a8070fc024780, 0x2040225f5402b032, 0x9860122a2882600, 0x3b2000000d220, 0x15008102f5e42673,
  0x3000c5400180241, 0xf12800801e22000, 0x1c4086300080, 0xa5024, 0x201240a0040a4b19, 0x2f26213821200007, 0x4a010069a0042c, 0x22c0000059a1033,
  0x10064080001, 0x525e9a0005d813af, 0x31e0050b4600002, 0xf10cc21212006a0, 0x85c2800018a112f, 0x2d00b42800037020, 0x480a0200000020, 0x144732050a5023,
  0x20c0c90200080682, 0x2d330245e096a8, 0x110000000018030b, 0x201201880002802a, 0x1501020001900980, 0x105c005805e2878e, 0xc85807e000005ac, 0x404c4527121c000,
  0x40b1687c9bc000, 0x2b000700b5a0010c, 0xf442400398b9052, 0x42c081381003c4b1, 0x2157800801e48008, 0x5c802290082a09, 0x818002a1500a8c, 0x20020e242c48a,
  0x418257240001600, 0x95d032220000580, 0x8e9498d10006a0, 0x15010002400034a0, 0xeb474018002a7, 0x40300001635600, 0xc010940211c109, 0x14000600800604,
  0x268a3c7a99e81280, 0x1140002b49600020, 0x42240601c08008, 0x18003000002068, 0x5003000000302ac, 0x94050000000852f, 0xc12b9200568040b, 0x401c30427aa80001,
  0x20440079410aa060, 0x25c02854010b402e, 0x121e0040944a84b2, 0x111b0088c000202e, 0x2d263400000005c0, 0x2b1002300043c883, 0x1a015c19101600, 0x4a00154c940965b7,
  0x20000250048b5009, 0x2040080010443aa0, 0x60000100d4002020, 0x2bc0ae700000002d, 0xacc50004b80620, 0x42807808202060, 0x4800000528c980, 0x2f0000490648166e,
  0x6980bc0251880001, 0x400120001b400a, 0x10100119ce720, 0x1004400240020, 0x314318007040, 0x6c400238040bd880, 0xcea40050080000, 0x626294040c09c02a,
  0x2043370010053220, 0x20003800013c052c, 0x60
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk42 : Refuted (17099604835172352, 10677301481343533, [43, 61, 73, 127, 191, 751, 3061], 3061, 5) := by
  refine refuted_of_verify (fr := [(34199209670344704, 21351114788403713, [43, 61, 73, 127, 191, 751, 6121], 6121, 5), (286883763834330946732032, 179101480401950318855303, [61, 73, 127, 191, 751, 3061, 5503, 131071], 131071, 5), (140079962809731907584, 87457776433684878803, [43, 61, 73, 127, 191, 751, 3061, 8191], 8191, 5)]) ?_ (by decide +kernel : (verify [(34199209670344704, 21351114788403713, [43, 61, 73, 127, 191, 751, 6121], 6121, 5), (286883763834330946732032, 179101480401950318855303, [61, 73, 127, 191, 751, 3061, 5503, 131071], 131071, 5), (140079962809731907584, 87457776433684878803, [43, 61, 73, 127, 191, 751, 3061, 8191], 8191, 5)] 64 17099604835172352 10677301481343533 [43, 61, 73, 127, 191, 751, 3061] 3061 5 (0, 0, wit42)).isSome = true)
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact chunk1
  · exact chunk5
  · exact chunk41

private theorem root_refuted : Refuted (17099604835172352, 10677301481343533, [43, 61, 73, 127, 191, 751, 3061], 3061, 5) := chunk42

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H2 :=
  H2_of_refuted root_refuted

end
end ExactChunked

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H2 :=
  ExactChunked.solution
