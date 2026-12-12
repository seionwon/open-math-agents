import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Step `OeisA247824.conjecture_2.R2.H3.R1.H2.R1.H2`: backward rank traps for slopes
`k = 21` and `k = 22` of `OeisA247824.conjecture_2`.

Credit: `@seionwon` (step stub and reduction), `@dreadloop` (R2.H3.R1.H2.R1 split),
`@Wrosoly` (backward rank-trap architecture), `@tharunekam` (prime-count certificates),
`@tushargupta-hy` (segmented sieve, bitmask Mobius decomposition, `WordMid`, `Mid64`,
upstream PR #188865), `@VestigeClub` (endpoint reduction for the counterexample found by
Khai-Hoan Nguyen-Dang), `@connoranderson`.

Proof overview (three certified phases, 566 steps for `k = 21`, 628 steps for `k = 22`,
both well within the 850-step budget):
1. Analytic Chebyshev-LP upper bound (`L = 27720, R = 90, D = 58`,
   `psi(x) <= 1.04157*x + 100*(log(x+2)+2)^2`, Abel summation + 15-bit certified exp table):
   150 certified steps drive `b` from `1748116320731` down to `444696778` (`k = 21`) and
   `1185161875` (`k = 22`).
2. Batched decoupled-`(D = 100, y = 7999)` LMO + exact odd-indexed `P2` upper bound
   (`pi(x) <= pi(7999) + Phi(x, 8000) - 1 - P2(x, 7999)` unconditionally) using a
   bit-spreading 16-bit prefix-sum table (`Spread16`, `B = 12, S = 4096`) for `P2`, 64-bit
   SWAR popcount (`Swar64`) across 5 geometric stages up to `A = 134217728` for `Phi`, and
   `30030`-wheel skipping (`phi(30030) = 5760`): 168 exact points drive `b` in 215 steps
   (`k = 21`) and 282 steps (`k = 22`) down to `187929926` and `474994211`, plus both exact
   fixed-point anchors `3921524170` (`pi = 186410819`) and `10425583477` (`pi = 473516561`).
3. Single-Nat composite-mask segmented sieve (`Helpers.sieveSmart`, `S = 16777216` odd numbers,
   33.554M integers) + `Swar64.rank2` above each exact anchor: 201 steps (`k = 21`) and 196
   steps (`k = 22`) reach the exact targets `186410819` and `473516561`.
-/

namespace Zone1

open Finset Real ArithmeticFunction Chebyshev

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

def Lcheb : ℕ := 27720
def Rcheb : ℕ := 90
def Dcheb : ℕ := 58

def posTerms : List (ℕ × ℕ) := [
  (1, 58), (6, 58), (10, 58), (15, 58), (21, 58), (22, 58), (28, 58), (35, 58),
  (36, 58), (55, 58), (60, 58), (88, 58), (90, 58), (99, 116), (120, 58), (126, 174),
  (154, 58), (168, 58), (210, 290), (220, 232), (264, 100), (280, 26), (315, 58), (330, 232),
  (396, 63), (462, 106), (495, 116), (504, 100), (693, 174), (770, 121), (924, 36), (1155, 48),
  (1260, 274), (1848, 48), (2520, 74), (2772, 103), (3080, 77), (4620, 160), (6930, 199)
]

def negTerms : List (ℕ × ℕ) := [
  (2, 58), (3, 58), (5, 58), (7, 58), (11, 58), (18, 58), (20, 58), (24, 58),
  (30, 116), (42, 58), (44, 58), (63, 58), (70, 58), (84, 58), (105, 174), (110, 174),
  (132, 58), (165, 58), (180, 116), (198, 174), (231, 116), (252, 216), (308, 142), (360, 58),
  (385, 121), (420, 58), (440, 116), (616, 32), (630, 232), (660, 74), (792, 47), (840, 84),
  (990, 174), (1320, 116), (1386, 100), (1540, 106), (1980, 10), (2310, 328), (3465, 159), (3960, 11),
  (5544, 120), (9240, 57), (13860, 554), (27720, 278)
]

def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * B ^ i

theorem pack_lt {B n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) :
    pack B f n < B ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ]
    have h1 := Nat.mul_le_mul_right (B ^ n) (show f n + 1 ≤ B from hf n (by omega))
    have h2 := ih (fun i hi => hf i (by omega))
    nlinarith

theorem pack_add {B n : ℕ} (f g : ℕ → ℕ) :
    pack B f n + pack B g n = pack B (fun i => f i + g i) n := by
  simp only [pack, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem pack_mul_const {B n : ℕ} (c : ℕ) (f : ℕ → ℕ) :
    c * pack B f n = pack B (fun i => c * f i) n := by
  simp only [pack, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n + 1) = f 0 + B * pack B (fun j => f (j + 1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_comm, mul_assoc, add_comm]

theorem pack_field {B n : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) {i : ℕ} (hi : i < n) :
    pack B f n / B ^ i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun j hj => hf (j + 1) (by omega)) (by omega)

theorem geom_div_eq_sum {B n : ℕ} (hB : 2 ≤ B) :
    (B ^ n - 1) / (B - 1) = ∑ i ∈ range n, B ^ i := by
  have hmul : (B - 1) * (∑ i ∈ range n, B ^ i) = B ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      have h1 : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have h2 : (B - 1) * B ^ n + B ^ n = B ^ n * B := by
        rw [mul_comm (B ^ n) B, ← add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

theorem prefix_pack (B : ℕ) {n : ℕ} (f : ℕ → ℕ) :
    pack B f n * pack B (fun _ => 1) n ≡ pack B (fun i => ∑ j ∈ range (i + 1), f j) n [MOD B ^ n] := by
  induction n generalizing f with
  | zero => simp [pack, Nat.ModEq]
  | succ n ih =>
    have hpre : ∀ i, ∑ j ∈ range (i + 1 + 1), f j = f 0 + ∑ j ∈ range (i + 1), f (j + 1) := by
      intro i; rw [sum_range_succ']; ring
    have hrhs : pack B (fun i => ∑ j ∈ range (i + 1), f j) (n + 1) =
        f 0 * pack B (fun _ => 1) (n + 1) + B * pack B (fun i => ∑ j ∈ range (i + 1), f (j + 1)) n := by
      rw [pack_head]
      simp only [hpre, pack, add_mul, sum_add_distrib, ← mul_sum, one_mul]
      rw [sum_range_succ' (f := fun i => B ^ i)]
      simp only [pow_succ, ← sum_mul, pow_zero, Nat.zero_add, sum_range_one]
      ring
    rw [hrhs, pack_head B f n, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h1 := (ih (fun j => f (j + 1))).mul_left' B
    rw [← pow_succ'] at h1
    refine Nat.ModEq.trans ?_ h1
    have hrep : pack B (fun _ => 1) (n + 1) = pack B (fun _ => 1) n + B ^ n := by
      unfold pack; rw [sum_range_succ]; simp
    rw [hrep, mul_add, mul_add]
    have hmul : B * (pack B (fun j => f (j + 1)) n * B ^ n) =
        pack B (fun j => f (j + 1)) n * B ^ (n + 1) := by rw [pow_succ']; ring
    rw [hmul]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))

-- Closed-form O(1) geometric-series bitmasks (0.9s kernel check!)
def M24L : ℕ := Nat.shiftLeft 1 (Nat.mul 24 Lcheb)
def mask24L : ℕ := Nat.sub M24L 1

theorem M24L_eq : M24L = (2 ^ 24) ^ Lcheb := by
  unfold M24L; change 1 <<< (24 * Lcheb) = _; rw [Nat.shiftLeft_eq, one_mul, pow_mul]

def termMask (mask d : ℕ) : ℕ :=
  Nat.sub (Nat.div mask (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 d)) 1)) 1

def buildDiff (mask : ℕ) (ts : List (ℕ × ℕ)) : ℕ :=
  ts.foldl (fun acc p => Nat.add acc (Nat.mul p.2 (termMask mask p.1))) 0

def rep24L (mask : ℕ) : ℕ :=
  Nat.div mask (Nat.sub (Nat.shiftLeft 1 24) 1)

def lbPack : ℕ :=
  Nat.mul Dcheb (Nat.sub (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 Rcheb)) 1) (Nat.sub (Nat.shiftLeft 1 24) 1)) 1)

def checkChebSWAR (mask r : ℕ) : Bool :=
  let sPos := Nat.land (Nat.mul (buildDiff mask posTerms) r) mask
  let sNeg := Nat.land (Nat.mul (buildDiff mask negTerms) r) mask
  let bias := Nat.mul (Nat.pow 2 23) r
  let diff := Nat.sub (Nat.add sPos bias) (Nat.add sNeg lbPack)
  Nat.beq (Nat.land diff bias) bias

theorem cheb_swar_ok : checkChebSWAR mask24L (rep24L mask24L) = true := by decide +kernel

theorem land_mask24L (x : ℕ) : Nat.land x mask24L = x % (2 ^ 24) ^ Lcheb := by
  unfold mask24L
  rw [M24L_eq, ← pow_mul]
  generalize 24 * Lcheb = N
  exact Nat.and_two_pow_sub_one_eq_mod x N

def sumDivFloor (ts : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (ts.map (fun p => p.2 * (k / p.1))).sum

theorem card_multiples_Icc (d k : ℕ) (hd : 0 < d) :
    ∑ j ∈ range (k + 1), (if 0 < j ∧ d ∣ j then 1 else 0) = k / d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ∣ k + 1
    · rw [if_pos ⟨by omega, h⟩]
      obtain ⟨m, hm⟩ := h
      have h1 : (k + 1) / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd]
      have hm1 : 1 ≤ m := by rcases m with _ | m <;> [simp at hm; omega]
      have hdm : d * m = d * (m - 1) + d := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.mul_succ]
      have hk : k = d * (m - 1) + (d - 1) := by omega
      have h2 : k / d = m - 1 := by
        rw [hk, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
      omega
    · rw [if_neg (by intro hc; exact h hc.2)]
      have : (k + 1) / d = k / d := by
        have hmod := Nat.div_add_mod k d
        have hlt : k % d < d := Nat.mod_lt k hd
        have hne : k % d + 1 ≠ d := by
          intro heq
          apply h
          refine ⟨k / d + 1, ?_⟩
          rw [Nat.mul_succ]; omega
        have hlt2 : k % d + 1 < d := by omega
        have hk1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
        rw [hk1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt2, add_zero]
      omega

theorem termMask_eq {d : ℕ} (hd : d ∣ Lcheb) :
    termMask mask24L d = pack (2 ^ 24) (fun i => if 0 < i ∧ d ∣ i then 1 else 0) Lcheb := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  set q := Lcheb / d
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd (by decide) hd) hdpos
  have hdq : d * q = Lcheb := Nat.mul_div_cancel' hd
  have hB : 2 ≤ (2 ^ 24) ^ d := by
    calc 2 ≤ 2 ^ 24 := by decide
      _ = (2 ^ 24) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ 24) ^ d := Nat.pow_le_pow_right (by decide) hdpos
  unfold termMask
  rw [nat_sub_eq, nat_div_eq, nat_sub_eq]
  have hden : Nat.shiftLeft 1 (Nat.mul 24 d) = (2 ^ 24) ^ d := by
    change 1 <<< (24 * d) = _; rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  have hnum : mask24L = ((2 ^ 24) ^ d) ^ q - 1 := by
    unfold mask24L; rw [nat_sub_eq, M24L_eq, ← pow_mul (2 ^ 24) d q, hdq]
  rw [hden, hnum, geom_div_eq_sum hB]
  have hsplit : ∑ j ∈ range q, ((2 ^ 24) ^ d) ^ j = 1 + ∑ j ∈ range (q - 1), (2 ^ 24) ^ (d * (j + 1)) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega]
    rw [sum_range_succ', pow_zero, add_comm]
    congr 1
    refine sum_congr rfl fun j _ => by rw [← pow_mul]
  rw [hsplit, Nat.add_sub_cancel_left]
  unfold pack
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => i / d - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    obtain ⟨hiL, hi0, ⟨m, rfl⟩⟩ := hi
    have hm1 : 1 ≤ m := by rcases m with _ | m <;> [simp at hi0; omega]
    rw [Nat.mul_div_cancel_left m hdpos]
    have hmq : m < q := by nlinarith
    omega
  · intro a ha b hb h
    simp only [mem_filter, mem_range] at ha hb
    obtain ⟨_, ha0, ⟨m1, rfl⟩⟩ := ha
    obtain ⟨_, hb0, ⟨m2, rfl⟩⟩ := hb
    have hm1 : 1 ≤ m1 := by rcases m1 with _ | m1 <;> [simp at ha0; omega]
    have hm2 : 1 ≤ m2 := by rcases m2 with _ | m2 <;> [simp at hb0; omega]
    rw [Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos] at h
    have : m1 = m2 := by omega
    rw [this]
  · intro j hj
    simp only [mem_range] at hj
    refine ⟨d * (j + 1), ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨?_, Nat.mul_pos hdpos (by omega), dvd_mul_right d _⟩
      have : j + 1 < q := by omega
      nlinarith
    · rw [Nat.mul_div_cancel_left _ hdpos]; omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨_, hi0, ⟨m, rfl⟩⟩ := hi
    have hm1 : 1 ≤ m := by rcases m with _ | m <;> [simp at hi0; omega]
    rw [Nat.mul_div_cancel_left _ hdpos, show m - 1 + 1 = m by omega]

theorem buildDiff_eq_gen (mask L : ℕ) (ts : List (ℕ × ℕ))
    (ht : ∀ p ∈ ts, termMask mask p.1 = pack (2 ^ 24) (fun i => if 0 < i ∧ p.1 ∣ i then 1 else 0) L) :
    buildDiff mask ts = pack (2 ^ 24) (fun i => (ts.map (fun p => if 0 < i ∧ p.1 ∣ i then p.2 else 0)).sum) L := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (f0 : ℕ → ℕ),
      (∀ p ∈ l, termMask mask p.1 = pack (2 ^ 24) (fun i => if 0 < i ∧ p.1 ∣ i then 1 else 0) L) →
      l.foldl (fun acc p => Nat.add acc (Nat.mul p.2 (termMask mask p.1))) (pack (2 ^ 24) f0 L) =
        pack (2 ^ 24) (fun i => f0 i + (l.map (fun p => if 0 < i ∧ p.1 ∣ i then p.2 else 0)).sum) L := by
    intro l
    induction l with
    | nil => intro f0 _; simp [pack]
    | cons p rest ih =>
      intro f0 hp
      have htm := hp p (by simp)
      simp only [List.foldl_cons]
      have hstep : Nat.add (pack (2 ^ 24) f0 L) (Nat.mul p.2 (termMask mask p.1)) =
          pack (2 ^ 24) (fun i => f0 i + if 0 < i ∧ p.1 ∣ i then p.2 else 0) L := by
        rw [nat_add_eq, nat_mul_eq, htm, pack_mul_const, pack_add]
        unfold pack
        refine sum_congr rfl fun i _ => ?_
        dsimp only
        split_ifs <;> simp
      rw [hstep, ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
      unfold pack
      refine sum_congr rfl fun i _ => ?_
      dsimp only; simp [add_assoc]
  have h := hfold ts (fun _ => 0) ht
  have h0 : pack (2 ^ 24) (fun _ => 0) L = 0 := by simp [pack]
  rw [h0] at h
  unfold buildDiff
  rw [h]
  unfold pack
  refine sum_congr rfl fun i _ => by dsimp only; simp

theorem buildDiff_eq (ts : List (ℕ × ℕ)) (hdvd : ∀ p ∈ ts, p.1 ∣ Lcheb) :
    buildDiff mask24L ts = pack (2 ^ 24) (fun i => (ts.map (fun p => if 0 < i ∧ p.1 ∣ i then p.2 else 0)).sum) Lcheb :=
  buildDiff_eq_gen mask24L Lcheb ts (fun p hp => termMask_eq (hdvd p hp))

theorem rep24L_eq : rep24L mask24L = pack (2 ^ 24) (fun _ => 1) Lcheb := by
  unfold rep24L
  rw [nat_div_eq, nat_sub_eq]
  have hden : Nat.shiftLeft 1 24 = 2 ^ 24 := rfl
  have hnum : mask24L = (2 ^ 24) ^ Lcheb - 1 := by unfold mask24L; rw [nat_sub_eq, M24L_eq]
  rw [hden, hnum, geom_div_eq_sum (by decide)]
  unfold pack; refine sum_congr rfl fun _ _ => by ring

theorem lbPack_eq : lbPack = pack (2 ^ 24) (fun k => if 1 ≤ k ∧ k < Rcheb then Dcheb else 0) Lcheb := by
  unfold lbPack
  rw [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_sub_eq, nat_sub_eq]
  have hden : Nat.shiftLeft 1 24 = 2 ^ 24 := rfl
  have hnum : Nat.shiftLeft 1 (Nat.mul 24 Rcheb) = (2 ^ 24) ^ Rcheb := by
    change 1 <<< (24 * Rcheb) = _; rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [hden, hnum, geom_div_eq_sum (by decide)]
  have hsplit : ∑ i ∈ range Rcheb, (2 ^ 24) ^ i = 1 + ∑ i ∈ Ico 1 Rcheb, (2 ^ 24) ^ i := by
    have : Rcheb = 1 + (Rcheb - 1) := by decide
    conv_lhs => rw [this, sum_range_add]
    simp only [sum_range_one, pow_zero]
    apply congrArg (1 + ·)
    refine sum_bij (fun j _ => 1 + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Ico] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; exact ⟨i - 1, by omega, by omega⟩
    · intro _ _; rfl
  rw [hsplit, Nat.add_sub_cancel_left, mul_sum]
  unfold pack
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  have hset : (range Lcheb).filter (fun i => 1 ≤ i ∧ i < Rcheb) = Ico 1 Rcheb := by
    have hRL : Rcheb ≤ Lcheb := by decide
    ext i; simp only [mem_filter, mem_range, mem_Ico]; constructor <;> intro h <;> omega
  rw [hset]

theorem cheb_ineq_period (k : ℕ) (hk : k < Lcheb) :
    sumDivFloor negTerms k + (if 1 ≤ k ∧ k < Rcheb then Dcheb else 0) ≤ sumDivFloor posTerms k := by
  have hpos_dvd : ∀ p ∈ posTerms, p.1 ∣ Lcheb := by decide
  have hneg_dvd : ∀ p ∈ negTerms, p.1 ∣ Lcheb := by decide
  have hpos_d : ∀ p ∈ posTerms, 0 < p.1 := by decide
  have hneg_d : ∀ p ∈ negTerms, 0 < p.1 := by decide
  have hsum_pre : ∀ (ts : List (ℕ × ℕ)), (∀ p ∈ ts, 0 < p.1) → ∀ i,
      ∑ j ∈ range (i + 1), (ts.map (fun p => if 0 < j ∧ p.1 ∣ j then p.2 else 0)).sum = sumDivFloor ts i := by
    intro ts hts i
    induction ts with
    | nil => simp [sumDivFloor]
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, sumDivFloor] at ih ⊢
      rw [sum_add_distrib, ih (fun q hq => hts q (List.mem_cons_of_mem _ hq))]
      congr 1
      have := card_multiples_Icc p.1 i (hts p (by simp))
      calc ∑ j ∈ range (i + 1), (if 0 < j ∧ p.1 ∣ j then p.2 else 0)
          = ∑ j ∈ range (i + 1), p.2 * (if 0 < j ∧ p.1 ∣ j then 1 else 0) :=
            sum_congr rfl fun j _ => by split_ifs <;> simp
        _ = p.2 * ∑ j ∈ range (i + 1), (if 0 < j ∧ p.1 ∣ j then 1 else 0) := (mul_sum ..).symm
        _ = p.2 * (i / p.1) := by rw [this]
  have hpos_bound : ∀ i < Lcheb, sumDivFloor posTerms i < 2 ^ 23 := by
    have hmax : sumDivFloor posTerms Lcheb < 2 ^ 23 := by decide
    intro i hi
    have hmono : sumDivFloor posTerms i ≤ sumDivFloor posTerms Lcheb := by
      unfold sumDivFloor
      have hle : ∀ l : List (ℕ × ℕ), (l.map (fun p => p.2 * (i / p.1))).sum ≤ (l.map (fun p => p.2 * (Lcheb / p.1))).sum := by
        intro l; induction l with
        | nil => simp
        | cons p t iht =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (Nat.mul_le_mul_left p.2 (Nat.div_le_div_right hi.le)) iht
      exact hle posTerms
    omega
  have hneg_bound : ∀ i < Lcheb, sumDivFloor negTerms i + (if 1 ≤ i ∧ i < Rcheb then Dcheb else 0) < 2 ^ 23 := by
    have hmax : sumDivFloor negTerms Lcheb + Dcheb < 2 ^ 23 := by decide
    intro i hi
    have hmono : sumDivFloor negTerms i ≤ sumDivFloor negTerms Lcheb := by
      unfold sumDivFloor
      have hle : ∀ l : List (ℕ × ℕ), (l.map (fun p => p.2 * (i / p.1))).sum ≤ (l.map (fun p => p.2 * (Lcheb / p.1))).sum := by
        intro l; induction l with
        | nil => simp
        | cons p t iht =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (Nat.mul_le_mul_left p.2 (Nat.div_le_div_right hi.le)) iht
      exact hle negTerms
    split_ifs <;> omega
  have hSpos : Nat.land (Nat.mul (buildDiff mask24L posTerms) (rep24L mask24L)) mask24L = pack (2 ^ 24) (sumDivFloor posTerms) Lcheb := by
    rw [land_mask24L, nat_mul_eq]
    rw [buildDiff_eq posTerms hpos_dvd, rep24L_eq]
    have hmod := prefix_pack (2 ^ 24) (n := Lcheb) (fun i => (posTerms.map (fun p => if 0 < i ∧ p.1 ∣ i then p.2 else 0)).sum)
    unfold Nat.ModEq at hmod
    rw [hmod]
    have heq : pack (2 ^ 24) (fun i => ∑ j ∈ range (i + 1), (posTerms.map (fun p => if 0 < j ∧ p.1 ∣ j then p.2 else 0)).sum) Lcheb =
        pack (2 ^ 24) (sumDivFloor posTerms) Lcheb := by
      unfold pack; refine sum_congr rfl fun i _ => by dsimp only; rw [hsum_pre posTerms hpos_d i]
    rw [heq, Nat.mod_eq_of_lt (pack_lt (fun i hi => by have := hpos_bound i hi; omega))]
  have hSneg : Nat.land (Nat.mul (buildDiff mask24L negTerms) (rep24L mask24L)) mask24L = pack (2 ^ 24) (sumDivFloor negTerms) Lcheb := by
    rw [land_mask24L, nat_mul_eq]
    rw [buildDiff_eq negTerms hneg_dvd, rep24L_eq]
    have hmod := prefix_pack (2 ^ 24) (n := Lcheb) (fun i => (negTerms.map (fun p => if 0 < i ∧ p.1 ∣ i then p.2 else 0)).sum)
    unfold Nat.ModEq at hmod
    rw [hmod]
    have heq : pack (2 ^ 24) (fun i => ∑ j ∈ range (i + 1), (negTerms.map (fun p => if 0 < j ∧ p.1 ∣ j then p.2 else 0)).sum) Lcheb =
        pack (2 ^ 24) (sumDivFloor negTerms) Lcheb := by
      unfold pack; refine sum_congr rfl fun i _ => by dsimp only; rw [hsum_pre negTerms hneg_d i]
    rw [heq, Nat.mod_eq_of_lt (pack_lt (fun i hi => by have := hneg_bound i hi; omega))]
  have hbias : Nat.mul (Nat.pow 2 23) (rep24L mask24L) = pack (2 ^ 24) (fun _ => 2 ^ 23) Lcheb := by
    rw [nat_mul_eq, nat_pow_eq, rep24L_eq, pack_mul_const]; unfold pack; simp
  set A := fun i => sumDivFloor posTerms i + 2 ^ 23
  set B := fun i => sumDivFloor negTerms i + (if 1 ≤ i ∧ i < Rcheb then Dcheb else 0)
  have hBA : ∀ i < Lcheb, B i ≤ A i := fun i hi => by
    have := hneg_bound i hi; dsimp [A, B]; omega
  have hDiff_pack : (pack (2 ^ 24) (sumDivFloor posTerms) Lcheb + pack (2 ^ 24) (fun _ => 2 ^ 23) Lcheb) -
      (pack (2 ^ 24) (sumDivFloor negTerms) Lcheb + lbPack) = pack (2 ^ 24) (fun i => A i - B i) Lcheb := by
    rw [lbPack_eq, pack_add, pack_add]
    have hadd : pack (2 ^ 24) (fun i => A i - B i) Lcheb + pack (2 ^ 24) B Lcheb = pack (2 ^ 24) A Lcheb := by
      rw [pack_add]; unfold pack
      refine sum_congr rfl fun i hi => by dsimp only; rw [Nat.sub_add_cancel (hBA i (mem_range.mp hi))]
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hextract : ∀ {sP sN bs L sP' sN' bs' D : ℕ},
      Nat.beq (Nat.land (Nat.sub (Nat.add sP bs) (Nat.add sN L)) bs) bs = true →
      sP = sP' → sN = sN' → bs = bs' → (sP' + bs') - (sN' + L) = D → D &&& bs' = bs' := by
    intro sP sN bs L sP' sN' bs' D hc h1 h2 h3 h4
    subst h1; subst h2; subst h3
    rw [Nat.beq_eq] at hc
    rw [← h4]
    exact hc
  have hchk : pack (2 ^ 24) (fun i => A i - B i) Lcheb &&& pack (2 ^ 24) (fun _ => 2 ^ 23) Lcheb =
      pack (2 ^ 24) (fun _ => 2 ^ 23) Lcheb :=
    hextract cheb_swar_ok hSpos hSneg hbias hDiff_pack
  have hbit := congrArg (fun z => z.testBit (24 * k + 23)) hchk
  rw [Nat.testBit_and] at hbit
  have hfield_bit : ∀ (g : ℕ → ℕ), (∀ i < Lcheb, g i < 2 ^ 24) →
      (pack (2 ^ 24) g Lcheb).testBit (24 * k + 23) = (g k).testBit 23 := by
    intro g hg
    have hf := pack_field (by positivity) hg hk
    have := congrArg (fun z => z.testBit 23) hf
    rw [Nat.testBit_mod_two_pow, show (2 ^ 24 : ℕ) ^ k = 2 ^ (24 * k) by rw [← pow_mul],
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at this
    simpa using this
  have hAB_lt : ∀ i < Lcheb, A i - B i < 2 ^ 24 := fun i hi => by
    have := hpos_bound i hi; dsimp [A, B]; omega
  rw [hfield_bit _ hAB_lt, hfield_bit _ (fun _ _ => by decide)] at hbit
  have h23 : (2 ^ 23 : ℕ).testBit 23 = true := by decide
  rw [h23, Bool.and_true] at hbit
  have hge23 : 2 ^ 23 ≤ A k - B k := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (show A k - B k < 2 ^ 23 by omega)
    rw [hbit] at this; exact Bool.noConfusion this
  dsimp [A, B] at hge23
  omega

theorem sumDivFloor_add_L (ts : List (ℕ × ℕ)) (hdvd : ∀ p ∈ ts, p.1 ∣ Lcheb) (k : ℕ) :
    sumDivFloor ts (k + Lcheb) = sumDivFloor ts k + sumDivFloor ts Lcheb := by
  unfold sumDivFloor
  induction ts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨m, hm⟩ := hdvd p (by simp)
    have hp0 : 0 < p.1 := Nat.pos_of_dvd_of_pos (hdvd p (by simp)) (by decide)
    have hdiv : (k + Lcheb) / p.1 = k / p.1 + Lcheb / p.1 := by
      rw [hm, Nat.add_mul_div_left _ _ hp0, Nat.mul_div_cancel_left _ hp0]
    rw [hdiv, mul_add, ih (fun q hq => hdvd q (List.mem_cons_of_mem _ hq))]
    ring

theorem cheb_ineq_all (k : ℕ) :
    sumDivFloor negTerms k + (if 1 ≤ k ∧ k < Rcheb then Dcheb else 0) ≤ sumDivFloor posTerms k := by
  have hbal : sumDivFloor posTerms Lcheb = sumDivFloor negTerms Lcheb := by decide
  have hd_pos : ∀ p ∈ posTerms, p.1 ∣ Lcheb := by decide
  have hd_neg : ∀ p ∈ negTerms, p.1 ∣ Lcheb := by decide
  have hq : ∀ q r, r < Lcheb →
      sumDivFloor negTerms (r + q * Lcheb) + (if 1 ≤ r + q * Lcheb ∧ r + q * Lcheb < Rcheb then Dcheb else 0) ≤
        sumDivFloor posTerms (r + q * Lcheb) := by
    intro q
    induction q with
    | zero => intro r hr; simpa using cheb_ineq_period r hr
    | succ q ih =>
      intro r hr
      have hstep : r + (q + 1) * Lcheb = (r + q * Lcheb) + Lcheb := by ring
      rw [hstep, sumDivFloor_add_L posTerms hd_pos, sumDivFloor_add_L negTerms hd_neg, hbal]
      have hgeR : ¬ (r + q * Lcheb + Lcheb < Rcheb) := by
        have : Rcheb ≤ Lcheb := by decide
        omega
      rw [if_neg (by intro hc; exact hgeR hc.2)]
      have hprev := ih r hr
      omega
  have hdiv := Nat.div_add_mod k Lcheb
  have hmod : k % Lcheb < Lcheb := Nat.mod_lt k (by decide)
  have heq : k = k % Lcheb + (k / Lcheb) * Lcheb := by rw [mul_comm]; omega
  rw [heq]
  exact hq (k / Lcheb) (k % Lcheb) hmod

noncomputable def Tfac (n : ℕ) : ℝ := Real.log (n.factorial : ℝ)

theorem Tfac_eq_sum_vonMangoldt (n : ℕ) :
    Tfac n = ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  unfold Tfac
  have hfac_nat : ∀ k : ℕ, ∏ m ∈ Icc 1 k, m = k.factorial := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hins : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hins, prod_insert (by simp), ih, Nat.factorial_succ]
  have hfac : ((n.factorial : ℕ) : ℝ) = ∏ m ∈ Icc 1 n, (m : ℝ) := by
    rw [← Nat.cast_prod, hfac_nat]
  rw [hfac, Real.log_prod (fun m hm => Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega))]
  have hvm : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ d ∈ (Icc 1 n).filter (· ∣ m), Λ d := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmn : m ≤ n := (mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := m)]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hm0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdm : d ≤ m := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨hd1, by omega⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl hvm]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hcard : ((Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have hbij : ((Icc 1 n).filter (fun m => d ∣ m)).card = (Icc 1 (n / d)).card := by
      refine card_bij (fun m _ => m / d) ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        obtain ⟨⟨h1, hn⟩, ⟨q, rfl⟩⟩ := hm
        rw [Nat.mul_div_cancel_left q (by omega)]
        have hq1 : 1 ≤ q := by rcases q with _ | q <;> [simp at h1; omega]
        exact ⟨hq1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
      · intro a ha b hb h
        simp only [mem_filter, mem_Icc] at ha hb
        obtain ⟨_, ⟨q1, rfl⟩⟩ := ha
        obtain ⟨_, ⟨q2, rfl⟩⟩ := hb
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at h
        rw [h]
      · intro q hq
        simp only [mem_Icc] at hq
        refine ⟨d * q, ?_, Nat.mul_div_cancel_left q (by omega)⟩
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mp hq.2 |> fun h => by linarith⟩, dvd_mul_right d q⟩
    rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (n / d) 1
  rw [hcard]

theorem Tfac_ge {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * Real.log n - n + 1 ≤ Tfac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [Tfac]
    · have ih' := ih (by omega)
      have hfac : Tfac (n + 2) = Tfac (n + 1) + Real.log (n + 2 : ℝ) := by
        unfold Tfac
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
        push_cast; ring
      rw [hfac]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hmul : ((n + 1 : ℕ) : ℝ) * (Real.log (n + 2 : ℝ) - Real.log (n + 1 : ℝ)) ≤ 1 := by
        have h1 : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp; push_cast; ring
        calc ((n + 1 : ℕ) : ℝ) * (Real.log (n + 2 : ℝ) - Real.log (n + 1 : ℝ))
            ≤ ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              simpa [Nat.cast_add, Nat.cast_one] using hlog
          _ = 1 := h1
      push_cast at ih' hmul ⊢
      have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [h2]
      linarith

theorem Tfac_le {n : ℕ} (hn : 1 ≤ n) : Tfac n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [Tfac]
    · have ih' := ih (by omega)
      have hfac : Tfac (n + 2) = Tfac (n + 1) + Real.log (n + 2 : ℝ) := by
        unfold Tfac
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
        push_cast; ring
      rw [hfac]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity), inv_div] at hlog
      have hmul : 1 ≤ ((n + 2 : ℕ) : ℝ) * (Real.log (n + 2 : ℝ) - Real.log (n + 1 : ℝ)) := by
        have h1 : ((n + 2 : ℕ) : ℝ) * (1 - ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) = 1 := by
          field_simp; push_cast; ring
        calc 1 = ((n + 2 : ℕ) : ℝ) * (1 - ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := h1.symm
          _ ≤ ((n + 2 : ℕ) : ℝ) * (Real.log (n + 2 : ℝ) - Real.log (n + 1 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              simpa [Nat.cast_add, Nat.cast_one] using hlog
      push_cast at ih' hmul ⊢
      have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [h2]
      linarith

theorem tlog_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpos : (0 : ℝ) < b / a := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  rw [Real.log_div hb0.ne' ha0.ne', inv_div] at h1
  have h2 : b - a ≤ b * (Real.log b - Real.log a) := by
    have heq : b * (1 - a / b) = b - a := by
      have : b ≠ 0 := hb0.ne'; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left h1 hb0.le
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  nlinarith

theorem tlog_diff_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) :
    (b * Real.log b - b) - (a * Real.log a - a) ≤ Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpos : (0 : ℝ) < b / a := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
    have heq : a * (b / a - 1) = b - a := by
      have : a ≠ 0 := ha0.ne'; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  nlinarith

theorem Tfac_div_le {x d : ℕ} (hd : 1 ≤ d) :
    Tfac (x / d) ≤ ((x : ℝ) / d) * Real.log ((x : ℝ) / d) - (x : ℝ) / d + Real.log (x + 1 : ℝ) + 2 := by
  set q := x / d
  have hqd : (q : ℝ) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x d
  by_cases hq0 : q = 0
  · have hT0 : Tfac q = 0 := by rw [hq0]; simp [Tfac]
    rw [hT0]
    have hlogx : 0 ≤ Real.log (x + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
    have hy_low : -1 ≤ ((x : ℝ) / d) * Real.log ((x : ℝ) / d) - (x : ℝ) / d := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hypos : (0 : ℝ) < (x : ℝ) / d := by positivity
        have := Real.one_sub_inv_le_log_of_pos hypos
        have hmul := mul_le_mul_of_nonneg_left this hypos.le
        rw [mul_sub, mul_one, mul_inv_cancel₀ hypos.ne'] at hmul
        linarith
    linarith
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have h1 := Tfac_le hq1
    have h2 := tlog_mono (by exact_mod_cast hq1) hqd
    have h3 : Real.log (q : ℝ) ≤ Real.log (x + 1 : ℝ) := by
      apply Real.log_le_log (by positivity)
      have hqx : q ≤ x := Nat.div_le_self x d
      exact_mod_cast (by omega : q ≤ x + 1)
    linarith

theorem Tfac_div_ge {x d : ℕ} (hd : 1 ≤ d) :
    ((x : ℝ) / d) * Real.log ((x : ℝ) / d) - (x : ℝ) / d - Real.log (x + 1 : ℝ) ≤ Tfac (x / d) := by
  set q := x / d
  have hqd : (q : ℝ) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x d
  have hqd1 : (x : ℝ) / d ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.lt_mul_div_succ x (by omega : 0 < d)
    have hcast : (x : ℝ) ≤ ((d * (q + 1) : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at hcast
    linarith
  by_cases hq0 : q = 0
  · have hT0 : Tfac q = 0 := by rw [hq0]; simp [Tfac]
    rw [hT0]
    have hlogx : 0 ≤ Real.log (x + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
    have hy1 : (x : ℝ) / d ≤ 1 := by simpa [hq0] using hqd1
    have hy_nonpos : ((x : ℝ) / d) * Real.log ((x : ℝ) / d) - (x : ℝ) / d ≤ 0 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hypos : (0 : ℝ) < (x : ℝ) / d := by positivity
        have : Real.log ((x : ℝ) / d) ≤ 0 := Real.log_nonpos hypos.le hy1
        nlinarith
    linarith
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have h1 := Tfac_ge hq1
    have h2 := tlog_diff_le (by exact_mod_cast hq1) hqd hqd1
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h3 : Real.log ((x : ℝ) / d) ≤ Real.log (x + 1 : ℝ) := by
      apply Real.log_le_log (by linarith)
      have : (x : ℝ) / d ≤ x := div_le_self (Nat.cast_nonneg x) (by exact_mod_cast hd)
      linarith
    linarith

theorem log_le_of_pow16_mid {p : ℕ} {r c : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hc0 : 0 ≤ c)
    (h1 : c ≤ ∑ k ∈ range 6, (r / 16) ^ k / (k.factorial : ℝ)) (h2 : (p : ℝ) ≤ c ^ 16) :
    Real.log (p : ℝ) ≤ r := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hexp : ∑ k ∈ range 6, (r / 16) ^ k / (k.factorial : ℝ) ≤ Real.exp (r / 16) :=
    Real.sum_le_exp_of_nonneg (by linarith) 6
  have hpow : c ^ 16 ≤ (Real.exp (r / 16)) ^ 16 := pow_le_pow_left₀ hc0 (h1.trans hexp) 16
  rw [← Real.exp_nat_mul] at hpow
  have h3 : (16 : ℕ) * (r / 16) = r := by push_cast; ring
  rw [h3] at hpow
  exact h2.trans hpow

theorem log2_le : Real.log 2 ≤ 693148 / 1000000 :=
  log_le_of_pow16_mid (p := 2) (r := 693148 / 1000000) (c := 104427383 / 100000000) (by decide) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)

theorem log3_le : Real.log 3 ≤ 1098613 / 1000000 :=
  log_le_of_pow16_mid (p := 3) (r := 1098613 / 1000000) (c := 107107553 / 100000000) (by decide) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)

theorem log5_le : Real.log 5 ≤ 1609438 / 1000000 :=
  log_le_of_pow16_mid (p := 5) (r := 1609438 / 1000000) (c := 110582302 / 100000000) (by decide) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)

theorem log7_le : Real.log 7 ≤ 1945911 / 1000000 :=
  log_le_of_pow16_mid (p := 7) (r := 1945911 / 1000000) (c := 112932423 / 100000000) (by decide) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)

theorem log11_le : Real.log 11 ≤ 2397896 / 1000000 :=
  log_le_of_pow16_mid (p := 11) (r := 2397896 / 1000000) (c := 116168145 / 100000000) (by decide) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)

theorem log2_ge : (20 : ℝ) / 29 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hb := Real.exp_bound (x := (20 : ℝ) / 29) (n := 6) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
  have h1 := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 29)] at h1
  norm_num at h1 ⊢
  linarith

theorem log30_ge : (34 : ℝ) / 10 ≤ Real.log 30 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hb := Real.exp_bound (x := (34 : ℝ) / 80) (n := 7) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
  have h1 := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 34 / 80)] at h1
  have h2 : Real.exp (34 / 80) ≤ 152960 / 100000 := by norm_num at h1; linarith
  have h3 : Real.exp (34 / 10) = (Real.exp (34 / 80)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (34 / 80)) ^ 8 ≤ (152960 / 100000 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ 30 := by norm_num

theorem log404_ge : (6 : ℝ) ≤ Real.log 404 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hb := Real.exp_bound (x := (3 : ℝ) / 4) (n := 7) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
  have h1 := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h1
  have h2 : Real.exp (3 / 4) ≤ 211701 / 100000 := by norm_num at h1; linarith
  have h3 : Real.exp 6 = (Real.exp (3 / 4)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (3 / 4)) ^ 8 ≤ (211701 / 100000 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ 404 := by norm_num

theorem log163300_ge : (12 : ℝ) ≤ Real.log 163300 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h404 : Real.exp 6 ≤ 404 := (Real.le_log_iff_exp_le (by norm_num)).mp log404_ge
  have h12 : Real.exp 12 = (Real.exp 6) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h12]
  calc (Real.exp 6) ^ 2 ≤ (404 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h404 2
    _ ≤ 163300 := by norm_num

theorem log_le_32 {x : ℕ} (hx : x ≤ 40000000000000) : Real.log ((x : ℝ) + 2) ≤ 32 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : ∑ k ∈ range 6, ((1 : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (1 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  have h2 : (1648 / 1000 : ℝ) ≤ Real.exp (1 / 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1; linarith
  have h3 : Real.exp 32 = (Real.exp (1 / 2)) ^ 64 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  have h4 : (40000000000002 : ℝ) ≤ (1648 / 1000 : ℝ) ^ 64 := by norm_num
  have h5 : ((x : ℝ) + 2) ≤ 40000000000002 := by exact_mod_cast (by omega : x + 2 ≤ 40000000000002)
  exact h5.trans (h4.trans (pow_le_pow_left₀ (by norm_num) h2 64))

def v2 (n : ℕ) : ℕ := if 8 ∣ n then 3 else if 4 ∣ n then 2 else if 2 ∣ n then 1 else 0
def v3 (n : ℕ) : ℕ := if 9 ∣ n then 2 else if 3 ∣ n then 1 else 0
def v5 (n : ℕ) : ℕ := if 5 ∣ n then 1 else 0
def v7 (n : ℕ) : ℕ := if 7 ∣ n then 1 else 0
def v11 (n : ℕ) : ℕ := if 11 ∣ n then 1 else 0

theorem log_of_factor {d : ℕ} (hf : d = 2 ^ v2 d * 3 ^ v3 d * 5 ^ v5 d * 7 ^ v7 d * 11 ^ v11 d) :
    Real.log (d : ℝ) = (v2 d : ℝ) * Real.log 2 + (v3 d : ℝ) * Real.log 3 +
      (v5 d : ℝ) * Real.log 5 + (v7 d : ℝ) * Real.log 7 + (v11 d : ℝ) * Real.log 11 := by
  conv_lhs => rw [hf]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  repeat rw [Real.log_pow]

theorem cheb_const_le :
    ((negTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum -
     (posTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum) ≤
      (Dcheb : ℝ) * (102999 / 100000) := by
  have hd_pos : ∀ p ∈ posTerms, p.1 ∣ Lcheb ∧ p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 * 11 ^ v11 p.1 := by decide
  have hd_neg : ∀ p ∈ negTerms, p.1 ∣ Lcheb ∧ p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 * 11 ^ v11 p.1 := by decide
  have hsum_log : ∀ (ts : List (ℕ × ℕ)),
      (∀ p ∈ ts, p.1 ∣ Lcheb ∧ p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 * 11 ^ v11 p.1) →
      (Lcheb : ℝ) * (ts.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum =
        ((ts.map (fun p => p.2 * (Lcheb / p.1) * v2 p.1)).sum : ℕ) * Real.log 2 +
        ((ts.map (fun p => p.2 * (Lcheb / p.1) * v3 p.1)).sum : ℕ) * Real.log 3 +
        ((ts.map (fun p => p.2 * (Lcheb / p.1) * v5 p.1)).sum : ℕ) * Real.log 5 +
        ((ts.map (fun p => p.2 * (Lcheb / p.1) * v7 p.1)).sum : ℕ) * Real.log 7 +
        ((ts.map (fun p => p.2 * (Lcheb / p.1) * v11 p.1)).sum : ℕ) * Real.log 11 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons p rest ih =>
      obtain ⟨hp, hfac⟩ := hts p (by simp)
      have hp0 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp (by decide)
      have hdiv : (Lcheb : ℝ) / (p.1 : ℝ) = ((Lcheb / p.1 : ℕ) : ℝ) := by
        rw [Nat.cast_div hp (Nat.cast_ne_zero.mpr hp0.ne')]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      rw [ih (fun q hq => hts q (List.mem_cons_of_mem _ hq))]
      have hterm : (Lcheb : ℝ) * ((p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ))) =
          (p.2 : ℝ) * ((Lcheb / p.1 : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
        rw [← hdiv]; ring
      rw [hterm, log_of_factor hfac]
      push_cast; ring
  have hN := hsum_log negTerms hd_neg
  have hP := hsum_log posTerms hd_pos
  have hc2 : (negTerms.map (fun p => p.2 * (Lcheb / p.1) * v2 p.1)).sum =
      (posTerms.map (fun p => p.2 * (Lcheb / p.1) * v2 p.1)).sum + 673864 := by decide
  have hc3 : (negTerms.map (fun p => p.2 * (Lcheb / p.1) * v3 p.1)).sum =
      (posTerms.map (fun p => p.2 * (Lcheb / p.1) * v3 p.1)).sum + 359673 := by decide
  have hc5 : (negTerms.map (fun p => p.2 * (Lcheb / p.1) * v5 p.1)).sum =
      (posTerms.map (fun p => p.2 * (Lcheb / p.1) * v5 p.1)).sum + 188925 := by decide
  have hc7 : (negTerms.map (fun p => p.2 * (Lcheb / p.1) * v7 p.1)).sum =
      (posTerms.map (fun p => p.2 * (Lcheb / p.1) * v7 p.1)).sum + 149604 := by decide
  have hc11 : (negTerms.map (fun p => p.2 * (Lcheb / p.1) * v11 p.1)).sum =
      (posTerms.map (fun p => p.2 * (Lcheb / p.1) * v11 p.1)).sum + 82808 := by decide
  have hdiff : (Lcheb : ℝ) * ((negTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum -
      (posTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum) =
      673864 * Real.log 2 + 359673 * Real.log 3 + 188925 * Real.log 5 + 149604 * Real.log 7 + 82808 * Real.log 11 := by
    rw [mul_sub, hN, hP, hc2, hc3, hc5, hc7, hc11]
    push_cast; ring
  nlinarith [log2_le, log3_le, log5_le, log7_le, log11_le, hdiff,
    show (Lcheb : ℝ) = 27720 by norm_num [Lcheb],
    show (Dcheb : ℝ) = 58 by norm_num [Dcheb]]

theorem psi_step (x : ℕ) :
    ψ (x : ℝ) - ψ ((x / Rcheb : ℕ) : ℝ) ≤ (102999 / 100000 : ℝ) * x + 152 * (Real.log (x + 1 : ℝ) + 2) := by
  have hsum_T : ∀ (ts : List (ℕ × ℕ)), (∀ p ∈ ts, 1 ≤ p.1) →
      (ts.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum =
        ∑ m ∈ Icc 1 x, Λ m * ((sumDivFloor ts (x / m) : ℕ) : ℝ) := by
    intro ts hts
    induction ts with
    | nil => simp [sumDivFloor]
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun q hq => hts q (List.mem_cons_of_mem _ hq)), Tfac_eq_sum_vonMangoldt (x / p.1), mul_sum]
      have hpad : ∑ d ∈ Icc 1 (x / p.1), (p.2 : ℝ) * (Λ d * (((x / p.1) / d : ℕ) : ℝ)) =
          ∑ m ∈ Icc 1 x, (p.2 : ℝ) * (Λ m * ((x / m / p.1 : ℕ) : ℝ)) := by
        have hsub : Icc 1 (x / p.1) ⊆ Icc 1 x := Icc_subset_Icc_right (Nat.div_le_self x p.1)
        rw [← sum_subset hsub]
        · refine sum_congr rfl fun m _ => ?_
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p.1 m]
        · intro m hm hnot
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hgt : x / p.1 < m := by simp only [mem_Icc] at hnot; omega
          have hzero : x / m / p.1 = 0 := by
            rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
            exact Nat.div_eq_of_lt hgt
          simp [hzero]
      rw [hpad, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [sumDivFloor, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      ring
  have hp1 : ∀ p ∈ posTerms, 1 ≤ p.1 := by decide
  have hn1 : ∀ p ∈ negTerms, 1 ≤ p.1 := by decide
  have hLHS : (Dcheb : ℝ) * (ψ (x : ℝ) - ψ ((x / Rcheb : ℕ) : ℝ)) ≤
      (posTerms.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum -
      (negTerms.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum := by
    rw [hsum_T posTerms hp1, hsum_T negTerms hn1, ← sum_sub_distrib]
    have hpsi : ψ (x : ℝ) - ψ ((x / Rcheb : ℕ) : ℝ) =
        ∑ m ∈ Icc 1 x, Λ m * (if 1 ≤ x / m ∧ x / m < Rcheb then (1 : ℝ) else 0) := by
      rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
      have hsub0 : Icc 0 (x / Rcheb) ⊆ Icc 0 x := Icc_subset_Icc_right (Nat.div_le_self x Rcheb)
      rw [← sum_sdiff hsub0, add_sub_cancel_right]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      have hset : (Icc 1 x).filter (fun m => 1 ≤ x / m ∧ x / m < Rcheb) = Icc 0 x \ Icc 0 (x / Rcheb) := by
        ext m
        simp only [mem_filter, mem_sdiff, mem_Icc]
        constructor
        · rintro ⟨⟨hm1, hmx⟩, _, hlt⟩
          refine ⟨⟨by omega, hmx⟩, fun h => ?_⟩
          have h1 : Rcheb * m ≤ x := (Nat.le_div_iff_mul_le (by decide : 0 < Rcheb)).mp h.2 |> fun hh => by linarith
          have h2 : Rcheb ≤ x / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        · rintro ⟨⟨_, hmx⟩, hnot⟩
          have hgt : x / Rcheb < m := by omega
          have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hgt)
          have h1 : 1 ≤ x / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h2 : x / m < Rcheb := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            have := Nat.lt_mul_div_succ x (by decide : 0 < Rcheb)
            have : Rcheb * (x / Rcheb + 1) ≤ Rcheb * m := Nat.mul_le_mul_left Rcheb (by omega)
            linarith
          exact ⟨⟨hm1, hmx⟩, h1, h2⟩
      rw [hset]
    rw [hpsi, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hL : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
    have hnat_ineq := cheb_ineq_all (x / m)
    generalize sumDivFloor negTerms (x / m) = a at hnat_ineq ⊢
    generalize sumDivFloor posTerms (x / m) = b at hnat_ineq ⊢
    by_cases hc : 1 ≤ x / m ∧ x / m < Rcheb
    · simp only [if_pos hc] at hnat_ineq ⊢
      have hcast : (a : ℝ) + (Dcheb : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat_ineq
      nlinarith
    · simp only [if_neg hc] at hnat_ineq ⊢
      have hcast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat_ineq
      nlinarith
  have hRHS_pos : (posTerms.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum ≤
      (posTerms.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum +
      ((posTerms.map (fun p => p.2)).sum : ℕ) * (Real.log (x + 1 : ℝ) + 2) := by
    have hgo : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, 1 ≤ p.1) →
        (l.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum ≤
          (l.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum +
          ((l.map (fun p => p.2)).sum : ℕ) * (Real.log (x + 1 : ℝ) + 2) := by
      intro l hl; induction l with
      | nil => simp
      | cons p t iht =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
        have h1 := Tfac_div_le (x := x) (hl p (by simp))
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p.2)
        have h3 := iht (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        linarith
    exact hgo posTerms hp1
  have hRHS_neg : (negTerms.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum -
      ((negTerms.map (fun p => p.2)).sum : ℕ) * Real.log (x + 1 : ℝ) ≤
      (negTerms.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum := by
    have hgo : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, 1 ≤ p.1) →
        (l.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum -
          ((l.map (fun p => p.2)).sum : ℕ) * Real.log (x + 1 : ℝ) ≤
          (l.map (fun p => (p.2 : ℝ) * Tfac (x / p.1))).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p t iht =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
        have h1 := Tfac_div_ge (x := x) (hl p (by simp))
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p.2)
        have h3 := iht (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        linarith
    exact hgo negTerms hn1
  have hexpand : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, 1 ≤ p.1) →
      (l.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum =
        ((x : ℝ) * Real.log (x : ℝ) - x) * (l.map (fun p => (p.2 : ℝ) / p.1)).sum -
        (x : ℝ) * (l.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / p.1))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p t iht =>
      simp only [List.map_cons, List.sum_cons]
      rw [iht (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hl p (by simp); omega)
      have hterm : ((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1 =
          ((x : ℝ) * Real.log (x : ℝ) - x) * (1 / (p.1 : ℝ)) - (x : ℝ) * (Real.log (p.1 : ℝ) / p.1) := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [Real.log_div (Nat.cast_ne_zero.mpr hx0) hp0]; ring
      rw [hterm]; ring
  have hbal_real : (posTerms.map (fun p => (p.2 : ℝ) / p.1)).sum =
      (negTerms.map (fun p => (p.2 : ℝ) / p.1)).sum := by
    have hLpos : (Lcheb : ℝ) ≠ 0 := by norm_num [Lcheb]
    apply mul_left_cancel₀ hLpos
    have hmul : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ∣ Lcheb) →
        (Lcheb : ℝ) * (l.map (fun p => (p.2 : ℝ) / p.1)).sum = ((sumDivFloor l Lcheb : ℕ) : ℝ) := by
      intro l hl; induction l with
      | nil => simp [sumDivFloor]
      | cons p t iht =>
        have hp := hl p (by simp)
        have hp0 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp (by decide)
        simp only [List.map_cons, List.sum_cons, sumDivFloor, Nat.cast_add, Nat.cast_mul, mul_add]
        rw [iht (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
        congr 1
        rw [Nat.cast_div hp (Nat.cast_ne_zero.mpr hp0.ne')]; ring
    rw [hmul posTerms (by decide), hmul negTerms (by decide)]
    exact_mod_cast (show sumDivFloor posTerms Lcheb = sumDivFloor negTerms Lcheb by decide)
  have hdiff_main : (posTerms.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum -
      (negTerms.map (fun p => (p.2 : ℝ) * (((x : ℝ) / p.1) * Real.log ((x : ℝ) / p.1) - (x : ℝ) / p.1))).sum =
      (x : ℝ) * ((negTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / p.1))).sum -
        (posTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / p.1))).sum) := by
    rw [hexpand posTerms hp1, hexpand negTerms hn1, hbal_real]; ring
  have hsum_abs : (posTerms.map (fun p => p.2)).sum + (negTerms.map (fun p => p.2)).sum = 8788 := by decide
  have hlogx : 0 ≤ Real.log (x + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  have hconst := cheb_const_le
  have hD : (Dcheb : ℝ) = 58 := by norm_num [Dcheb]
  have hsum_cast : (((posTerms.map (fun p => p.2)).sum : ℕ) : ℝ) + (((negTerms.map (fun p => p.2)).sum : ℕ) : ℝ) = 8788 := by
    exact_mod_cast hsum_abs
  have hcx : (x : ℝ) * ((negTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / p.1))).sum -
      (posTerms.map (fun p => (p.2 : ℝ) * (Real.log (p.1 : ℝ) / p.1))).sum) ≤
      (x : ℝ) * ((Dcheb : ℝ) * (102999 / 100000)) :=
    mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg x)
  nlinarith

theorem psi_upper (x : ℕ) :
    ψ (x : ℝ) ≤ (104157 / 100000 : ℝ) * x + 100 * (Real.log (x + 2 : ℝ) + 2) ^ 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 90
    · rcases eq_or_ne x 0 with rfl | hx0
      · simp [psi_zero]; positivity
      · have hpi : (Nat.primeCounting x : ℝ) ≤ (x : ℝ) + 1 := by
          have : Nat.primeCounting x ≤ x + 1 := @Nat.count_le Nat.Prime _ (x + 1)
          exact_mod_cast this
        have hpm := Chebyshev.psi_le_primeCounting_mul_log x
        have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
        have hlog2_nn : 0 ≤ Real.log (x + 2 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
        have h128 : (x : ℝ) ≤ 2 ^ 7 := by exact_mod_cast (by omega : x ≤ 128)
        have hlx : Real.log (x : ℝ) ≤ 5 := by
          calc Real.log (x : ℝ) ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by positivity) h128
            _ = 7 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
            _ ≤ 5 := by linarith [log2_le]
        have hx89 : (x : ℝ) ≤ 89 := by exact_mod_cast (by omega : x ≤ 89)
        nlinarith
    · push Not at hx
      have hlt : x / Rcheb < x := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (x / Rcheb) hlt
      have hstep := psi_step x
      have hdiv_le : ((x / Rcheb : ℕ) : ℝ) ≤ (x : ℝ) / 90 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self x 90
      have hlog_drop : Real.log ((x / Rcheb : ℕ) + 2 : ℝ) ≤ Real.log (x + 2 : ℝ) - 34 / 10 := by
        have h1 : ((x / Rcheb : ℕ) + 2 : ℝ) * 30 ≤ (x : ℝ) + 2 := by
          have : (x / 90) * 90 ≤ x := Nat.div_mul_le_self x 90
          have hcast : ((x / 90 : ℕ) : ℝ) * 90 ≤ (x : ℝ) := by exact_mod_cast this
          have hx90' : (90 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
          change ((x / 90 : ℕ) + 2 : ℝ) * 30 ≤ (x : ℝ) + 2
          linarith
        have hpos : (0 : ℝ) < ((x / Rcheb : ℕ) + 2 : ℝ) := by positivity
        have hlog1 : Real.log (((x / Rcheb : ℕ) + 2 : ℝ) * 30) ≤ Real.log ((x : ℝ) + 2) :=
          Real.log_le_log (by positivity) h1
        rw [Real.log_mul hpos.ne' (by norm_num)] at hlog1
        linarith [log30_ge]
      have hlog12 : Real.log (x + 1 : ℝ) ≤ Real.log (x + 2 : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      have hLge : (54 / 10 : ℝ) ≤ Real.log (x + 2 : ℝ) + 2 := by
        have : (30 : ℝ) ≤ (x : ℝ) + 2 := by exact_mod_cast (by omega : 30 ≤ x + 2)
        have := Real.log_le_log (by norm_num) this
        linarith [log30_ge]
      have hLsub : 0 ≤ Real.log ((x / Rcheb : ℕ) + 2 : ℝ) + 2 := by
        have : 0 ≤ Real.log ((x / Rcheb : ℕ) + 2 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (x / Rcheb)])
        linarith
      have hsq : (Real.log ((x / Rcheb : ℕ) + 2 : ℝ) + 2) ^ 2 ≤ (Real.log (x + 2 : ℝ) + 2 - 34 / 10) ^ 2 :=
        pow_le_pow_left₀ hLsub (by linarith) 2
      nlinarith

theorem theta_upper_real {t : ℝ} (ht : 0 ≤ t) :
    θ t ≤ (104157 / 100000 : ℝ) * t + 100 * (Real.log (t + 2) + 2) ^ 2 := by
  have hfl : θ t = θ (⌊t⌋₊ : ℝ) := Chebyshev.theta_eq_theta_coe_floor t
  rw [hfl]
  have h1 := (Chebyshev.theta_le_psi (⌊t⌋₊ : ℝ)).trans (psi_upper ⌊t⌋₊)
  have h2 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have h3 : Real.log ((⌊t⌋₊ : ℝ) + 2) ≤ Real.log (t + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnn : 0 ≤ Real.log ((⌊t⌋₊ : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log ((⌊t⌋₊ : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊t⌋₊])
    linarith
  have hsq : (Real.log ((⌊t⌋₊ : ℝ) + 2) + 2) ^ 2 ≤ (Real.log (t + 2) + 2) ^ 2 :=
    pow_le_pow_left₀ hnn (by linarith) 2
  nlinarith

noncomputable def liF (t : ℝ) : ℝ :=
  t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3 + 6 * t / (Real.log t) ^ 4 +
    24 * t / (Real.log t) ^ 5 + 240 * t / (Real.log t) ^ 6

theorem hasDerivAt_div_log_pow {t : ℝ} (ht : 1 < t) (k : ℕ) :
    HasDerivAt (fun u => u / (Real.log u) ^ k)
      (1 / (Real.log t) ^ k - (k : ℝ) / (Real.log t) ^ (k + 1)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hlog0 : Real.log t ≠ 0 := hlogpos.ne'
  have hpow0 : (Real.log t) ^ k ≠ 0 := pow_ne_zero k hlog0
  have hd1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have hd2 : HasDerivAt (fun u : ℝ => (Real.log u) ^ k) ((k : ℝ) * (Real.log t) ^ (k - 1) * t⁻¹) t := by
    simpa [mul_assoc] using (Real.hasDerivAt_log ht0).fun_pow k
  have hdiv := hd1.fun_div hd2 hpow0
  have hval : (1 * Real.log t ^ k - t * ((k : ℝ) * Real.log t ^ (k - 1) * t⁻¹)) / (Real.log t ^ k) ^ 2 =
      1 / Real.log t ^ k - (k : ℝ) / Real.log t ^ (k + 1) := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  rwa [hval] at hdiv

theorem hasDerivAt_liF {t : ℝ} (ht : 1 < t) :
    HasDerivAt liF (1 / (Real.log t) ^ 2 + (120 - 1440 / Real.log t) / (Real.log t) ^ 6) t := by
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h2 := hasDerivAt_div_log_pow ht 2
  have h3 := (hasDerivAt_div_log_pow ht 3).const_mul 2
  have h4 := (hasDerivAt_div_log_pow ht 4).const_mul 6
  have h5 := (hasDerivAt_div_log_pow ht 5).const_mul 24
  have h6 := (hasDerivAt_div_log_pow ht 6).const_mul 240
  have hsum := (((h2.fun_add h3).fun_add h4).fun_add h5).fun_add h6
  have heq : (fun u => u / Real.log u ^ 2 + 2 * (u / Real.log u ^ 3) + 6 * (u / Real.log u ^ 4) +
      24 * (u / Real.log u ^ 5) + 240 * (u / Real.log u ^ 6)) = liF := by
    funext u; unfold liF; ring
  have hval : 1 / Real.log t ^ 2 - (2 : ℕ) / Real.log t ^ (2 + 1) +
      2 * (1 / Real.log t ^ 3 - (3 : ℕ) / Real.log t ^ (3 + 1)) +
      6 * (1 / Real.log t ^ 4 - (4 : ℕ) / Real.log t ^ (4 + 1)) +
      24 * (1 / Real.log t ^ 5 - (5 : ℕ) / Real.log t ^ (5 + 1)) +
      240 * (1 / Real.log t ^ 6 - (6 : ℕ) / Real.log t ^ (6 + 1)) =
      1 / Real.log t ^ 2 + (120 - 1440 / Real.log t) / Real.log t ^ 6 := by
    push_cast; field_simp; ring
  rw [heq, hval] at hsum
  exact hsum

theorem integral_one_div_log_sq_le {x : ℝ} (hx : 163300 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ liF x + 5400 := by
  have hi1 : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume 2 404 :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num)
  have hi2 : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume 404 163300 :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num)
  have hi3 : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume 163300 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
  have hpart1 : ∫ t in (2 : ℝ)..404, 1 / (Real.log t) ^ 2 ≤ 850 := by
    have hconst : ∫ _t in (2 : ℝ)..404, ((29 / 20 : ℝ) ^ 2) = (404 - 2) * (29 / 20 : ℝ) ^ 2 := by simp
    have hle : ∫ t in (2 : ℝ)..404, 1 / (Real.log t) ^ 2 ≤ ∫ _t in (2 : ℝ)..404, ((29 / 20 : ℝ) ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi1 intervalIntegrable_const
      intro t ht
      have hlog : (20 : ℝ) / 29 ≤ Real.log t := log2_ge.trans (Real.log_le_log (by norm_num) ht.1)
      have hinv : 1 / Real.log t ≤ 29 / 20 := by rw [div_le_iff₀ (by linarith)]; linarith
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hinv 2
    rw [hconst] at hle; linarith
  have hpart2 : ∫ t in (404 : ℝ)..163300, 1 / (Real.log t) ^ 2 ≤ 4550 := by
    have hconst : ∫ _t in (404 : ℝ)..163300, ((1 / 6 : ℝ) ^ 2) = (163300 - 404) * (1 / 6 : ℝ) ^ 2 := by simp
    have hle : ∫ t in (404 : ℝ)..163300, 1 / (Real.log t) ^ 2 ≤ ∫ _t in (404 : ℝ)..163300, ((1 / 6 : ℝ) ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi2 intervalIntegrable_const
      intro t ht
      have hlog : (6 : ℝ) ≤ Real.log t := log404_ge.trans (Real.log_le_log (by norm_num) ht.1)
      have hinv : 1 / Real.log t ≤ 1 / 6 := by rw [div_le_iff₀ (by linarith)]; linarith
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hinv 2
    rw [hconst] at hle; linarith
  have hpart3 : ∫ t in (163300 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ liF x := by
    let g := fun t => 1 / (Real.log t) ^ 2 + (120 - 1440 / Real.log t) / (Real.log t) ^ 6
    have hg_cont : ContinuousOn g (Set.uIcc 163300 x) := by
      rw [Set.uIcc_of_le hx]
      have hlogc : ContinuousOn Real.log (Set.Icc 163300 x) :=
        Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div (hlogc.pow 2)
          (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      · refine ContinuousOn.div ?_ (hlogc.pow 6)
          (fun t ht => pow_ne_zero 6 (Real.log_pos (by linarith [ht.1])).ne')
        exact continuousOn_const.sub (continuousOn_const.div hlogc
          (fun t ht => (Real.log_pos (by linarith [ht.1])).ne'))
    have hftc : ∫ t in (163300 : ℝ)..x, g t = liF x - liF 163300 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le hx] at ht; exact hasDerivAt_liF (by linarith [ht.1]))
        hg_cont.intervalIntegrable
    have hle : ∫ t in (163300 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ ∫ t in (163300 : ℝ)..x, g t := by
      apply intervalIntegral.integral_mono_on hx hi3 hg_cont.intervalIntegrable
      intro t ht
      dsimp only [g]
      have hlog : (12 : ℝ) ≤ Real.log t := log163300_ge.trans (Real.log_le_log (by norm_num) ht.1)
      have hdiv : 1440 / Real.log t ≤ 120 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hnn : 0 ≤ (120 - 1440 / Real.log t) / (Real.log t) ^ 6 := by positivity
      linarith
    have hli0 : 0 ≤ liF 163300 := by
      unfold liF; have : 0 < Real.log 163300 := Real.log_pos (by norm_num); positivity
    linarith
  linarith

theorem integral_one_div_t_log_sq_le {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) ≤ 29 / 20 := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    have hlogc : ContinuousOn Real.log (Set.Icc 2 x) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
    refine continuousOn_const.div (continuousOn_id.mul (hlogc.pow 2)) ?_
    intro t ht
    exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun u => -(1 / Real.log u)) (1 / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 := ((Real.hasDerivAt_log ht0).fun_inv hlog0).fun_neg
    have hfun : (fun u => -(Real.log u)⁻¹) = (fun u => -(1 / Real.log u)) := by funext u; simp [one_div]
    have hval : -(-t⁻¹ / Real.log t ^ 2) = 1 / (t * Real.log t ^ 2) := by field_simp
    rw [hfun, hval] at h1
    exact h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hinv2 : 1 / Real.log 2 ≤ 29 / 20 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [log2_ge]
  have hinvx : 0 ≤ 1 / Real.log x := by positivity
  linarith

theorem pi_le_real {x : ℕ} (hxlo : 163300 ≤ x) (hxhi : x ≤ 40000000000000) {L : ℝ}
    (hLpos : 0 < L) (hL : L ≤ Real.log (x : ℝ)) :
    (Nat.primeCounting x : ℝ) ≤
      (104157 / 100000 : ℝ) * ((x : ℝ) / L) *
        (1 + 1 / L + 2 / L ^ 2 + 6 / L ^ 3 + 24 / L ^ 4 + 240 / L ^ 5) + 195000 := by
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
  have hx163 : (163300 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlo
  have hform := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  rw [Nat.floor_natCast] at hform
  rw [hform]
  have hlogx : 0 < Real.log (x : ℝ) := by linarith
  have hlogx12 : (12 : ℝ) ≤ Real.log (x : ℝ) := log163300_ge.trans (Real.log_le_log (by norm_num) hx163)
  have hEx : 100 * (Real.log ((x : ℝ) + 2) + 2) ^ 2 ≤ 115600 := by
    have h32 := log_le_32 hxhi
    have hnn : 0 ≤ Real.log ((x : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log ((x : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    have hsq : (Real.log ((x : ℝ) + 2) + 2) ^ 2 ≤ 34 ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
    linarith
  have hth_x : θ (x : ℝ) ≤ (104157 / 100000 : ℝ) * (x : ℝ) + 115600 :=
    (theta_upper_real (Nat.cast_nonneg x)).trans (by linarith)
  have hterm1 : θ (x : ℝ) / Real.log (x : ℝ) ≤ (104157 / 100000 : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) + 115600 / 12 := by
    have h1 : θ (x : ℝ) / Real.log (x : ℝ) ≤ ((104157 / 100000 : ℝ) * (x : ℝ) + 115600) / Real.log (x : ℝ) :=
      div_le_div_of_nonneg_right hth_x hlogx.le
    have h2 : 115600 / Real.log (x : ℝ) ≤ 115600 / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx12
    have h3 : ((104157 / 100000 : ℝ) * (x : ℝ) + 115600) / Real.log (x : ℝ) =
        (104157 / 100000 : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) + 115600 / Real.log (x : ℝ) := by ring
    linarith
  have hint_th : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 (x : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr (Chebyshev.integrableOn_theta_div_id_mul_log_sq (x : ℝ))
  have hint_1 : IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume 2 (x : ℝ) :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hint_2 : IntervalIntegrable (fun t => 1 / (t * Real.log t ^ 2)) MeasureTheory.volume 2 (x : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx2]
    have hlogc : ContinuousOn Real.log (Set.Icc 2 (x : ℝ)) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
    refine continuousOn_const.div (continuousOn_id.mul (hlogc.pow 2)) ?_
    intro t ht
    exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hint_le : ∫ t in (2 : ℝ)..(x : ℝ), θ t / (t * Real.log t ^ 2) ≤
      (104157 / 100000 : ℝ) * (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t ^ 2) +
      115600 * (∫ t in (2 : ℝ)..(x : ℝ), 1 / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_1.const_mul _) (hint_2.const_mul _)]
    apply intervalIntegral.integral_mono_on hx2 hint_th ((hint_1.const_mul _).add (hint_2.const_mul _))
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hth_t : θ t ≤ (104157 / 100000 : ℝ) * t + 115600 := by
      have h1 := theta_upper_real ht0.le
      have h2 : Real.log (t + 2) ≤ Real.log ((x : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith [ht.2])
      have hnn : 0 ≤ Real.log (t + 2) + 2 := by
        have : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith); linarith
      have hsq : (Real.log (t + 2) + 2) ^ 2 ≤ (Real.log ((x : ℝ) + 2) + 2) ^ 2 :=
        pow_le_pow_left₀ hnn (by linarith) 2
      linarith
    have hdiv := div_le_div_of_nonneg_right hth_t (by positivity : (0 : ℝ) ≤ t * Real.log t ^ 2)
    have hrew : ((104157 / 100000 : ℝ) * t + 115600) / (t * Real.log t ^ 2) =
        (104157 / 100000 : ℝ) * (1 / Real.log t ^ 2) + 115600 * (1 / (t * Real.log t ^ 2)) := by
      have htne : t ≠ 0 := ht0.ne'
      field_simp
    linarith
  have hi_bound1 := integral_one_div_log_sq_le hx163
  have hi_bound2 := integral_one_div_t_log_sq_le hx2
  have hinv : 1 / Real.log (x : ℝ) ≤ 1 / L := div_le_div_of_nonneg_left (by norm_num) hLpos hL
  have hpow_le : ∀ k : ℕ, 1 / (Real.log (x : ℝ)) ^ k ≤ 1 / L ^ k := fun k => by
    simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hinv k
  have hmain_le : (x : ℝ) / Real.log (x : ℝ) + liF (x : ℝ) ≤
      ((x : ℝ) / L) * (1 + 1 / L + 2 / L ^ 2 + 6 / L ^ 3 + 24 / L ^ 4 + 240 / L ^ 5) := by
    unfold liF
    have h1 := hpow_le 1
    have h2 := hpow_le 2
    have h3 := hpow_le 3
    have h4 := hpow_le 4
    have h5 := hpow_le 5
    have h6 := hpow_le 6
    have hxnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have hstep : (x : ℝ) * (1 / Real.log (x : ℝ) ^ 1 + 1 / Real.log (x : ℝ) ^ 2 +
        2 * (1 / Real.log (x : ℝ) ^ 3) + 6 * (1 / Real.log (x : ℝ) ^ 4) +
        24 * (1 / Real.log (x : ℝ) ^ 5) + 240 * (1 / Real.log (x : ℝ) ^ 6)) ≤
        (x : ℝ) * (1 / L ^ 1 + 1 / L ^ 2 + 2 * (1 / L ^ 3) + 6 * (1 / L ^ 4) +
        24 * (1 / L ^ 5) + 240 * (1 / L ^ 6)) :=
      mul_le_mul_of_nonneg_left (by linarith) hxnn
    have hlhs : (x : ℝ) / Real.log (x : ℝ) + ((x : ℝ) / Real.log (x : ℝ) ^ 2 + 2 * (x : ℝ) / Real.log (x : ℝ) ^ 3 +
        6 * (x : ℝ) / Real.log (x : ℝ) ^ 4 + 24 * (x : ℝ) / Real.log (x : ℝ) ^ 5 + 240 * (x : ℝ) / Real.log (x : ℝ) ^ 6) =
        (x : ℝ) * (1 / Real.log (x : ℝ) ^ 1 + 1 / Real.log (x : ℝ) ^ 2 +
        2 * (1 / Real.log (x : ℝ) ^ 3) + 6 * (1 / Real.log (x : ℝ) ^ 4) +
        24 * (1 / Real.log (x : ℝ) ^ 5) + 240 * (1 / Real.log (x : ℝ) ^ 6)) := by ring
    have hrhs : ((x : ℝ) / L) * (1 + 1 / L + 2 / L ^ 2 + 6 / L ^ 3 + 24 / L ^ 4 + 240 / L ^ 5) =
        (x : ℝ) * (1 / L ^ 1 + 1 / L ^ 2 + 2 * (1 / L ^ 3) + 6 * (1 / L ^ 4) +
        24 * (1 / L ^ 5) + 240 * (1 / L ^ 6)) := by
      have hL0 : L ≠ 0 := hLpos.ne'
      field_simp
    linarith
  nlinarith

-- O(1) precomputed eUp table (zero exponential call-by-name blowup!)
def eScale : ℕ := 1000000000

def eUp : ℕ → ℕ
  | 0 => 1000977040
  | 1 => 1001955035
  | 2 => 1003913893
  | 3 => 1007843105
  | 4 => 1015747725
  | 5 => 1031743441
  | 6 => 1064494529
  | 7 => 1133148603
  | 8 => 1284025757
  | 9 => 1648722145
  | 10 => 2718284712
  | 11 => 7389071776
  | 12 => 54598381711
  | 13 => 2980983285461
  | 14 => 8886261348197858
  | _ => 0

theorem exp_inv1024_le : Real.exp (1 / 1024) ≤ (eUp 0 : ℝ) / eScale := by
  have hb := Real.exp_bound (x := (1 : ℝ) / 1024) (n := 4) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
  have h1 := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1024)] at h1
  norm_num [eUp, eScale] at h1 ⊢
  linarith

theorem eUp_sq_ok : ∀ i : Fin 14, eUp i.val * eUp i.val ≤ eUp (i.val + 1) * eScale := by decide

theorem exp_pow2_le {i : ℕ} (hi : i < 15) : Real.exp ((2 ^ i : ℕ) / 1024 : ℝ) ≤ (eUp i : ℝ) / eScale := by
  induction i with
  | zero => simpa using exp_inv1024_le
  | succ i ih =>
    have hexp : Real.exp ((2 ^ (i + 1) : ℕ) / 1024 : ℝ) = (Real.exp ((2 ^ i : ℕ) / 1024 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp]
    have hsq : (Real.exp ((2 ^ i : ℕ) / 1024 : ℝ)) ^ 2 ≤ ((eUp i : ℝ) / eScale) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (ih (by omega)) 2
    refine hsq.trans ?_
    have hSpos : (0 : ℝ) < (eScale : ℝ) := by norm_num [eScale]
    rw [div_pow, div_le_div_iff₀ (by positivity) hSpos]
    have hnat : eUp i * eUp i ≤ eUp (i + 1) * eScale := eUp_sq_ok ⟨i, by omega⟩
    have hcast : ((eUp i * eUp i : ℕ) : ℝ) ≤ ((eUp (i + 1) * eScale : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    nlinarith

def expUbGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc =>
    let acc' := if Nat.mod m 2 == 1 then
      Nat.div (Nat.add (Nat.mul acc (eUp (Nat.sub 14 n))) (Nat.sub eScale 1)) eScale
    else acc
    expUbGo n (Nat.div m 2) acc'

def expUbNat (m : ℕ) : ℕ :=
  let acc := expUbGo 15 m eScale
  Nat.div (Nat.add acc (Nat.sub eScale 1)) eScale

theorem ceil_div_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ (a + (b - 1)) / b * b := by
  have hrem := Nat.mod_lt (a + (b - 1)) hb
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  rw [mul_comm] at hdm
  omega

theorem expUbGo_spec : ∀ (n m acc : ℕ) (base : ℕ), n ≤ 15 → m < 2 ^ n →
    Real.exp ((base : ℝ) / 1024) ≤ (acc : ℝ) / eScale →
    Real.exp (((base + m * 2 ^ (15 - n) : ℕ) : ℝ) / 1024) ≤ (expUbGo n m acc : ℝ) / eScale := by
  intro n
  induction n with
  | zero =>
    intro m acc base _ hm hacc
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simpa [expUbGo] using hacc
  | succ n ih =>
    intro m acc base hn hm hacc
    unfold expUbGo
    dsimp only
    rw [nat_mod_eq, nat_div_eq, nat_sub_eq, nat_div_eq, nat_add_eq, nat_mul_eq, nat_sub_eq]
    have hidx : 14 - n = 15 - (n + 1) := by omega
    have h2 : 15 - n = (15 - (n + 1)) + 1 := by omega
    have hdiv_lt : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hm2 : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    by_cases hodd : m % 2 = 1
    · have hbeq : (m % 2 == 1) = true := by simp [hodd]
      simp only [hbeq, ↓reduceIte, hidx]
      have hstep : Real.exp (((base + 2 ^ (15 - (n + 1)) : ℕ) : ℝ) / 1024) ≤
          (((acc * eUp (15 - (n + 1)) + (eScale - 1)) / eScale : ℕ) : ℝ) / eScale := by
        have hadd : (((base + 2 ^ (15 - (n + 1)) : ℕ) : ℝ) / 1024) =
            (base : ℝ) / 1024 + ((2 ^ (15 - (n + 1)) : ℕ) : ℝ) / 1024 := by push_cast; ring
        rw [hadd, Real.exp_add]
        have hmul := mul_le_mul hacc (exp_pow2_le (i := 15 - (n + 1)) (by omega)) (Real.exp_pos _).le (by positivity)
        refine hmul.trans ?_
        have hSpos : (0 : ℝ) < (eScale : ℝ) := by norm_num [eScale]
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hSpos]
        have hnat := ceil_div_mul_ge (acc * eUp (15 - (n + 1))) eScale (by decide)
        have hcast : ((acc * eUp (15 - (n + 1)) : ℕ) : ℝ) ≤
            (((acc * eUp (15 - (n + 1)) + (eScale - 1)) / eScale * eScale : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simp only [Nat.cast_mul] at hcast
        nlinarith
      have hrec := ih (m / 2) _ (base + 2 ^ (15 - (n + 1))) (by omega) hdiv_lt hstep
      have hbe : base + m * 2 ^ (15 - (n + 1)) = (base + 2 ^ (15 - (n + 1))) + (m / 2) * 2 ^ (15 - n) := by
        set q := m / 2
        have hq : m = 2 * q + 1 := by omega
        rw [h2, pow_succ, hq]; ring
      rw [hbe]
      exact hrec
    · have hmod0 : m % 2 = 0 := by omega
      have hbeq : (m % 2 == 1) = false := by simp [hmod0]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (m / 2) acc base (by omega) hdiv_lt hacc
      have hbe : base + m * 2 ^ (15 - (n + 1)) = base + (m / 2) * 2 ^ (15 - n) := by
        set q := m / 2
        have hq : m = 2 * q := by omega
        rw [h2, pow_succ, hq]; ring
      rw [hbe]
      exact hrec

theorem exp_le_expUbNat {m : ℕ} (hm : m < 2 ^ 15) : Real.exp ((m : ℝ) / 1024) ≤ (expUbNat m : ℝ) := by
  have h1 := expUbGo_spec 15 m eScale 0 le_rfl hm (by norm_num [eScale])
  simp only [Nat.sub_self, pow_zero, mul_one, zero_add] at h1
  refine h1.trans ?_
  unfold expUbNat
  dsimp only
  rw [nat_div_eq, nat_add_eq, nat_sub_eq]
  have hSpos : (0 : ℝ) < (eScale : ℝ) := by norm_num [eScale]
  rw [div_le_iff₀ hSpos]
  exact_mod_cast ceil_div_mul_ge (expUbGo 15 m eScale) eScale (by decide)

def analyticStep (x m : ℕ) : ℕ :=
  let m2 := Nat.mul m m
  let m3 := Nat.mul m2 m
  let m4 := Nat.mul m3 m
  let m5 := Nat.mul m4 m
  let m6 := Nat.mul m5 m
  let poly := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m5 (Nat.mul 1024 m4))
      (Nat.mul 2097152 m3)) (Nat.mul 6442450944 m2))
      (Nat.mul 26388279066624 m)) 270215977642229760
  let num := Nat.mul (Nat.mul 104157 x) (Nat.mul 1024 poly)
  let den := Nat.mul 100000 m6
  Nat.add (Nat.add (Nat.div num den) 1) 195000

theorem pi_le_analyticStep {x m : ℕ} (hxlo : 163300 ≤ x) (hxhi : x ≤ 40000000000000)
    (hm1 : 1 ≤ m) (hmhi : m < 2 ^ 15) (hxm : expUbNat m ≤ x) :
    Nat.primeCounting x ≤ analyticStep x m := by
  have hlog : ((m : ℝ) / 1024) ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (exp_le_expUbNat hmhi).trans (by exact_mod_cast hxm)
  have hpi := pi_le_real hxlo hxhi (L := (m : ℝ) / 1024) (by positivity) hlog
  have hmain : (104157 / 100000 : ℝ) * ((x : ℝ) / ((m : ℝ) / 1024)) *
      (1 + 1 / ((m : ℝ) / 1024) + 2 / ((m : ℝ) / 1024) ^ 2 + 6 / ((m : ℝ) / 1024) ^ 3 +
       24 / ((m : ℝ) / 1024) ^ 4 + 240 / ((m : ℝ) / 1024) ^ 5) + 195000 ≤ (analyticStep x m : ℝ) := by
    set poly := m ^ 5 + 1024 * m ^ 4 + 2097152 * m ^ 3 + 6442450944 * m ^ 2 + 26388279066624 * m + 270215977642229760
    set num := 104157 * x * (1024 * poly)
    set den := 100000 * m ^ 6
    have hden_pos : 0 < den := by dsimp [den]; positivity
    have hdiv_lt : (num : ℝ) / (den : ℝ) ≤ ((num / den + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_mul_div_succ num hden_pos
      have hcast : (num : ℝ) ≤ ((den * (num / den + 1) : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at hcast ⊢; linarith
    have heq_alg : (104157 / 100000 : ℝ) * ((x : ℝ) / ((m : ℝ) / 1024)) *
        (1 + 1 / ((m : ℝ) / 1024) + 2 / ((m : ℝ) / 1024) ^ 2 + 6 / ((m : ℝ) / 1024) ^ 3 +
         24 / ((m : ℝ) / 1024) ^ 4 + 240 / ((m : ℝ) / 1024) ^ 5) = (num : ℝ) / (den : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [num, den, poly]; push_cast; field_simp; ring
    have hstep_eq : analyticStep x m = num / den + 1 + 195000 := by
      unfold analyticStep
      dsimp only
      simp only [nat_add_eq, nat_mul_eq, nat_div_eq]
      dsimp only [num, den, poly]
      have hpoly : m * m * m * m * m + 1024 * (m * m * m * m) + 2097152 * (m * m * m) +
          6442450944 * (m * m) + 26388279066624 * m + 270215977642229760 =
          m ^ 5 + 1024 * m ^ 4 + 2097152 * m ^ 3 + 6442450944 * m ^ 2 +
          26388279066624 * m + 270215977642229760 := by ring
      have hden : 100000 * (m * m * m * m * m * m) = 100000 * m ^ 6 := by ring
      rw [hpoly, hden]
    rw [heq_alg]
    have hcast2 : ((num / den + 1 : ℕ) : ℝ) + 195000 = ((num / den + 1 + 195000 : ℕ) : ℝ) := by push_cast; ring
    have hstep_cast : ((num / den + 1 + 195000 : ℕ) : ℝ) = ((analyticStep x m : ℕ) : ℝ) := by
      exact_mod_cast hstep_eq.symm
    linarith
  exact_mod_cast hpi.trans hmain

def backStep (k b : ℕ) : ℕ := min b (Nat.primeCounting (k * (b + 1322164) - 20868473))

theorem backStep_mono (k : ℕ) : Monotone (backStep k) := by
  intro a b hab
  apply min_le_min hab
  exact Nat.monotone_primeCounting (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473)

def checkAnalyticChain (k : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | cur, [], target => Nat.ble cur target
  | cur, (m, nxt) :: rest, target =>
    let x := Nat.sub (Nat.mul k (Nat.add cur 1322164)) 20868473
    if Nat.ble 163300 x && Nat.ble x 40000000000000 && Nat.ble 1 m && Nat.blt m 32768 &&
       Nat.ble (expUbNat m) x && Nat.ble (analyticStep x m) nxt then
      checkAnalyticChain k nxt rest target
    else false

theorem checkAnalyticChain_sound (k : ℕ) : ∀ (steps : List (ℕ × ℕ)) (b u target : ℕ),
    b ≤ u → checkAnalyticChain k u steps target = true → (backStep k)^[steps.length] b ≤ target := by
  intro steps
  induction steps with
  | nil =>
    intro b u target hbu hchk
    simp only [checkAnalyticChain, Nat.ble_eq] at hchk
    exact hbu.trans hchk
  | cons p rest ih =>
    intro b u target hbu hchk
    rcases p with ⟨m, nxt⟩
    simp only [checkAnalyticChain] at hchk
    split_ifs at hchk with hc
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      have hstep : backStep k b ≤ nxt := by
        have hm := backStep_mono k hbu
        refine hm.trans ?_
        unfold backStep
        exact (min_le_right u _).trans ((pi_le_analyticStep h1 h2 h3 (by omega) h5).trans h6)
      simpa only [List.length_cons, Function.iterate_succ_apply] using
        ih (backStep k b) nxt target hstep hchk


theorem backStep_le_self (k b : ℕ) : backStep k b ≤ b := min_le_left _ _

theorem backStep_iter_mono (k n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (backStep k)^[n] a ≤ (backStep k)^[n] b := by
  induction n generalizing a b with
  | zero => exact hab
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (backStep_mono k hab)

theorem backStep_iter_anti (k b : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (backStep k)^[n] b ≤ (backStep k)^[m] b := by
  induction hmn with
  | refl => exact le_rfl
  | @step n' _ ih =>
    rw [Function.iterate_succ_apply']
    exact (backStep_le_self k _).trans ih

theorem checkAnalyticChain_sound_len (k N : ℕ) (steps : List (ℕ × ℕ)) (b u target : ℕ)
    (hN : steps.length = N) (hbu : b ≤ u) (hchk : checkAnalyticChain k u steps target = true) :
    (backStep k)^[N] b ≤ target :=
  hN ▸ checkAnalyticChain_sound k steps b u target hbu hchk

end Zone1

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
namespace H2Small
open H2Seg
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
end H2Phi
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
end H2Masks
end

section
namespace Swar64
open Finset

def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card

def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d

def pop64 (t : ℕ) : ℕ :=
  let v := Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)
  let u := Nat.add (Nat.land v 0x3333333333333333) (Nat.land (Nat.shiftRight v 2) 0x3333333333333333)
  let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) 0x0f0f0f0f0f0f0f0f
  Nat.mod w 255

def swar64 (M5 M3 M0F MFF T : ℕ) : ℕ :=
  let v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
  let u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
  let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
  let w1 := Nat.add w (Nat.shiftRight w 8)
  let w2 := Nat.add w1 (Nat.shiftRight w1 16)
  Nat.land (Nat.add w2 (Nat.shiftRight w2 32)) MFF

def rank2 (D tot T t : ℕ) : ℕ :=
  let r := Nat.land t 63
  let sh := Nat.sub t r
  let base := Nat.sub tot (Nat.mod (Nat.shiftRight D sh) 0xffffffffffffffff)
  let tail := pop64 (Nat.land (Nat.shiftRight T sh) (Nat.sub (Nat.shiftLeft 1 r) 1))
  Nat.add base tail

-- Base-B packing helper
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * B ^ i

theorem pack_digits (B t n : ℕ) : pack B (fun i => t / B ^ i % B) n = t % B ^ n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl

theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n + 1) = f 0 + B * pack B (fun i => f (i + 1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_comm, mul_assoc, add_comm]

theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B ^ i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

theorem pack_lt {B n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    pack B f n < B ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ]
    have h1 := Nat.mul_le_mul_right (B ^ n) (show f n + 1 ≤ B from hf n (by omega))
    have h2 := ih (fun i hi => hf i (by omega))
    nlinarith

-- Byte extraction
def byteAt (x k : ℕ) : ℕ := (x >>> (8 * k)) % 256

theorem byteAt_eq_div_mod (x k : ℕ) : byteAt x k = x / 256 ^ k % 256 := by
  unfold byteAt
  rw [Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [pow_mul]; rfl]

theorem byteAt_lt (x k : ℕ) : byteAt x k < 256 := Nat.mod_lt _ (by decide)

theorem testBit_byteAt (x k b : ℕ) :
    (byteAt x k).testBit b = (decide (b < 8) && x.testBit (8 * k + b)) := by
  unfold byteAt
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem byteAt_eq_zero_of_lt {x N k : ℕ} (hx : x < 256 ^ N) (hk : N ≤ k) : byteAt x k = 0 := by
  rw [byteAt_eq_div_mod]
  have h1 : 256 ^ N ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx h1), Nat.zero_mod]

theorem eq_of_byteAt_eq {x y : ℕ} (h : ∀ k, byteAt x k = byteAt y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun z => z.testBit (i % 8)) (h (i / 8))
  rw [testBit_byteAt, testBit_byteAt] at h1
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdiv : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simpa [hm, hdiv] using h1

theorem byteAt_land (x y k : ℕ) : byteAt (Nat.land x y) k = Nat.land (byteAt x k) (byteAt y k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (x &&& y) k).testBit b = (byteAt x k &&& byteAt y k).testBit b
  rw [testBit_byteAt, Nat.testBit_and, Nat.testBit_and, testBit_byteAt, testBit_byteAt]
  by_cases hb : b < 8 <;> simp [hb]

theorem byteAt_shiftRight_mul (x d k : ℕ) : byteAt (Nat.shiftRight x (8 * d)) k = byteAt x (d + k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (x >>> (8 * d)) k).testBit b = (byteAt x (d + k)).testBit b
  rw [testBit_byteAt, testBit_byteAt, Nat.testBit_shiftRight]
  have : 8 * d + (8 * k + b) = 8 * (d + k) + b := by omega
  rw [this]

theorem byteAt_shiftRight_land {x M s k : ℕ} (hs : s < 8) (hM : byteAt M k < 2 ^ (8 - s)) :
    byteAt (Nat.land (Nat.shiftRight x s) M) k = Nat.land (Nat.shiftRight (byteAt x k) s) (byteAt M k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt ((x >>> s) &&& M) k).testBit b = ((byteAt x k >>> s) &&& byteAt M k).testBit b
  rw [testBit_byteAt, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_shiftRight, testBit_byteAt, testBit_byteAt]
  by_cases hb : b < 8 - s
  · have hb8 : b < 8 := by omega
    have hbs : s + b < 8 := by omega
    have hidx : s + (8 * k + b) = 8 * k + (s + b) := by omega
    simp [hb8, hbs, hidx]
  · by_cases hb8 : b < 8
    · have hMf : (byteAt M k).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
      have hM2 : M.testBit (8 * k + b) = false := by
        have := testBit_byteAt M k b
        simp [hb8, hMf] at this
        exact this
      simp [hb8, hM2]
    · simp [hb8]

theorem byteAt_add {x y : ℕ} (h : ∀ k, byteAt x k + byteAt y k < 256) (k : ℕ) :
    byteAt (Nat.add x y) k = byteAt x k + byteAt y k := by
  have hx : ∃ N, x < 256 ^ N ∧ y < 256 ^ N ∧ k < N := by
    refine ⟨max (max x y) k + 1, ?_, ?_, by omega⟩
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
  obtain ⟨N, hxN, hyN, hkN⟩ := hx
  have hpx : pack 256 (byteAt x) N = x := by
    have := pack_digits 256 x N
    simp_rw [← byteAt_eq_div_mod] at this
    rw [this, Nat.mod_eq_of_lt hxN]
  have hpy : pack 256 (byteAt y) N = y := by
    have := pack_digits 256 y N
    simp_rw [← byteAt_eq_div_mod] at this
    rw [this, Nat.mod_eq_of_lt hyN]
  have hsum : Nat.add x y = pack 256 (fun j => byteAt x j + byteAt y j) N := by
    change x + y = _
    conv_lhs => rw [← hpx, ← hpy]
    unfold pack
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _; ring
  rw [byteAt_eq_div_mod, hsum]
  exact field_of_pack (by decide) (fun j => byteAt x j + byteAt y j) (fun j _ => h j) k hkN

theorem byteAt_sub {x y : ℕ} (h : ∀ k, byteAt y k ≤ byteAt x k) (k : ℕ) :
    byteAt (Nat.sub x y) k = byteAt x k - byteAt y k := by
  have hex : ∃ N, x < 256 ^ N ∧ y < 256 ^ N ∧ k < N := by
    refine ⟨max (max x y) k + 1, ?_, ?_, by omega⟩
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
    · exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 256))
  obtain ⟨N, hxN, hyN, hkN⟩ := hex
  set z := pack 256 (fun j => byteAt x j - byteAt y j) N
  have hzb : ∀ j, byteAt z j = byteAt x j - byteAt y j := by
    intro j
    by_cases hj : j < N
    · rw [byteAt_eq_div_mod]
      exact field_of_pack (by decide) _ (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) (byteAt_lt x i)) j hj
    · have hzlt : z < 256 ^ N := pack_lt _ (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) (byteAt_lt x i))
      rw [byteAt_eq_zero_of_lt hzlt (by omega), byteAt_eq_zero_of_lt hxN (by omega), byteAt_eq_zero_of_lt hyN (by omega)]
  have hadd : Nat.add z y = x := by
    apply eq_of_byteAt_eq
    intro j
    rw [byteAt_add (fun i => by rw [hzb]; have := h i; have := byteAt_lt x i; omega), hzb]
    have := h j; omega
  have hsub : Nat.sub x y = z := by
    change x - y = z
    have : z + y = x := hadd
    omega
  rw [hsub, hzb]

-- Byte 4-bit shift helper
theorem byteAt_shiftRight_four (u k : ℕ) :
    byteAt (Nat.shiftRight u 4) k = byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16) := by
  apply Nat.eq_of_testBit_eq
  intro b
  change (byteAt (u >>> 4) k).testBit b = _
  rw [testBit_byteAt, Nat.testBit_shiftRight]
  have hlt : byteAt u k / 16 < 2 ^ 4 := by
    have := byteAt_lt u k; omega
  have heq : byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16) =
      2 ^ 4 * (byteAt u (k + 1) % 16) + byteAt u k / 16 := by ring
  rw [heq, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hb : b < 4
  · simp only [hb, ↓reduceIte, show b < 8 by omega, decide_true, Bool.true_and]
    have hdiv16 : byteAt u k / 16 = byteAt u k >>> 4 := by rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv16, Nat.testBit_shiftRight, testBit_byteAt]
    have : 4 + (8 * k + b) = 8 * k + (4 + b) := by omega
    simp [show 4 + b < 8 by omega, this]
  · simp only [hb, ↓reduceIte]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, testBit_byteAt]
    by_cases hb8 : b < 8
    · have : 4 + (8 * k + b) = 8 * (k + 1) + (b - 4) := by omega
      simp [hb8, show b - 4 < 4 by omega, show b - 4 < 8 by omega, this]
    · simp [hb8, show ¬ (b - 4 < 4) by omega]

-- Single-byte SWAR popcount verified exhaustively for all 256 bytes
def bStep1 (b : ℕ) := Nat.sub b (Nat.land (Nat.shiftRight b 1) 0x55)
def bStep2 (b : ℕ) := Nat.add (Nat.land (bStep1 b) 0x33) (Nat.land (Nat.shiftRight (bStep1 b) 2) 0x33)
def bPop (b : ℕ) := Nat.add (Nat.mod (bStep2 b) 16) (Nat.div (bStep2 b) 16)

theorem byte_swar_ok : ∀ b : Fin 256,
    Nat.land (Nat.shiftRight b.val 1) 0x55 ≤ b.val ∧
    Nat.land (bStep1 b.val) 0x33 + Nat.land (Nat.shiftRight (bStep1 b.val) 2) 0x33 < 256 ∧
    bStep2 b.val % 16 ≤ 4 ∧
    bStep2 b.val / 16 ≤ 4 ∧
    bPop b.val = cntBits b.val 8 ∧
    bPop b.val ≤ 8 := by decide +kernel

theorem periodicF_eq_pack (step d : ℕ) (hstep : 0 < step) :
    periodicF step d = pack (2 ^ step) (fun _ => 1) (2 ^ d) := by
  induction d with
  | zero => simp [periodicF, pack]
  | succ d ih =>
    change (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) = _
    have hlt : periodicF step d < 2 ^ (step * 2 ^ d) := by
      rw [ih, pow_mul]
      exact pack_lt _ (fun _ _ => Nat.one_lt_two_pow (by omega))
    have hlor : (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) =
        2 ^ (step * 2 ^ d) * periodicF step d + periodicF step d := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < step * 2 ^ d
      · simp [hi, show ¬ step * 2 ^ d ≤ i by omega]
      · have hle : step * 2 ^ d ≤ i := by omega
        have hf : (periodicF step d).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))
        simp [hi, hle, hf]
    rw [hlor, ih, add_comm]
    unfold pack
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [one_mul, pow_mul, ← pow_add]

theorem byteAt_mul_periodic64 (c W k : ℕ) (hc : c < 2 ^ 64) :
    byteAt (Nat.mul c (periodicF 64 W)) k = if k < 8 * 2 ^ W then byteAt c (k % 8) else 0 := by
  have hp : Nat.mul c (periodicF 64 W) = pack (2 ^ 64) (fun _ => c) (2 ^ W) := by
    change c * periodicF 64 W = _
    rw [periodicF_eq_pack 64 W (by decide)]
    unfold pack
    rw [mul_sum]
    apply sum_congr rfl
    intro i _; ring
  have hlt : Nat.mul c (periodicF 64 W) < 256 ^ (8 * 2 ^ W) := by
    rw [hp, show (256 : ℕ) ^ (8 * 2 ^ W) = (2 ^ 64) ^ (2 ^ W) by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_mul]; congr 1; ring]
    exact pack_lt _ (fun _ _ => hc)
  split_ifs with hk
  · set j := k / 8
    have hj : j < 2 ^ W := by omega
    have hword : (Nat.mul c (periodicF 64 W)) / (2 ^ 64) ^ j % 2 ^ 64 = c := by
      rw [hp]; exact field_of_pack (by positivity) _ (fun _ _ => hc) j hj
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_byteAt, testBit_byteAt]
    by_cases hb : b < 8
    · simp only [hb, decide_true, Bool.true_and]
      have h1 := congrArg (fun z => z.testBit (8 * (k % 8) + b)) hword
      have h2 : (Nat.mul c (periodicF 64 W) / (2 ^ 64) ^ j % 2 ^ 64).testBit (8 * (k % 8) + b) =
          (Nat.mul c (periodicF 64 W)).testBit (64 * j + (8 * (k % 8) + b)) := by
        rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        simp [show 8 * (k % 8) + b < 64 by omega]
      rw [h2] at h1
      have hidx : 64 * j + (8 * (k % 8) + b) = 8 * k + b := by omega
      rw [hidx] at h1
      exact h1
    · simp [hb]
  · exact byteAt_eq_zero_of_lt hlt (by omega)

theorem byteAt_c5 (r : ℕ) (hr : r < 8) : byteAt 0x5555555555555555 r = 0x55 :=
  (show ∀ j : Fin 8, byteAt 0x5555555555555555 j.val = 0x55 from by decide +kernel) ⟨r, hr⟩
theorem byteAt_c3 (r : ℕ) (hr : r < 8) : byteAt 0x3333333333333333 r = 0x33 :=
  (show ∀ j : Fin 8, byteAt 0x3333333333333333 j.val = 0x33 from by decide +kernel) ⟨r, hr⟩
theorem byteAt_c0f (r : ℕ) (hr : r < 8) : byteAt 0x0f0f0f0f0f0f0f0f r = 0x0f :=
  (show ∀ j : Fin 8, byteAt 0x0f0f0f0f0f0f0f0f j.val = 0x0f from by decide +kernel) ⟨r, hr⟩
theorem byteAt_cff (r : ℕ) (hr : r < 8) : byteAt 0x00000000000000ff r = if r = 0 then 0xff else 0 :=
  (show ∀ j : Fin 8, byteAt 0x00000000000000ff j.val = if j.val = 0 then 0xff else 0 from by decide +kernel) ⟨r, hr⟩

theorem swar_bytes {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) :
    let P64 := periodicF 64 W
    let M5 := Nat.mul 0x5555555555555555 P64
    let M3 := Nat.mul 0x3333333333333333 P64
    let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
    let v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
    let u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
    let w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
    ∀ k, byteAt w k = if k < 8 * 2 ^ W then cntBits (byteAt T k) 8 else 0 := by
  intro P64 M5 M3 M0F v u w k
  have hT256 : T < 256 ^ (8 * 2 ^ W) := by
    rwa [show (256 : ℕ) ^ (8 * 2 ^ W) = 2 ^ (64 * 2 ^ W) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]; congr 1; ring]
  have hM5 : ∀ j, byteAt M5 j = if j < 8 * 2 ^ W then 0x55 else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c5 _ (Nat.mod_lt _ (by decide))
    · rfl
  have hM3 : ∀ j, byteAt M3 j = if j < 8 * 2 ^ W then 0x33 else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c3 _ (Nat.mod_lt _ (by decide))
    · rfl
  have hM0F : ∀ j, byteAt M0F j = if j < 8 * 2 ^ W then 0x0f else 0 := fun j => by
    rw [byteAt_mul_periodic64 _ W j (by decide)]
    split_ifs with h
    · exact byteAt_c0f _ (Nat.mod_lt _ (by decide))
    · rfl
  have hsh1 : ∀ j, byteAt (Nat.land (Nat.shiftRight T 1) M5) j =
      if j < 8 * 2 ^ W then Nat.land (Nat.shiftRight (byteAt T j) 1) 0x55 else 0 := by
    intro j
    rw [byteAt_shiftRight_land (by decide) (by rw [hM5]; split_ifs <;> decide), hM5]
    split_ifs <;> simp
  have hv : ∀ j, byteAt v j = if j < 8 * 2 ^ W then bStep1 (byteAt T j) else 0 := by
    intro j
    have hle : ∀ i, byteAt (Nat.land (Nat.shiftRight T 1) M5) i ≤ byteAt T i := by
      intro i; rw [hsh1]
      split_ifs with hi
      · exact (byte_swar_ok ⟨byteAt T i, byteAt_lt T i⟩).1
      · exact Nat.zero_le _
    rw [byteAt_sub hle, hsh1]
    split_ifs with hj
    · rfl
    · rw [byteAt_eq_zero_of_lt hT256 (by omega)]
  have hu : ∀ j, byteAt u j = if j < 8 * 2 ^ W then bStep2 (byteAt T j) else 0 := by
    intro j
    have ha : ∀ i, byteAt (Nat.land v M3) i = if i < 8 * 2 ^ W then Nat.land (bStep1 (byteAt T i)) 0x33 else 0 := by
      intro i; rw [byteAt_land, hv, hM3]; split_ifs <;> simp
    have hb : ∀ i, byteAt (Nat.land (Nat.shiftRight v 2) M3) i =
        if i < 8 * 2 ^ W then Nat.land (Nat.shiftRight (bStep1 (byteAt T i)) 2) 0x33 else 0 := by
      intro i
      rw [byteAt_shiftRight_land (by decide) (by rw [hM3]; split_ifs <;> decide), hv, hM3]
      split_ifs <;> simp
    have hadd_lt : ∀ i, byteAt (Nat.land v M3) i + byteAt (Nat.land (Nat.shiftRight v 2) M3) i < 256 := by
      intro i; rw [ha, hb]
      split_ifs with hi
      · exact (byte_swar_ok ⟨byteAt T i, byteAt_lt T i⟩).2.1
      · decide
    rw [byteAt_add hadd_lt, ha, hb]
    split_ifs <;> rfl
  have hu_nib : ∀ j, byteAt u j % 16 ≤ 4 ∧ byteAt u j / 16 ≤ 4 := by
    intro j; rw [hu]
    split_ifs with hj
    · exact ⟨(byte_swar_ok ⟨byteAt T j, byteAt_lt T j⟩).2.2.1, (byte_swar_ok ⟨byteAt T j, byteAt_lt T j⟩).2.2.2.1⟩
    · simp
  have hu_lt : ∀ j, byteAt u j + byteAt (Nat.shiftRight u 4) j < 256 := by
    intro j
    rw [byteAt_shiftRight_four]
    have h1 := hu_nib j
    have h2 := hu_nib (j + 1)
    omega
  rw [byteAt_land, byteAt_add hu_lt, hM0F]
  split_ifs with hk
  · rw [byteAt_shiftRight_four]
    have h1 := hu_nib k
    have h2 := hu_nib (k + 1)
    have hland : ∀ z, Nat.land z 0x0f = z % 16 := fun z => Nat.and_two_pow_sub_one_eq_mod z 4
    rw [hland]
    have hmod : (byteAt u k + (byteAt u k / 16 + 16 * (byteAt u (k + 1) % 16))) % 16 =
        byteAt u k % 16 + byteAt u k / 16 := by omega
    rw [hmod, hu, if_pos hk]
    exact (byte_swar_ok ⟨byteAt T k, byteAt_lt T k⟩).2.2.2.2.1
  · simp

theorem cntBits_le (s N : ℕ) : cntBits s N ≤ N :=
  (card_filter_le ..).trans_eq (card_range N)

theorem cntBits_split (s a b : ℕ) : cntBits s (a + b) = cntBits s a + cntBits (s >>> a) b := by
  unfold cntBits
  have hu : (range (a + b)).filter (fun i => s.testBit i) =
      (range a).filter (fun i => s.testBit i) ∪
      ((range b).filter (fun j => (s >>> a).testBit j)).map (addLeftEmbedding a) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_map, addLeftEmbedding_apply, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hi, hb⟩
      by_cases h : i < a
      · left; exact ⟨h, hb⟩
      · right; refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le (by omega)]
    · rintro (⟨h1, h2⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hd : Disjoint ((range a).filter (fun i => s.testBit i))
      (((range b).filter (fun j => (s >>> a).testBit j)).map (addLeftEmbedding a)) := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [mem_filter, mem_range, mem_map, addLeftEmbedding_apply] at h1 h2
    obtain ⟨j, _, rfl⟩ := h2
    omega
  rw [hu, card_union_of_disjoint hd, card_map]

theorem cntBits_eq_sum_bytes (s m : ℕ) :
    cntBits s (8 * m) = ∑ k ∈ range m, cntBits (byteAt s k) 8 := by
  induction m with
  | zero => simp [cntBits]
  | succ m ih =>
    rw [show 8 * (m + 1) = 8 * m + 8 by ring, cntBits_split, ih, sum_range_succ]
    congr 1
    unfold cntBits
    congr 1
    ext b
    simp only [mem_filter, mem_range, Nat.testBit_shiftRight, testBit_byteAt]
    constructor
    · rintro ⟨hb, ht⟩; exact ⟨hb, by simp [hb, ht]⟩
    · rintro ⟨hb, ht⟩; simp [hb] at ht; exact ⟨hb, ht⟩

theorem cntBits_eq_sum_words (s m : ℕ) :
    cntBits s (64 * m) = ∑ j ∈ range m, cntBits ((s >>> (64 * j)) % 2 ^ 64) 64 := by
  induction m with
  | zero => simp [cntBits]
  | succ m ih =>
    rw [show 64 * (m + 1) = 64 * m + 64 by ring, cntBits_split, ih, sum_range_succ]
    congr 1
    unfold cntBits
    congr 1
    ext b
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hb, ht⟩; exact ⟨hb, by simp [hb, ht]⟩
    · rintro ⟨hb, ht⟩; simp [hb] at ht; exact ⟨hb, ht⟩

theorem pack_modEq_sum {B M n : ℕ} (hB : B ≡ 1 [MOD M]) (f : ℕ → ℕ) :
    pack B f n ≡ ∑ i ∈ range n, f i [MOD M] := by
  induction n with
  | zero => simp [pack, Nat.ModEq]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, sum_range_succ]
    refine ih.add ?_
    simpa using (hB.pow n).mul_left (f n)

theorem pop64_eq {t : ℕ} (ht : t < 2 ^ 64) : pop64 t = cntBits t 64 := by
  have hb := swar_bytes (T := t) (W := 0) (by simpa using ht)
  have hp0 : periodicF 64 0 = 1 := rfl
  simp only [hp0, show ∀ c, Nat.mul c 1 = c from fun _ => Nat.mul_one _] at hb
  set w := Nat.land (Nat.add
    (Nat.add (Nat.land (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 0x3333333333333333)
      (Nat.land (Nat.shiftRight (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 2) 0x3333333333333333))
    (Nat.shiftRight (Nat.add (Nat.land (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 0x3333333333333333)
      (Nat.land (Nat.shiftRight (Nat.sub t (Nat.land (Nat.shiftRight t 1) 0x5555555555555555)) 2) 0x3333333333333333)) 4))
    0x0f0f0f0f0f0f0f0f
  change w % 255 = cntBits t 64
  have hwlt : w < 256 ^ 8 := by
    have h1 : w ≤ 0x0f0f0f0f0f0f0f0f := Nat.and_le_right
    omega
  have hwp : w = pack 256 (fun k => cntBits (byteAt t k) 8) 8 := by
    have hd := pack_digits 256 w 8
    rw [Nat.mod_eq_of_lt hwlt] at hd
    rw [← hd]
    unfold pack
    apply sum_congr rfl
    intro k hk
    dsimp only
    rw [← byteAt_eq_div_mod, hb k, if_pos (by simpa using mem_range.mp hk)]
  have hmod : w ≡ cntBits t 64 [MOD 255] := by
    rw [hwp, show (64 : ℕ) = 8 * 8 by decide, cntBits_eq_sum_bytes]
    exact pack_modEq_sum (by decide : 256 ≡ 1 [MOD 255]) _
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt (lt_of_le_of_lt (cntBits_le t 64) (by decide))]

theorem swar64_eq_pack {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) :
    let P64 := periodicF 64 W
    swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T =
      pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) := by
  intro P64
  set M5 := Nat.mul 0x5555555555555555 P64
  set M3 := Nat.mul 0x3333333333333333 P64
  set M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  set MFF := Nat.mul 0x00000000000000ff P64
  set v := Nat.sub T (Nat.land (Nat.shiftRight T 1) M5)
  set u := Nat.add (Nat.land v M3) (Nat.land (Nat.shiftRight v 2) M3)
  set w := Nat.land (Nat.add u (Nat.shiftRight u 4)) M0F
  set w1 := Nat.add w (Nat.shiftRight w 8)
  set w2 := Nat.add w1 (Nat.shiftRight w1 16)
  set w3 := Nat.add w2 (Nat.shiftRight w2 32)
  have hw : ∀ k, byteAt w k = if k < 8 * 2 ^ W then cntBits (byteAt T k) 8 else 0 :=
    swar_bytes hT
  have hw_le : ∀ k, byteAt w k ≤ 8 := fun k => by
    rw [hw]; split_ifs; exact cntBits_le _ _; exact Nat.zero_le _
  have hw1 : ∀ k, byteAt w1 k = byteAt w k + byteAt w (k + 1) := fun k => by
    rw [byteAt_add (fun i => by rw [show (8 : ℕ) = 8 * 1 by rfl, byteAt_shiftRight_mul]; have := hw_le i; have := hw_le (1 + i); omega)]
    rw [show (8 : ℕ) = 8 * 1 by rfl, byteAt_shiftRight_mul, Nat.add_comm 1 k]
  have hw1_le : ∀ k, byteAt w1 k ≤ 16 := fun k => by
    rw [hw1]; have := hw_le k; have := hw_le (k + 1); omega
  have hw2 : ∀ k, byteAt w2 k = byteAt w1 k + byteAt w1 (k + 2) := fun k => by
    rw [byteAt_add (fun i => by rw [show (16 : ℕ) = 8 * 2 by rfl, byteAt_shiftRight_mul]; have := hw1_le i; have := hw1_le (2 + i); omega)]
    rw [show (16 : ℕ) = 8 * 2 by rfl, byteAt_shiftRight_mul, Nat.add_comm 2 k]
  have hw2_le : ∀ k, byteAt w2 k ≤ 32 := fun k => by
    rw [hw2]; have := hw1_le k; have := hw1_le (k + 2); omega
  have hw3 : ∀ k, byteAt w3 k = byteAt w2 k + byteAt w2 (k + 4) := fun k => by
    rw [byteAt_add (fun i => by rw [show (32 : ℕ) = 8 * 4 by rfl, byteAt_shiftRight_mul]; have := hw2_le i; have := hw2_le (4 + i); omega)]
    rw [show (32 : ℕ) = 8 * 4 by rfl, byteAt_shiftRight_mul, Nat.add_comm 4 k]
  have hw3_sum : ∀ j < 2 ^ W, byteAt w3 (8 * j) = cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 := by
    intro j hj
    have h8 : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 = ∑ i ∈ range 8, cntBits (byteAt T (8 * j + i)) 8 := by
      rw [show (64 : ℕ) = 8 * 8 by decide, cntBits_eq_sum_bytes]
      apply sum_congr rfl
      intro i hi
      have hi8 := mem_range.mp hi
      congr 1
      apply Nat.eq_of_testBit_eq
      intro b
      rw [testBit_byteAt, testBit_byteAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hb : b < 8
      · have : 64 * j + (8 * i + b) = 8 * (8 * j + i) + b := by omega
        simp [hb, show 8 * i + b < 64 by omega, this]
      · simp [hb]
    rw [h8, hw3, hw2, hw2, hw1, hw1, hw1, hw1]
    simp only [hw, show 8 * j < 8 * 2 ^ W by omega,
      show 8 * j + 1 < 8 * 2 ^ W by omega, show 8 * j + 2 < 8 * 2 ^ W by omega,
      show 8 * j + 2 + 1 < 8 * 2 ^ W by omega, show 8 * j + 4 < 8 * 2 ^ W by omega,
      show 8 * j + 4 + 1 < 8 * 2 ^ W by omega, show 8 * j + 4 + 2 < 8 * 2 ^ W by omega,
      show 8 * j + 4 + 2 + 1 < 8 * 2 ^ W by omega, ↓reduceIte]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hMFF : ∀ k, byteAt MFF k = if k < 8 * 2 ^ W ∧ k % 8 = 0 then 0xff else 0 := fun k => by
    rw [byteAt_mul_periodic64 _ W k (by decide)]
    split_ifs with h1 h2
    · rw [byteAt_cff _ (Nat.mod_lt _ (by decide)), if_pos h2.2]
    · rw [byteAt_cff _ (Nat.mod_lt _ (by decide)), if_neg (fun hm => h2 ⟨h1, hm⟩)]
    · omega
    · rfl
  apply eq_of_byteAt_eq
  intro k
  change byteAt (Nat.land w3 MFF) k = _
  rw [byteAt_land, hMFF]
  have hplt : pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) < 256 ^ (8 * 2 ^ W) := by
    rw [show (256 : ℕ) ^ (8 * 2 ^ W) = (2 ^ 64) ^ (2 ^ W) by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_mul]; congr 1; ring]
    exact pack_lt _ (fun _ _ => lt_of_le_of_lt (cntBits_le _ _) (by decide))
  by_cases hk : k < 8 * 2 ^ W
  · set j := k / 8
    have hj : j < 2 ^ W := by omega
    have hword := field_of_pack (B := 2 ^ 64) (by positivity)
      (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64)
      (fun _ _ => lt_of_le_of_lt (cntBits_le _ _) (by decide)) j hj
    have hpb : byteAt (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W)) k =
        byteAt (cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (k % 8) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [testBit_byteAt, testBit_byteAt]
      by_cases hb : b < 8
      · simp only [hb, decide_true, Bool.true_and]
        have h1 := congrArg (fun z => z.testBit (8 * (k % 8) + b)) hword
        have h2 : (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) / (2 ^ 64) ^ j % 2 ^ 64).testBit (8 * (k % 8) + b) =
            (pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W)).testBit (64 * j + (8 * (k % 8) + b)) := by
          rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          simp [show 8 * (k % 8) + b < 64 by omega]
        rw [h2, show 64 * j + (8 * (k % 8) + b) = 8 * k + b by omega] at h1
        exact h1
      · simp [hb]
    rw [hpb]
    by_cases hm : k % 8 = 0
    · simp only [hk, hm, and_self, ↓reduceIte]
      have hkeq : k = 8 * j := by omega
      rw [hkeq, hw3_sum j hj]
      have hland : ∀ z, Nat.land z 0xff = z % 256 := fun z => Nat.and_two_pow_sub_one_eq_mod z 8
      have hcntlt : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 < 256 :=
        lt_of_le_of_lt (cntBits_le _ _) (by decide)
      rw [hland, Nat.mod_eq_of_lt hcntlt]
      unfold byteAt
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      exact (Nat.mod_eq_of_lt hcntlt).symm
    · simp only [hk, hm, and_false, ↓reduceIte]
      change (byteAt w3 k &&& 0) = _
      rw [Nat.and_zero]
      have hlt256 : cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 < 256 ^ 1 :=
        lt_of_le_of_lt (cntBits_le _ _) (by decide)
      exact (byteAt_eq_zero_of_lt hlt256 (by omega)).symm
  · simp only [hk, false_and, ↓reduceIte]
    change (byteAt w3 k &&& 0) = _
    rw [Nat.and_zero]
    exact (byteAt_eq_zero_of_lt hplt (by omega)).symm

theorem pack_shiftRight_words {B : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < B) (n q : ℕ) (hq : q ≤ n) :
    pack B f n / B ^ q = pack B (fun j => f (q + j)) (n - q) := by
  have h1 : pack B f n = pack B f q + B ^ q * pack B (fun j => f (q + j)) (n - q) := by
    unfold pack
    conv_lhs => rw [show n = q + (n - q) by omega]
    rw [sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_add]; ring
  have hlt : pack B f q < B ^ q := pack_lt f (fun j _ => hf j)
  have hBpos : 0 < B ^ q := by
    have : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    positivity
  rw [h1, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hlt, zero_add]

theorem swar64_shift_mod {T W q : ℕ} (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hq : q ≤ 2 ^ W) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    Nat.mod (Nat.shiftRight D (64 * q)) 0xffffffffffffffff =
      ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 := by
  intro P64 D
  have hD : D = pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * j)) % 2 ^ 64) 64) (2 ^ W) :=
    swar64_eq_pack hT
  have hsh : Nat.shiftRight D (64 * q) =
      pack (2 ^ 64) (fun j => cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) (2 ^ W - q) := by
    change D >>> (64 * q) = _
    rw [Nat.shiftRight_eq_div_pow, hD, pow_mul]
    exact pack_shiftRight_words _ (fun j => lt_of_le_of_lt (cntBits_le _ _) (by decide)) (2 ^ W) q hq
  change Nat.shiftRight D (64 * q) % 0xffffffffffffffff = _
  rw [hsh]
  have hmod := pack_modEq_sum (M := 0xffffffffffffffff) (by decide : 2 ^ 64 ≡ 1 [MOD 0xffffffffffffffff])
    (fun j => cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) (n := 2 ^ W - q)
  have hsum_le : ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 < 0xffffffffffffffff := by
    calc ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64
        ≤ ∑ _j ∈ range (2 ^ W - q), 64 := sum_le_sum (fun j _ => cntBits_le _ 64)
      _ = (2 ^ W - q) * 64 := by simp
      _ ≤ 64 * 2 ^ W := by nlinarith [Nat.sub_le (2 ^ W) q]
      _ < 0xffffffffffffffff := hW
  unfold Nat.ModEq at hmod
  rw [hmod, Nat.mod_eq_of_lt hsum_le]

theorem swar64_tot {T W : ℕ} (hT : T < 2 ^ (64 * 2 ^ W)) (hW : 64 * 2 ^ W < 0xffffffffffffffff) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    Nat.mod D 0xffffffffffffffff = cntBits T (64 * 2 ^ W) := by
  intro P64 D
  have h := swar64_shift_mod (q := 0) hT hW (Nat.zero_le _)
  dsimp only at h
  rw [Nat.mul_zero, Nat.sub_zero] at h
  have hsr : Nat.shiftRight D 0 = D := rfl
  rw [hsr] at h
  rw [h, cntBits_eq_sum_words]
  simp only [Nat.zero_add]

theorem rank2_eq {T W t : ℕ} (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (ht : t ≤ 64 * 2 ^ W) :
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    rank2 D (Nat.mod D 0xffffffffffffffff) T t = cntBits T t := by
  intro P64 D
  unfold rank2
  have hr : Nat.land t 63 = t % 64 := Nat.and_two_pow_sub_one_eq_mod t 6
  set r := t % 64
  set q := t / 64
  have hsh : Nat.sub t (Nat.land t 63) = 64 * q := by
    rw [hr]; change t - t % 64 = 64 * (t / 64); omega
  have hq : q ≤ 2 ^ W := by omega
  have hr64 : r < 64 := Nat.mod_lt t (by decide)
  have htot : Nat.mod D 0xffffffffffffffff = cntBits T (64 * 2 ^ W) := swar64_tot hT hW
  have hsuf : Nat.mod (Nat.shiftRight D (64 * q)) 0xffffffffffffffff =
      ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 :=
    swar64_shift_mod hT hW hq
  have hbase : cntBits T (64 * 2 ^ W) - ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 =
      cntBits T (64 * q) := by
    rw [cntBits_eq_sum_words, cntBits_eq_sum_words]
    have hsplit : ∑ j ∈ range (2 ^ W), cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 =
        ∑ j ∈ range q, cntBits ((T >>> (64 * j)) % 2 ^ 64) 64 +
        ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64 := by
      conv_lhs => rw [show 2 ^ W = q + (2 ^ W - q) by omega]
      rw [sum_range_add]
    rw [hsplit]
    exact Nat.add_sub_cancel _ _
  have htail : pop64 (Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (Nat.shiftLeft 1 r) 1)) =
      cntBits (T >>> (64 * q)) r := by
    have hpow : Nat.shiftLeft 1 r = 2 ^ r := by change 1 <<< r = 2 ^ r; simp [Nat.shiftLeft_eq]
    rw [hpow]
    have hland : Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (2 ^ r) 1) = (T >>> (64 * q)) % 2 ^ r :=
      Nat.and_two_pow_sub_one_eq_mod (T >>> (64 * q)) r
    rw [hland]
    have hlt64 : (T >>> (64 * q)) % 2 ^ r < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hr64.le)
    rw [pop64_eq hlt64]
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  dsimp only
  rw [hsh, hr, htot, hsuf]
  change (cntBits T (64 * 2 ^ W) - ∑ j ∈ range (2 ^ W - q), cntBits ((T >>> (64 * (q + j))) % 2 ^ 64) 64) +
      pop64 (Nat.land (Nat.shiftRight T (64 * q)) (Nat.sub (Nat.shiftLeft 1 r) 1)) = cntBits T t
  rw [hbase, htail, ← cntBits_split, show 64 * q + r = t by omega]

end Swar64
end

section
open Finset
namespace H2Count
open H2Phi H2Seg Swar64
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (_hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg Swar64 H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
namespace H2Glue
open H2Phi H2Seg Swar64 H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end


section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13,17] ++ primesE 256 18 18 289 8 ++ primesE 20480 289 289 (y+1) 15
theorem primes_ok {y : ℕ} (ha : 289 ≤ y + 1) (hb : y ≤ 40958) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 18 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
end

section
namespace H2FastLog
def lgStep : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun D ih m => Bool.rec (Nat.add (Nat.pow 2 D) (ih (Nat.shiftRight m (Nat.pow 2 D))))
    (ih m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0))
theorem beq_f {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hb : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem log2_shift {m k : ℕ} (h : m / 2 ^ k ≠ 0) :
    Nat.log2 m = k + Nat.log2 (m / 2 ^ k) := by
  have hm : m ≠ 0 := by
    intro h0; apply h; simp [h0]
  have h1 := Nat.log2_self_le h
  have h2 := @Nat.lt_log2_self (m / 2 ^ k)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt hm]
    have : m < (m / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ k) (by positivity)
      nlinarith [Nat.div_add_mod m (2 ^ k), Nat.mod_lt m (show 0 < 2 ^ k by positivity)]
    calc m < (m / 2 ^ k + 1) * 2 ^ k := this
      _ ≤ 2 ^ (Nat.log2 (m / 2 ^ k) + 1) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + Nat.log2 (m / 2 ^ k) + 1) := by rw [← pow_add]; ring_nf
  · rw [Nat.le_log2 hm]
    calc 2 ^ (k + Nat.log2 (m / 2 ^ k)) = 2 ^ Nat.log2 (m / 2 ^ k) * 2 ^ k := by
          rw [pow_add, mul_comm]
      _ ≤ m / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ m := Nat.div_mul_le_self m _
theorem lgStep_eq : ∀ (D m : ℕ), m < 2 ^ 2 ^ D → lgStep D m = Nat.log2 m := by
  intro D
  induction D with
  | zero =>
    intro m hm
    have : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases this with rfl | rfl <;> rfl
  | succ D ih =>
    intro m hm
    show Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.pow 2 D) (lgStep D (Nat.shiftRight m (Nat.pow 2 D))))
      (lgStep D m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0) = _
    have hs : Nat.shiftRight m (Nat.pow 2 D) = m / 2 ^ 2 ^ D := by
      show m >>> 2 ^ D = _
      exact Nat.shiftRight_eq_div_pow m _
    rw [hs]
    by_cases h0 : m / 2 ^ 2 ^ D = 0
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = true := by rw [h0]; rfl
      rw [hb]
      apply ih
      rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
      · exact h
      · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = false := beq_f h0
      rw [hb]
      show 2 ^ D + lgStep D (m / 2 ^ 2 ^ D) = _
      rw [ih, log2_shift h0]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert hm using 2
      rw [pow_succ]; ring
theorem lgStep_shift {m : ℕ} (D : ℕ) (h0 : Nat.shiftRight m (2 ^ D) = 0) :
    lgStep D m = Nat.log2 m := by
  apply lgStep_eq
  change m >>> 2 ^ D = 0 at h0
  rw [Nat.shiftRight_eq_div_pow] at h0
  rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
  · exact h
  · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
def flogBig (m : ℕ) : ℕ :=
  Bool.rec (Nat.log2 m) (lgStep 16 m) (Nat.beq (Nat.shiftRight m 65536) 0)
theorem flogBig_eq (m : ℕ) : flogBig m = Nat.log2 m := by
  unfold flogBig
  by_cases h0 : Nat.shiftRight m 65536 = 0
  · rw [show Nat.beq (Nat.shiftRight m 65536) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 16 h0
  · rw [beq_f h0]
def flog (m : ℕ) : ℕ :=
  Bool.rec (flogBig m) (lgStep 6 m) (Nat.beq (Nat.shiftRight m 64) 0)
theorem flog_eq (m : ℕ) : flog m = Nat.log2 m := by
  unfold flog
  by_cases h0 : Nat.shiftRight m 64 = 0
  · rw [show Nat.beq (Nat.shiftRight m 64) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 6 h0
  · rw [beq_f h0]; exact flogBig_eq m
theorem flog_fun : flog = Nat.log2 := funext flog_eq
end H2FastLog
end

section
open Finset
namespace WordMid
def select (z : ℕ) := Nat.land (Nat.shiftRight 0x218868f01f892dc5a234e5595fbabc9d6fd27fd52e8b58e980805bf7b19cd47aa73cf9128d004d984e9ed03035e83c29c1000 (Nat.mul 6 (Nat.mod z 67))) 63

def wordGo (f : ℕ → ℕ) (a fuel m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih v =>
    let rest := Nat.land v (Nat.sub v 1)
    let n := select (Nat.xor v rest)
    Bool.rec (Nat.add (f (Nat.add a n)) (ih rest)) 0 (Nat.beq v 0)) fuel m

def word (f : ℕ → ℕ) (a m : ℕ) := wordGo f a 64 m

def chunks (f : ℕ → ℕ) (fuel t a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih v j => Bool.rec (Nat.add (word f j (Nat.land v 0xffffffffffffffff))
      (ih (Nat.shiftRight v 64) (Nat.add j 64))) 0 (Nat.beq v 0))
    fuel t a

def sliceBits (B a b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight B a) (Nat.sub (Nat.shiftLeft 1 (Nat.sub b a)) 1)

def sumSlice (m a len : ℕ) (f : ℕ → ℕ) : ℕ :=
  chunks f (Nat.shiftRight (Nat.add len 63) 6) m a

theorem select_pow {k : ℕ} (hk : k < 64) : select (2^k) = k :=
  (show ∀ j : Fin 64, select (2^j.val) = j.val from by decide +kernel) ⟨k,hk⟩

theorem peel {v : ℕ} (hv : v ≠ 0) (hb : v < 2^64) :
    ∃ i < 64, v.testBit i = true ∧ select (v ^^^ (v &&& (v-1))) = i ∧
      ∀ j, (v &&& (v-1)).testBit j = (decide (j ≠ i) && v.testBit j) := by
  obtain ⟨i, m, ⟨k, hk⟩, he⟩ := Nat.exists_eq_two_pow_mul_odd hv
  have e : v = 2^(i+1) * k + 2^i := by rw [he,hk,pow_succ]; ring
  have pos : 0 < 2^i := by positivity
  have cap : 2^i < 2^(i+1) := by rw [pow_succ]; omega
  have e' : v-1 = 2^(i+1) * k + (2^i-1) := by omega
  have hi : i < 64 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have bit (j : ℕ) : v.testBit j =
      (if j < i+1 then decide (i=j) else k.testBit (j-(i+1))) := by
    rw [e,Nat.testBit_two_pow_mul_add _ cap,Nat.testBit_two_pow]
  have rest (j : ℕ) : (v &&& (v-1)).testBit j = (decide (j ≠ i) && v.testBit j) := by
    rw [Nat.testBit_and,e',Nat.testBit_two_pow_mul_add _ (by omega : 2^i-1 < 2^(i+1)),
      Nat.testBit_two_pow_sub_one,bit]
    by_cases h : j < i+1
    · by_cases hj : j=i <;> simp_all [eq_comm]
    · have : j ≠ i := by omega
      simp [h,this]
  have peak : v.testBit i = true := by simp [bit]
  refine ⟨i, hi, peak, ?_, rest⟩
  have hx : v ^^^ (v &&& (v-1)) = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,rest,Nat.testBit_two_pow]
    by_cases h : j=i
    · subst j; simp [peak]
    · simp [h,Ne.symm h]
  rw [hx, select_pow hi]

def slots (m n : ℕ) := (range n).filter (m.testBit ·)

theorem wordGo_ok (f : ℕ → ℕ) (a fuel m : ℕ) (hb : m < 2^64)
    (hc : (slots m 64).card ≤ fuel) :
    wordGo f a fuel m = ∑ i ∈ slots m 64, f (a+i) := by
  induction fuel generalizing m with
  | zero =>
    have : slots m 64 = ∅ := card_eq_zero.mp (by omega)
    simp [this,wordGo]
  | succ n ih =>
    by_cases hm : m=0
    · subst m; simp [wordGo,slots]
    · obtain ⟨i, hi, hbit, hsel, hrest⟩ := peel hm hb
      let r := m &&& (m-1)
      have hr : slots r 64 = (slots m 64).erase i := by
        ext j; simp [slots,r,hrest,and_left_comm]
      have hin : i ∈ slots m 64 := by simp [slots,hi,hbit]
      have hrc : (slots r 64).card ≤ n := by
        rw [hr,card_erase_of_mem hin]; omega
      have hrb : r < 2^64 := lt_of_le_of_lt Nat.and_le_left hb
      change Bool.rec (motive := fun _ => ℕ) (f (a + select (m ^^^ r)) + wordGo f a n r)
        0 (Nat.beq m 0) = _
      rw [H2FastLog.beq_f hm, show select (m ^^^ r) = i from hsel,ih r hrb hrc,hr]
      exact add_sum_erase (slots m 64) (fun j => f (a+j)) hin


def tally (f : ℕ → ℕ) (a m n : ℕ) :=
  ∑ j ∈ range n, if m.testBit j then f (a+j) else 0

theorem chunks_ok (f : ℕ → ℕ) (fuel m a : ℕ) :
    chunks f fuel m a = tally f a m (64*fuel) := by
  induction fuel generalizing m a with
  | zero => simp [chunks,tally]
  | succ n ih =>
    by_cases hm : m=0
    · subst m; simp [chunks,tally]
    · let lo := m &&& 0xffffffffffffffff
      have hlo : lo = m % 2^64 := Nat.and_two_pow_sub_one_eq_mod m 64
      have hw : word f a lo = tally f a m 64 := by
        rw [word, wordGo_ok _ _ _ _ (hlo ▸ Nat.mod_lt _ (by positivity))
          ((card_filter_le ..).trans_eq (card_range 64))]
        simp only [slots, sum_filter, tally]
        apply sum_congr rfl
        intro j hj
        rw [hlo, Nat.testBit_mod_two_pow]; simp only [mem_range.mp hj, decide_true, Bool.true_and]
      change Bool.rec (motive := fun _ => ℕ)
        (word f a lo + chunks f n (m >>> 64) (a+64)) 0 (Nat.beq m 0) = _
      rw [H2FastLog.beq_f hm]
      change word f a lo + chunks f n (m >>> 64) (a+64) = _
      rw [hw, ih, show 64*(n+1) = 64+64*n by omega]
      simp only [tally,sum_range_add,Nat.testBit_shiftRight,add_assoc]


theorem sliceBits_eq (B a b : ℕ) : sliceBits B a b = (B >>> a) % 2 ^ (b - a) := by
  unfold sliceBits
  have h1 : Nat.shiftLeft 1 (Nat.sub b a) = 2 ^ (b - a) := by
    change 1 <<< (b - a) = 2 ^ (b - a); simp [Nat.shiftLeft_eq]
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (B >>> a) (b - a)

theorem sumSlice_eq (B a b : ℕ) (f : ℕ → ℕ) :
    sumSlice (sliceBits B a b) a (b - a) f =
      ∑ i ∈ (Ico a b).filter (fun i => B.testBit i), f i := by
  unfold sumSlice
  rw [chunks_ok, sliceBits_eq]
  have hsh : Nat.shiftRight (Nat.add (b - a) 63) 6 = (b - a + 63) / 64 := by
    change (b - a + 63) >>> 6 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [hsh]
  set d := b - a
  set m := (B >>> a) % 2 ^ d
  set N := 64 * ((d + 63) / 64)
  have hdN : d ≤ N := by dsimp [N]; omega
  unfold tally
  rw [← sum_filter]
  apply sum_bij (fun j _ => a + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico] at hj ⊢
    have hm : m.testBit j = true := hj.2
    rw [show m = (B >>> a) % 2 ^ d from rfl, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro _ _ _ _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    refine ⟨i - a, ?_, by omega⟩
    simp only [mem_filter, mem_range, m, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    simpa [Nat.add_sub_of_le hi.1.1] using hi.2
  · intro _ _; rfl

theorem sliceBits_eq_zero_iff (B a b : ℕ) :
    sliceBits B a b = 0 ↔ (Ico a b).filter (fun i => B.testBit i) = ∅ := by
  rw [sliceBits_eq, eq_empty_iff_forall_notMem]
  constructor
  · intro h0 i hi
    simp only [mem_filter, mem_Ico] at hi
    have htb : ((B >>> a) % 2 ^ (b - a)).testBit (i - a) = false := by rw [h0, Nat.zero_testBit]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at htb
    have h1 : i - a < b - a := by omega
    have h2 : a + (i - a) = i := by omega
    simp [h1, h2, hi.2] at htb
  · intro hemp
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < b - a
    · have hnm := hemp (a + j)
      simp only [mem_filter, mem_Ico, not_and] at hnm
      have hf : B.testBit (a + j) ≠ true := hnm ⟨by omega, by omega⟩
      cases hb : B.testBit (a + j)
      · simp
      · exact absurd hb hf
    · simp [hj]
end WordMid
end

section
open Finset H2Seg H2Small H2Mu H2Masks H2Count H2Demo H2TargetOrd H2FastLog Swar64 WordMid
namespace Mid64

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))

theorem periodicF_eq_periodic : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    change Nat.lor (periodicF step d) (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) = _
    rw [ih]; rfl

def cpatF (p depth len : ℕ) : ℕ := Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem cpatF_eq : cpatF = cpat := by funext p d l; simp only [cpatF, periodicF_eq_periodic]; rfl

def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1
theorem depthF_eq : depthF = depthOf := by funext S p; simp only [depthF, flog_fun]; rfl

def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1
theorem depthCF_eq : depthCF = depthC := by funext N m; simp only [depthCF, flog_fun]; rfl

def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
def nextRF (R y p : ℕ) := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
theorem nextRF_eq : nextRF = nextR := by
  funext R y p; simp only [nextRF, nextR, cEntry, cpatF_eq, depthCF_eq]

def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : H2Phi.Φ z k = Fc k ((z + 1) / 2) := phi_odd hk

theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2

def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2 * (A + j) + 1)

theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p + 1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S + p ≤ p * 2 ^ (depthOf S p) :=
    (Nat.lt_mul_div_succ (S + p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S + p) / p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h, hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩

theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (_ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬ p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab

theorem initial (A S : ℕ) : Matches (2 ^ S - 1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m; omega

theorem clr_lt {A T p d S : ℕ} (hT : T < 2 ^ S) : clr A T p d S < 2 ^ S :=
  lt_of_le_of_lt Nat.and_le_left hT

theorem Fc_step {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) :
    Fc r (A + u) = Fc r A + cntBits T u := by
  have hsplit : Fc r (A + u) = Fc r A + ((range u).filter (fun j => Surv r (2 * (A + j) + 1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hsplit]
  congr 1
  unfold cntBits
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj, hs⟩; exact ⟨hj, (ht j (by omega)).mpr hs⟩
  · rintro ⟨hj, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩

theorem Fc_clip {T A S r : ℕ} (ht : Matches T A S r) (t : ℕ) :
    Fc r (min t (A + S)) = Fc r (min t A) + cntBits T (min S (t - A)) := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show t - A = 0 by omega, min_eq_right (Nat.zero_le _)]
    simp [cntBits]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A + S) = A + min S (t - A) by omega]
    exact Fc_step ht (min_le_left _ _)

def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1))
def target (w n : ℕ) := (w / n + 1) / 2

theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega

theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)

theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (p := n) (c := t + 1) hn (by omega)
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega] at h
  unfold target cut
  change n < max a (min b (w / (2 * t + 1) + 1)) ↔ _
  omega

theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬ b ≤ n by omega, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu, sum_union hd]

theorem card_bits_eq_sub {B a b : ℕ} (hab : a ≤ b) :
    (bits B a b).card = cntBits B b - cntBits B a := by
  have h := bits_split (B := B) (Nat.zero_le a) hab (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have h0 (n : ℕ) : (bits B 0 n).card = cntBits B n := by
    unfold bits cntBits; rw [Nat.Ico_zero_eq_range]
  rw [h0 b, h0 a] at h
  omega

def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)

theorem prefixTotal_step {T B w a b A W k : ℕ}
    (ht : Matches T A (64 * 2 ^ W) k) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (ha : 0 < a) (hab : a ≤ b) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    let tot := Nat.mod D 0xffffffffffffffff
    let u := cut w a b (A + S)
    let v := cut w a b A
    prefixTotal B w a b k (A + S) = prefixTotal B w a b k A +
      ((bits B a u).card * tot +
        sumSlice (sliceBits B u v) u (v - u)
          (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))) := by
  intro S P64 D tot u v
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    change max a (min b (w / (2 * (A + S) + 1) + 1)) ≤ max a (min b (w / (2 * A + 1) + 1))
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  have hmain : prefixTotal B w a b k (A + S) =
      prefixTotal B w a b k A + ∑ n ∈ bits B a b, cntBits T (min S (target w n - A)) := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    exact Fc_clip ht (target w n)
  rw [hmain]
  congr 1
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have htot : tot = cntBits T S := swar64_tot hT hW
  have hfull : ∑ n ∈ bits B a u, cntBits T (min S (target w n - A)) = (bits B a u).card * tot := by
    rw [htot]
    trans ∑ _n ∈ bits B a u, cntBits T S
    · apply sum_congr rfl
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
      rw [show min S (target w n - A) = S by omega]
    · simp
  have hzero : ∑ n ∈ bits B v b, cntBits T (min S (target w n - A)) = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    rw [show min S (target w n - A) = 0 by omega]
    simp [cntBits]
  have hloc : ∑ n ∈ bits B u v, cntBits T (min S (target w n - A)) =
      sumSlice (sliceBits B u v) u (v - u)
        (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)) := by
    rw [sumSlice_eq]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A + S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    have hsh : Nat.shiftRight (Nat.add (Nat.div w n) 1) 1 = target w n := by
      change (w / n + 1) >>> 1 = (w / n + 1) / 2
      rw [Nat.shiftRight_eq_div_pow]
    have hmin : min S (target w n - A) = target w n - A := by omega
    rw [hmin, hsh]
    exact (rank2_eq hT hW (by omega)).symm
  rw [hfull, hzero, Nat.add_zero, hloc]

noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· ≤ r))
noncomputable def prior (y k : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· < k))

def signTotal (x y r A sg R : ℕ) := prefixTotal (sg &&& R) (x / r) (y / r + 1) (y + 1) r A
def level (x y r A P N R : ℕ) : ℤ := (signTotal x y r A P R : ℤ) - signTotal x y r A N R

theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]

theorem level_final {x y r s A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2)
    (hr : r.Prime) (h3 : 3 ≤ r) (_hry : r ≤ y) (hA : (x / (y + 1) + 1) / 2 ≤ A) :
    H2Lmo.Inner r (y + 1) y x = level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) := by
  set R := rough y r PL with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, rough, testBit_roughMask (by omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
      simp at hpr; omega
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, h3', h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3', fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3', h4⟩
      have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
      refine ⟨⟨⟨h1pos, h2⟩, h3', fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  unfold level signTotal prefixTotal
  push_cast
  have hval : ∀ n, y / r + 1 ≤ n → ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
      (Fc r (min (target (x / r) n) A) : ℤ) := by
    intro n hn
    have hnr := (Nat.div_lt_iff_lt_mul hr.pos).mp (show y / r < n by generalize y / r = Q at hn; omega)
    have hw := Nat.div_le_div_left (a := x) (show y + 1 ≤ n * r by omega) (by omega)
    have he : (x / r) / n = x / (n * r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc h3]
    simp only [target, he, min_eq_left (show (x / (n * r) + 1) / 2 ≤ A by omega)]
  congr 1
  · have hsetP : ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r)).filter
        (fun n => ArithmeticFunction.moebius n = 1) = bits (posMask y s PL &&& R) (y / r + 1) (y + 1) := by
      ext n
      rw [mem_filter, hmem, bits, mem_filter, mem_Ico, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3', h4⟩, h5⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        exact ⟨⟨h1, by omega⟩, (testBit_posMask hPL hs h2).mpr ⟨h1pos, h3', h5⟩, (hRbit n h1pos h2).mpr h4⟩
      · rintro ⟨⟨h1, h2⟩, hP, hRb⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        have hny : n ≤ y := by omega
        obtain ⟨_, h3', h5⟩ := (testBit_posMask hPL hs hny).mp hP
        exact ⟨⟨h1, hny, h3', (hRbit n h1pos hny).mp hRb⟩, h5⟩
    rw [hsetP]
    apply sum_congr rfl
    intro n hn
    exact hval n (mem_Ico.mp (mem_filter.mp hn).1).1
  · have hsetN : ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r)).filter
        (fun n => ArithmeticFunction.moebius n = -1) = bits (negMask y s PL &&& R) (y / r + 1) (y + 1) := by
      ext n
      rw [mem_filter, hmem, bits, mem_filter, mem_Ico, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3', h4⟩, h5⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        exact ⟨⟨h1, by omega⟩, (testBit_negMask hPL hs h2).mpr ⟨h1pos, h3', h5⟩, (hRbit n h1pos h2).mpr h4⟩
      · rintro ⟨⟨h1, h2⟩, hN, hRb⟩
        have h1pos : 1 ≤ n := by generalize y / r = Q at h1; omega
        have hny : n ≤ y := by omega
        obtain ⟨_, h3', h5⟩ := (testBit_negMask hPL hs hny).mp hN
        exact ⟨⟨h1, hny, h3', (hRbit n h1pos hny).mp hRb⟩, h5⟩
    rw [hsetN]
    apply sum_congr rfl
    intro n hn
    exact hval n (mem_Ico.mp (mem_filter.mp hn).1).1

theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y + 1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y + 1) p) (y + 1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      have ⟨hm, hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm, decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, hy⟩, by simp⟩)⟩
      have ⟨hq, hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq, decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y + 1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2 ^ j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2 ^ j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬ q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]

theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p + 1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp

end Mid64
end

section
namespace Spread16
open Finset Swar64

theorem prefix_pack (B : ℕ) {n : ℕ} (f : ℕ → ℕ) :
    pack B f n * pack B (fun _ => 1) n ≡ pack B (fun i => ∑ j ∈ range (i + 1), f j) n [MOD B ^ n] := by
  induction n generalizing f with
  | zero => simp [pack, Nat.ModEq]
  | succ n ih =>
    have hpre : ∀ i, ∑ j ∈ range (i + 1 + 1), f j = f 0 + ∑ j ∈ range (i + 1), f (j + 1) := by
      intro i; rw [sum_range_succ']; ring
    have hrhs : pack B (fun i => ∑ j ∈ range (i + 1), f j) (n + 1) =
        f 0 * pack B (fun _ => 1) (n + 1) + B * pack B (fun i => ∑ j ∈ range (i + 1), f (j + 1)) n := by
      rw [pack_head]
      simp only [hpre, pack, add_mul, sum_add_distrib, ← mul_sum, one_mul]
      rw [sum_range_succ' (f := fun i => B ^ i)]
      simp only [pow_succ, ← sum_mul, pow_zero, Nat.zero_add, sum_range_one]
      ring
    rw [hrhs, pack_head B f n, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h1 := (ih (fun j => f (j + 1))).mul_left' B
    rw [← pow_succ'] at h1
    refine Nat.ModEq.trans ?_ h1
    have hrep : pack B (fun _ => 1) (n + 1) = pack B (fun _ => 1) n + B ^ n := by
      unfold pack; rw [sum_range_succ]; simp
    rw [hrep, mul_add, mul_add]
    have hmul : B * (pack B (fun j => f (j + 1)) n * B ^ n) =
        pack B (fun j => f (j + 1)) n * B ^ (n + 1) := by rw [pow_succ']; ring
    rw [hmul]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))

theorem periodicF_eq_pack (step d : ℕ) (hstep : 0 < step) :
    periodicF step d = pack (2 ^ step) (fun _ => 1) (2 ^ d) := by
  induction d with
  | zero => simp [periodicF, pack]
  | succ d ih =>
    change (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) = _
    have hlt : periodicF step d < 2 ^ (step * 2 ^ d) := by
      rw [ih, pow_mul]
      exact pack_lt _ (fun _ _ => Nat.one_lt_two_pow (by omega))
    have hlor : (periodicF step d ||| (periodicF step d <<< (step * 2 ^ d))) =
        2 ^ (step * 2 ^ d) * periodicF step d + periodicF step d := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < step * 2 ^ d
      · simp [hi, show ¬ step * 2 ^ d ≤ i by omega]
      · have hle : step * 2 ^ d ≤ i := by omega
        have hf : (periodicF step d).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))
        simp [hi, hle, hf]
    rw [hlor, ih, add_comm]
    unfold pack
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => by simp only [one_mul, pow_mul, ← pow_add]

def stageMask (B j : ℕ) : ℕ :=
  let ones := Nat.sub (Nat.shiftLeft 1 (Nat.pow 2 j)) 1
  let rep := periodicF (Nat.mul 32 (Nat.pow 2 j)) (Nat.sub (Nat.sub B 1) j)
  Nat.mul ones rep

theorem testBit_stageMask {B j b : ℕ} (hj : j < B) :
    (stageMask B j).testBit b =
      decide (b < 16 * 2 ^ B ∧ b % (32 * 2 ^ j) < 2 ^ j) := by
  unfold stageMask
  set w := 2 ^ j
  set st := 32 * w
  set cnt := 2 ^ (B - 1 - j)
  have hwpos : 0 < w := by positivity
  have hstpos : 0 < st := by omega
  have hones : Nat.sub (Nat.shiftLeft 1 (Nat.pow 2 j)) 1 = 2 ^ w - 1 := by
    change (1 <<< w) - 1 = _; simp [Nat.shiftLeft_eq]
  have hst_eq : Nat.mul 32 (Nat.pow 2 j) = st := rfl
  have hcnt_mul : st * cnt = 16 * 2 ^ B := by
    have hpow : 2 ^ j * 2 ^ (B - 1 - j) = 2 ^ (B - 1) := by rw [← pow_add]; congr 1; omega
    have hB1 : 2 * 2 ^ (B - 1) = 2 ^ B := by rw [← pow_succ']; congr 1; omega
    dsimp [st, cnt, w]; linarith [hpow, hB1]
  have hp : Nat.mul (2 ^ w - 1) (periodicF st (B - 1 - j)) = pack (2 ^ st) (fun _ => 2 ^ w - 1) cnt := by
    change (2 ^ w - 1) * periodicF st (B - 1 - j) = _
    rw [periodicF_eq_pack st (B - 1 - j) hstpos]
    unfold pack; rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
  rw [hones, hst_eq]
  change (Nat.mul (2 ^ w - 1) (periodicF st (B - 1 - j))).testBit b = _
  rw [hp]
  have hlt_ones : 2 ^ w - 1 < 2 ^ st := by
    have h1 : 2 ^ w ≤ 2 ^ st := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ w := by positivity
    omega
  by_cases hb : b < 16 * 2 ^ B
  · set q := b / st
    set r := b % st
    have hq : q < cnt := by
      rw [Nat.div_lt_iff_lt_mul hstpos, mul_comm, hcnt_mul]; exact hb
    have hr : r < st := Nat.mod_lt b hstpos
    have hfld := field_of_pack (B := 2 ^ st) (by positivity) (fun _ => 2 ^ w - 1) (fun _ _ => hlt_ones) q hq
    have hbit := congrArg (fun z => z.testBit r) hfld
    rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one] at hbit
    have hidx : st * q + r = b := Nat.div_add_mod b st
    rw [hidx] at hbit
    simp only [hr, decide_true, Bool.true_and] at hbit
    simp only [hb, true_and, hbit, r]
  · have hpack_lt : pack (2 ^ st) (fun _ => 2 ^ w - 1) cnt < 2 ^ (16 * 2 ^ B) := by
      rw [← hcnt_mul, pow_mul 2 st cnt]
      exact pack_lt _ (fun _ _ => hlt_ones)
    have hle : 16 * 2 ^ B ≤ b := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hpack_lt (Nat.pow_le_pow_right (by decide) hle))]
    simp [hb]

def SpreadAt (B k T x : ℕ) : Prop :=
  ∀ b, x.testBit b =
    (decide (b < 16 * 2 ^ B ∧ b % (16 * 2 ^ k) < 2 ^ k) &&
      T.testBit ((b / (16 * 2 ^ k)) * 2 ^ k + b % (16 * 2 ^ k)))

theorem spreadAt_top {B T : ℕ} (hT : T < 2 ^ (2 ^ B)) : SpreadAt B B T T := by
  intro b
  by_cases hb : b < 2 ^ B
  · have hlt16 : b < 16 * 2 ^ B := by omega
    rw [Nat.div_eq_of_lt hlt16, Nat.mod_eq_of_lt hlt16]
    simp [hb, hlt16]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlt16 : b < 16 * 2 ^ B
    · rw [Nat.mod_eq_of_lt hlt16]; simp [hb]
    · simp [hlt16]

def spreadStep (B j x : ℕ) : ℕ :=
  let m := stageMask B j
  let sh := Nat.pow 2 j
  let lo := Nat.land x m
  let hi := Nat.land (Nat.shiftRight x sh) m
  Nat.lor lo (Nat.shiftLeft hi (Nat.mul 16 sh))

theorem spreadAt_step {B j T x : ℕ} (hj : j < B) (hx : SpreadAt B (j + 1) T x) :
    SpreadAt B j T (spreadStep B j x) := by
  intro b
  unfold spreadStep
  set w := 2 ^ j with hw_def
  have hwpos : 0 < w := by positivity
  have hpow1 : 2 ^ (j + 1) = 2 * w := by rw [pow_succ']
  have h16_1 : 16 * 2 ^ (j + 1) = 32 * w := by rw [hpow1]; ring
  change ((x &&& stageMask B j) ||| (((x >>> w) &&& stageMask B j) <<< (16 * w))).testBit b = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_stageMask hj, testBit_stageMask hj, hx, hx, h16_1, hpow1, ← hw_def]
  by_cases hb : b < 16 * 2 ^ B
  · set q := b / (16 * w) with hq_def
    set r := b % (16 * w) with hr_def
    have hqr : 16 * w * q + r = b := Nat.div_add_mod b (16 * w)
    have hr : r < 16 * w := Nat.mod_lt b (by omega)
    by_cases hq2 : q % 2 = 0
    · set k := q / 2
      have hqeq : q = 2 * k := by omega
      have hb_eq : b = 32 * w * k + r := by
        calc b = 16 * w * q + r := hqr.symm
          _ = 16 * w * (2 * k) + r := by rw [hqeq]
          _ = 32 * w * k + r := by ring
      have hb32_div : b / (32 * w) = k := by
        rw [hb_eq, Nat.mul_add_div (by omega : 0 < 32 * w), Nat.div_eq_of_lt (by omega : r < 32 * w), add_zero]
      have hb32_mod : b % (32 * w) = r := by
        rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hhi_false : (decide (b ≥ 16 * w) &&
          ((decide (w + (b - 16 * w) < 16 * 2 ^ B ∧ (w + (b - 16 * w)) % (32 * w) < 2 * w) &&
             T.testBit ((w + (b - 16 * w)) / (32 * w) * (2 * w) + (w + (b - 16 * w)) % (32 * w))) &&
            decide (b - 16 * w < 16 * 2 ^ B ∧ (b - 16 * w) % (32 * w) < w))) = false := by
        by_cases hge : b ≥ 16 * w
        · have hq2pos : 1 ≤ k := by
            by_contra hc; have h0 : k = 0 := by omega
            rw [h0] at hb_eq; omega
          have hsub : b - 16 * w = 32 * w * (k - 1) + (16 * w + r) := by
            have h1 : 32 * w * k = 32 * w * (k - 1) + 32 * w := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              ring
            omega
          have hmod : (b - 16 * w) % (32 * w) = 16 * w + r := by
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp [hge, hmod, show ¬ (16 * w + r < w) by omega]
        · simp [hge]
      rw [hhi_false, Bool.or_false, hb32_div, hb32_mod]
      by_cases hrw : r < w
      · have hidx : k * (2 * w) + r = q * w + r := by rw [hqeq]; ring
        simp [hb, hrw, show r < 2 * w by omega, hidx]
      · simp [hb, hrw]
    · set k := q / 2
      have hqeq : q = 2 * k + 1 := by omega
      have hb_eq : b = 32 * w * k + (16 * w + r) := by
        calc b = 16 * w * q + r := hqr.symm
          _ = 16 * w * (2 * k + 1) + r := by rw [hqeq]
          _ = 32 * w * k + (16 * w + r) := by ring
      have hge : b ≥ 16 * w := by omega
      have hb32_mod : b % (32 * w) = 16 * w + r := by
        rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hlo_false : ((decide (b < 16 * 2 ^ B ∧ b % (32 * w) < 2 * w) &&
            T.testBit (b / (32 * w) * (2 * w) + b % (32 * w))) &&
            decide (b < 16 * 2 ^ B ∧ b % (32 * w) < w)) = false := by
        rw [hb32_mod]; simp [show ¬ (16 * w + r < w) by omega]
      rw [hlo_false, Bool.false_or]
      have hsub : b - 16 * w = 32 * w * k + r := by omega
      have hsub_mod : (b - 16 * w) % (32 * w) = r := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hadd : w + (b - 16 * w) = 32 * w * k + (w + r) := by omega
      by_cases hrw : r < w
      · have hadd_div : (w + (b - 16 * w)) / (32 * w) = k := by
          rw [hadd, Nat.mul_add_div (by omega : 0 < 32 * w), Nat.div_eq_of_lt (by omega : w + r < 32 * w), add_zero]
        have hadd_mod : (w + (b - 16 * w)) % (32 * w) = w + r := by
          rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hidx : k * (2 * w) + (w + r) = q * w + r := by rw [hqeq]; ring
        have hadd_lt : w + (b - 16 * w) < 16 * 2 ^ B := by omega
        simp [hb, hge, hsub_mod, hadd_div, hadd_mod, hrw, show b - 16 * w < 16 * 2 ^ B by omega,
          hadd_lt, show w + r < 2 * w by omega, hidx]
      · simp [hb, hge, hsub_mod, hrw]
  · have hlo : decide (b < 16 * 2 ^ B ∧ b % (32 * w) < w) = false := by simp [hb]
    rw [hlo, Bool.and_false, Bool.false_or]
    have hhi_mask : decide (b - 16 * w < 16 * 2 ^ B ∧ (b - 16 * w) % (32 * w) < w) = false := by
      by_cases hsub_lt : b - 16 * w < 16 * 2 ^ B
      · have h2B : 16 * 2 ^ B ≤ b := by omega
        have h16B : ∃ c, 16 * 2 ^ B = 32 * w * c := by
          refine ⟨2 ^ (B - 1 - j), ?_⟩
          have hpow : 2 * w * 2 ^ (B - 1 - j) = 2 ^ B := by
            rw [← hpow1, ← pow_add]; congr 1; omega
          linarith
        obtain ⟨c, hc⟩ := h16B
        have hcpos : 1 ≤ c := by
          rcases c with _ | c
          · simp at hc
          · omega
        have h32c : 32 * w * c = 32 * w * (c - 1) + 32 * w := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega]
          ring
        set d := (b - 16 * w) - 32 * w * (c - 1)
        have hd1 : 16 * w ≤ d := by omega
        have hd2 : d < 32 * w := by omega
        have hmod : (b - 16 * w) % (32 * w) = d := by
          rw [show b - 16 * w = 32 * w * (c - 1) + d by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
        simp [hmod, show ¬ (d < w) by omega]
      · simp [hsub_lt]
    rw [hhi_mask, Bool.and_false, Bool.and_false]
    simp [hb]

def spreadMasks (B : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range B).reverse.map (fun j => (Nat.pow 2 j, Nat.mul 16 (Nat.pow 2 j), stageMask B j))

def spread16 (ms : List (ℕ × ℕ × ℕ)) (T : ℕ) : ℕ :=
  ms.foldl (fun x p => Nat.lor (Nat.land x p.2.2) (Nat.shiftLeft (Nat.land (Nat.shiftRight x p.1) p.2.2) p.2.1)) T

theorem spread16_eq_pack {B T : ℕ} (hT : T < 2 ^ (2 ^ B)) :
    spread16 (spreadMasks B) T = pack (2 ^ 16) (fun i => if T.testBit i then 1 else 0) (2 ^ B) := by
  have hfold : ∀ (k : ℕ), k ≤ B →
      ∀ (x : ℕ), SpreadAt B k T x →
        SpreadAt B 0 T (((List.range k).reverse.map (fun j => (Nat.pow 2 j, Nat.mul 16 (Nat.pow 2 j), stageMask B j))).foldl
          (fun x p => Nat.lor (Nat.land x p.2.2) (Nat.shiftLeft (Nat.land (Nat.shiftRight x p.1) p.2.2) p.2.1)) x) := by
    intro k
    induction k with
    | zero => intro _ x hx; simpa using hx
    | succ k ih =>
      intro hk x hx
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons]
      exact ih (by omega) _ (spreadAt_step (by omega) hx)
  have h0 : SpreadAt B 0 T (spread16 (spreadMasks B) T) := hfold B le_rfl T (spreadAt_top hT)
  apply Nat.eq_of_testBit_eq
  intro b
  rw [h0 b]
  simp only [pow_zero, mul_one]
  have hpack_lt : pack (2 ^ 16) (fun i => if T.testBit i then 1 else 0) (2 ^ B) < 2 ^ (16 * 2 ^ B) := by
    rw [pow_mul]; exact pack_lt _ (fun _ _ => by split_ifs <;> decide)
  by_cases hb : b < 16 * 2 ^ B
  · set q := b / 16
    set r := b % 16
    have hq : q < 2 ^ B := by omega
    have hr : r < 16 := Nat.mod_lt b (by decide)
    have hfld := field_of_pack (B := 2 ^ 16) (by decide) (fun i => if T.testBit i then 1 else 0)
      (fun _ _ => by split_ifs <;> decide) q hq
    have hbit := congrArg (fun z => z.testBit r) hfld
    rw [Nat.testBit_mod_two_pow, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hbit
    have hidx : 16 * q + r = b := Nat.div_add_mod b 16
    rw [hidx] at hbit
    simp only [hr, decide_true, Bool.true_and] at hbit
    rw [hbit]
    by_cases hr0 : r = 0
    · rw [hr0]
      simp only [hb, show 0 < 1 by decide, and_self, decide_true, Bool.true_and, Nat.add_zero]
      cases T.testBit q <;> decide
    · have hlt1 : ¬ (r < 1) := by omega
      simp only [hb, hlt1, and_false, decide_false, Bool.false_and]
      split_ifs
      · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hpack_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hb]

def buildP16 (ms : List (ℕ × ℕ × ℕ)) (rep16 mask16 T : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.land (Nat.mul (spread16 ms T) rep16) mask16) 16

def lookup16 (P16 t : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight P16 (Nat.shiftLeft t 4)) 0xffff

theorem lookup16_buildP16 {B T t : ℕ} (hB : 2 ^ B < 2 ^ 16) (hT : T < 2 ^ (2 ^ B)) (ht : t ≤ 2 ^ B) :
    lookup16 (buildP16 (spreadMasks B) (periodicF 16 B) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 (2 ^ B))) 1) T) t =
      cntBits T t := by
  unfold buildP16 lookup16
  have hE := spread16_eq_pack hT
  have hrep : periodicF 16 B = pack (2 ^ 16) (fun _ => 1) (2 ^ B) := periodicF_eq_pack 16 B (by decide)
  have hmask : Nat.land (Nat.mul (spread16 (spreadMasks B) T) (periodicF 16 B))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 (2 ^ B))) 1) =
      (spread16 (spreadMasks B) T * periodicF 16 B) % (2 ^ 16) ^ (2 ^ B) := by
    have hs : Nat.shiftLeft 1 (Nat.mul 16 (2 ^ B)) = 2 ^ (16 * 2 ^ B) := by
      change 1 <<< (16 * 2 ^ B) = _; simp [Nat.shiftLeft_eq]
    rw [hs, ← pow_mul]
    generalize 16 * 2 ^ B = N
    exact Nat.and_two_pow_sub_one_eq_mod _ N
  have hpre : (spread16 (spreadMasks B) T * periodicF 16 B) % (2 ^ 16) ^ (2 ^ B) =
      pack (2 ^ 16) (fun i => cntBits T (i + 1)) (2 ^ B) := by
    rw [hE, hrep]
    have hmod := prefix_pack (2 ^ 16) (n := 2 ^ B) (fun i => if T.testBit i then 1 else 0)
    unfold Nat.ModEq at hmod
    rw [hmod]
    have hsum : ∀ i, ∑ j ∈ range (i + 1), (if T.testBit j then 1 else 0) = cntBits T (i + 1) := by
      intro i; unfold cntBits; rw [Finset.card_filter]
    have hpack_eq : pack (2 ^ 16) (fun i => ∑ j ∈ range (i + 1), if T.testBit j then 1 else 0) (2 ^ B) =
        pack (2 ^ 16) (fun i => cntBits T (i + 1)) (2 ^ B) := by
      unfold pack; refine sum_congr rfl fun i _ => by dsimp only; rw [hsum]
    rw [hpack_eq, Nat.mod_eq_of_lt (pack_lt _ (fun i hi => by
      have : cntBits T (i + 1) ≤ i + 1 := (card_filter_le ..).trans_eq (card_range _)
      omega))]
  have hP : Nat.shiftLeft (pack (2 ^ 16) (fun i => cntBits T (i + 1)) (2 ^ B)) 16 =
      pack (2 ^ 16) (fun i => cntBits T i) (2 ^ B + 1) := by
    rw [pack_head, show cntBits T 0 = 0 by simp [cntBits], zero_add]
    change _ <<< 16 = _; rw [Nat.shiftLeft_eq, mul_comm]
  rw [hmask, hpre, hP]
  have hsh4 : Nat.shiftLeft t 4 = 16 * t := by change t <<< 4 = _; rw [Nat.shiftLeft_eq]; ring
  rw [hsh4]
  have hland : ∀ z, Nat.land z 0xffff = z % 2 ^ 16 := fun z => Nat.and_two_pow_sub_one_eq_mod z 16
  rw [hland]
  change (pack (2 ^ 16) (fun i => cntBits T i) (2 ^ B + 1) >>> (16 * t)) % 2 ^ 16 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  exact field_of_pack (by decide) _ (fun i hi => by
    have : cntBits T i ≤ i := (card_filter_le ..).trans_eq (card_range _)
    omega) t (by omega)

end Spread16
end

section
namespace Helpers
open Finset Swar64 H2FastLog

theorem prime_count_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  have h1 : ∀ n, Nat.primeCounting n = ((range (n + 1)).filter Nat.Prime).card := fun n => by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [h1 a, h1 b]
  have hu : (Ioc a b).filter Nat.Prime ∪ (range (a + 1)).filter Nat.Prime = (range (b + 1)).filter Nat.Prime := by
    ext p; simp only [mem_union, mem_filter, mem_Ioc, mem_range]; constructor
    · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inr ⟨by omega, hp⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
  have hd : Disjoint ((Ioc a b).filter Nat.Prime) ((range (a + 1)).filter Nat.Prime) := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_filter, mem_Ioc, mem_range] at h1 h2; omega
  rw [← card_union_of_disjoint hd, hu]

theorem totient_30030 : Nat.totient 30030 = 5760 := by
  have h1 : (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by decide
  rw [h1]
  rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
  rw [Nat.totient_prime (by decide), Nat.totient_prime (by decide), Nat.totient_prime (by decide),
    Nat.totient_prime (by decide), Nat.totient_prime (by decide), Nat.totient_prime (by decide)]

theorem card_coprime_block (a : ℕ) :
    ((Ioc a (a + 30030)).filter (fun n => Nat.Coprime n 30030)).card = 5760 := by
  rw [← totient_30030, Nat.totient]
  apply card_bij (fun n _ => n % 30030)
  · intro n hn
    simp only [mem_filter, mem_Ioc, mem_range] at hn ⊢
    exact ⟨Nat.mod_lt n (by decide), Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact hn.2.symm.gcd_eq_one)⟩
  · intro x hx y hy h
    simp only [mem_filter, mem_Ioc] at hx hy
    have h1 := Nat.div_add_mod x 30030
    have h2 := Nat.div_add_mod y 30030
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    set k := (a + 30030 - r) / 30030
    refine ⟨30030 * k + r, ?_, ?_⟩
    · simp only [mem_filter, mem_Ioc]
      have hdiv := Nat.div_add_mod (a + 30030 - r) 30030
      have hmod := Nat.mod_lt (a + 30030 - r) (by decide : 0 < 30030)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcop : Nat.Coprime (30030 * k + r) 30030 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_mul_left_add_right, Nat.gcd_comm]
        exact hr.2.symm.gcd_eq_one
      exact hcop
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]

theorem primeCounting_wheel30030_le {a b : ℕ} (ha : 13 ≤ a) (hab : a ≤ b) :
    Nat.primeCounting b ≤ Nat.primeCounting a + 5760 * ((b - a) / 30030 + 1) := by
  have hIoc := prime_count_Ioc hab
  set Q := (b - a) / 30030 + 1
  have hb_le : b ≤ a + 30030 * Q := by
    have h1 := Nat.lt_mul_div_succ (b - a) (by decide : 0 < 30030)
    dsimp [Q]; omega
  have hsub : (Ioc a b).filter Nat.Prime ⊆ (Ioc a (a + 30030 * Q)).filter (fun n => Nat.Coprime n 30030) := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2.trans hb_le⟩, ?_⟩
    have h14 : 14 ≤ p := by omega
    rw [hp.2.coprime_iff_not_dvd]
    intro hdvd
    have hfac : (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by decide
    rw [hfac] at hdvd
    rcases hp.2.dvd_mul.mp hdvd with h | h
    · have := Nat.le_of_dvd (by decide) h; omega
    · rcases hp.2.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide) h; omega
      · rcases hp.2.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd (by decide) h; omega
        · rcases hp.2.dvd_mul.mp h with h | h
          · have := Nat.le_of_dvd (by decide) h; omega
          · rcases hp.2.dvd_mul.mp h with h | h
            · have := Nat.le_of_dvd (by decide) h; omega
            · have := Nat.le_of_dvd (by decide) h; omega
  have hcard_Q : ∀ q : ℕ, ((Ioc a (a + 30030 * q)).filter (fun n => Nat.Coprime n 30030)).card = 5760 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hq1 : a + 30030 * (q + 1) = a + 30030 * q + 30030 := by ring
      have hu : (Ioc a (a + 30030 * (q + 1))).filter (fun n => Nat.Coprime n 30030) =
          (Ioc a (a + 30030 * q)).filter (fun n => Nat.Coprime n 30030) ∪
          (Ioc (a + 30030 * q) (a + 30030 * q + 30030)).filter (fun n => Nat.Coprime n 30030) := by
        rw [hq1]; ext n; simp only [mem_union, mem_filter, mem_Ioc]; constructor
        · rintro ⟨⟨h1, h2⟩, hc⟩
          by_cases hle : n ≤ a + 30030 * q
          · exact Or.inl ⟨⟨h1, hle⟩, hc⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
        · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩) <;> exact ⟨⟨by omega, by omega⟩, hc⟩
      have hd : Disjoint ((Ioc a (a + 30030 * q)).filter (fun n => Nat.Coprime n 30030))
          ((Ioc (a + 30030 * q) (a + 30030 * q + 30030)).filter (fun n => Nat.Coprime n 30030)) := by
        rw [disjoint_left]; intro n h1 h2
        simp only [mem_filter, mem_Ioc] at h1 h2; omega
      rw [hu, card_union_of_disjoint hd, ih, card_coprime_block]; ring
  have hle := (card_le_card hsub).trans_eq (hcard_Q Q)
  omega

def sieveSmartStep (A S comp p : ℕ) : ℕ :=
  let r := Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p
  let first := Bool.rec (Nat.sub p r) 0 (Nat.beq r 0)
  Bool.rec comp
    (let rem := Nat.sub S first
     Bool.rec
       (let d := Nat.add (lgStep 5 (Nat.div (Nat.sub rem 1) p)) 1
        Nat.lor comp (Nat.shiftLeft (periodicF p d) first))
       (Nat.lor comp (Nat.shiftLeft 1 first))
       (Nat.ble rem p))
    (Nat.blt first S)

def sieveSmart (A S : ℕ) (ps : List ℕ) : ℕ :=
  let maskS := Nat.sub (Nat.shiftLeft 1 S) 1
  let comp := ps.foldl (sieveSmartStep A S) 0
  Nat.xor maskS (Nat.land comp maskS)

theorem testBit_periodicF {step : ℕ} (hstep : 0 < step) (d k : ℕ) :
    (periodicF step d).testBit k = decide (k < step * 2 ^ d ∧ k % step = 0) := by
  induction d generalizing k with
  | zero =>
    change (1 : ℕ).testBit k = decide (k < step * 1 ∧ k % step = 0)
    rw [Nat.mul_one, show (1 : ℕ).testBit k = decide (k = 0) by simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ d ih =>
    set span := step * 2 ^ d
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (d + 1) = span + span := by simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    change (periodicF step d ||| (periodicF step d <<< span)).testBit k = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, hdouble]
    by_cases hk : k < span
    · simp [hk, show ¬ k ≥ span by omega, show k < span + span by omega]
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, show k ≥ span by omega, heq, hiff]

theorem sieveSmart_lt (A S : ℕ) (ps : List ℕ) : sieveSmart A S ps < 2 ^ S := by
  unfold sieveSmart
  have hsh : Nat.shiftLeft 1 S = 2 ^ S := by change 1 <<< S = _; simp [Nat.shiftLeft_eq]
  rw [hsh]
  have hmask : Nat.sub (2 ^ S) 1 < 2 ^ S := Nat.sub_one_lt_of_lt (Nat.two_pow_pos S)
  have hland : Nat.land (ps.foldl (sieveSmartStep A S) 0) (Nat.sub (2 ^ S) 1) < 2 ^ S :=
    lt_of_le_of_lt Nat.and_le_right hmask
  exact Nat.xor_lt_two_pow hmask hland

theorem sieveSmart_prime_bit {A S : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1)
    {j : ℕ} (hj : j < S) (hpr : (2 * (A + j) + 1).Prime) :
    (sieveSmart A S ps).testBit j = true := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), (∀ p ∈ l, 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1) →
      acc.testBit j = false → (l.foldl (sieveSmartStep A S) acc).testBit j = false := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      obtain ⟨hp3, hpodd, hplt⟩ := hl p (by simp)
      have hndvd : ¬ p ∣ 2 * (A + j) + 1 := by
        intro hd
        rcases (Nat.dvd_prime hpr).mp hd with h1 | h2 <;> omega
      unfold sieveSmartStep
      dsimp only
      set r := Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p
      have hr_eq : r = (A + (p + 1) / 2) % p := rfl
      have hrlt : r < p := by rw [hr_eq]; exact Nat.mod_lt _ (by omega)
      set first : ℕ := Bool.rec (motive := fun _ => ℕ) (Nat.sub p r) 0 (Nat.beq r 0)
      have hfirst_dvd : p ∣ first + r := by
        dsimp [first]
        by_cases hr0 : r = 0
        · rw [Nat.beq_eq.mpr hr0, hr0]; simp
        · have hbf : Nat.beq r 0 = false := by
            cases h : Nat.beq r 0
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h) hr0
          rw [hbf]; dsimp only
          change p ∣ (p - r) + r
          rw [Nat.sub_add_cancel hrlt.le]
      by_cases hlt : first < S
      · rw [Nat.blt_eq.mpr hlt]; dsimp only
        rw [show Nat.sub S first = S - first from rfl]
        by_cases hle : S - first ≤ p
        · rw [Nat.ble_eq.mpr hle]; dsimp only
          change (acc ||| (1 <<< first)).testBit j = false
          rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft]
          by_cases hjf : j = first
          · exfalso; apply hndvd; rw [H2Seg.dvd_odd_iff hpodd, hjf]; exact hfirst_dvd
          · by_cases hge : j ≥ first
            · have hpos : j - first ≠ 0 := by omega
              rw [show (1 : ℕ).testBit (j - first) = decide (j - first = 0) by
                simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := j - first))]
              simp [hge, hpos]
            · simp [hge]
        · have hbf : Nat.ble (S - first) p = false := by
            cases h : Nat.ble (S - first) p
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hle
          rw [hbf]; dsimp only
          change (acc ||| (periodicF p _ <<< first)).testBit j = false
          rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft, testBit_periodicF (by omega)]
          by_cases hge : j ≥ first
          · by_cases hmod : (j - first) % p = 0
            · exfalso; apply hndvd
              rw [H2Seg.dvd_odd_iff hpodd, ← hr_eq]
              have hd1 : p ∣ j - first := Nat.dvd_of_mod_eq_zero hmod
              have hsum : j + r = (j - first) + (first + r) := by omega
              rw [hsum]; exact dvd_add hd1 hfirst_dvd
            · simp [hge, hmod]
          · simp [hge]
      · have hbf : Nat.blt first S = false := by
          cases h : Nat.blt first S
          · rfl
          · exact absurd (Nat.blt_eq.mp h) hlt
        rw [hbf]; exact hacc
  have hcomp0 : (ps.foldl (sieveSmartStep A S) 0).testBit j = false :=
    hfold ps 0 hps (Nat.zero_testBit j)
  unfold sieveSmart
  have hsh : Nat.shiftLeft 1 S = 2 ^ S := by change 1 <<< S = _; simp [Nat.shiftLeft_eq]
  rw [hsh]
  change ((2 ^ S - 1) ^^^ (ps.foldl (sieveSmartStep A S) 0 &&& (2 ^ S - 1))).testBit j = true
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hcomp0]
  simp [hj]

theorem primeCounting_le_sieveSmart {A S z : ℕ} {ps : List ℕ}
    (hA : 1 ≤ A) (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1)
    (hzlo : 2 * A ≤ z) (hzhi : (z + 1) / 2 ≤ A + S) :
    Nat.primeCounting z ≤
      Nat.primeCounting (2 * A) + cntBits (sieveSmart A S ps) ((z + 1) / 2 - A) := by
  have hIoc := prime_count_Ioc hzlo
  have hcard : ((Ioc (2 * A) z).filter Nat.Prime).card ≤
      cntBits (sieveSmart A S ps) ((z + 1) / 2 - A) := by
    unfold cntBits
    apply card_le_card_of_injOn (fun q => q / 2 - A)
    · intro q hq
      simp only [mem_coe, mem_filter, mem_Ioc, mem_range] at hq ⊢
      obtain ⟨⟨h1, h2⟩, hpr⟩ := hq
      have hodd : q % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
      have hjlt : q / 2 - A < (z + 1) / 2 - A := by omega
      have hqeq : 2 * (A + (q / 2 - A)) + 1 = q := by omega
      refine ⟨hjlt, sieveSmart_prime_bit hps (by omega) ?_⟩
      rwa [hqeq]
    · intro q1 hq1 q2 hq2 heq
      simp only [mem_coe, mem_filter, mem_Ioc] at hq1 hq2
      have h1 := hq1.2.eq_two_or_odd.resolve_left (by omega)
      have h2 := hq2.2.eq_two_or_odd.resolve_left (by omega)
      dsimp only at heq; omega
  omega

end Helpers
end
section
open Finset ArithmeticFunction H2Phi H2Count H2Lmo H2Seg H2Masks Swar64 WordMid H2FastLog Mid64 H2TargetOrd
namespace CoreTheory

-- =========================================================================
-- 1. Unconditional Meissel Upper Bound (NO x < y^3 requirement!)
-- =========================================================================

def P2 (x y : ℕ) : ℕ :=
  ∑ p ∈ (Icc (y + 1) (Nat.sqrt x)).filter Nat.Prime,
    (Nat.primeCounting (x / p) + 1 - Nat.primeCounting p)

private theorem prime_count_Icc {a b : ℕ} (hab : a ≤ b + 1) :
    ((Icc a b).filter Nat.Prime).card + Nat.primeCounting (a - 1) = Nat.primeCounting b := by
  have hcard (n : ℕ) : Nat.primeCounting n = ((Icc 1 n).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    congr 1; ext p; simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h2, h1⟩ => ⟨⟨h1.one_le, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h2, h1⟩⟩
  rw [hcard (a - 1), hcard b]
  by_cases ha : a = 0
  · subst ha; simp only [Nat.zero_sub]
    have h0 : (Icc 1 0).filter Nat.Prime = ∅ := by ext p; simp
    rw [h0, card_empty, add_zero]
    refine congrArg Finset.card ?_
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
  · have hu : (Icc 1 b).filter Nat.Prime = (Icc 1 (a - 1)).filter Nat.Prime ∪ (Icc a b).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpa : p < a
        · left; exact ⟨⟨h1, by omega⟩, hp⟩
        · right; exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hd : Disjoint ((Icc 1 (a - 1)).filter Nat.Prime) ((Icc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hu, card_union_of_disjoint hd, add_comm]

private theorem prime_count_Icc_prime {p b : ℕ} (hp : p.Prime) (hpb : p ≤ b) :
    ((Icc p b).filter Nat.Prime).card = Nat.primeCounting b + 1 - Nat.primeCounting p := by
  have h1 := prime_count_Icc (a := p) (b := b) (by omega)
  have h2 : Nat.primeCounting p = Nat.primeCounting (p - 1) + 1 := by
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    unfold Nat.primeCounting Nat.primeCounting'
    conv_lhs => rw [Nat.count_succ, if_pos hp, ← hsub]
  have h3 : Nat.primeCounting p ≤ Nat.primeCounting b := Nat.monotone_primeCounting hpb
  omega

private theorem minFac_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  have hne : p * q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
  have hm := Nat.minFac_prime hne
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp h).ge
  · exact hpq.trans ((Nat.prime_dvd_prime_iff_eq hm hq).mp h).ge

theorem phi_eq_card_surv (z k : ℕ) : Φ z k = ((Icc 1 z).filter (fun n => Surv k n)).card := by
  unfold Φ; congr 1

theorem meissel_upper_bound {x y : ℕ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    Nat.primeCounting x + P2 x y + 1 ≤ Nat.primeCounting y + Φ x (y + 1) := by
  let S : Finset ℕ := (Icc 1 x).filter (fun n => Surv (y + 1) n)
  have hScard : S.card = Φ x (y + 1) := (phi_eq_card_surv x (y + 1)).symm
  let A : Finset ℕ := {1}
  let B : Finset ℕ := (Icc (y + 1) x).filter Nat.Prime
  let Ps : Finset ℕ := (Icc (y + 1) (Nat.sqrt x)).filter Nat.Prime
  let C : Finset ℕ := Ps.biUnion (fun p => ((Icc p (x / p)).filter Nat.Prime).image (fun q => p * q))
  have hAS : A ⊆ S := by
    intro n hn
    rw [Finset.mem_singleton.mp hn]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    intro m _ h2 hd; have := Nat.le_of_dvd zero_lt_one hd; omega
  have hBS : B ⊆ S := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hp'.1
    have hpr := hp'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, ?_⟩
    intro m hm h2m hd
    rcases (Nat.dvd_prime hpr).mp hd with h | h <;> omega
  have hCS : C ⊆ S := by
    intro n hn
    simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Ps] at hn
    obtain ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, q, ⟨⟨hq1, hq2⟩, hqp⟩, rfl⟩ := hn
    have hprod_le : p * q ≤ x := (Nat.mul_le_mul_left p hq2).trans (Nat.mul_div_le x p)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpp.two_le; have := hqp.two_le; nlinarith, hprod_le⟩, ?_⟩
    intro m hm h2m hd
    have hm1 : m ≠ 1 := by omega
    have hmf := Nat.minFac_prime hm1
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hd' : m.minFac ∣ p * q := (Nat.minFac_dvd m).trans hd
    rcases hmf.dvd_mul.mp hd' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hmf hpp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hmf hqp).mp h; omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rw [Finset.mem_singleton.mp h1] at h2
    exact Nat.not_prime_one (Finset.mem_filter.mp h2).2
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rw [Finset.mem_singleton.mp h1] at h2
    simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Ps] at h2
    obtain ⟨p, ⟨_, hpp⟩, q, ⟨_, hqp⟩, heq⟩ := h2
    have := hpp.two_le; have := hqp.two_le; nlinarith
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have hnp := (Finset.mem_filter.mp h1).2
    simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Ps] at h2
    obtain ⟨p, ⟨_, hpp⟩, q, ⟨_, hqp⟩, rfl⟩ := h2
    rcases (Nat.dvd_prime hnp).mp (dvd_mul_right p q) with h | h
    · exact hpp.ne_one h
    · have := hpp.two_le; have := hqp.two_le; nlinarith
  have hCcard : C.card = P2 x y := by
    unfold C P2
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_le : p ≤ Nat.sqrt x := (Finset.mem_Icc.mp hp'.1).2
      have hpp := hp'.2
      rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hpp.pos h)]
      have hp_le_div : p ≤ x / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (Nat.le_sqrt.mp hp_le)
      exact prime_count_Icc_prime hpp hp_le_div
    · intro p1 hp1 p2 hp2 hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      obtain ⟨q1, ⟨⟨h1a, _⟩, hq1⟩, rfl⟩ := h1
      obtain ⟨q2, ⟨⟨h2a, _⟩, hq2⟩, heq⟩ := h2
      have hp1p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have hp2p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      have hm1 := minFac_mul_primes hp1p hq1 h1a
      have hm2 := minFac_mul_primes hp2p hq2 h2a
      rw [heq] at hm2
      exact hne (hm1.symm.trans hm2)
  have hBcard : B.card + Nat.primeCounting y = Nat.primeCounting x := by
    simpa using prime_count_Icc (a := y + 1) (b := x) (by omega)
  have hsub : A ∪ B ∪ C ⊆ S := union_subset (union_subset hAS hBS) hCS
  have hle : (A ∪ B ∪ C).card ≤ S.card := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩),
    card_union_of_disjoint hAB, card_singleton, hCcard, hScard] at hle
  omega

-- =========================================================================
-- 2. Exact Decoupled (D, y) Buchstab/Möbius Identity for Φ(x, y + 1)
-- =========================================================================

theorem phi_two (x : ℕ) : Φ x 2 = x := by
  rw [phi_eq_card_surv]
  have h : (Icc 1 x).filter (fun n => Surv 2 n) = Icc 1 x := by
    ext n; rw [Finset.mem_filter, and_iff_left_iff_imp]; intro _ m hm h2; omega
  rw [h, Nat.card_Icc]; simp only [Nat.add_sub_cancel]

theorem phi_step_not_prime {x k : ℕ} (hk : 2 ≤ k) (hnp : ¬ k.Prime) :
    Φ x (k + 1) = Φ x k := by
  rw [phi_eq_card_surv, phi_eq_card_surv]
  congr 1; ext n
  rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h m hm h2; exact h m (by omega) h2
  · intro h m hm h2 hd
    by_cases hmk : m = k
    · subst hmk
      have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
      have hlt : m.minFac < m := lt_of_le_of_ne (Nat.minFac_le (by omega))
        (fun he => hnp (he ▸ hmf))
      exact h m.minFac hlt hmf.two_le ((Nat.minFac_dvd m).trans hd)
    · exact h m (by omega) h2 hd

theorem phi_step_prime {x p : ℕ} (hp : p.Prime) :
    Φ x (p + 1) + Φ (x / p) p = Φ x p := by
  rw [phi_eq_card_surv, phi_eq_card_surv, phi_eq_card_surv]
  let A : Finset ℕ := (Icc 1 x).filter (fun n => Surv p n)
  let B : Finset ℕ := A.filter (fun n => ¬ p ∣ n)
  let C : Finset ℕ := A.filter (fun n => p ∣ n)
  have hB : B = (Icc 1 x).filter (fun n => Surv (p + 1) n) := by
    ext n; simp only [B, A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, h1⟩, h2⟩
      refine ⟨hn, fun m hm h2m hd => ?_⟩
      by_cases hmp : m = p
      · subst hmp; exact h2 hd
      · exact h1 m (by omega) h2m hd
    · rintro ⟨hn, h1⟩
      exact ⟨⟨hn, fun m hm h2m => h1 m (by omega) h2m⟩, h1 p (by omega) hp.two_le⟩
  have hC : C.card = ((Icc 1 (x / p)).filter (fun n => Surv p n)).card := by
    apply card_bij (fun n _ => n / p)
    · intro n hn
      simp only [C, A, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨⟨h1, h2⟩, hsurv⟩, hd⟩ := hn
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos, Nat.div_le_div_right h2⟩,
        fun m hm h2m hdm => hsurv m hm h2m (hdm.trans (Nat.div_dvd_of_dvd hd))⟩
    · intro a ha b hb h
      simp only [C, Finset.mem_filter] at ha hb
      have := congrArg (p * ·) h
      rwa [Nat.mul_div_cancel' ha.2, Nat.mul_div_cancel' hb.2] at this
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨h1, h2⟩, hsurv⟩ := hq
      refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
      simp only [C, A, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by nlinarith [hp.two_le], (Nat.mul_le_mul_left p h2).trans (Nat.mul_div_le x p)⟩,
        fun m hm h2m hdm => ?_⟩, dvd_mul_right p q⟩
      have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
      have hle := Nat.minFac_le (show 0 < m by omega)
      have hd' : m.minFac ∣ p * q := (Nat.minFac_dvd m).trans hdm
      rcases hmf.dvd_mul.mp hd' with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hmf hp).mp h; omega
      · exact hsurv m.minFac (by omega) hmf.two_le h
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]; intro n h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsplit : B.card + C.card = A.card := by
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext n; simp only [B, C, Finset.mem_union, Finset.mem_filter]; tauto
  rw [← hB, ← hC]; exact hsplit

theorem phi_shift {x D y : ℕ} (hD : 2 ≤ D) (hDy : D ≤ y) :
    ((Φ x (y + 1) : ℕ) : ℤ) =
      (Φ x (D + 1) : ℤ) - ∑ r ∈ (Icc (D + 1) y).filter Nat.Prime, (Φ (x / r) r : ℤ) := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases eq_or_lt_of_le hDy with h | h
    · rw [← h]
      have hemp : (Icc (D + 1) D).filter Nat.Prime = ∅ := by ext r; simp
      rw [hemp, sum_empty, sub_zero]
    · have hDy' : D ≤ y := by omega
      have hih := ih hDy'
      have hIcc : Icc (D + 1) (y + 1) = insert (y + 1) (Icc (D + 1) y) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : y + 1 ∉ Icc (D + 1) y := by simp
      by_cases hp : (y + 1).Prime
      · have hst := phi_step_prime (x := x) hp
        rw [hIcc, filter_insert, if_pos hp, sum_insert (by simp [hnotmem])]
        omega
      · have hst := phi_step_not_prime (x := x) (by omega) hp
        rw [hIcc, filter_insert, if_neg hp, hst, hih]

def MobSum (k D x : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => k ≤ q ∧ q < D + 1) D, moebius n * ((Φ (x / n) k : ℕ) : ℤ)

theorem mobSum_top (D x : ℕ) (hD : 1 ≤ D) : MobSum (D + 1) D x = (Φ x (D + 1) : ℤ) := by
  unfold MobSum
  have h1 : SFP (fun q => D + 1 ≤ q ∧ q < D + 1) D = {1} := by
    ext n; simp only [SFP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, _, hpf⟩
      by_contra hne
      have hmf := Nat.minFac_prime hne
      have hmem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hmf, Nat.minFac_dvd n, by omega⟩
      have := hpf n.minFac hmem; omega
    · rintro rfl
      exact ⟨⟨le_rfl, hD⟩, squarefree_one, by simp⟩
  rw [h1, sum_singleton, moebius_apply_one, one_mul, Nat.div_one]

theorem mobSum_step {k D x : ℕ} (hk : 2 ≤ k) (hkD : k ≤ D) :
    MobSum (k + 1) D x = MobSum k D x - (if k.Prime then H2Lmo.Inner k (D + 1) D x else 0) := by
  by_cases hp : k.Prime
  · rw [if_pos hp]
    have hstep_n : ∀ n ∈ SFP (fun q => k + 1 ≤ q ∧ q < D + 1) D,
        moebius n * ((Φ (x / n) (k + 1) : ℕ) : ℤ) =
          moebius n * ((Φ (x / n) k : ℕ) : ℤ) - moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ) := by
      intro n _
      have hst := phi_step_prime (x := x / n) hp
      rw [Nat.div_div_eq_div_mul] at hst
      have hstZ : ((Φ (x / n) (k + 1) : ℕ) : ℤ) = (Φ (x / n) k : ℤ) - (Φ (x / (n * k)) k : ℤ) := by omega
      rw [hstZ]; ring
    have hS1 : MobSum (k + 1) D x =
        (∑ n ∈ SFP (fun q => k + 1 ≤ q ∧ q < D + 1) D, moebius n * ((Φ (x / n) k : ℕ) : ℤ)) -
        (∑ n ∈ SFP (fun q => k + 1 ≤ q ∧ q < D + 1) D, moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ)) := by
      unfold MobSum
      rw [sum_congr rfl hstep_n, sum_sub_distrib]
    let Sbig := SFP (fun q => k + 1 ≤ q ∧ q < D + 1) D
    have hSbig_eq : Sbig = SFP (fun q => k < q ∧ q < D + 1) D := by
      ext n; simp only [Sbig, SFP, Finset.mem_filter]; constructor <;>
        (rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun q hq => ?_⟩; have := h3 q hq; omega)
    have hsplit2 : ∑ n ∈ Sbig, moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ) =
        (∑ n ∈ Sbig.filter (fun n => n * k ≤ D), moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ)) +
        H2Lmo.Inner k (D + 1) D x := by
      unfold H2Lmo.Inner
      rw [← hSbig_eq, ← sum_filter]
      have hu := (sum_filter_add_sum_filter_not Sbig (fun n => n * k ≤ D)
        (fun n => moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ))).symm
      rw [hu]; congr 1
      apply sum_congr _ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, not_le]
    let Sk := SFP (fun q => k ≤ q ∧ q < D + 1) D
    have hS_no_k : Sk.filter (fun m => ¬ k ∣ m) = Sbig := by
      ext n; simp only [Sk, Sbig, SFP, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hsq, hpf⟩, hnd⟩
        refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
        have hq' := hpf q hq
        have hne : q ≠ k := fun he => hnd (he ▸ Nat.dvd_of_mem_primeFactors hq)
        omega
      · rintro ⟨⟨h1, h2⟩, hsq, hpf⟩
        refine ⟨⟨⟨h1, h2⟩, hsq, fun q hq => by have := hpf q hq; omega⟩, fun hd => ?_⟩
        have := hpf k (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩); omega
    have hS_with_k : ∑ m ∈ Sk.filter (fun m => k ∣ m), moebius m * ((Φ (x / m) k : ℕ) : ℤ) =
        - ∑ n ∈ Sbig.filter (fun n => n * k ≤ D), moebius n * ((Φ (x / (n * k)) k : ℕ) : ℤ) := by
      rw [← sum_neg_distrib]
      symm
      apply sum_bij (fun n _ => n * k)
      · intro n hn
        simp only [Sbig, Sk, SFP, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨⟨h1, _⟩, hsq, hpf⟩, hnk⟩ := hn
        have hcop : Nat.Coprime n k := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hd
          have := hpf k (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩); omega
        have hsq_nk : Squarefree (n * k) := (Nat.squarefree_mul hcop).mpr ⟨hsq, hp.squarefree⟩
        refine ⟨⟨⟨by nlinarith [hp.pos], hnk⟩, hsq_nk, fun q hq => ?_⟩, dvd_mul_left k n⟩
        rw [Nat.primeFactors_mul (by omega) hp.ne_zero, Finset.mem_union] at hq
        rcases hq with hq | hq
        · have := hpf q hq; omega
        · rw [hp.primeFactors, Finset.mem_singleton] at hq; omega
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right hp.pos h
      · intro m hm
        simp only [Sk, Sbig, SFP, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        obtain ⟨⟨⟨h1, h2⟩, hsq, hpf⟩, hdm⟩ := hm
        refine ⟨m / k, ?_, Nat.div_mul_cancel hdm⟩
        have hpos_d : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hp.pos
        have hle_d : m / k ≤ D := (Nat.div_le_self m k).trans h2
        have hsq_d : Squarefree (m / k) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm)
        have hnk : m / k * k ≤ D := by rwa [Nat.div_mul_cancel hdm]
        have hnd : ¬ k ∣ m / k := by
          intro hdk
          have hk2 : k * k ∣ m := by
            have := Nat.mul_dvd_mul_right hdk k
            rwa [Nat.div_mul_cancel hdm] at this
          have hu := hsq k hk2
          rw [Nat.isUnit_iff] at hu; have := hp.two_le; omega
        refine ⟨⟨⟨hpos_d, hle_d⟩, hsq_d, fun q hq => ?_⟩, hnk⟩
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans (Nat.div_dvd_of_dvd hdm), by omega⟩
        have hq' := hpf q hqm
        have hne : q ≠ k := fun he => hnd (he ▸ hqd)
        omega
      · intro n hn
        simp only [Sbig, SFP, Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨⟨h1, _⟩, _, hpf⟩, _⟩ := hn
        have hcop : Nat.Coprime n k := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hd
          have := hpf k (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩); omega
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_apply_prime hp]; ring
    have hMob_k : MobSum k D x =
        (∑ m ∈ Sk.filter (fun m => ¬ k ∣ m), moebius m * ((Φ (x / m) k : ℕ) : ℤ)) +
        (∑ m ∈ Sk.filter (fun m => k ∣ m), moebius m * ((Φ (x / m) k : ℕ) : ℤ)) := by
      have h := (sum_filter_add_sum_filter_not Sk (fun m => k ∣ m)
        (fun m => moebius m * ((Φ (x / m) k : ℕ) : ℤ))).symm
      rw [add_comm] at h
      exact h
    rw [hS_no_k, hS_with_k] at hMob_k
    linarith [hS1, hsplit2, hMob_k]
  · rw [if_neg hp, sub_zero]
    unfold MobSum
    have hset : SFP (fun q => k + 1 ≤ q ∧ q < D + 1) D = SFP (fun q => k ≤ q ∧ q < D + 1) D := by
      ext n; simp only [SFP, Finset.mem_filter]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun q hq => by have := h3 q hq; omega⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun q hq => ?_⟩
        have hq' := h3 q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hne : q ≠ k := fun he => hp (he ▸ hqp)
        omega
    rw [hset]
    apply sum_congr rfl
    intro n _
    rw [phi_step_not_prime hk hp]

theorem phi_mob_decomp {x D : ℕ} (hD : 2 ≤ D) :
    ((Φ x (D + 1) : ℕ) : ℤ) =
      (∑ n ∈ SFP (fun q => q ≤ D) D, moebius n * ((x / n : ℕ) : ℤ)) -
      H2Lmo.Inner 2 (D + 1) D x -
      ∑ r ∈ (Icc 3 D).filter Nat.Prime, H2Lmo.Inner r (D + 1) D x := by
  have hind : ∀ k, 2 ≤ k → k ≤ D + 1 →
      MobSum k D x = MobSum 2 D x - ∑ r ∈ (Icc 2 (k - 1)).filter Nat.Prime, H2Lmo.Inner r (D + 1) D x := by
    intro k hk hkD
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with h | h
      · have hk1 : k = 1 := by omega
        subst hk1
        have hemp : (Icc 2 1).filter Nat.Prime = ∅ := by ext r; simp
        rw [hemp, sum_empty, sub_zero]
      · have hk2 : 2 ≤ k := by omega
        have hst := mobSum_step (k := k) (D := D) (x := x) hk2 (by omega)
        have hih := ih hk2 (by omega)
        have hIcc : Icc 2 k = insert k (Icc 2 (k - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k ∉ Icc 2 (k - 1) := by simp; omega
        simp only [Nat.add_sub_cancel]
        rw [hIcc, filter_insert]
        by_cases hp : k.Prime
        · rw [if_pos hp, sum_insert (by simp [hnm])]; rw [if_pos hp] at hst; linarith
        · rw [if_neg hp]; rw [if_neg hp] at hst; linarith
  have htop := hind (D + 1) (by omega) le_rfl
  rw [mobSum_top D x (by omega)] at htop
  have hsplit2 : Icc 2 D = insert 2 (Icc 3 D) := by ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [Nat.add_sub_cancel] at htop
  rw [hsplit2, filter_insert, if_pos Nat.prime_two, sum_insert (by simp)] at htop
  have hMob2 : MobSum 2 D x = ∑ n ∈ SFP (fun q => q ≤ D) D, moebius n * ((x / n : ℕ) : ℤ) := by
    unfold MobSum
    have hset : SFP (fun q => 2 ≤ q ∧ q < D + 1) D = SFP (fun q => q ≤ D) D := by
      ext n; simp only [SFP, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun q hq => by have := h3 q hq; omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun q hq => ⟨(Nat.prime_of_mem_primeFactors hq).two_le, by have := h3 q hq; omega⟩⟩
    rw [hset]
    apply sum_congr rfl
    intro n _
    rw [phi_two]
  rw [hMob2] at htop
  linarith

-- =========================================================================
-- 3. Explicit S0(x, 100)
-- =========================================================================

def primes100 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

theorem primes100_ok : PrimeList 100 primes100 := by
  refine ⟨by decide +kernel, fun p => ?_⟩
  by_cases hp : p ≤ 100
  · have hcheck : ∀ n : Fin 101, (n.1 ∈ primes100) ↔ n.1.Prime := by decide +kernel
    simpa [hp] using hcheck ⟨p, by omega⟩
  · constructor
    · intro hm
      have hle : ∀ q ∈ primes100, q ≤ 100 := by decide +kernel
      exact absurd (hle p hm) hp
    · rintro ⟨_, hle⟩; exact absurd hle hp

theorem primes100_sorted : primes100.Pairwise (· < ·) := by decide +kernel

def s0Terms100 : List (ℕ × ℤ) :=
  ((List.range 101).filter (fun d => 1 ≤ d && decide (Squarefree d))).map
    (fun d => (d, if (primes100.filter (fun p => p ∣ d)).length % 2 = 1 then (-1 : ℤ) else 1)) ++
  ((List.range 101).filter (fun m => 51 ≤ m && m % 2 == 1 && decide (Squarefree m))).map
    (fun m => (2 * m, if (primes100.filter (fun p => p ∣ m)).length % 2 = 1 then (1 : ℤ) else -1))

def s0Eval100 (x : ℕ) : ℤ :=
  (s0Terms100.map (fun e => e.2 * ((x / e.1 : ℕ) : ℤ))).sum

private theorem list_sum_eq_finset_sum_filter {N : ℕ} (P : ℕ → Bool) (f : ℕ → ℤ) :
    (((List.range (N + 1)).filter P).map f).sum = ∑ n ∈ (Icc 0 N).filter (fun n => P n = true), f n := by
  have hnd : ((List.range (N + 1)).filter P).Nodup := (List.nodup_range).filter _
  rw [← List.sum_toFinset f hnd]
  congr 1; ext n
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Nat.zero_le _, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩

theorem s0Eval100_eq (x : ℕ) :
    s0Eval100 x =
      (∑ n ∈ SFP (fun q => q ≤ 100) 100, moebius n * ((x / n : ℕ) : ℤ)) - H2Lmo.Inner 2 101 100 x := by
  unfold s0Eval100 s0Terms100
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  rw [list_sum_eq_finset_sum_filter (N := 100), list_sum_eq_finset_sum_filter (N := 100)]
  have h1 : (Icc 0 100).filter (fun d => (1 ≤ d && decide (Squarefree d)) = true) =
      SFP (fun q => q ≤ 100) 100 := by
    ext n; simp only [SFP, Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h1, hsq⟩
      exact ⟨⟨h1, h2⟩, hsq, fun q hq => (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans h2⟩
    · rintro ⟨⟨h1, h2⟩, hsq, _⟩; exact ⟨⟨Nat.zero_le _, h2⟩, h1, hsq⟩
  have hsum1 : ∑ n ∈ (Icc 0 100).filter (fun d => (1 ≤ d && decide (Squarefree d)) = true),
      ((fun e : ℕ × ℤ => e.2 * ((x / e.1 : ℕ) : ℤ)) ∘
        (fun d => (d, if (primes100.filter (fun p => p ∣ d)).length % 2 = 1 then (-1 : ℤ) else 1))) n =
      ∑ n ∈ SFP (fun q => q ≤ 100) 100, moebius n * ((x / n : ℕ) : ℤ) := by
    rw [h1]
    apply sum_congr rfl
    intro n hn
    simp only [SFP, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Function.comp_apply]
    rw [H2Masks.mu_of_bits primes100_ok hn.1.1 hn.1.2 hn.2.1]
  have h2 : (Icc 0 100).filter (fun m => (51 ≤ m && m % 2 == 1 && decide (Squarefree m)) = true) =
      (SFP (fun q => 2 < q ∧ q < 101) 100).filter (fun n => 100 < n * 2) := by
    ext n; simp only [SFP, Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, ⟨h51, hodd⟩, hsq⟩
      refine ⟨⟨⟨by omega, h2⟩, hsq, fun q hq => ⟨?_, ?_⟩⟩, by omega⟩
      · have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hne2 : q ≠ 2 := by intro h; subst h; omega
        have := hqp.two_le; omega
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega
    · rintro ⟨⟨⟨h1, h2⟩, hsq, hpf⟩, hgt⟩
      refine ⟨⟨Nat.zero_le _, h2⟩, ⟨by omega, ?_⟩, hsq⟩
      by_contra hne
      have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have := hpf 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, by omega⟩); omega
  have hsum2 : ∑ n ∈ (Icc 0 100).filter (fun m => (51 ≤ m && m % 2 == 1 && decide (Squarefree m)) = true),
      ((fun e : ℕ × ℤ => e.2 * ((x / e.1 : ℕ) : ℤ)) ∘
        (fun m => (2 * m, if (primes100.filter (fun p => p ∣ m)).length % 2 = 1 then (1 : ℤ) else -1))) n =
      - H2Lmo.Inner 2 101 100 x := by
    rw [h2]
    unfold H2Lmo.Inner
    rw [← sum_filter, ← sum_neg_distrib]
    apply sum_congr rfl
    intro n hn
    simp only [SFP, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Function.comp_apply, phi_two, Nat.mul_comm 2 n]
    rw [H2Masks.mu_of_bits primes100_ok hn.1.1.1 hn.1.1.2 hn.1.2.1]
    split_ifs <;> ring
  rw [hsum1, hsum2]; ring

-- =========================================================================
-- 4. Sweep A: Odd-indexed prefixTotalOdd and P2(x, 1145)
-- =========================================================================

def prefixTotalOdd (B w a b k A : ℕ) : ℕ :=
  ∑ j ∈ bits B a b, Fc k (min ((w / (2 * j + 1) + 1) / 2) A)

def cutOdd (w a b t : ℕ) : ℕ :=
  max a (min b (Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1) 1))

theorem beforeOdd {w a b j t : ℕ} (ha : a ≤ j) (hb : j < b) :
    j < cutOdd w a b t ↔ t < (w / (2 * j + 1) + 1) / 2 := by
  have h := le_seg (x := w) (p := 2 * j + 1) (c := t + 1) (by omega) (by omega)
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega] at h
  have hsh : Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1) 1 =
      (w / (2 * t + 1) + 1) / 2 := by
    change (w / (2 * t + 1) + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  unfold cutOdd
  rw [hsh]
  omega


theorem prefixTotalOdd_step_p16 {T B w a b A Bm k : ℕ}
    (ht : Matches T A (2 ^ Bm) k) (hT : T < 2 ^ (2 ^ Bm))
    (hBm : 2 ^ Bm < 2 ^ 16) (hab : a ≤ b) :
    let S := 2 ^ Bm
    let P16 := Spread16.buildP16 (Spread16.spreadMasks Bm) (periodicF 16 Bm)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 S)) 1) T
    let tot := Spread16.lookup16 P16 S
    let u := cutOdd w a b (A + S)
    let v := cutOdd w a b A
    prefixTotalOdd B w a b k (A + S) = prefixTotalOdd B w a b k A +
      ((bits B a u).card * tot +
        sumSlice (sliceBits B u v) u (v - u)
          (fun j => Spread16.lookup16 P16 (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))) := by
  intro S P16 tot u v
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    unfold u v cutOdd
    have hsh (t : ℕ) : Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1) 1 =
        (w / (2 * t + 1) + 1) / 2 := by
      change (w / (2 * t + 1) + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
    rw [hsh (A + S), hsh A]
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1)
  have hmain : prefixTotalOdd B w a b k (A + S) =
      prefixTotalOdd B w a b k A + ∑ j ∈ bits B a b, cntBits T (min S ((w / (2 * j + 1) + 1) / 2 - A)) := by
    unfold prefixTotalOdd
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Fc_clip ht ((w / (2 * j + 1) + 1) / 2)
  rw [hmain]
  congr 1
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have htot : tot = cntBits T S := Spread16.lookup16_buildP16 hBm hT le_rfl
  have hfull : ∑ j ∈ bits B a u, cntBits T (min S ((w / (2 * j + 1) + 1) / 2 - A)) = (bits B a u).card * tot := by
    rw [htot]
    trans ∑ _j ∈ bits B a u, cntBits T S
    · apply sum_congr rfl
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have he := (beforeOdd (w := w) h1 (h2.trans_le (huv.trans hvb))).mp h2
      rw [show min S ((w / (2 * j + 1) + 1) / 2 - A) = S by omega]
    · simp
  have hzero : ∑ j ∈ bits B v b, cntBits T (min S ((w / (2 * j + 1) + 1) / 2 - A)) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have he := (beforeOdd (w := w) (t := A) ((hau.trans huv).trans h1) h2).not.mp (not_lt.mpr h1)
    have h0 : (w / (2 * j + 1) + 1) / 2 - A = 0 := by omega
    rw [h0, Nat.min_zero]
    simp [cntBits]
  have hloc : ∑ j ∈ bits B u v, cntBits T (min S ((w / (2 * j + 1) + 1) / 2 - A)) =
      sumSlice (sliceBits B u v) u (v - u)
        (fun j => Spread16.lookup16 P16 (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1) A)) := by
    rw [sumSlice_eq]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have he := (beforeOdd (w := w) (t := A + S) (hau.trans h1) (h2.trans_le hvb)).not.mp (not_lt.mpr h1)
    have hsh : Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1 = (w / (2 * j + 1) + 1) / 2 := by
      change (w / (2 * j + 1) + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
    have hleS : (w / (2 * j + 1) + 1) / 2 - A ≤ S := by omega
    rw [min_eq_right hleS, hsh]
    exact (Spread16.lookup16_buildP16 hBm hT hleS).symm
  rw [hfull, hzero, Nat.add_zero, hloc]

theorem pi_eq_fc_add {z k : ℕ} (hk : 3 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Nat.primeCounting z + 1 = Fc k ((z + 1) / 2) + Nat.primeCounting (k - 1) := by
  rw [← phi_Fc hk]
  let S : Finset ℕ := (Icc 1 z).filter (fun n => Surv k n)
  let A : Finset ℕ := {1}
  let B : Finset ℕ := (Icc k z).filter Nat.Prime
  have hS : S = A ∪ B := by
    ext n; simp only [S, A, B, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsurv⟩
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · right
        have hge : k ≤ n := by
          by_contra hlt
          exact hsurv n (by omega) (by omega) dvd_rfl
        exact ⟨⟨hge, h2⟩, (H2Glue.surv_prime (by omega) hge (by omega)).mp hsurv⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨le_rfl, by omega⟩, fun m _ h2 hd => by have := Nat.le_of_dvd zero_lt_one hd; omega⟩
      · exact ⟨⟨by omega, h2⟩, (H2Glue.surv_prime (by omega) h1 (by omega)).mpr hp⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rw [Finset.mem_singleton.mp h1] at h2
    exact Nat.not_prime_one (Finset.mem_filter.mp h2).2
  have hPhi : Φ z k = 1 + B.card := by
    change S.card = _
    rw [hS, card_union_of_disjoint hAB, card_singleton]
  have hB : B.card + Nat.primeCounting (k - 1) = Nat.primeCounting z :=
    prime_count_Icc (a := k) (b := z) hkz
  omega

theorem sum_pi_primes_Icc (y s : ℕ) (hys : y ≤ s) :
    let P := (Icc (y + 1) s).filter Nat.Prime
    ∑ p ∈ P, (Nat.primeCounting p - 1) = P.card * (P.card + 2 * Nat.primeCounting y - 1) / 2 := by
  intro P
  have hbij : ∑ p ∈ P, (Nat.primeCounting p - 1) = ∑ i ∈ range P.card, (Nat.primeCounting y + i) := by
    symm
    apply sum_bij (fun i _ => Nat.nth Nat.Prime (Nat.primeCounting y + i))
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hPcard : P.card + Nat.primeCounting y = Nat.primeCounting s := prime_count_Icc (by omega)
      have hpr : (Nat.nth Nat.Prime (Nat.primeCounting y + i)).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hpr⟩
      · by_contra hle; push Not at hle
        have hcnt := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.primeCounting y + i)
        have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.primeCounting y + i) + 1) ≤
            Nat.count Nat.Prime (y + 1) := Nat.count_monotone Nat.Prime (by omega)
        rw [Nat.count_succ, if_pos hpr, hcnt] at hmono
        change _ ≤ Nat.primeCounting y at hmono
        omega
      · by_contra hgt; push Not at hgt
        have hcnt := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.primeCounting y + i)
        have hmono : Nat.count Nat.Prime (s + 1) ≤
            Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.primeCounting y + i)) :=
          Nat.count_monotone Nat.Prime (by omega)
        rw [hcnt] at hmono
        change Nat.primeCounting s ≤ _ at hmono
        omega
    · intro a _ b _ h
      have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime h
      omega
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
      have hcnt_le : Nat.primeCounting y ≤ Nat.count Nat.Prime p :=
        Nat.count_monotone Nat.Prime h1
      have hcnt_lt : Nat.count Nat.Prime p < Nat.primeCounting s := by
        have h3 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (s + 1) :=
          Nat.count_monotone Nat.Prime (by omega)
        rw [Nat.count_succ, if_pos hpr] at h3
        exact h3
      have hPcard : P.card + Nat.primeCounting y = Nat.primeCounting s := prime_count_Icc (by omega)
      refine ⟨Nat.count Nat.Prime p - Nat.primeCounting y, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_sub_cancel' hcnt_le, Nat.nth_count hpr]
    · intro i _
      have hpr := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (Nat.primeCounting y + i)
      have hcnt := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.primeCounting y + i)
      change Nat.primeCounting y + i = Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.primeCounting y + i) + 1) - 1
      rw [Nat.count_succ, if_pos hpr, hcnt, Nat.add_sub_cancel]
  rw [hbij, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id]
  set n := P.card
  set c := Nat.primeCounting y
  rcases n with _ | n
  · simp
  · have hev : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨m, hm⟩ := hev
    have h1 : (n + 1) * (n + 1 + 2 * c - 1) = 2 * ((n + 1) * c + m) := by
      have : n + 1 + 2 * c - 1 = n + 2 * c := by omega
      rw [this]; linarith
    rw [Nat.add_sub_cancel, hm, Nat.mul_div_cancel_left _ (by decide), h1,
      Nat.mul_div_cancel_left _ (by decide)]

private lemma nat_pow_sub_one (m : ℕ) : Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 := rfl

theorem sieveSeg_le (A S : ℕ) : ∀ (L : List (ℕ × ℕ)) (s : ℕ), sieveSeg A S L s ≤ s := by
  intro L; induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact (ih _).trans Nat.and_le_left

private theorem oddTab_testBit_iff {S k j : ℕ} (hk : 3 ≤ k) (hj : j < S)
    (hlo : k ≤ 2 * j + 1) (hhi : 2 * j + 1 < k ^ 2) :
    (H2Glue.oddTab S k).testBit j = true ↔ (2 * j + 1).Prime := by
  unfold H2Glue.oddTab
  rw [nat_pow_sub_one, testBit_sieveSeg hj _ _ (H2Demo.oddPats_valid S k), Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_and, zero_add]
  rw [surv_iff hk (by omega) H2Demo.oddPats_complete]
  exact H2Glue.surv_prime (by omega) hlo hhi

private theorem oddTab_lt (S k : ℕ) : H2Glue.oddTab S k < 2 ^ S := by
  unfold H2Glue.oddTab
  have hle := sieveSeg_le 0 S (H2Demo.oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
  have hlt : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    rw [nat_pow_sub_one]; exact Nat.sub_one_lt_of_lt (Nat.two_pow_pos S)
  exact lt_of_le_of_lt hle hlt


def PM : ℕ := H2Glue.oddTab 81000 410

theorem PM_testBit_iff {j : ℕ} (hlo : 205 ≤ j) (hhi : j < 81000) :
    PM.testBit j = true ↔ (2 * j + 1).Prime :=
  oddTab_testBit_iff (by decide) hhi (by omega) (by omega)

theorem oddTab_lt_pow {S k M : ℕ} (h : S ≤ M) : H2Glue.oddTab S k < 2 ^ M :=
  lt_of_lt_of_le (oddTab_lt S k) (Nat.pow_le_pow_right (by decide) h)

theorem PM_lt : PM < 2 ^ (64 * 2 ^ 11) := oddTab_lt_pow (by decide)

theorem P2_eq_prefixTotalOdd {x A : ℕ}
    (hxlo : 7999 * 7999 ≤ x) (hxdiv : x / 8001 < 1810 * 1810) (hxsq : Nat.sqrt x < 162000)
    (hA : (x / 8001 + 1) / 2 ≤ A)
    (hpi7999 : Nat.primeCounting 7999 = 1007) (hpi1809 : Nat.primeCounting 1809 = 279)
    (hcnt4000 : cntBits PM 4000 = 928) :
    let b := (Nat.sqrt x + 1) / 2
    let n := cntBits PM b - 928
    P2 x 7999 = prefixTotalOdd PM x 4000 b 1810 A + 278 * n - n * (n + 2013) / 2 := by
  intro b n
  have hsq7999 : 7999 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hxlo
  have hsq1810 : 1810 ≤ Nat.sqrt x := by omega
  have hb_lo : 4000 ≤ b := by dsimp [b]; omega
  have hb_hi : b ≤ 81000 := by dsimp [b]; omega
  let P := (Icc 8000 (Nat.sqrt x)).filter Nat.Prime
  have hP_bij : P.card = n := by
    have hcard : (bits PM 4000 b).card = n := by
      rw [card_bits_eq_sub hb_lo, hcnt4000]
    rw [← hcard]
    apply card_bij (fun p _ => p / 2)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
      have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
      simp only [bits, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, (PM_testBit_iff (by omega) (by omega)).mpr ?_⟩
      rw [show 2 * (p / 2) + 1 = p by omega]; exact hpr
    · intro p1 hp1 p2 hp2 h
      have h1 := (Finset.mem_filter.mp hp1).2.eq_two_or_odd.resolve_left (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1; omega)
      have h2 := (Finset.mem_filter.mp hp2).2.eq_two_or_odd.resolve_left (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1; omega)
      omega
    · intro j hj
      simp only [bits, Finset.mem_filter, Finset.mem_Ico] at hj
      obtain ⟨⟨h1, h2⟩, hbit⟩ := hj
      have hpr := (PM_testBit_iff (by omega) (by omega)).mp hbit
      refine ⟨2 * j + 1, ?_, by omega⟩
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hP2_split : P2 x 7999 + ∑ p ∈ P, (Nat.primeCounting p - 1) = ∑ p ∈ P, Nat.primeCounting (x / p) := by
    unfold P2
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hple : p ≤ x / p := (Nat.le_div_iff_mul_le hp.2.pos).mpr (Nat.le_sqrt.mp hp.1.2)
    have hpi_le : Nat.primeCounting p ≤ Nat.primeCounting (x / p) := Nat.monotone_primeCounting hple
    have hpi_pos : 1 ≤ Nat.primeCounting p := by
      have : Nat.primeCounting 2 ≤ Nat.primeCounting p := Nat.monotone_primeCounting hp.2.two_le
      have h2 : Nat.primeCounting 2 = 1 := by decide
      omega
    omega
  have hsum_sub := sum_pi_primes_Icc 7999 (Nat.sqrt x) hsq7999
  dsimp only at hsum_sub
  rw [hP_bij, hpi7999] at hsum_sub
  have hsum_fc : ∑ p ∈ P, Nat.primeCounting (x / p) = prefixTotalOdd PM x 4000 b 1810 A + 278 * n := by
    have hfc_p : ∑ p ∈ P, Nat.primeCounting (x / p) =
        ∑ p ∈ P, (Fc 1810 ((x / p + 1) / 2) + 278) := by
      apply sum_congr rfl
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hodd := hp.2.eq_two_or_odd.resolve_left (by omega)
      have hlt : x / p < 1810 ^ 2 := by
        have h1 : x / p ≤ x / 8001 := Nat.div_le_div_left (by omega) (by decide)
        linarith
      have hge : 1810 ≤ x / p + 1 := by
        have h1 : Nat.sqrt x ≤ x / p :=
          (Nat.le_div_iff_mul_le hp.2.pos).mpr ((Nat.mul_le_mul_left _ hp.1.2).trans (Nat.sqrt_le x))
        omega
      have hpi := pi_eq_fc_add (z := x / p) (k := 1810) (by decide) hlt hge
      rw [hpi1809] at hpi; omega
    rw [hfc_p, sum_add_distrib, sum_const, smul_eq_mul, hP_bij, mul_comm n 278]
    refine congrArg (· + 278 * n) ?_
    unfold prefixTotalOdd
    apply sum_bij (fun p _ => p / 2)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hodd := hp.2.eq_two_or_odd.resolve_left (by omega)
      simp only [bits, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, (PM_testBit_iff (by omega) (by omega)).mpr ?_⟩
      rw [show 2 * (p / 2) + 1 = p by omega]; exact hp.2
    · intro p1 hp1 p2 hp2 h
      have h1 := (Finset.mem_filter.mp hp1).2.eq_two_or_odd.resolve_left (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1; omega)
      have h2 := (Finset.mem_filter.mp hp2).2.eq_two_or_odd.resolve_left (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1; omega)
      omega
    · intro j hj
      simp only [bits, Finset.mem_filter, Finset.mem_Ico] at hj
      obtain ⟨⟨h1, h2⟩, hbit⟩ := hj
      have hpr := (PM_testBit_iff (by omega) (by omega)).mp hbit
      refine ⟨2 * j + 1, ?_, by omega⟩
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hpr⟩
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hodd := hp.2.eq_two_or_odd.resolve_left (by omega)
      have heq : 2 * (p / 2) + 1 = p := by omega
      have hleA : (x / p + 1) / 2 ≤ A := by
        have h1 : x / p ≤ x / 8001 := Nat.div_le_div_left (by omega) (by decide)
        omega
      rw [heq, min_eq_left hleA]
  have heq2013 : n + 2 * 1007 - 1 = n + 2013 := by omega
  rw [heq2013] at hsum_sub
  rw [hsum_sub, hsum_fc] at hP2_split
  omega

end CoreTheory
end

section
open Finset ArithmeticFunction H2Phi H2Count H2Lmo H2Seg H2Masks Swar64 WordMid H2FastLog Mid64 CoreTheory Zone1
namespace CoreSweeps

def primes409 : List ℕ :=
  [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409
]

theorem primes409_ok : PrimeList 409 primes409 := by
  refine ⟨by decide +kernel, fun p => ?_⟩
  by_cases hp : p ≤ 409
  · have hcheck : ∀ n : Fin 410, (n.1 ∈ primes409) ↔ n.1.Prime := by decide +kernel
    simpa [hp] using hcheck ⟨p, by omega⟩
  · constructor
    · intro hm
      have hle : ∀ q ∈ primes409, q ≤ 409 := by decide +kernel
      exact absurd (hle p hm) hp
    · rintro ⟨_, hle⟩; exact absurd hle hp

theorem primes409_sorted : primes409.Pairwise (· < ·) := by decide +kernel

def enumAccF (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d

theorem enumAccF_eq (d m off : ℕ) (acc : List ℕ) :
    enumAccF d m off acc = H2Enum.enumAcc d m off acc := rfl

theorem enumAcc_sorted : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Pairwise (· < ·) →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (H2Enum.enumAcc d m off acc).Pairwise (· < ·) ∧
      ∀ a ∈ H2Enum.enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hpw hacc
    rw [H2Enum.enumAcc_zero]
    split_ifs
    · exact ⟨hpw, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.pairwise_cons.mpr ⟨fun a ha => by have := hacc a ha; simp at this; omega, hpw⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact le_rfl
      · have := hacc a h; simp at this; omega
  | succ d ih =>
    intro m off acc hm hpw hacc
    rw [H2Enum.enumAcc_succ]
    split_ifs
    · exact ⟨hpw, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨p1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hpw
        (fun a ha => by have := hacc a ha; rw [h2] at this; omega)
      obtain ⟨p2, b2⟩ := ih _ off _ hlo p1 b1
      exact ⟨p2, b2⟩

private lemma sliceBits_lt (B a b : ℕ) : sliceBits B a b < 2 ^ (b - a) := by
  unfold sliceBits
  have h1 : Nat.shiftLeft 1 (Nat.sub b a) = 2 ^ (b - a) := by
    change 1 <<< (b - a) = 2 ^ (b - a); simp [Nat.shiftLeft_eq]
  rw [h1]
  have h2 : Nat.land (Nat.shiftRight B a) (Nat.sub (2 ^ (b - a)) 1) ≤ 2 ^ (b - a) - 1 := Nat.and_le_right
  exact lt_of_le_of_lt h2 (Nat.sub_one_lt_of_lt (Nat.two_pow_pos _))

private lemma testBit_sliceBits (B a b i : ℕ) :
    (sliceBits B a b).testBit i = (decide (i < b - a) && B.testBit (a + i)) := by
  unfold sliceBits
  have h1 : Nat.shiftLeft 1 (Nat.sub b a) = 2 ^ (b - a) := by
    change 1 <<< (b - a) = 2 ^ (b - a); simp [Nat.shiftLeft_eq]
  rw [h1]
  change ((B >>> a) &&& (2 ^ (b - a) - 1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_comm]



def primesUpTo (u d : ℕ) : List ℕ :=
  primes409 ++ (enumAccF d (sliceBits PM 205 u) 205 []).map (fun j => Nat.add (Nat.mul 2 j) 1)

theorem primesUpTo_ok {u d : ℕ} (hlo : 205 ≤ u) (hhi : u ≤ 81000) (hd : u - 205 ≤ 2 ^ d) :
    PrimeList (2 * u - 1) (primesUpTo u d) := by
  have hlt : sliceBits PM 205 u < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (sliceBits_lt PM 205 u) (Nat.pow_le_pow_right (by decide) hd)
  have hspec := H2Enum.enumAcc_spec d (sliceBits PM 205 u) 205 [] hlt
  have hnd := (H2Enum.enumAcc_nodup d (sliceBits PM 205 u) 205 [] hlt List.nodup_nil (by simp)).1
  have hinj : Function.Injective (fun j => Nat.add (Nat.mul 2 j) 1) := by
    intro a b h; dsimp at h; omega
  have hnd2 : ((enumAccF d (sliceBits PM 205 u) 205 []).map (fun j => Nat.add (Nat.mul 2 j) 1)).Nodup := by
    rw [enumAccF_eq]; exact hnd.map hinj
  have hmem_hi : ∀ p, p ∈ (enumAccF d (sliceBits PM 205 u) 205 []).map (fun j => Nat.add (Nat.mul 2 j) 1) ↔
      p.Prime ∧ 410 ≤ p ∧ p ≤ 2 * u - 1 := by
    intro p
    rw [enumAccF_eq, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have h1 := (hspec j).mp hj
      simp only [List.not_mem_nil, or_false, testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hge, hltj, hbit⟩ := h1
      rw [show 205 + (j - 205) = j by omega] at hbit
      have hpr := (PM_testBit_iff hge (by omega)).mp hbit
      exact ⟨hpr, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨hpr, h1, h2⟩
      have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
      refine ⟨p / 2, (hspec (p / 2)).mpr (Or.inl ⟨by omega, ?_⟩), by dsimp; omega⟩
      rw [testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [show 205 + (p / 2 - 205) = p / 2 by omega]
      exact (PM_testBit_iff (by omega) (by omega)).mpr (by rw [show 2 * (p / 2) + 1 = p by omega]; exact hpr)
  refine ⟨List.nodup_append.mpr ⟨primes409_ok.nodup, hnd2, ?_⟩, fun p => ?_⟩
  · intro a ha b hb hab
    have h1 := ((primes409_ok.mem a).mp ha).2
    have h2 := ((hmem_hi b).mp hb).2.1
    omega
  · unfold primesUpTo
    rw [List.mem_append, primes409_ok.mem, hmem_hi]
    constructor
    · rintro (⟨hp, h1⟩ | ⟨hp, _, h2⟩) <;> exact ⟨hp, by omega⟩
    · rintro ⟨hp, hle⟩
      by_cases h409 : p ≤ 409
      · exact Or.inl ⟨hp, h409⟩
      · exact Or.inr ⟨hp, by omega, hle⟩

theorem primesUpTo_sorted {u d : ℕ} (_hlo : 205 ≤ u) (hd : u - 205 ≤ 2 ^ d) :
    (primesUpTo u d).Pairwise (· < ·) := by
  have hlt : sliceBits PM 205 u < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (sliceBits_lt PM 205 u) (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨hs, hge⟩ := enumAcc_sorted d (sliceBits PM 205 u) 205 [] hlt List.Pairwise.nil (by simp)
  unfold primesUpTo
  rw [enumAccF_eq, List.pairwise_append]
  refine ⟨primes409_sorted, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hs.imp (fun h => by dsimp; omega)
  · intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have h1 := ((primes409_ok.mem a).mp ha).2
    have h2 := hge j hj
    dsimp; omega

theorem oddPrimesUpTo_valid {u d A : ℕ} (hlo : 205 ≤ u) (hhi : u ≤ 81000) (hd : u - 205 ≤ 2 ^ d)
    (hA : 2 * u - 1 < 2 * A + 1) :
    ∀ p ∈ (primesUpTo u d).filter (fun p => Nat.ble 3 p), 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1 := by
  intro p hp
  obtain ⟨hmem, h3⟩ := List.mem_filter.mp hp
  have h3' : 3 ≤ p := Nat.le_of_ble_eq_true h3
  have hPL := ((primesUpTo_ok hlo hhi hd).mem p).mp hmem
  exact ⟨h3', hPL.1.eq_two_or_odd.resolve_left (by omega), by omega⟩

def primePatsF (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  (PL.filter (fun p => Nat.ble 3 p)).map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))

theorem primePatsF_valid {y S : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) :
    ∀ e ∈ primePatsF S PL, ValidPat S e := by
  intro e he
  unfold primePatsF at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpl, hb⟩ := List.mem_filter.mp hp
  have h3 : 3 ≤ p := Nat.le_of_ble_eq_true hb
  have hpr : p.Prime := ((hPL.mem p).mp hpl).1
  have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
  refine ⟨hodd, H2Demo.depthOf S p, ?_, by rw [cpatF_eq, depthF_eq]; rfl⟩
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hpr.pos
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1

theorem primePatsF_complete {K S : ℕ} {PL : List ℕ} (hK : 3 ≤ K) (hPL : PrimeList (K - 1) PL) :
    Complete K (primePatsF S PL) := by
  constructor
  · intro e he
    unfold primePatsF at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hpl, hb⟩ := List.mem_filter.mp hp
    have hle := ((hPL.mem p).mp hpl).2
    exact ⟨Nat.le_of_ble_eq_true hb, by omega⟩
  · intro p hp h3 hk
    refine ⟨(p, cpatF p (depthF S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePatsF
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, Nat.ble_eq.mpr h3⟩, rfl⟩

private lemma nat_pow_sub_one' (m : ℕ) : Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 := rfl

theorem sieveSeg_matches {A S K : ℕ} {L : List (ℕ × ℕ)} (hK : 3 ≤ K)
    (hv : ∀ e ∈ L, ValidPat S e) (hc : Complete K L) :
    Matches (sieveSeg A S L (Nat.sub (Nat.pow 2 S) 1)) A S K := by
  intro j hj
  rw [testBit_sieveSeg hj L _ hv, nat_pow_sub_one', Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_and]
  exact surv_iff hK (by omega) hc

theorem sieveSeg_lt {A S : ℕ} {L : List (ℕ × ℕ)} :
    sieveSeg A S L (Nat.sub (Nat.pow 2 S) 1) < 2 ^ S := by
  have hle := sieveSeg_le A S L (Nat.sub (Nat.pow 2 S) 1)
  have hlt : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    rw [nat_pow_sub_one']; exact Nat.sub_one_lt_of_lt (Nat.two_pow_pos S)
  exact lt_of_le_of_lt hle hlt

theorem primeCounting_eq_primeList_length {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) :
    Nat.primeCounting y = PL.length := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← List.toFinset_card_of_nodup hPL.nodup]
  congr 1; ext p; simp only [Nat.mem_primesLE, List.mem_toFinset, hPL.mem]; tauto

def swarD (W T : ℕ) : ℕ :=
  let P64 := periodicF 64 W
  swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
    (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T

theorem rank2_swarD {T W tot u : ℕ} (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hu : u ≤ 64 * 2 ^ W)
    (htot : tot = Nat.mod (swarD W T) 0xffffffffffffffff) :
    rank2 (swarD W T) tot T u = cntBits T u := by
  rw [htot]; exact rank2_eq hT hW hu



def DPM : ℕ := swarD 11 PM
def totPM : ℕ := 14773

theorem totPM_eq : totPM = Nat.mod (swarD 11 PM) 0xffffffffffffffff := by decide +kernel

theorem rank2_PM {u : ℕ} (hu : u ≤ 64 * 2 ^ 11) : rank2 DPM totPM PM u = cntBits PM u := by
  have h1 : DPM = swarD 11 PM := rfl
  rw [h1]
  exact @rank2_swarD PM 11 totPM u PM_lt (by decide) hu totPM_eq

theorem cntBits_PM_4000 : cntBits PM 4000 = 928 := by
  rw [← rank2_PM (by decide)]; decide +kernel

theorem pi_7999 : Nat.primeCounting 7999 = 1007 := by
  rw [primeCounting_eq_primeList_length (primesUpTo_ok (u := 4000) (d := 12) (by decide) (by decide) (by decide))]
  decide +kernel

theorem pi_1809 : Nat.primeCounting 1809 = 279 := by
  rw [primeCounting_eq_primeList_length (primesUpTo_ok (u := 905) (d := 10) (by decide) (by decide) (by decide))]
  decide +kernel

-- Batched Sweep A: Odd-Indexed P2 Runner using Spread16 (B = 12, S = 4096)
def p2StateB (B : ℕ) (Q : List (ℕ × ℕ)) (A : ℕ) : List ℕ :=
  Q.map (fun e => prefixTotalOdd B e.1 4000 e.2 1810 A)

def p2State (Q : List (ℕ × ℕ)) (A : ℕ) : List ℕ := p2StateB PM Q A

theorem p2StateB_zero (B : ℕ) (Q : List (ℕ × ℕ)) : p2StateB B Q 0 = List.replicate Q.length 0 := by
  induction Q with
  | nil => rfl
  | cons e t ih =>
    simp only [p2StateB, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢
    rw [ih, show prefixTotalOdd B e.1 4000 e.2 1810 0 = 0 by simp [prefixTotalOdd, Fc]]

theorem p2State_zero (Q : List (ℕ × ℕ)) : p2State Q 0 = List.replicate Q.length 0 :=
  p2StateB_zero PM Q

def p2BlockAddB16 (B dpm tpm P16 tot A S : ℕ) (Q : List (ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  List.zipWith (fun e cur =>
    let u := cutOdd e.1 4000 e.2 (Nat.add A S)
    let v := cutOdd e.1 4000 e.2 A
    let full := Bool.rec (Nat.mul (Nat.sub (rank2 dpm tpm B u) 928) tot) 0 (Nat.beq u 4000)
    let loc := sumSlice (sliceBits B u v) u (Nat.sub v u)
      (fun j => Spread16.lookup16 P16 (Nat.sub (Nat.shiftRight (Nat.add (Nat.div e.1 (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))
    Nat.add cur (Nat.add full loc)) Q acc

theorem p2BlockAddB16_eq {B dpm tpm T A Bm : ℕ} {Q : List (ℕ × ℕ)}
    (hrk : ∀ u ≤ 81000, rank2 dpm tpm B u = cntBits B u)
    (h4000 : cntBits B 4000 = 928)
    (ht : Matches T A (2 ^ Bm) 1810) (hT : T < 2 ^ (2 ^ Bm))
    (hBm : 2 ^ Bm < 2 ^ 16)
    (hQ : ∀ e ∈ Q, 4000 ≤ e.2 ∧ e.2 ≤ 81000) :
    let S := 2 ^ Bm
    let P16 := Spread16.buildP16 (Spread16.spreadMasks Bm) (periodicF 16 Bm)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 S)) 1) T
    let tot := Spread16.lookup16 P16 S
    p2BlockAddB16 B dpm tpm P16 tot A S Q (p2StateB B Q A) = p2StateB B Q (A + S) := by
  intro S P16 tot
  induction Q with
  | nil => rfl
  | cons e t ih =>
    have he := hQ e (by simp)
    have htQ : ∀ x ∈ t, 4000 ≤ x.2 ∧ x.2 ≤ 81000 := fun x hx => hQ x (List.mem_cons_of_mem _ hx)
    simp only [p2BlockAddB16, p2StateB, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih htQ]
    refine congrArg (fun v => v :: p2StateB B t (A + S)) ?_
    have hstep := prefixTotalOdd_step_p16 (B := B) (w := e.1) (a := 4000) (b := e.2) ht hT hBm he.1
    dsimp only at hstep
    set u := cutOdd e.1 4000 e.2 (A + S)
    set v := cutOdd e.1 4000 e.2 A
    have hu_lo : 4000 ≤ u := le_max_left ..
    have hu_hi : u ≤ 81000 := by
      have : u ≤ e.2 := max_le he.1 (min_le_left ..)
      omega
    have hfull_eq : Bool.rec (Nat.mul (Nat.sub (rank2 dpm tpm B u) 928) tot) 0 (Nat.beq u 4000) =
        (bits B 4000 u).card * tot := by
      rw [card_bits_eq_sub hu_lo, h4000, hrk _ hu_hi]
      by_cases hu4 : u = 4000
      · rw [Nat.beq_eq.mpr hu4, hu4, h4000]; simp
      · have hbf : Nat.beq u 4000 = false := by
          cases hb : Nat.beq u 4000
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hu4
        rw [hbf]; rfl
    change prefixTotalOdd B e.1 4000 e.2 1810 A +
      (Bool.rec (Nat.mul (Nat.sub (rank2 dpm tpm B u) 928) tot) 0 (Nat.beq u 4000) +
        sumSlice (sliceBits B u v) u (v - u)
          (fun j => Spread16.lookup16 P16 (Nat.sub (Nat.shiftRight (Nat.add (Nat.div e.1 (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))) = _
    rw [hfull_eq, hstep]

def p2RunLoop16 (B dpm tpm S : ℕ) (ms : List (ℕ × ℕ × ℕ)) (rep16 mask16 full : ℕ)
    (pats : List (ℕ × ℕ)) (Q : List (ℕ × ℕ)) (n A0 : ℕ) (acc : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ cur => cur)
    (fun _ ih A cur =>
      let T := sieveSeg A S pats full
      let P16 := Spread16.buildP16 ms rep16 mask16 T
      let tot := Spread16.lookup16 P16 S
      ih (Nat.add A S) (p2BlockAddB16 B dpm tpm P16 tot A S Q cur))
    n A0 acc

def p2Run16 (Bm n A0 : ℕ) (Q : List (ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  let S := Nat.shiftLeft 1 Bm
  let pats := primePatsF S (primesUpTo 905 10)
  let ms := Spread16.spreadMasks Bm
  let rep16 := periodicF 16 Bm
  let mask16 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 S)) 1
  let full := Nat.sub (Nat.pow 2 S) 1
  p2RunLoop16 PM DPM totPM S ms rep16 mask16 full pats Q n A0 acc

theorem p2RunLoop16_sound {B dpm tpm Bm n A0 : ℕ} {pats Q : List (ℕ × ℕ)} {acc : List ℕ}
    (hrk : ∀ u ≤ 81000, rank2 dpm tpm B u = cntBits B u)
    (h4000 : cntBits B 4000 = 928)
    (hv : ∀ e ∈ pats, ValidPat (2 ^ Bm) e)
    (hc : Complete 1810 pats)
    (hBm : 2 ^ Bm < 2 ^ 16)
    (hQ : ∀ e ∈ Q, 4000 ≤ e.2 ∧ e.2 ≤ 81000)
    (hacc : acc = p2StateB B Q A0) :
    let S := 2 ^ Bm
    p2RunLoop16 B dpm tpm S (Spread16.spreadMasks Bm) (periodicF 16 Bm)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 S)) 1) (Nat.sub (Nat.pow 2 S) 1)
      pats Q n A0 acc = p2StateB B Q (A0 + n * S) := by
  intro S
  induction n generalizing A0 acc with
  | zero => simp [p2RunLoop16, hacc]
  | succ n ih =>
    unfold p2RunLoop16
    dsimp only
    rw [hacc]
    have hT_match := sieveSeg_matches (A := A0) (S := S) (K := 1810) (by decide) hv hc
    have hT_lt := sieveSeg_lt (A := A0) (S := S) (L := pats)
    have hstep := p2BlockAddB16_eq (B := B) (dpm := dpm) (tpm := tpm) hrk h4000 hT_match hT_lt hBm hQ
    dsimp only at hstep
    rw [hstep]
    have hres := ih (A0 := A0 + S) (acc := p2StateB B Q (A0 + S)) rfl
    rw [show A0 + S + n * S = A0 + (n + 1) * S by ring] at hres
    exact hres

theorem p2Run16_sound {Bm n A0 : ℕ} {Q : List (ℕ × ℕ)} {acc : List ℕ}
    (hBm : 2 ^ Bm < 2 ^ 16)
    (hQ : ∀ e ∈ Q, 4000 ≤ e.2 ∧ e.2 ≤ 81000)
    (hacc : acc = p2State Q A0) :
    p2Run16 Bm n A0 Q acc = p2State Q (A0 + n * (2 ^ Bm)) := by
  have hS : Nat.shiftLeft 1 Bm = 2 ^ Bm := by
    change 1 <<< Bm = 2 ^ Bm; simp [Nat.shiftLeft_eq]
  have hPL := primesUpTo_ok (u := 905) (d := 10) (by decide) (by decide) (by decide)
  have hv := primePatsF_valid (S := 2 ^ Bm) hPL
  have hc := primePatsF_complete (K := 1810) (S := 2 ^ Bm) (by decide) hPL
  unfold p2Run16
  rw [hS]
  exact p2RunLoop16_sound (fun u hu => rank2_PM (by omega)) cntBits_PM_4000 hv hc hBm hQ hacc

-- Batched Sweep B: Decoupled (D = 100, y = 7999) Special-Leaf Runner
def P100 : ℕ := 0xe8e42422468840ce0460c442
def N100 : ℕ := 0x20208c2cc28208e20e08a28ac
def R3_100 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaa

theorem P100_eq : P100 = posMask 100 10 primes100 := rfl
theorem N100_eq : N100 = negMask 100 10 primes100 := rfl
theorem R3_100_eq : R3_100 = prior 100 3 primes100 := rfl

def pop128 (z : ℕ) : ℕ :=
  Nat.add (pop64 (Nat.land z 0xffffffffffffffff)) (pop64 (Nat.shiftRight z 64))

theorem pop128_eq {z : ℕ} (hz : z < 2 ^ 128) : pop128 z = cntBits z 128 := by
  unfold pop128
  have hlo_eq : Nat.land z 0xffffffffffffffff = z % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod z 64
  have hlo_lt : z % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt z (by decide)
  have hhi_lt : Nat.shiftRight z 64 < 2 ^ 64 := by
    change z >>> 64 < 2 ^ 64
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by omega)
  rw [hlo_eq, pop64_eq hlo_lt, pop64_eq hhi_lt]
  have hcnt_lo : cntBits (z % 2 ^ 64) 64 = cntBits z 64 := by
    unfold cntBits; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩
  rw [hcnt_lo, show (128 : ℕ) = 64 + 64 by decide, cntBits_split]
  rfl

theorem pop128_sliceBits {B a u : ℕ} (hau : a ≤ u) (hu : u - a ≤ 128) :
    pop128 (sliceBits B a u) = (bits B a u).card := by
  have hlt : sliceBits B a u < 2 ^ 128 :=
    lt_of_lt_of_le (sliceBits_lt B a u) (Nat.pow_le_pow_right (by decide) hu)
  rw [pop128_eq hlt]
  unfold cntBits bits
  symm
  apply card_bij (fun i _ => i - a)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    obtain ⟨⟨h1, h2⟩, hbit⟩ := hi
    refine ⟨by omega, ?_⟩
    rw [testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show a + (i - a) = i by omega]⟩
  · intro i1 hi1 i2 hi2 h
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi1 hi2; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨_, h1, h2⟩ := hj
    refine ⟨a + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, h2⟩

def nmax (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)
def nmin (a b : ℕ) : ℕ := Bool.rec b a (Nat.ble a b)
def cutF (w a b t : ℕ) : ℕ := nmax a (nmin b (Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1))

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  cases hb : Nat.ble a b
  · have h : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq.mpr h'] at hb; exact Bool.false_ne_true hb.symm
    dsimp only; omega
  · have h : a ≤ b := Nat.le_of_ble_eq_true hb
    dsimp only; omega

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases hb : Nat.ble a b
  · have h : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq.mpr h'] at hb; exact Bool.false_ne_true hb.symm
    dsimp only; omega
  · have h : a ≤ b := Nat.le_of_ble_eq_true hb
    dsimp only; omega

theorem cutF_eq (w a b t : ℕ) : cutF w a b t = cut w a b t := by
  unfold cutF cut; rw [nmax_eq, nmin_eq]


def primes_3_7999 : List ℕ := (primesUpTo 4000 12).filter (fun p => Nat.ble 3 p)

noncomputable def phiPosTerm (x A r : ℕ) : ℕ :=
  if r ≤ 100 then signTotal x 100 r A P100 (rough 100 r primes100)
  else Fc r (min (target x r) A)

noncomputable def phiNegTerm (x A r : ℕ) : ℕ :=
  if r ≤ 100 then signTotal x 100 r A N100 (rough 100 r primes100)
  else 0

noncomputable def phiPNFrom (l : List ℕ) (x A : ℕ) : ℕ × ℕ :=
  ((l.map (phiPosTerm x A)).sum, (l.map (phiNegTerm x A)).sum)

noncomputable def phiPNStateFrom (l : List ℕ) (xs : List ℕ) (A : ℕ) : List (ℕ × ℕ) :=
  xs.map (fun x => phiPNFrom l x A)

noncomputable def phiTerm (x A r : ℕ) : ℤ :=
  if r ≤ 100 then
    level x 100 r A P100 N100 (rough 100 r primes100)
  else
    (Fc r (min (target x r) A) : ℤ)

noncomputable def phiSpecFrom (l : List ℕ) (x A : ℕ) : ℤ :=
  (l.map (phiTerm x A)).sum

noncomputable def phiSpecOne (x A : ℕ) : ℤ := phiSpecFrom primes_3_7999 x A
noncomputable def phiPNOne (x A : ℕ) : ℕ × ℕ := phiPNFrom primes_3_7999 x A
noncomputable def phiPNState (xs : List ℕ) (A : ℕ) : List (ℕ × ℕ) := phiPNStateFrom primes_3_7999 xs A

theorem phiPNFrom_sub_eq (l : List ℕ) (x A : ℕ) :
    ((phiPNFrom l x A).1 : ℤ) - ((phiPNFrom l x A).2 : ℤ) = phiSpecFrom l x A := by
  induction l with
  | nil => simp [phiPNFrom, phiSpecFrom]
  | cons r t ih =>
    simp only [phiPNFrom, phiSpecFrom, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, Nat.cast_add]
    have hterm : (phiPosTerm x A r : ℤ) - (phiNegTerm x A r : ℤ) = phiTerm x A r := by
      unfold phiPosTerm phiNegTerm phiTerm level
      split_ifs <;> simp
    linarith

theorem phiPNStateFrom_zero (l xs : List ℕ) : phiPNStateFrom l xs 0 = List.replicate xs.length (0, 0) := by
  have hz : ∀ x, phiPNFrom l x 0 = (0, 0) := by
    intro x
    unfold phiPNFrom
    have h1 : (l.map (phiPosTerm x 0)).sum = 0 := by
      rw [List.sum_eq_zero]; intro v hv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      unfold phiPosTerm; split_ifs <;> simp [signTotal, prefixTotal, Fc]
    have h2 : (l.map (phiNegTerm x 0)).sum = 0 := by
      rw [List.sum_eq_zero]; intro v hv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      unfold phiNegTerm; split_ifs <;> simp [signTotal, prefixTotal, Fc]
    rw [h1, h2]
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [phiPNStateFrom, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢
    rw [hz x, ih]

theorem phiPNState_zero (xs : List ℕ) : phiPNState xs 0 = List.replicate xs.length (0, 0) :=
  phiPNStateFrom_zero primes_3_7999 xs

theorem phi_8000_eq_s0_sub_phiSpecFrom {l : List ℕ} {x A : ℕ}
    (hnd : l.Nodup) (hmem : ∀ r, r ∈ l ↔ r.Prime ∧ 3 ≤ r ∧ r ≤ 7999)
    (hA : (x / 101 + 1) / 2 ≤ A) :
    ((Φ x 8000 : ℕ) : ℤ) = s0Eval100 x - phiSpecFrom l x A := by
  have hshift := phi_shift (x := x) (D := 100) (y := 7999) (by decide) (by decide)
  have hmob := phi_mob_decomp (x := x) (D := 100) (by decide)
  have hs0 := s0Eval100_eq x
  have hspec : phiSpecFrom l x A =
      (∑ r ∈ (Icc 3 100).filter Nat.Prime, H2Lmo.Inner r 101 100 x) +
      (∑ r ∈ (Icc 101 7999).filter Nat.Prime, ((Φ (x / r) r : ℕ) : ℤ)) := by
    unfold phiSpecFrom
    rw [← List.sum_toFinset _ hnd]
    have hset : l.toFinset = (Icc 3 100).filter Nat.Prime ∪ (Icc 101 7999).filter Nat.Prime := by
      ext r; simp only [List.mem_toFinset, hmem, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, h3, h7999⟩
        by_cases h100 : r ≤ 100
        · exact Or.inl ⟨⟨h3, h100⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h7999⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨hp, by omega, by omega⟩
    have hdisj : Disjoint ((Icc 3 100).filter Nat.Prime) ((Icc 101 7999).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hset, sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      unfold phiTerm
      rw [if_pos hr.1.2, P100_eq, N100_eq]
      exact (level_final primes100_ok (fun m hm => by nlinarith) hr.2 hr.1.1 hr.1.2 hA).symm
    · apply sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      unfold phiTerm
      rw [if_neg (by omega)]
      have htar : target x r ≤ A := by
        unfold target
        have hdiv : x / r ≤ x / 101 := Nat.div_le_div_left hr.1.1 (by decide)
        omega
      rw [min_eq_left htar]
      unfold target
      rw [← phi_Fc (by omega)]
  linarith

def CoversFrom (y curP : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ (∀ p, p ∈ l ↔ p.Prime ∧ curP ≤ p ∧ p ≤ y)

private theorem coversFrom_filter {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hst : PL.Pairwise (· < ·)) :
    CoversFrom y 3 (PL.filter (fun p => Nat.ble 3 p)) := by
  refine ⟨hst.filter _, fun p => ?_⟩
  rw [List.mem_filter, hPL.mem, Nat.ble_eq]; tauto

theorem coversFrom_3_7999 : CoversFrom 7999 3 primes_3_7999 :=
  coversFrom_filter
    (primesUpTo_ok (u := 4000) (d := 12) (by decide) (by decide) (by decide))
    (primesUpTo_sorted (u := 4000) (d := 12) (by decide) (by decide))

theorem phi_8000_eq_s0_sub_phiSpec {x A : ℕ} (hA : (x / 101 + 1) / 2 ≤ A) :
    ((Φ x 8000 : ℕ) : ℤ) = s0Eval100 x - phiSpecOne x A :=
  phi_8000_eq_s0_sub_phiSpecFrom
    ((primesUpTo_ok (u := 4000) (d := 12) (by decide) (by decide) (by decide)).nodup.filter _)
    coversFrom_3_7999.2 hA

theorem coversFrom_cons {y curP r : ℕ} {rest : List ℕ} (h : CoversFrom y curP (r :: rest)) :
    r.Prime ∧ curP ≤ r ∧ r ≤ y ∧
    (∀ q, curP ≤ q → q < r → ¬ q.Prime) ∧
    CoversFrom y (r + 1) rest := by
  obtain ⟨hpw, hmem⟩ := h
  obtain ⟨hrel, hpw_rest⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hrp, hcur, hry⟩ := (hmem r).mp (by simp)
  refine ⟨hrp, hcur, hry, ?_, hpw_rest, fun p => ?_⟩
  · intro q hq1 hq2 hqp
    have hm := (hmem q).mpr ⟨hqp, hq1, by omega⟩
    rcases List.mem_cons.mp hm with rfl | hmr
    · omega
    · have := hrel q hmr; omega
  · constructor
    · intro hp
      obtain ⟨hpr, _, hpy⟩ := (hmem p).mp (List.mem_cons_of_mem _ hp)
      have hlt := hrel p hp
      exact ⟨hpr, by omega, hpy⟩
    · rintro ⟨hpr, h1, h2⟩
      have hm := (hmem p).mpr ⟨hpr, by omega, h2⟩
      rcases List.mem_cons.mp hm with rfl | hmr
      · omega
      · exact hmr

def phiAddSmallF (r D tot T A S PR NR : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | _, [] => []
  | x :: xs, (p, n) :: acc =>
    let a := Nat.add (Nat.div 100 r) 1
    let w := Nat.div x r
    let v := cutF w a 101 A
    Bool.rec
      (let u := cutF w a 101 (Nat.add A S)
       let dP := Nat.add (Nat.mul (pop128 (sliceBits PR a u)) tot)
         (sumSlice (sliceBits PR u v) u (Nat.sub v u)
           (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)))
       let dN := Nat.add (Nat.mul (pop128 (sliceBits NR a u)) tot)
         (sumSlice (sliceBits NR u v) u (Nat.sub v u)
           (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)))
       (Nat.add p dP, Nat.add n dN) :: phiAddSmallF r D tot T A S PR NR xs acc)
      ((p, n) :: acc)
      (Nat.beq v a)

def phiAddLargeF (r D tot T A S : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | _, [] => []
  | x :: xs, (p, n) :: acc =>
    let t := Nat.shiftRight (Nat.add (Nat.div x r) 1) 1
    Bool.rec
      (let d := Bool.rec (rank2 D tot T (Nat.sub t A)) tot (Nat.ble (Nat.add A S) t)
       (Nat.add p d, n) :: phiAddLargeF r D tot T A S xs acc)
      ((p, n) :: acc)
      (Nat.ble t A)

private lemma cut_mono_w {w1 w2 a b t : ℕ} (hw : w1 ≤ w2) : cut w1 a b t ≤ cut w2 a b t := by
  unfold cut
  apply max_le_max_left; apply min_le_min_left
  exact Nat.add_le_add_right (Nat.div_le_div_right hw) 1

theorem phiAddSmallF_eq {r T A W R : ℕ} {xs : List ℕ} {acc : List (ℕ × ℕ)}
    (_hr : r ≤ 100) (ht : Matches T A (64 * 2 ^ W) r) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hdesc : xs.Pairwise (· ≥ ·)) (hlen : acc.length = xs.length) :
    let S := 64 * 2 ^ W
    let D := swarD W T
    let tot := Nat.mod D 0xffffffffffffffff
    phiAddSmallF r D tot T A S (Nat.land P100 R) (Nat.land N100 R) xs acc =
      List.zipWith (fun x cur =>
        (cur.1 + (signTotal x 100 r (A + S) P100 R - signTotal x 100 r A P100 R),
         cur.2 + (signTotal x 100 r (A + S) N100 R - signTotal x 100 r A N100 R))) xs acc := by
  intro S D tot
  induction xs generalizing acc with
  | nil => cases acc with | nil => rfl | cons _ _ => simp at hlen
  | cons x t ih =>
    cases acc with
    | nil => simp at hlen
    | cons cur rest =>
      obtain ⟨hrel, hdesc_t⟩ := List.pairwise_cons.mp hdesc
      have ha_pos : 0 < 100 / r + 1 := Nat.succ_pos _
      have ha_le : 100 / r + 1 ≤ 101 := by have : 100 / r ≤ 100 := Nat.div_le_self ..; omega
      have hstep_one : ∀ y : ℕ,
          let a := 100 / r + 1
          let w := y / r
          let u := cut w a 101 (A + S)
          let v := cut w a 101 A
          (signTotal y 100 r (A + S) P100 R - signTotal y 100 r A P100 R =
            pop128 (sliceBits (Nat.land P100 R) a u) * tot +
              sumSlice (sliceBits (Nat.land P100 R) u v) u (v - u)
                (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))) ∧
          (signTotal y 100 r (A + S) N100 R - signTotal y 100 r A N100 R =
            pop128 (sliceBits (Nat.land N100 R) a u) * tot +
              sumSlice (sliceBits (Nat.land N100 R) u v) u (v - u)
                (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))) := by
        intro y a w u v
        have hau : a ≤ u := le_max_left ..
        have hu101 : u ≤ 101 := max_le ha_le (min_le_left ..)
        have hP := prefixTotal_step (B := P100 &&& R) (w := w) (a := a) (b := 101) ht hT hW ha_pos ha_le
        have hN := prefixTotal_step (B := N100 &&& R) (w := w) (a := a) (b := 101) ht hT hW ha_pos ha_le
        dsimp only at hP hN
        have hcardP : pop128 (sliceBits (Nat.land P100 R) a u) = (bits (P100 &&& R) a u).card :=
          pop128_sliceBits hau (by omega)
        have hcardN : pop128 (sliceBits (Nat.land N100 R) a u) = (bits (N100 &&& R) a u).card :=
          pop128_sliceBits hau (by omega)
        constructor
        · unfold signTotal; rw [hP, ← hcardP, Nat.add_sub_cancel_left]; rfl
        · unfold signTotal; rw [hN, ← hcardN, Nat.add_sub_cancel_left]; rfl
      set a := 100 / r + 1
      set w := x / r
      set u := cut w a 101 (A + S)
      set v := cut w a 101 A
      rcases cur with ⟨p, n⟩
      simp only [phiAddSmallF, cutF_eq]
      change Bool.rec (motive := fun _ => List (ℕ × ℕ))
        ((p + (pop128 (sliceBits (Nat.land P100 R) a u) * tot +
            sumSlice (sliceBits (Nat.land P100 R) u v) u (v - u)
              (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A))),
          n + (pop128 (sliceBits (Nat.land N100 R) a u) * tot +
            sumSlice (sliceBits (Nat.land N100 R) u v) u (v - u)
              (fun q => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w q) 1) 1) A)))) ::
          phiAddSmallF r D tot T A S (Nat.land P100 R) (Nat.land N100 R) t rest)
        ((p, n) :: rest) (Nat.beq v a) = _
      by_cases hva : v = a
      · have hbeq : Nat.beq v a = true := Nat.beq_eq.mpr hva
        rw [hbeq]; dsimp only
        have hzero : ∀ y, y ≤ x →
            signTotal y 100 r (A + S) P100 R - signTotal y 100 r A P100 R = 0 ∧
            signTotal y 100 r (A + S) N100 R - signTotal y 100 r A N100 R = 0 := by
          intro y hyx
          have hvy_le : cut (y / r) a 101 A ≤ a :=
            (cut_mono_w (a := a) (b := 101) (t := A) (Nat.div_le_div_right (c := r) hyx)).trans_eq hva
          have hvy_ge : a ≤ cut (y / r) a 101 A := le_max_left ..
          have hvya : cut (y / r) a 101 A = a := by omega
          have huy_le : cut (y / r) a 101 (A + S) ≤ cut (y / r) a 101 A := by
            unfold cut
            change max a (min 101 ((y / r) / (2 * (A + S) + 1) + 1)) ≤ max a (min 101 ((y / r) / (2 * A + 1) + 1))
            apply max_le_max_left; apply min_le_min_left
            exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
          have huy_ge : a ≤ cut (y / r) a 101 (A + S) := le_max_left ..
          have huya : cut (y / r) a 101 (A + S) = a := by omega
          obtain ⟨h1, h2⟩ := hstep_one y
          rw [huya, hvya] at h1 h2
          have hs0 (B : ℕ) : sliceBits B a a = 0 := by unfold sliceBits; simp
          have hpop0 : pop128 0 = 0 := rfl
          have hsum0 (f : ℕ → ℕ) : sumSlice 0 a (a - a) f = 0 := by rw [Nat.sub_self]; rfl
          rw [hs0, hpop0, hsum0] at h1 h2
          exact ⟨by omega, by omega⟩
        have hzip_id : ∀ (ys : List ℕ) (ac : List (ℕ × ℕ)), ac.length = ys.length →
            (∀ y ∈ ys, y ≤ x) →
            List.zipWith (fun y cur =>
              (cur.1 + (signTotal y 100 r (A + S) P100 R - signTotal y 100 r A P100 R),
               cur.2 + (signTotal y 100 r (A + S) N100 R - signTotal y 100 r A N100 R))) ys ac = ac := by
          intro ys
          induction ys with
          | nil => intro ac hl _; cases ac <;> simp at hl ⊢
          | cons y ty ihy =>
            intro ac hl hall
            cases ac with
            | nil => simp at hl
            | cons c cr =>
              obtain ⟨hz1, hz2⟩ := hzero y (hall y (by simp))
              rw [List.zipWith_cons_cons, hz1, hz2, Nat.add_zero, Nat.add_zero, Prod.mk.eta,
                ihy cr (by simp at hl; exact hl) (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
        exact (hzip_id (x :: t) ((p, n) :: rest) hlen (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact le_rfl
          · exact hrel y hm)).symm
      · have hbeq : Nat.beq v a = false := by
          cases hb : Nat.beq v a
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hva
        rw [hbeq]; dsimp only
        rw [List.zipWith_cons_cons, ih hdesc_t (by simp at hlen; exact hlen)]
        obtain ⟨h1, h2⟩ := hstep_one x
        rw [h1, h2]

theorem phiAddLargeF_eq {r T A W : ℕ} {xs : List ℕ} {acc : List (ℕ × ℕ)}
    (ht : Matches T A (64 * 2 ^ W) r) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hdesc : xs.Pairwise (· ≥ ·)) (hlen : acc.length = xs.length) :
    let S := 64 * 2 ^ W
    let D := swarD W T
    let tot := Nat.mod D 0xffffffffffffffff
    phiAddLargeF r D tot T A S xs acc =
      List.zipWith (fun x cur =>
        (cur.1 + (Fc r (min (target x r) (A + S)) - Fc r (min (target x r) A)), cur.2)) xs acc := by
  intro S D tot
  induction xs generalizing acc with
  | nil => cases acc with | nil => rfl | cons _ _ => simp at hlen
  | cons x t ih =>
    cases acc with
    | nil => simp at hlen
    | cons cur rest =>
      obtain ⟨hrel, hdesc_t⟩ := List.pairwise_cons.mp hdesc
      rcases cur with ⟨p, n⟩
      have hsh : Nat.shiftRight (Nat.add (Nat.div x r) 1) 1 = target x r := by
        change (x / r + 1) >>> 1 = (x / r + 1) / 2; rw [Nat.shiftRight_eq_div_pow]
      simp only [phiAddLargeF, hsh]
      by_cases h1 : target x r ≤ A
      · rw [Nat.ble_eq.mpr h1]; dsimp only
        have hzero : ∀ y, y ≤ x → Fc r (min (target y r) (A + S)) - Fc r (min (target y r) A) = 0 := by
          intro y hyx
          have hty : target y r ≤ target x r := by
            unfold target
            exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right hyx) 1)
          rw [min_eq_left (by omega : target y r ≤ A + S), min_eq_left (by omega : target y r ≤ A), Nat.sub_self]
        have hzip_id : ∀ (ys : List ℕ) (ac : List (ℕ × ℕ)), ac.length = ys.length →
            (∀ y ∈ ys, y ≤ x) →
            List.zipWith (fun y cur =>
              (cur.1 + (Fc r (min (target y r) (A + S)) - Fc r (min (target y r) A)), cur.2)) ys ac = ac := by
          intro ys
          induction ys with
          | nil => intro ac hl _; cases ac <;> simp at hl ⊢
          | cons y ty ihy =>
            intro ac hl hall
            cases ac with
            | nil => simp at hl
            | cons c cr =>
              rw [List.zipWith_cons_cons, hzero y (hall y (by simp)), Nat.add_zero, Prod.mk.eta,
                ihy cr (by simp at hl; exact hl) (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
        exact (hzip_id (x :: t) ((p, n) :: rest) hlen (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact le_rfl
          · exact hrel y hm)).symm
      · have hb1 : Nat.ble (target x r) A = false := by
          cases hb : Nat.ble (target x r) A
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hb) h1
        rw [hb1]; dsimp only
        rw [List.zipWith_cons_cons, ih hdesc_t (by simp at hlen; exact hlen)]
        have hclip := Fc_clip ht (target x r)
        have htot : tot = cntBits T S := swar64_tot hT hW
        have hval : Bool.rec (rank2 D tot T (target x r - A)) tot (Nat.ble (A + S) (target x r)) =
            cntBits T (min S (target x r - A)) := by
          by_cases h2 : A + S ≤ target x r
          · rw [Nat.ble_eq.mpr h2]; dsimp only
            rw [show min S (target x r - A) = S by omega, htot]
          · have hb2 : Nat.ble (A + S) (target x r) = false := by
              cases hb : Nat.ble (A + S) (target x r)
              · rfl
              · exact absurd (Nat.le_of_ble_eq_true hb) h2
            rw [hb2]; dsimp only
            rw [show min S (target x r - A) = target x r - A by omega]
            exact rank2_swarD hT hW (by omega) rfl
        change (p + Bool.rec (rank2 D tot T (target x r - A)) tot (Nat.ble (A + S) (target x r)), n) :: _ = _
        rw [hval, hclip, Nat.add_sub_cancel_left]

def phiBlockLoopF (M5 M3 M0F MFF A S rLim : ℕ) (xs : List ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, _, acc => acc
  | (r, pat) :: rest, T, R, acc =>
    Bool.rec
      (Bool.rec
        (let D := swar64 M5 M3 M0F MFF T
         let tot := Nat.mod D 0xffffffffffffffff
         let acc' := phiAddLargeF r D tot T A S xs acc
         let T' := Nat.land T (Nat.shiftRight pat (Nat.mod (Nat.add A (Nat.div (Nat.add r 1) 2)) r))
         phiBlockLoopF M5 M3 M0F MFF A S rLim xs rest T' R acc')
        acc (Nat.blt rLim r))
      (let D := swar64 M5 M3 M0F MFF T
       let tot := Nat.mod D 0xffffffffffffffff
       let R' := nextRF R 100 r
       let acc' := phiAddSmallF r D tot T A S (Nat.land P100 R') (Nat.land N100 R') xs acc
       let T' := Nat.land T (Nat.shiftRight pat (Nat.mod (Nat.add A (Nat.div (Nat.add r 1) 2)) r))
       phiBlockLoopF M5 M3 M0F MFF A S rLim xs rest T' R' acc')
      (Nat.ble r 100)

private lemma zipWith_pn_assoc {α : Type*} (xs : List α) (f1 f2 g1 g2 : α → ℕ) (acc : List (ℕ × ℕ))
    (hlen : acc.length = xs.length) :
    List.zipWith (fun x cur => (cur.1 + g1 x, cur.2 + g2 x)) xs
      (List.zipWith (fun x cur => (cur.1 + f1 x, cur.2 + f2 x)) xs acc) =
      List.zipWith (fun x cur => (cur.1 + (f1 x + g1 x), cur.2 + (f2 x + g2 x))) xs acc := by
  induction xs generalizing acc with
  | nil => cases acc with | nil => rfl | cons _ _ => simp at hlen
  | cons x t ih =>
    cases acc with
    | nil => simp at hlen
    | cons c r =>
      simp only [List.zipWith_cons_cons]
      rw [ih r (by simp at hlen; exact hlen)]; congr 1; ext <;> dsimp <;> omega

private lemma zipWith_pn_zero {α : Type*} (xs : List α) (acc : List (ℕ × ℕ)) (hlen : acc.length = xs.length) :
    List.zipWith (fun _ cur => (cur.1 + 0, cur.2 + 0)) xs acc = acc := by
  induction xs generalizing acc with
  | nil => cases acc <;> simp at hlen ⊢
  | cons x t ih =>
    cases acc with
    | nil => simp at hlen
    | cons c r =>
      rw [List.zipWith_cons_cons, Nat.add_zero, Nat.add_zero, Prod.mk.eta, ih r (by simp at hlen; exact hlen)]

private lemma phiPosTerm_mono (x r : ℕ) {A1 A2 : ℕ} (h : A1 ≤ A2) :
    phiPosTerm x A1 r ≤ phiPosTerm x A2 r := by
  unfold phiPosTerm
  split_ifs
  · unfold signTotal prefixTotal
    apply sum_le_sum; intro n _
    unfold Fc
    apply card_le_card
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · unfold Fc
    apply card_le_card
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩

private lemma phiNegTerm_mono (x r : ℕ) {A1 A2 : ℕ} (h : A1 ≤ A2) :
    phiNegTerm x A1 r ≤ phiNegTerm x A2 r := by
  unfold phiNegTerm
  split_ifs
  · unfold signTotal prefixTotal
    apply sum_le_sum; intro n _
    unfold Fc
    apply card_le_card
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · exact le_rfl

private lemma phiPNFrom_mono (l : List ℕ) (x : ℕ) {A1 A2 : ℕ} (h : A1 ≤ A2) :
    (phiPNFrom l x A1).1 ≤ (phiPNFrom l x A2).1 ∧ (phiPNFrom l x A1).2 ≤ (phiPNFrom l x A2).2 := by
  induction l with
  | nil => simp [phiPNFrom]
  | cons r t ih =>
    simp only [phiPNFrom, List.map_cons, List.sum_cons] at ih ⊢
    exact ⟨Nat.add_le_add (phiPosTerm_mono x r h) ih.1, Nat.add_le_add (phiNegTerm_mono x r h) ih.2⟩

theorem phiBlockLoopF_eq {W A maxX : ℕ} {xs : List ℕ}
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hmax : ∀ x ∈ xs, x ≤ maxX) (hdesc : xs.Pairwise (· ≥ ·)) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    let M5 := Nat.mul 0x5555555555555555 P64
    let M3 := Nat.mul 0x3333333333333333 P64
    let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
    let MFF := Nat.mul 0x00000000000000ff P64
    ∀ (l : List ℕ) (curP T R : ℕ) (acc : List (ℕ × ℕ)),
      3 ≤ curP → CoversFrom 7999 curP l →
      Matches T A S curP → T < 2 ^ S →
      (curP ≤ 100 → R = prior 100 curP primes100) →
      acc.length = xs.length →
      phiBlockLoopF M5 M3 M0F MFF A S (maxX / (2 * A + 1)) xs
        (l.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))) T R acc =
      List.zipWith (fun x cur =>
        (cur.1 + ((phiPNFrom l x (A + S)).1 - (phiPNFrom l x A).1),
         cur.2 + ((phiPNFrom l x (A + S)).2 - (phiPNFrom l x A).2))) xs acc := by
  intro S P64 M5 M3 M0F MFF l
  induction l with
  | nil =>
    intro curP T R acc _ _ _ _ _ hlen
    simp only [List.map_nil, phiBlockLoopF, phiPNFrom, List.sum_nil, Nat.sub_self]
    exact (zipWith_pn_zero xs acc hlen).symm
  | cons r rest ih =>
    intro curP T R acc hcur hcov hT hTlt hR hlen
    obtain ⟨hrp, hcur_r, hr7999, hgap, hcov_rest⟩ := coversFrom_cons hcov
    have hTr : Matches T A S r := skip_spec hT (by omega) hcur_r hgap
    have hT'eq : Nat.land T (Nat.shiftRight (cpatF r (depthF S r) (Nat.add S r))
        (Nat.mod (Nat.add A (Nat.div (Nat.add r 1) 2)) r)) = clr A T r (H2Demo.depthOf S r) S := by
      unfold clr; rw [cpatF_eq, depthF_eq]
    have hT'm : Matches (clr A T r (H2Demo.depthOf S r) S) A S (r + 1) :=
      clear_spec hTr hrp (by omega)
    have hT'lt : clr A T r (H2Demo.depthOf S r) S < 2 ^ S := clr_lt hTlt
    simp only [List.map_cons, phiBlockLoopF]
    by_cases hr100 : r ≤ 100
    · rw [Nat.ble_eq.mpr hr100]; dsimp only
      have hR_eq : nextRF R 100 r = rough 100 r primes100 := by
        rw [nextRF_eq, hR (by omega), gap primes100_ok hcur_r hgap, nextR_ok primes100_ok hrp hr100]
      have hadd := phiAddSmallF_eq (R := nextRF R 100 r) hr100 hTr hTlt hW hdesc hlen
      dsimp only [swarD] at hadd
      rw [hadd, hR_eq, hT'eq]
      have hlen' : (List.zipWith (fun x cur =>
          (cur.1 + (signTotal x 100 r (A + S) P100 (rough 100 r primes100) - signTotal x 100 r A P100 (rough 100 r primes100)),
           cur.2 + (signTotal x 100 r (A + S) N100 (rough 100 r primes100) - signTotal x 100 r A N100 (rough 100 r primes100)))) xs acc).length = xs.length := by
        simp [hlen]
      rw [ih (r + 1) _ _ _ (by omega) hcov_rest hT'm hT'lt
        (fun _ => (succ_prior 100 r primes100).symm) hlen']
      rw [zipWith_pn_assoc xs _ _ _ _ acc hlen]
      congr 1; funext x cur
      have hm1 := phiPosTerm_mono x r (Nat.le_add_right A S)
      have hm2 := phiNegTerm_mono x r (Nat.le_add_right A S)
      obtain ⟨hm3, hm4⟩ := phiPNFrom_mono rest x (Nat.le_add_right A S)
      simp only [phiPNFrom, List.map_cons, List.sum_cons, phiPosTerm, phiNegTerm, if_pos hr100] at hm1 hm2 hm3 hm4 ⊢
      ext <;> dsimp <;> omega
    · have hbf : Nat.ble r 100 = false := by
        cases hb : Nat.ble r 100
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) hr100
      rw [hbf]; dsimp only
      by_cases hlim : maxX / (2 * A + 1) < r
      · rw [Nat.blt_eq.mpr hlim]; dsimp only
        have hzero : ∀ x ∈ xs,
            (phiPNFrom (r :: rest) x (A + S)).1 - (phiPNFrom (r :: rest) x A).1 = 0 ∧
            (phiPNFrom (r :: rest) x (A + S)).2 - (phiPNFrom (r :: rest) x A).2 = 0 := by
          intro x hx
          have hxm := hmax x hx
          have hallP : ∀ q ∈ r :: rest, phiPosTerm x (A + S) q = phiPosTerm x A q := by
            intro q hq
            have hqr : r ≤ q := by
              rcases List.mem_cons.mp hq with rfl | hqm
              · exact le_rfl
              · exact (List.pairwise_cons.mp hcov.1).1 q hqm |>.le
            have hdiv : x / (2 * A + 1) < q :=
              lt_of_le_of_lt (Nat.div_le_div_right hxm) (lt_of_lt_of_le hlim hqr)
            have htar : target x q < A + 1 := by
              have := (lt_seg (x := x) (p := q) (c := A + 1) (by omega) (by omega)).mpr
              rw [show 2 * (A + 1) - 1 = 2 * A + 1 by omega] at this
              exact this hdiv
            unfold phiPosTerm
            rw [if_neg (by omega), if_neg (by omega),
              min_eq_left (by omega : target x q ≤ A + S), min_eq_left (by omega : target x q ≤ A)]
          have hallN : ∀ q ∈ r :: rest, phiNegTerm x (A + S) q = phiNegTerm x A q := by
            intro q hq
            have hqr : r ≤ q := by
              rcases List.mem_cons.mp hq with rfl | hqm
              · exact le_rfl
              · exact (List.pairwise_cons.mp hcov.1).1 q hqm |>.le
            unfold phiNegTerm; rw [if_neg (by omega), if_neg (by omega)]
          unfold phiPNFrom
          rw [List.map_congr_left hallP, List.map_congr_left hallN]
          exact ⟨Nat.sub_self _, Nat.sub_self _⟩
        symm
        clear ih hT'm hT'lt hT'eq hTr hcov_rest hgap hcur_r hrp hr7999 hcov hT hTlt hR hmax hdesc
        induction xs generalizing acc with
        | nil => cases acc <;> simp at hlen ⊢
        | cons x tx ihx =>
          cases acc with
          | nil => simp at hlen
          | cons c cr =>
            obtain ⟨hz1, hz2⟩ := hzero x (by simp)
            rw [List.zipWith_cons_cons, hz1, hz2, Nat.add_zero, Nat.add_zero, Prod.mk.eta,
              ihx cr (by simp at hlen; exact hlen) (fun y hy => hzero y (List.mem_cons_of_mem _ hy))]
      · have hlf : Nat.blt (maxX / (2 * A + 1)) r = false := by
          cases hb : Nat.blt (maxX / (2 * A + 1)) r
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hlim
        rw [hlf]; dsimp only
        have hadd := phiAddLargeF_eq (r := r) hTr hTlt hW hdesc hlen
        dsimp only [swarD] at hadd
        rw [hadd, hT'eq]
        have hlen' : (List.zipWith (fun x cur =>
            (cur.1 + (Fc r (min (target x r) (A + S)) - Fc r (min (target x r) A)), cur.2)) xs acc).length = xs.length := by
          simp [hlen]
        rw [ih (r + 1) _ _ _ (by omega) hcov_rest hT'm hT'lt (fun h => by omega) hlen']
        have hadd0 : List.zipWith (fun x cur => (cur.1 + (Fc r (min (target x r) (A + S)) - Fc r (min (target x r) A)), cur.2)) xs acc =
            List.zipWith (fun x cur => (cur.1 + (Fc r (min (target x r) (A + S)) - Fc r (min (target x r) A)), cur.2 + 0)) xs acc := rfl
        rw [hadd0, zipWith_pn_assoc xs _ _ _ _ acc hlen]
        congr 1; funext x cur
        have hm1 := phiPosTerm_mono x r (Nat.le_add_right A S)
        obtain ⟨hm3, hm4⟩ := phiPNFrom_mono rest x (Nat.le_add_right A S)
        simp only [phiPNFrom, List.map_cons, List.sum_cons, phiPosTerm, phiNegTerm, if_neg hr100, zero_add] at hm1 hm3 hm4 ⊢
        exact Prod.ext (by omega) rfl

def phiRunLoopF (S M5 M3 M0F MFF full : ℕ) (pats : List (ℕ × ℕ)) (maxX : ℕ) (xs : List ℕ)
    (n A0 : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ) → List (ℕ × ℕ))
    (fun _ cur => cur)
    (fun _ ih A cur =>
      let rLim := Nat.div maxX (Nat.add (Nat.mul 2 A) 1)
      ih (Nat.add A S) (phiBlockLoopF M5 M3 M0F MFF A S rLim xs pats full R3_100 cur))
    n A0 acc

def phiRunF (W n A0 maxX : ℕ) (xs : List ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let S := Nat.shiftLeft 64 W
  let pats := primes_3_7999.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))
  let P64 := periodicF 64 W
  let M5 := Nat.mul 0x5555555555555555 P64
  let M3 := Nat.mul 0x3333333333333333 P64
  let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  let MFF := Nat.mul 0x00000000000000ff P64
  let full := Nat.sub (Nat.pow 2 S) 1
  phiRunLoopF S M5 M3 M0F MFF full pats maxX xs n A0 acc

theorem phiRunLoopF_sound {l : List ℕ} {W n A0 maxX : ℕ} {xs : List ℕ} {acc : List (ℕ × ℕ)}
    (hcov : CoversFrom 7999 3 l)
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hmax : ∀ x ∈ xs, x ≤ maxX) (hdesc : xs.Pairwise (· ≥ ·))
    (hacc : acc = phiPNStateFrom l xs A0) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    phiRunLoopF S (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) (Nat.sub (Nat.pow 2 S) 1)
      (l.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))) maxX xs n A0 acc =
      phiPNStateFrom l xs (A0 + n * S) := by
  intro S P64
  induction n generalizing A0 acc with
  | zero => simp [phiRunLoopF, hacc]
  | succ n ih =>
    unfold phiRunLoopF
    dsimp only
    rw [hacc]
    have hTinit : Matches (Nat.sub (Nat.pow 2 S) 1) A0 S 3 := by
      rw [nat_pow_sub_one']; exact initial A0 S
    have hTlt : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
      rw [nat_pow_sub_one']; exact Nat.sub_one_lt_of_lt (Nat.two_pow_pos _)
    have hlen : (phiPNStateFrom l xs A0).length = xs.length := by simp [phiPNStateFrom]
    have hloop := phiBlockLoopF_eq (W := W) (A := A0) hW hmax hdesc
      l 3 (Nat.sub (Nat.pow 2 S) 1) R3_100 (phiPNStateFrom l xs A0)
      le_rfl hcov hTinit hTlt (fun _ => R3_100_eq) hlen
    change phiRunLoopF S (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) (Nat.sub (Nat.pow 2 S) 1)
      (l.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))) maxX xs n (A0 + S)
      (phiBlockLoopF (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
        (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) A0 S
        (maxX / (2 * A0 + 1)) xs (l.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p))))
        (Nat.sub (Nat.pow 2 S) 1) R3_100 (phiPNStateFrom l xs A0)) = _
    rw [hloop]
    have hzip : List.zipWith (fun x cur =>
        (cur.1 + ((phiPNFrom l x (A0 + S)).1 - (phiPNFrom l x A0).1),
         cur.2 + ((phiPNFrom l x (A0 + S)).2 - (phiPNFrom l x A0).2))) xs (phiPNStateFrom l xs A0) =
        phiPNStateFrom l xs (A0 + S) := by
      clear ih hloop hlen hmax hacc hdesc
      induction xs with
      | nil => rfl
      | cons x tx ihx =>
        simp only [phiPNStateFrom, List.map_cons, List.zipWith_cons_cons] at ihx ⊢
        rw [ihx]
        obtain ⟨hm1, hm2⟩ := phiPNFrom_mono l x (Nat.le_add_right A0 S)
        congr 1; ext <;> dsimp <;> omega
    rw [hzip]
    have hres := ih (A0 := A0 + S) (acc := phiPNStateFrom l xs (A0 + S)) rfl
    rw [show A0 + S + n * S = A0 + (n + 1) * S by ring] at hres
    exact hres

theorem phiRunF_sound {W n A0 maxX : ℕ} {xs : List ℕ} {acc : List (ℕ × ℕ)}
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hmax : ∀ x ∈ xs, x ≤ maxX) (hdesc : xs.Pairwise (· ≥ ·))
    (hacc : acc = phiPNState xs A0) :
    phiRunF W n A0 maxX xs acc = phiPNState xs (A0 + n * (64 * 2 ^ W)) := by
  have hS : Nat.shiftLeft 64 W = 64 * 2 ^ W := by
    change 64 <<< W = 64 * 2 ^ W; exact Nat.shiftLeft_eq 64 W
  unfold phiRunF
  rw [hS]
  exact phiRunLoopF_sound coversFrom_3_7999 hW hmax hdesc hacc



-- Phase 2 Combined Meissel Certificate Checker (y = 7999, K = 1810)
def meisselCheckOne (AP2 APhi x b p2 : ℕ) (phiPN : ℕ × ℕ) (u : ℕ) : Bool :=
  Nat.ble 63984001 x &&
  Nat.blt (Nat.div x 8001) 3276100 &&
  Nat.ble 4000 b &&
  Nat.ble b 80999 &&
  Nat.ble (Nat.mul (Nat.sub (Nat.mul 2 b) 1) (Nat.sub (Nat.mul 2 b) 1)) x &&
  Nat.blt x (Nat.mul (Nat.add (Nat.mul 2 b) 1) (Nat.add (Nat.mul 2 b) 1)) &&
  Nat.ble (Nat.shiftRight (Nat.add (Nat.div x 8001) 1) 1) AP2 &&
  Nat.ble (Nat.shiftRight (Nat.add (Nat.div x 101) 1) 1) APhi &&
  let n := Nat.sub (rank2 DPM totPM PM b) 928
  let p2tot := Nat.sub (Nat.add p2 (Nat.mul 278 n)) (Nat.div (Nat.mul n (Nat.add n 2013)) 2)
  decide ((1006 : ℤ) + (s0Eval100 x - ((phiPN.1 : ℤ) - (phiPN.2 : ℤ))) - (p2tot : ℤ) ≤ (u : ℤ))

theorem meisselCheckOne_sound {AP2 APhi x b p2 u : ℕ} {phiPN : ℕ × ℕ}
    (hp2 : p2 = prefixTotalOdd PM x 4000 b 1810 AP2)
    (hphi : phiPN = phiPNOne x APhi)
    (hok : meisselCheckOne AP2 APhi x b p2 phiPN u = true) :
    Nat.primeCounting x ≤ u := by
  unfold meisselCheckOne at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hxlo, hxdiv⟩, hblo⟩, hbhi⟩, hsqlo⟩, hsqhi⟩, hAP2⟩, hAPhi⟩, hineq⟩ := hok
  have hsh8001 : Nat.shiftRight (Nat.add (Nat.div x 8001) 1) 1 = (x / 8001 + 1) / 2 := by
    change (x / 8001 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  have hsh101 : Nat.shiftRight (Nat.add (Nat.div x 101) 1) 1 = (x / 101 + 1) / 2 := by
    change (x / 101 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [hsh8001] at hAP2
  rw [hsh101] at hAPhi
  have hsq_ge : 2 * b - 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hsqlo
  have hsq_lt : Nat.sqrt x < 2 * b + 1 := Nat.sqrt_lt.mpr hsqhi
  have hb_eq : (Nat.sqrt x + 1) / 2 = b := by omega
  have hP2 := P2_eq_prefixTotalOdd (x := x) (A := AP2) (by omega) (by omega) (by omega) hAP2
    pi_7999 pi_1809 cntBits_PM_4000
  dsimp only at hP2
  rw [hb_eq, ← hp2] at hP2
  have hrk : rank2 DPM totPM PM b = cntBits PM b := rank2_PM (by omega)
  rw [hrk] at hineq
  have hphi_sub : (phiPN.1 : ℤ) - (phiPN.2 : ℤ) = phiSpecOne x APhi := by
    rw [hphi]; exact phiPNFrom_sub_eq primes_3_7999 x APhi
  rw [hphi_sub] at hineq
  change (1006 : ℤ) + (s0Eval100 x - phiSpecOne x APhi) -
    ((p2 + 278 * (cntBits PM b - 928) - (cntBits PM b - 928) * ((cntBits PM b - 928) + 2013) / 2 : ℕ) : ℤ) ≤
    (u : ℤ) at hineq
  have hPhi := phi_8000_eq_s0_sub_phiSpec (x := x) (A := APhi) hAPhi
  have hM := meissel_upper_bound (x := x) (y := 7999) (by decide) (by omega)
  rw [pi_7999, hP2] at hM
  have hMZ : (Nat.primeCounting x : ℤ) + ((p2 + 278 * (cntBits PM b - 928) -
      (cntBits PM b - 928) * ((cntBits PM b - 928) + 2013) / 2 : ℕ) : ℤ) + 1 ≤
      1007 + ((Φ x 8000 : ℕ) : ℤ) := by exact_mod_cast hM
  rw [hPhi] at hMZ
  omega

def meisselCheckList (AP2 APhi : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | [], [], [], [] => true
  | (x, b) :: Q, p2 :: p2s, phi :: phis, u :: us =>
      meisselCheckOne AP2 APhi x b p2 phi u && meisselCheckList AP2 APhi Q p2s phis us
  | _, _, _, _ => false

theorem meisselCheckList_sound {AP2 APhi : ℕ} :
    ∀ (Q : List (ℕ × ℕ)) (p2s : List ℕ) (phis : List (ℕ × ℕ)) (us : List ℕ),
      p2s = p2State Q AP2 →
      phis = phiPNState (Q.map Prod.fst) APhi →
      meisselCheckList AP2 APhi Q p2s phis us = true →
      ∀ e ∈ (Q.map Prod.fst).zip us, Nat.primeCounting e.1 ≤ e.2 := by
  intro Q
  induction Q with
  | nil =>
    intro _ _ _ _ _ _ e he; simp at he
  | cons xb Q ih =>
    intro p2s phis us hp2 hphi hok
    cases p2s with
    | nil => simp [p2State, p2StateB] at hp2
    | cons p2 p2t =>
      cases phis with
      | nil => simp [phiPNState, phiPNStateFrom] at hphi
      | cons phi phit =>
        cases us with
        | nil => simp [meisselCheckList] at hok
        | cons u ut =>
          simp only [meisselCheckList, Bool.and_eq_true] at hok
          change p2 :: p2t = prefixTotalOdd PM xb.1 4000 xb.2 1810 AP2 :: p2State Q AP2 at hp2
          rw [List.cons.injEq] at hp2
          change phi :: phit = phiPNOne xb.1 APhi :: phiPNState (Q.map Prod.fst) APhi at hphi
          rw [List.cons.injEq] at hphi
          have h1 : Nat.primeCounting xb.1 ≤ u :=
            meisselCheckOne_sound hp2.1 hphi.1 hok.1
          have hrest := ih p2t phit ut hp2.2 hphi.2 hok.2
          intro e he
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at he
          rcases he with rfl | hmem
          · exact h1
          · exact hrest e hmem

-- Phase 2 Wheel-30030 Chain Checker
def wheelSubOK (k xcp ucp : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, nxt :: rest =>
      let x := Nat.sub (Nat.mul k (Nat.add cur 1322164)) 20868473
      let ok :=
        if Nat.ble x xcp then Nat.ble ucp nxt
        else Nat.ble 13 xcp && Nat.ble (Nat.add ucp (Nat.mul 5760 (Nat.add (Nat.div (Nat.sub x xcp) 30030) 1))) nxt
      ok && wheelSubOK k xcp ucp nxt rest

theorem wheelSubOK_sound {k xcp ucp : ℕ} (hcp : Nat.primeCounting xcp ≤ ucp) :
    ∀ (sub : List ℕ) (cur : ℕ), wheelSubOK k xcp ucp cur sub = true →
      (backStep k)^[sub.length] cur ≤ sub.foldl (fun _ b => b) cur := by
  intro sub
  induction sub with
  | nil => intro cur _; exact le_rfl
  | cons nxt rest ih =>
    intro cur hok
    simp only [wheelSubOK, Bool.and_eq_true] at hok
    obtain ⟨hstep, hrest⟩ := hok
    have hpi : Nat.primeCounting (k * (cur + 1322164) - 20868473) ≤ nxt := by
      split_ifs at hstep with hle
      · have hle' : k * (cur + 1322164) - 20868473 ≤ xcp := Nat.le_of_ble_eq_true hle
        have hnxt : ucp ≤ nxt := Nat.le_of_ble_eq_true hstep
        exact (Nat.monotone_primeCounting hle').trans (hcp.trans hnxt)
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hstep
        have hgt : xcp ≤ k * (cur + 1322164) - 20868473 := by
          have : ¬ (k * (cur + 1322164) - 20868473 ≤ xcp) := fun h => hle (Nat.ble_eq.mpr h)
          omega
        have hstep2 : ucp + 5760 * ((k * (cur + 1322164) - 20868473 - xcp) / 30030 + 1) ≤ nxt := hstep.2
        have hw := Helpers.primeCounting_wheel30030_le hstep.1 hgt
        omega
    have h1 : backStep k cur ≤ nxt := (min_le_right cur _).trans hpi
    simp only [List.length_cons, List.foldl_cons]
    rw [Function.iterate_succ_apply]
    exact (backStep_iter_mono k rest.length h1).trans (ih nxt hrest)

def wheelChainOK (k : ℕ) (bounds : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | cur, (xcp, ucp, sub) :: rest =>
      bounds.any (fun e => Nat.beq e.1 xcp && Nat.ble e.2 ucp) &&
      wheelSubOK k xcp ucp cur sub &&
      wheelChainOK k bounds (sub.foldl (fun _ b => b) cur) rest

theorem wheelChain_sound {k : ℕ} {bounds : List (ℕ × ℕ)}
    (hb : ∀ e ∈ bounds, Nat.primeCounting e.1 ≤ e.2) :
    ∀ (cps : List (ℕ × ℕ × List ℕ)) (cur : ℕ), wheelChainOK k bounds cur cps = true →
      (backStep k)^[(cps.map (fun c => c.2.2.length)).sum] cur ≤
        cps.foldl (fun acc c => c.2.2.foldl (fun _ b => b) acc) cur := by
  intro cps
  induction cps with
  | nil => intro cur _; exact le_rfl
  | cons cp rest ih =>
    intro cur hok
    rcases cp with ⟨xcp, ucp, sub⟩
    simp only [wheelChainOK, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
    obtain ⟨⟨⟨e, he, hex, heu⟩, hsub⟩, hrest⟩ := hok
    have hcp : Nat.primeCounting xcp ≤ ucp := by
      have := hb e he; rw [hex] at this; exact this.trans heu
    have h1 := wheelSubOK_sound hcp sub cur hsub
    have h2 := ih (sub.foldl (fun _ b => b) cur) hrest
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact (backStep_iter_mono k _ h1).trans h2

-- Phase 3 Single-Nat Composite-Mask Sieve + Exact Tail Chain Checker
def tailCheckList (A S base D tot T : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, u) :: rest =>
      let hz := Nat.shiftRight (Nat.add z 1) 1
      Nat.ble (Nat.mul 2 A) z &&
      Nat.ble hz (Nat.add A S) &&
      Nat.ble (Nat.add base (rank2 D tot T (Nat.sub hz A))) u &&
      tailCheckList A S base D tot T rest

def tailRunSmart (A W base : ℕ) (ps : List ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let S := Nat.shiftLeft 64 W
  let T := Helpers.sieveSmart A S ps
  let D := swarD W T
  let tot := Nat.mod D 0xffffffffffffffff
  tailCheckList A S base D tot T qs

theorem tailCheckList_sound {A W base : ℕ} {ps : List ℕ}
    (hA : 1 ≤ A) (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1)
    (hbase : Nat.primeCounting (2 * A) ≤ base) :
    let S := 64 * 2 ^ W
    let T := Helpers.sieveSmart A S ps
    let D := swarD W T
    let tot := Nat.mod D 0xffffffffffffffff
    ∀ (qs : List (ℕ × ℕ)), tailCheckList A S base D tot T qs = true →
      ∀ e ∈ qs, Nat.primeCounting e.1 ≤ e.2 := by
  intro S T D tot qs
  have hT_lt : T < 2 ^ (64 * 2 ^ W) := Helpers.sieveSmart_lt A S ps
  induction qs with
  | nil => intro _ _ h; simp at h
  | cons zu rest ih =>
    intro hok e he
    simp only [tailCheckList, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨hzlo, hzhi⟩, hle⟩, hrest⟩ := hok
    rcases List.mem_cons.mp he with rfl | hmem
    · have hsh : Nat.shiftRight (Nat.add e.1 1) 1 = (e.1 + 1) / 2 := by
        change (e.1 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
      rw [hsh] at hzhi hle
      change 2 * A ≤ e.1 at hzlo
      change (e.1 + 1) / 2 ≤ A + S at hzhi
      change base + rank2 D tot T ((e.1 + 1) / 2 - A) ≤ e.2 at hle
      have hrk : rank2 D tot T ((e.1 + 1) / 2 - A) = cntBits T ((e.1 + 1) / 2 - A) :=
        rank2_swarD hT_lt hW (by omega) rfl
      rw [hrk] at hle
      have hpi : Nat.primeCounting e.1 ≤ Nat.primeCounting (2 * A) + cntBits T ((e.1 + 1) / 2 - A) :=
        Helpers.primeCounting_le_sieveSmart hA hps hzlo hzhi
      omega
    · exact ih hrest e hmem

theorem tailRunSmart_sound {A W base : ℕ} {ps : List ℕ} {qs : List (ℕ × ℕ)}
    (hA : 1 ≤ A) (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 * A + 1)
    (hbase : Nat.primeCounting (2 * A) ≤ base)
    (hok : tailRunSmart A W base ps qs = true) :
    ∀ e ∈ qs, Nat.primeCounting e.1 ≤ e.2 := by
  have hS : Nat.shiftLeft 64 W = 64 * 2 ^ W := by
    change 64 <<< W = 64 * 2 ^ W; exact Nat.shiftLeft_eq 64 W
  unfold tailRunSmart at hok
  rw [hS] at hok
  exact tailCheckList_sound hA hW hps hbase qs hok

def exactChainOK (k : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | cur, (x, nxt) :: rest =>
      Nat.beq x (Nat.sub (Nat.mul k (Nat.add cur 1322164)) 20868473) &&
      exactChainOK k nxt rest

theorem exactChain_sound {k : ℕ} :
    ∀ (qs : List (ℕ × ℕ)) (cur : ℕ),
      (∀ e ∈ qs, Nat.primeCounting e.1 ≤ e.2) →
      exactChainOK k cur qs = true →
      (backStep k)^[qs.length] cur ≤ qs.foldl (fun _ e => e.2) cur := by
  intro qs
  induction qs with
  | nil => intro cur _ _; exact le_rfl
  | cons xn rest ih =>
    intro cur hb hok
    rcases xn with ⟨x, nxt⟩
    simp only [exactChainOK, Bool.and_eq_true, Nat.beq_eq] at hok
    have hpi : Nat.primeCounting (k * (cur + 1322164) - 20868473) ≤ nxt := by
      have hx : x = k * (cur + 1322164) - 20868473 := hok.1
      rw [← hx]; exact hb (x, nxt) (by simp)
    have h1 : backStep k cur ≤ nxt := (min_le_right cur _).trans hpi
    simp only [List.length_cons, List.foldl_cons]
    rw [Function.iterate_succ_apply]
    exact (backStep_iter_mono k rest.length h1).trans
      (ih nxt (fun e he => hb e (List.mem_cons_of_mem _ he)) hok.2)

end CoreSweeps
end

section
open Zone1 CoreTheory CoreSweeps
namespace OeisCerts

def z1Chain21 : List (ℕ × ℕ) := [
  (31983, 1266206170946), (31653, 927052466466), (31334, 685903119366), (31025, 512723442043), (30727, 387124529042), (30439, 295162630564),
  (30162, 227191885109), (29894, 176501691211), (29635, 138366301410), (29386, 109425762430), (29146, 87279260997), (28914, 70195913027),
  (28691, 56912884636), (28476, 46506002858), (28269, 38291834355), (28070, 31761328309), (27879, 26532647045), (27695, 22318240455),
  (27518, 18899169743), (27347, 16108287692), (27184, 13815461067), (27027, 11920856943), (26875, 10346837626), (26730, 9031556851),
  (26591, 7926553709), (26458, 6993320698), (26329, 6201591487), (26206, 5526515558), (26088, 4948254225), (25975, 4450693325),
  (25867, 4020684342), (25763, 3647598747), (25663, 3322662285), (25567, 3038602487), (25476, 2789253376), (25388, 2569692260),
  (25304, 2375677551), (25224, 2203639406), (25147, 2050647582), (25073, 1914208705), (25003, 1792119243), (24935, 1682640453),
  (24871, 1584138330), (24809, 1495336252), (24750, 1415065533), (24693, 1342369662), (24639, 1276358843), (24588, 1216257009),
  (24538, 1161484355), (24491, 1111432372), (24446, 1065611491), (24403, 1023588036), (24362, 984976840), (24323, 949434914),
  (24285, 916695590), (24249, 886480855), (24215, 858541282), (24182, 832688564), (24151, 808717142), (24121, 786475312),
  (24092, 765825139), (24065, 746608424), (24039, 728712779), (24014, 712035315), (23990, 696481651), (23968, 681935173),
  (23946, 668346997), (23926, 655614464), (23906, 643698987), (23887, 632537041), (23869, 622069565), (23852, 612241513),
  (23836, 603001450), (23820, 594327381), (23805, 586172982), (23791, 578494688), (23778, 571251418), (23765, 564429262),
  (23753, 557990544), (23741, 551923904), (23730, 546194538), (23719, 540793210), (23709, 535687537), (23699, 530870048),
  (23690, 526310401), (23681, 522002591), (23673, 517917996), (23665, 514051825), (23657, 510399560), (23650, 506934436),
  (23643, 503652896), (23636, 500551577), (23630, 497605197), (23624, 494811151), (23618, 492166974), (23612, 489670335),
  (23607, 487297359), (23602, 485046287), (23598, 482893961), (23593, 480860488), (23589, 478923040), (23585, 477080453),
  (23581, 475331618), (23577, 473675482), (23573, 472111047), (23570, 470616399), (23567, 469190848), (23563, 467854588),
  (23561, 466565208), (23558, 465343045), (23555, 464187529), (23553, 463077470), (23550, 462033118), (23548, 461033418),
  (23546, 460078048), (23543, 459187182), (23541, 458339944), (23540, 457515644), (23538, 456734519), (23536, 455996311),
  (23534, 455300773), (23533, 454627381), (23531, 453996279), (23530, 453387014), (23528, 452819690), (23527, 452273918),
  (23526, 451749600), (23525, 451246640), (23524, 450764946), (23523, 450304428), (23521, 449885087), (23521, 449466623),
  (23520, 449069087), (23519, 448692400), (23518, 448336488), (23517, 448001280), (23516, 447686707), (23515, 447392703),
  (23515, 447099235), (23514, 446826260), (23514, 446553771), (23513, 446301701), (23512, 446069993), (23512, 445838677),
  (23511, 445627658), (23511, 445416986), (23510, 445226550), (23510, 445036419), (23509, 444866466), (23509, 444696778)
]

def z1Chain22 : List (ℕ × ℕ) := [
  (32031, 1324443194490), (31747, 1012750478381), (31472, 781423359098), (31206, 608262444970), (30950, 477534547283), (30702, 378044076790),
  (30463, 301718113848), (30232, 242711993769), (30009, 196752026853), (29794, 160690486474), (29587, 132192433959), (29387, 109517638857),
  (29194, 91355812071), (29008, 76713993665), (28830, 64832592427), (28657, 55135558780), (28491, 47173271544), (28332, 40596673419),
  (28178, 35135801550), (28030, 30576772574), (27888, 26750489332), (27751, 23523447553), (27619, 20788783401), (27493, 18459850185),
  (27371, 16468049449), (27254, 14756980194), (27142, 13280657655), (27034, 12001888512), (26930, 10890000563), (26831, 9919214093),
  (26735, 9068874512), (26643, 8321362886), (26555, 7661925878), (26471, 7078164389), (26389, 6560139472), (26312, 6098650038),
  (26237, 5686593012), (26165, 5317657010), (26097, 4986230599), (26031, 4687882240), (25967, 4418770924), (25907, 4175222218),
  (25849, 3954380828), (25793, 3753750561), (25740, 3570998773), (25689, 3404223411), (25640, 3251748424), (25593, 3112093307),
  (25548, 2983947084), (25505, 2866146025), (25464, 2757654532), (25424, 2657658068), (25386, 2565319178), (25350, 2479887374),
  (25315, 2400787560), (25282, 2327403329), (25251, 2259178190), (25220, 2195790576), (25191, 2136768736), (25163, 2081770325),
  (25136, 2030482470), (25111, 1982536051), (25086, 1937754603), (25063, 1895817031), (25041, 1856505352), (25019, 1819694318),
  (24999, 1785118449), (24979, 1752678447), (24960, 1722209887), (24942, 1693559689), (24925, 1666584999), (24909, 1641152186),
  (24893, 1617203980), (24878, 1594619794), (24863, 1573352414), (24850, 1553226794), (24836, 1534271173), (24824, 1516321160),
  (24812, 1499346935), (24800, 1483320494), (24789, 1468153526), (24779, 1453761743), (24769, 1440125399), (24759, 1427225890),
  (24750, 1414985820), (24741, 1403390192), (24733, 1392365889), (24725, 1381900910), (24717, 1371983915), (24709, 1362604203),
  (24702, 1353694276), (24696, 1345188642), (24689, 1337137105), (24683, 1329475667), (24677, 1322198124), (24672, 1315242740),
  (24666, 1308660385), (24661, 1302390430), (24656, 1296428645), (24651, 1290771016), (24647, 1285359094), (24643, 1280189942),
  (24639, 1275260758), (24635, 1270568876), (24631, 1266111760), (24627, 1261887005), (24624, 1257838802), (24621, 1253965494),
  (24617, 1250318718), (24614, 1246843425), (24612, 1243485247), (24609, 1240296067), (24606, 1237274580), (24604, 1234366975),
  (24601, 1231624907), (24599, 1228994895), (24597, 1226476208), (24595, 1224068148), (24593, 1221770045), (24591, 1219581259),
  (24589, 1217501179), (24587, 1215529224), (24586, 1213613110), (24584, 1211804217), (24582, 1210102035), (24581, 1208454560),
  (24580, 1206861554), (24578, 1205374179), (24577, 1203940672), (24576, 1202560823), (24575, 1201234431), (24573, 1200012476),
  (24572, 1198843470), (24571, 1197727239), (24570, 1196663616), (24569, 1195652441), (24569, 1194642600), (24568, 1193685009),
  (24567, 1192779521), (24566, 1191925998), (24565, 1191124306), (24565, 1190323536), (24564, 1189574436), (24563, 1188876888),
  (24563, 1188180082), (24562, 1187534685), (24562, 1186889948), (24561, 1186296486), (24561, 1185703605), (24560, 1185161875)
]

def Q168 : List (ℕ × ℕ) := [
  (25779348277, 80280), (24476190971, 78224), (23306265313, 76332), (22253132199, 74587),
  (21302795493, 72977), (20443150047, 71490), (19663779279, 70114), (18955749935, 68840),
  (18311180185, 67659), (17723347819, 66565), (17186324629, 65548), (16694849887, 64604),
  (16244340069, 63727), (15830775951, 62910), (15450564471, 62150), (15100529247, 61442),
  (14777891877, 60782), (14480159717, 60167), (14205088877, 59593), (13950690667, 59057),
  (13715203195, 58556), (13496978133, 58088), (13294595953, 57651), (13106743783, 57242),
  (12932212701, 56860), (12769982369, 56502), (12619039467, 56167), (12478514797, 55854),
  (12347616161, 55560), (12225585461, 55285), (12111798227, 55027), (12005615117, 54785),
  (11906469455, 54558), (11813913079, 54346), (11727420079, 54147), (11646565107, 53960),
  (11570954231, 53784), (11500205927, 53620), (11433954863, 53465), (11371938491, 53320),
  (11313889467, 53183), (11259515983, 53055), (11208593683, 52935), (11160897969, 52823),
  (11116215617, 52717), (11074286653, 52617), (11034956351, 52524), (10998084395, 52436),
  (10963494389, 52353), (10931021597, 52276), (10900586687, 52203), (10872001097, 52134),
  (10845175419, 52070), (10820024975, 52010), (10796414443, 51953), (10774220227, 51899),
  (10753345219, 51849), (10733727357, 51802), (10715297913, 51757), (10697988357, 51716),
  (10681741709, 51676), (10666436331, 51639), (10652065183, 51604), (10638562859, 51572),
  (10625879661, 51541), (10613962789, 51512), (10602758937, 51485), (10592234489, 51459),
  (10582322763, 51435), (10572993707, 51413), (10564214519, 51391), (10555959261, 51371),
  (10548200873, 51352), (10540894541, 51334), (10534020971, 51318), (10527575191, 51302),
  (10521531175, 51287), (10515827411, 51273), (10510473997, 51260), (10505435029, 51248),
  (10500715853, 51237), (10496266199, 51226), (10492070601, 51215), (10488134493, 51206),
  (10484440847, 51197), (10480953319, 51188), (10477691885, 51180), (10474637845, 51173),
  (10471760421, 51166), (10469048107, 51159), (10466490057, 51153), (10464073621, 51147),
  (10461804079, 51141), (10459671905, 51136), (10425583477, 51053), (9230694610, 48038),
  (8757600961, 46791), (8334841120, 45648), (7956003178, 44598), (7615547734, 43634),
  (7308896599, 42746), (7032045220, 41929), (6781579228, 41175), (6554461099, 40480),
  (6348090445, 39837), (6160259725, 39244), (5988995212, 38694), (5832553990, 38186),
  (5689445836, 37714), (5558360182, 37277), (5438075290, 36872), (5327602186, 36495),
  (5226034825, 36146), (5132531737, 35821), (5046346036, 35519), (4966861246, 35238),
  (4893485566, 34977), (4825652248, 34733), (4762921363, 34507), (4704862537, 34296),
  (4651083343, 34099), (4601226844, 33916), (4554961597, 33745), (4512027895, 33586),
  (4472173675, 33437), (4435143766, 33298), (4400732074, 33169), (4368724273, 33048),
  (4338970549, 32935), (4311255211, 32830), (4285429117, 32732), (4261384684, 32640),
  (4238958658, 32554), (4218066535, 32473), (4198592206, 32398), (4180427962, 32328),
  (4163483272, 32263), (4147701226, 32201), (4132953199, 32144), (4119215692, 32091),
  (4106353003, 32040), (4094352931, 31994), (4083151363, 31950), (4072668625, 31909),
  (4062877018, 31870), (4053744328, 31835), (4045220428, 31801), (4037244418, 31770),
  (4029801220, 31740), (4022822773, 31713), (4016322349, 31687), (4010237788, 31663),
  (4004552227, 31641), (3999247501, 31620), (3994269766, 31600), (3989625721, 31582),
  (3985279267, 31565), (3981211105, 31548), (3977410420, 31533), (3973859908, 31519),
  (3970547620, 31506), (3967433992, 31494), (3964537042, 31482), (3961814917, 31471),
  (3959257264, 31461), (3956882626, 31452), (3955078600, 31445), (3921524170, 31311)
]

def xs168 : List ℕ := Q168.map Prod.fst

def p2Mid168 : List ℕ := [
  286651653, 277286761, 268641241, 260424841, 252910214, 246170961, 239718096, 233840870,
  228201263, 223218372, 218467113, 214112540, 209961923, 206271668, 202726534, 199460436,
  196404092, 193481420, 190840899, 188395414, 186049985, 183927601, 181848851, 179990520,
  178248389, 176586634, 175135791, 173632316, 172319673, 171040069, 169912524, 168811100,
  167743415, 166727502, 165870504, 164968649, 164170267, 163502241, 162802955, 162091655,
  161485870, 160864926, 160325643, 159846397, 159367759, 158887621, 158511909, 158114035,
  157701992, 157352638, 157027062, 156704129, 156412416, 156131964, 155843102, 155602588,
  155409244, 155196044, 154981062, 154812396, 154622411, 154457996, 154328611, 154205381,
  154059324, 153927740, 153820416, 153708297, 153591024, 153496910, 153406661, 153320210,
  153265583, 153176156, 153089490, 153024997, 152963398, 152885349, 152819047, 152754888,
  152712104, 152671342, 152613105, 152585248, 152530680, 152506184, 152473769, 152442712,
  152412739, 152384213, 152356711, 152320590, 152295077, 152279858, 151877168, 138296773,
  132691747, 127504909, 122796058, 118574608, 114708537, 111148630, 107905734, 104849559,
  102044458, 99501723, 97151725, 94982253, 92988433, 91124682, 89409086, 87841598,
  86379219, 84973818, 83687254, 82493814, 81383633, 80417418, 79488575, 78620482,
  77829031, 77091229, 76364976, 75693246, 75067458, 74510008, 73961842, 73509226,
  73056323, 72613207, 72190690, 71813367, 71453538, 71129849, 70828009, 70547062,
  70285826, 70050070, 69831876, 69619402, 69422905, 69235710, 69070126, 68912305,
  68750383, 68589847, 68442520, 68307509, 68184781, 68073449, 67955625, 67848447,
  67757897, 67671801, 67607902, 67535406, 67472537, 67400937, 67338438, 67290929,
  67240177, 67197709, 67133700, 67101720, 67053847, 67019979, 66986781, 66461058
]

def p2Vals168 : List ℕ := [
  592493616, 560045422, 531022779, 504751564, 481187401, 460149890, 440915628, 423586493,
  407659934, 393411536, 380296964, 368378341, 357370820, 347449742, 338232937, 329797416,
  322023638, 314788765, 308198724, 302129329, 296455463, 291270795, 286373204, 281914579,
  277772488, 273894372, 270393675, 266991090, 263919493, 261007343, 258364634, 255855261,
  253477397, 251243100, 249252051, 247294150, 245510948, 243925055, 242368823, 240856695,
  239503439, 238183496, 236990888, 235901711, 234852456, 233838821, 232963650, 232098065,
  231248569, 230488889, 229779486, 229096808, 228467532, 227871347, 227286324, 226767823,
  226313600, 225855247, 225409982, 225025361, 224632852, 224277814, 223969326, 223678036,
  223374287, 223094907, 222848132, 222605486, 222365313, 222155678, 221956907, 221768211,
  221617475, 221437427, 221265548, 221120993, 220984742, 220835907, 220703372, 220576809,
  220475740, 220379839, 220269848, 220193603, 220093350, 220025693, 219952968, 219884142,
  219818612, 219756478, 219697470, 219631540, 219577945, 219536511, 218713602, 190892891,
  179928197, 170106898, 161371107, 153633254, 146690000, 140429290, 134809429, 129656376,
  124991318, 120797856, 116979995, 113501586, 110337377, 107426603, 104771029, 102356623,
  100131038, 98036822, 96126824, 94368569, 92743375, 91307095, 89950180, 88692377,
  87545234, 86481542, 85456943, 84511996, 83635198, 82846591, 82086332, 81437617,
  80804158, 80194255, 79617260, 79097236, 78605239, 78158947, 77743806, 77357391,
  76998513, 76672252, 76370167, 76079889, 75810658, 75556245, 75327915, 75111863,
  74895501, 74684413, 74490035, 74311128, 74147548, 73998102, 73844857, 73704618,
  73583354, 73468620, 73377903, 73280325, 73194086, 73100627, 73017882, 72951292,
  72882840, 72823820, 72744221, 72697744, 72636224, 72589743, 72546956, 71844454
]

def us168 : List ℕ := [
  1124514677, 1070099548, 1021141956, 976985238, 937061415, 900881991, 868027259, 838130764,
  810874666, 785984041, 763212940, 742346196, 723195657, 705596637, 689397756, 674470515,
  660698360, 647978105, 636215260, 625329739, 615245253, 605893183, 597213853, 589152312,
  581659451, 574689210, 568200715, 562157957, 556525112, 551272601, 546372215, 541797344,
  537526081, 533535886, 529806060, 526317332, 523055090, 519999998, 517138757, 514461945,
  511954773, 509606158, 507406776, 505345730, 503413933, 501600257, 499899689, 498305576,
  496809065, 495405185, 494088095, 492851001, 491691419, 490603198, 489580720, 488619571,
  487715565, 486865578, 486067860, 485318726, 484614506, 483951778, 483329846, 482745147,
  482195281, 481679190, 481193981, 480737988, 480308480, 479903966, 479523267, 479165153,
  478828952, 478512422, 478215337, 477936514, 477674522, 477427090, 477195316, 476977000,
  476772683, 476579652, 476398008, 476227385, 476067496, 475916519, 475774969, 475642812,
  475518160, 475400520, 475289317, 475184791, 475086509, 474994211, 473516561, 421582209,
  400941708, 382455646, 365853092, 350904597, 337416608, 325217956, 314163997, 304122323,
  294986383, 286659330, 279056738, 272103354, 265736770, 259895948, 254532364, 249602873,
  245065975, 240885558, 237029614, 233471184, 230183826, 227142301, 224328975, 221722301,
  219306712, 217066425, 214986213, 213055503, 211262144, 209596322, 208046401, 206605247,
  205264019, 204014185, 202850622, 201765556, 200754235, 199811884, 198932620, 198112860,
  197348464, 196636167, 195970560, 195349471, 194768029, 194226041, 193719713, 193246296,
  192804256, 192391206, 192005676, 191645518, 191308921, 190993657, 190699626, 190424595,
  190167699, 189927804, 189702369, 189492535, 189295953, 189112108, 188940176, 188779588,
  188629890, 188489080, 188358025, 188234802, 188118864, 188011442, 187929926, 186410819
]

def phiStage1 : List (ℕ × ℕ) := [
  (165761172, 111012933), (165761172, 111012933), (165761172, 111012933), (165761172, 111012933),
  (165761172, 111012933), (165761172, 111012933), (165761172, 111012933), (165761172, 111012933),
  (165761172, 111012933), (165761172, 111007493), (165761172, 110999843), (165760564, 110989912),
  (165704591, 110976540), (165570514, 110960305), (165360284, 110942048), (165113884, 110919995),
  (164834559, 110898377), (164529484, 110869505), (164202085, 110837768), (163860339, 110807805),
  (163511993, 110779374), (163162889, 110744279), (162819719, 110708502), (162474278, 110672267),
  (162131619, 110637807), (161797013, 110605776), (161468977, 110574129), (161152549, 110542849),
  (160851054, 110509738), (160558661, 110474943), (160273945, 110442486), (160001613, 110410211),
  (159740831, 110377478), (159489424, 110346848), (159248600, 110317410), (159020220, 110288330),
  (158802967, 110259828), (158595470, 110233111), (158397349, 110208064), (158208699, 110184270),
  (158028062, 110160916), (157856105, 110139035), (157694437, 110118553), (157541472, 110099339),
  (157397143, 110081371), (157260554, 110063849), (157130842, 110047005), (157008233, 110030875),
  (156893089, 110015198), (156783239, 110000499), (156680448, 109986700), (156583009, 109973762),
  (156491077, 109960997), (156404145, 109948996), (156322441, 109937676), (156245140, 109926885),
  (156172640, 109916319), (156104273, 109906397), (156039846, 109897074), (155978830, 109888313),
  (155921301, 109880123), (155866991, 109872396), (155815639, 109865159), (155767306, 109858347),
  (155721774, 109851908), (155678827, 109845811), (155638664, 109839830), (155600683, 109834231),
  (155564924, 109828986), (155531019, 109824015), (155499233, 109819353), (155469296, 109814973),
  (155441083, 109810874), (155414332, 109806958), (155389300, 109803310), (155365686, 109799860),
  (155343450, 109796643), (155322590, 109793609), (155303000, 109790758), (155284522, 109788070),
  (155266925, 109785582), (155250518, 109783217), (155234881, 109780986), (155220226, 109778897),
  (155206569, 109776930), (155193543, 109775079), (155181384, 109773353), (155170042, 109771731),
  (155159389, 109770201), (155149346, 109768775), (155139892, 109767414), (155130858, 109766128),
  (155122327, 109764912), (155114290, 109763762), (154986677, 109745659), (149899508, 108960180),
  (147545219, 108564311), (145257232, 108138395), (143049782, 107708896), (140932503, 107280609),
  (138902340, 106844995), (136969630, 106419973), (135133214, 106001764), (133398168, 105592579),
  (131769832, 105188980), (130237656, 104796341), (128799765, 104415973), (127447132, 104048515),
  (126175678, 103691851), (124971342, 103352270), (123837246, 103031814), (122777637, 102722274),
  (121785245, 102427356), (120861594, 102141415), (119996505, 101869180), (119184677, 101609334),
  (118422074, 101369515), (117707274, 101147761), (117037946, 100938729), (116410323, 100736300),
  (115822286, 100543746), (115271682, 100362331), (114758360, 100189818), (114279515, 100025435),
  (113831630, 99872906), (113410988, 99730776), (113017556, 99596417), (112649802, 99471460),
  (112304445, 99353968), (111981109, 99243042), (111678087, 99137531), (111395817, 99037923),
  (111131057, 98944942), (110883181, 98856899), (110651558, 98774767), (110433951, 98698184),
  (110229517, 98626674), (110038582, 98560112), (109859254, 98497998), (109692049, 98440061),
  (109535600, 98385329), (109389420, 98333815), (109252573, 98285750), (109124055, 98240531),
  (109003901, 98197636), (108892359, 98157678), (108787578, 98120344), (108688992, 98085093),
  (108597308, 98051968), (108511248, 98020869), (108430825, 97991944), (108355732, 97964805),
  (108285420, 97939477), (108219751, 97915462), (108158046, 97892843), (108100422, 97871717),
  (108046422, 97852000), (107995745, 97833495), (107948105, 97816241), (107903977, 97800071),
  (107862519, 97785035), (107823679, 97770890), (107787615, 97757634), (107753882, 97745027),
  (107722060, 97733182), (107692434, 97722140), (107669825, 97713822), (107249096, 97558460)
]
def phiStage2 : List (ℕ × ℕ) := [
  (502606936, 421504293), (492976712, 418809892), (483870744, 416113763), (475211503, 413437070),
  (466985524, 410844463), (459277731, 408269804), (452025471, 405748926), (445164583, 403403763),
  (438701006, 401080963), (432665538, 398833649), (426977904, 396711651), (421636122, 394657627),
  (416603181, 392737692), (411902312, 390882158), (407478541, 389121380), (403341746, 387432745),
  (399465706, 385843046), (395831183, 384320052), (392418566, 382883332), (389219219, 381504714),
  (386220872, 380195073), (383413612, 378932643), (380759725, 377755309), (378268203, 376635045),
  (375923154, 375587201), (373722664, 374582756), (371660773, 373623850), (369728286, 372704126),
  (367901334, 371844265), (366186717, 371042686), (364573752, 370283261), (363055620, 369574269),
  (361621907, 368912268), (360277231, 368291178), (359015033, 367696815), (357831342, 367136045),
  (356723456, 366603403), (355683421, 366103562), (354704035, 365635512), (353782518, 365188500),
  (352919119, 364763687), (352109865, 364357990), (351352045, 363971685), (350642074, 363607234),
  (349976825, 363262930), (349350654, 362939849), (348759390, 362636659), (348203594, 362352471),
  (347682966, 362085991), (347191779, 361835748), (346729271, 361601229), (346293368, 361380902),
  (345882411, 361174244), (345497039, 360980401), (345134094, 360798451), (344791988, 360627397),
  (344469762, 360466533), (344166552, 360315339), (343880874, 360173331), (343610718, 360039901),
  (343357576, 359914705), (343118804, 359795027), (342894678, 359681024), (342684014, 359573384),
  (342486347, 359472241), (342300424, 359377277), (342125999, 359287957), (341961783, 359204024),
  (341807289, 359125050), (341661591, 359049815), (341524654, 358978389), (341395791, 358911241),
  (341274355, 358848108), (341159880, 358788602), (341051941, 358732665), (340950957, 358680219),
  (340856238, 358631033), (340766898, 358584609), (340683062, 358541058), (340604270, 358500016),
  (340530205, 358461629), (340460661, 358425422), (340394708, 358391267), (340332854, 358359290),
  (340274826, 358329218), (340220173, 358300849), (340169204, 358274337), (340121123, 358249496),
  (340076055, 358226096), (340033339, 358204056), (339993248, 358183207), (339955321, 358163576),
  (339919476, 358145081), (339885909, 358127588), (339350398, 357845747), (319766914, 347101516),
  (311545921, 342346313), (303917065, 337798865), (296858993, 333459794), (290335228, 329362052),
  (284322417, 325421434), (278752898, 321663061), (273588101, 318210896), (268798946, 314931986),
  (264386913, 311766726), (260285154, 308844253), (256474347, 306095151), (252949931, 303521042),
  (249688943, 301077593), (246659560, 298742123), (243840454, 296555876), (241205530, 294510928),
  (238759059, 292615439), (236485434, 290816151), (234360796, 289130775), (232374631, 287574183),
  (230522871, 286122684), (228802523, 284725903), (227197318, 283424824), (225696419, 282220621),
  (224296001, 281091052), (222992684, 280013403), (221777800, 278999098), (220643188, 278057875),
  (219587679, 277184178), (218606359, 276358333), (217694657, 275583230), (216843077, 274857479),
  (216044586, 274182747), (215300671, 273542887), (214606564, 272945203), (213959954, 272376805),
  (213353437, 271846600), (212788369, 271352749), (212258549, 270892368), (211763376, 270462943),
  (211298614, 270059253), (210865888, 269677665), (210461358, 269320157), (210085006, 268982652),
  (209730318, 268666670), (209398877, 268371854), (209089467, 268096723), (208798044, 267839211),
  (208525674, 267594796), (208272117, 267364187), (208035369, 267148909), (207813392, 266947456),
  (207606537, 266757324), (207412261, 266578066), (207231026, 266411151), (207060735, 266254845),
  (206901512, 266108798), (206753100, 265972528), (206613801, 265844688), (206483833, 265725392),
  (206362321, 265613793), (206248274, 265509314), (206141781, 265411699), (206042413, 265320463),
  (205949552, 265235410), (205862320, 265155243), (205781224, 265079436), (205705106, 265008198),
  (205633596, 264941282), (205567079, 264879092), (205516483, 264831889), (204576956, 263946533)
]
def phiStage3 : List (ℕ × ℕ) := [
  (910555720, 1021830013), (887157711, 1007388239), (865454254, 993679363), (845390659, 980498233),
  (826759521, 967809105), (809446588, 955989407), (793322933, 944786635), (778430410, 933910789),
  (764541497, 923810095), (751621168, 914296176), (739657444, 905250715), (728521464, 896570273),
  (718137944, 888358832), (708405455, 880703622), (699359001, 873452800), (690879458, 866623196),
  (682925729, 860291220), (675506400, 854229539), (668569768, 848524295), (662067949, 843204385),
  (656007330, 838085953), (650342890, 833301935), (645072928, 828818934), (640171075, 824570848),
  (635564420, 820578393), (631275761, 816781088), (627257761, 813212875), (623482944, 809875335),
  (619955192, 806687583), (616638932, 803689812), (613530681, 800830181), (610621057, 798105910),
  (607892668, 795559354), (605346163, 793138755), (602960676, 790832548), (600718918, 788670676),
  (598601825, 786649141), (596613426, 784757554), (594725663, 782986220), (592923139, 781328074),
  (591236177, 779757764), (589647581, 778276426), (588156810, 776889237), (586760573, 775561392),
  (585446649, 774310624), (584211437, 773136968), (583049338, 772035879), (581954202, 771003698),
  (580927294, 770021493), (579962599, 769099073), (579058948, 768234546), (578204863, 767422548),
  (577401517, 766660596), (576643820, 765946148), (575932958, 765275460), (575264296, 764644993),
  (574635461, 764052038), (574044720, 763487207), (573489526, 762952207), (572967604, 762449669),
  (572478403, 761978022), (572017226, 761533719), (571584017, 761116515), (571177220, 760724545),
  (570795248, 760356336), (570435982, 760010418), (570098600, 759685163), (569780976, 759379616),
  (569480160, 759091930), (569196912, 758821072), (568930511, 758566211), (568680148, 758326595),
  (568444711, 758101347), (568222121, 757889178), (568011504, 757689649), (567814149, 757502533),
  (567629299, 757327063), (567455023, 757161465), (567291221, 757006076), (567137187, 756859738),
  (566992780, 756722766), (566856952, 756593589), (566728343, 756471780), (566607856, 756357562),
  (566494679, 756250329), (566388029, 756149080), (566288418, 756054432), (566194811, 755965779),
  (566106973, 755882246), (566024122, 755803541), (565946026, 755729259), (565872018, 755659124),
  (565802472, 755593222), (565737200, 755531294), (564695031, 754527079), (526754590, 715974983),
  (510812317, 699257457), (496164389, 683771947), (482839682, 669081708), (470575752, 655466120),
  (459377111, 642386351), (448898115, 629662040), (438817027, 618077815), (429209994, 607120869),
  (420233550, 596738188), (411721774, 586840038), (403903818, 577563769), (396653825, 568696909),
  (389657383, 560440857), (383107161, 552875206), (377060994, 545627371), (371506528, 538556558),
  (366357544, 531812066), (361608452, 525491712), (357230423, 519453830), (353170327, 513686208),
  (349333746, 508361875), (345623715, 503439681), (342149013, 498887785), (338923500, 494673489),
  (335934973, 490697175), (333164343, 486917408), (330593077, 483293911), (328180797, 479931390),
  (325922112, 476810060), (323818895, 473855645), (321864768, 471063365), (320046885, 468466198),
  (318348093, 466051851), (316756787, 463802889), (315273062, 461707241), (313892688, 459756212),
  (312604535, 457936432), (311404461, 456241218), (310283454, 454660995), (309228479, 453187066),
  (308243590, 451812035), (307312452, 450531392), (306410518, 449334760), (305570943, 448220023),
  (304784875, 447176294), (304045862, 446202544), (303353814, 445293649), (302705534, 444443051),
  (302099983, 443648496), (301535825, 442907458), (301009131, 442205046), (300515768, 441544596),
  (300055727, 440928351), (299624058, 440350522), (299222150, 439812333), (298845925, 439308512),
  (298494289, 438837733), (298166371, 438391820), (297858746, 437964027), (297571635, 437564879),
  (297303038, 437191369), (297051348, 436841747), (296816192, 436515102), (296596658, 436209916),
  (296391724, 435925268), (296199103, 435657659), (296020042, 435408681), (295851946, 435174729),
  (295693953, 434954926), (295547088, 434750788), (295435434, 434595739), (293340059, 431711887)
]
def phiStage4 : List (ℕ × ℕ) := [
  (1565492980, 2200776957), (1518421255, 2146288388), (1474487781, 2092663456), (1431689267, 2043685011),
  (1391370350, 1996349542), (1352805418, 1951184241), (1317349447, 1908442573), (1283571029, 1867595260),
  (1251579365, 1830058399), (1222293112, 1792837926), (1195283180, 1756977084), (1170549430, 1722330425),
  (1147198131, 1689640421), (1124579933, 1659631226), (1103643341, 1631630360), (1084316604, 1604487685),
  (1066213223, 1579021619), (1049438601, 1554862626), (1033786470, 1532542361), (1019270289, 1511899618),
  (1005333032, 1492791345), (991990942, 1475069403), (979590510, 1458176077), (968035678, 1442031197),
  (957217573, 1426880360), (947162270, 1412588709), (937770764, 1399291493), (928940867, 1386911964),
  (920633035, 1375380402), (912886914, 1364630117), (905664241, 1354487205), (898924153, 1344888915),
  (892629226, 1335784122), (886753436, 1327219906), (881261642, 1318956515), (876117315, 1311231703),
  (871255191, 1304008034), (866706720, 1297248859), (862398904, 1290919352), (858358884, 1284994392),
  (854577499, 1279448418), (851035590, 1274253658), (847718069, 1269388748), (844611026, 1264831925),
  (841700900, 1260481589), (838970091, 1256391754), (836407963, 1252555217), (834005571, 1248958574),
  (831730238, 1245584635), (829585991, 1242417136), (827576887, 1239448414), (825689851, 1236660080),
  (823918024, 1234043461), (822257490, 1231585219), (820699233, 1229190645), (819234042, 1226939700),
  (817856086, 1224822591), (816561190, 1222832934), (815344414, 1220963842), (814201149, 1219208289),
  (813128972, 1217560571), (812118342, 1216008323), (811167964, 1214550804), (810264320, 1213181417),
  (809415734, 1211895084), (808618038, 1210686518), (807868420, 1209550229), (807164028, 1208482819),
  (806500639, 1207477637), (805876271, 1206531462), (805288653, 1205641085), (804736372, 1204803875),
  (804217215, 1204017004), (803728088, 1203275939), (803267557, 1202578838), (802836017, 1201925120),
  (802431372, 1201312133), (802049770, 1200733651), (801691298, 1200190729), (801354120, 1199679621),
  (801038038, 1199201032), (800740456, 1198749754), (800459390, 1198324230), (800195930, 1197925083),
  (799948518, 1197550470), (799714890, 1197196765), (799496727, 1196866021), (799292156, 1196556292),
  (799099725, 1196264463), (798918257, 1195989414), (798747224, 1195729967), (798585333, 1195484904),
  (798433354, 1195254709), (798290596, 1195038440), (796009108, 1191581241), (715749202, 1062722172),
  (682675890, 1008255771), (650461980, 959584115), (621163199, 915969146), (594825854, 876772987),
  (571097292, 841468834), (549670261, 809595380), (530280016, 780759582), (512695440, 754611854),
  (496713032, 730852767), (482163096, 709228092), (468894168, 689510671), (456771573, 671499787),
  (445679803, 655024045), (435519620, 639932331), (426194225, 626084165), (417627630, 613365531),
  (409750978, 601672184), (402498688, 590907341), (395813390, 580984940), (389646857, 571833965),
  (383954132, 563386323), (378690893, 555576732), (373822610, 548354631), (369317154, 541670401),
  (365142985, 535478934), (361273066, 529738998), (357681783, 524412491), (354348149, 519469594),
  (351253830, 514881242), (348378106, 510618024), (345706187, 506656271), (343220654, 502971323),
  (340910396, 499545799), (338758314, 496354939), (336751962, 493381594), (334884997, 490613418),
  (333143027, 488031494), (331520121, 485626266), (330007780, 483384212), (328596945, 481292973),
  (327280187, 479342079), (326053957, 477525085), (324907954, 475827243), (323840893, 474245640),
  (322841844, 472764776), (321909317, 471383204), (321039206, 470093625), (320224530, 468886774),
  (319463309, 467759453), (318754065, 466708042), (318091948, 465726676), (317471823, 464808375),
  (316893609, 463951502), (316351038, 463148069), (315845886, 462399732), (315372986, 461699202),
  (314931001, 461044621), (314518800, 460433876), (314132116, 459860812), (313771257, 459326133),
  (313433586, 458825777), (313117234, 458357430), (312821745, 457919866), (312545829, 457511064),
  (312288257, 457129750), (312046182, 456771273), (311821122, 456437752), (311609773, 456124358),
  (311411117, 455829914), (311226526, 455556474), (311086231, 455348775), (308478355, 451485674)
]
def phiStage5 : List (ℕ × ℕ) := [
  (1995779859, 2967941732), (1895411106, 2817911258), (1805295250, 2683219527), (1724166640, 2561973964),
  (1650949540, 2452563236), (1584711977, 2353593612), (1524653028, 2263865971), (1470086440, 2182351636),
  (1420405190, 2108143411), (1375091914, 2040467128), (1333693077, 1978640526), (1295801306, 1922057890),
  (1261064885, 1870191467), (1229174411, 1822578485), (1199854074, 1778805323), (1172857669, 1738506344),
  (1147972219, 1701361678), (1125006083, 1667084307), (1103786545, 1635415808), (1084159209, 1606127382),
  (1065990397, 1579016109), (1049152621, 1553892202), (1033536242, 1530592294), (1019040636, 1508965162),
  (1005571087, 1488871652), (993051419, 1470194374), (981401806, 1452816670), (970555497, 1436638292),
  (960452713, 1421568107), (951033333, 1407518925), (942250440, 1394418778), (934054409, 1382194105),
  (926399964, 1370779637), (919255074, 1360123762), (912577269, 1350165976), (906335271, 1340857217),
  (900497360, 1332152333), (895035836, 1324007200), (889921247, 1316379837), (885132017, 1309239977),
  (880649350, 1302556826), (876450512, 1296296890), (872517890, 1290434413), (868834579, 1284943231),
  (865384674, 1279799040), (862147303, 1274971886), (859110044, 1270443728), (856262143, 1266198692),
  (853591174, 1262216490), (851082881, 1258477959), (848732641, 1254974039), (846525020, 1251683029),
  (844452390, 1248594682), (842509857, 1245699127), (840686834, 1242980878), (838972903, 1240425673),
  (837360852, 1238022388), (835845998, 1235763789), (834422637, 1233642050), (833085274, 1231649200),
  (831830927, 1229778756), (830648637, 1228016687), (829538562, 1226362154), (828495700, 1224807663),
  (827516371, 1223347457), (826595825, 1221975522), (825730732, 1220685640), (824917819, 1219473951),
  (824152253, 1218332889), (823431776, 1217258822), (822753633, 1216248090), (822116213, 1215297709),
  (821517087, 1214404478), (820952629, 1213563251), (820421226, 1212771920), (819923224, 1212029838),
  (819456311, 1211333994), (819015972, 1210677318), (818602301, 1210061005), (818213148, 1209480818),
  (817848426, 1208937535), (817504951, 1208425257), (817180676, 1207942215), (816876609, 1207489109),
  (816591112, 1207063858), (816321554, 1206662343), (816069786, 1206286888), (815833743, 1205935291),
  (815611608, 1205604016), (815402213, 1205291784), (815204813, 1204997270), (815017982, 1204719080),
  (814842623, 1204457771), (814677859, 1204212271), (812045004, 1200287756), (719722149, 1062722172),
  (683151183, 1008255771), (650461980, 959584115), (621163199, 915969146), (594825854, 876772987),
  (571097292, 841468834), (549670261, 809595380), (530280016, 780759582), (512695440, 754611854),
  (496713032, 730852767), (482163096, 709228092), (468894168, 689510671), (456771573, 671499787),
  (445679803, 655024045), (435519620, 639932331), (426194225, 626084165), (417627630, 613365531),
  (409750978, 601672184), (402498688, 590907341), (395813390, 580984940), (389646857, 571833965),
  (383954132, 563386323), (378690893, 555576732), (373822610, 548354631), (369317154, 541670401),
  (365142985, 535478934), (361273066, 529738998), (357681783, 524412491), (354348149, 519469594),
  (351253830, 514881242), (348378106, 510618024), (345706187, 506656271), (343220654, 502971323),
  (340910396, 499545799), (338758314, 496354939), (336751962, 493381594), (334884997, 490613418),
  (333143027, 488031494), (331520121, 485626266), (330007780, 483384212), (328596945, 481292973),
  (327280187, 479342079), (326053957, 477525085), (324907954, 475827243), (323840893, 474245640),
  (322841844, 472764776), (321909317, 471383204), (321039206, 470093625), (320224530, 468886774),
  (319463309, 467759453), (318754065, 466708042), (318091948, 465726676), (317471823, 464808375),
  (316893609, 463951502), (316351038, 463148069), (315845886, 462399732), (315372986, 461699202),
  (314931001, 461044621), (314518800, 460433876), (314132116, 459860812), (313771257, 459326133),
  (313433586, 458825777), (313117234, 458357430), (312821745, 457919866), (312545829, 457511064),
  (312288257, 457129750), (312046182, 456771273), (311821122, 456437752), (311609773, 456124358),
  (311411117, 455829914), (311226526, 455556474), (311086231, 455348775), (308478355, 451485674)
]

def p2Chain21 : List (ℕ × ℕ × List ℕ) := [
  (9230694610, 421582209, [443608449, 439225089, 421582209]),
  (8757600961, 400941708, [420606348, 416678028, 400941708]),
  (8334841120, 382455646, [400069726, 396561886, 382455646]),
  (7956003178, 365853092, [381670052, 378507812, 365853092]),
  (7615547734, 350904597, [365149077, 362315157, 350904597]),
  (7308896599, 337416608, [350267168, 347703968, 337416608]),
  (7032045220, 325217956, [336841636, 334526116, 325217956]),
  (6781579228, 314163997, [324693277, 322585117, 314163997]),
  (6554461099, 304122323, [313689683, 311783123, 304122323]),
  (6348090445, 294986383, [303689743, 301950223, 294986383]),
  (6160259725, 286659330, [294590850, 293001090, 286659330]),
  (5988995212, 279056738, [286297058, 284839778, 279056738]),
  (5832553990, 272103354, [278727354, 277402554, 272103354]),
  (5689445836, 265736770, [271802050, 270592450, 265736770]),
  (5558360182, 259895948, [265460108, 264348428, 259895948]),
  (5438075290, 254532364, [259641484, 258621964, 254532364]),
  (5327602186, 249602873, [254297273, 253352633, 249602873]),
  (5226034825, 245065975, [249385975, 248516215, 245065975]),
  (5132531737, 240885558, [244865718, 244059318, 240885558]),
  (5046346036, 237029614, [240704494, 239972974, 237029614]),
  (4966861246, 233471184, [236858064, 236172624, 233471184]),
  (4893485566, 230183826, [233311506, 232672146, 230183826]),
  (4825652248, 227142301, [230039581, 229463581, 227142301]),
  (4762921363, 224328975, [227007375, 226465935, 224328975]),
  (4704862537, 221722301, [224204861, 223709501, 221722301]),
  (4651083343, 219306712, [221604952, 221132632, 219306712]),
  (4601226844, 217066425, [219197625, 218759865, 217066425]),
  (4554961597, 214986213, [216967653, 216570213, 214986213]),
  (4512027895, 213055503, [214892943, 214518543, 213055503]),
  (4472173675, 211262144, [212967104, 212615744, 211262144]),
  (4435143766, 209596322, [211180322, 210852002, 209596322]),
  (4400732074, 208046401, [209520961, 209221441, 208046401]),
  (4368724273, 206605247, [207976127, 207693887, 206605247]),
  (4338970549, 205264019, [206536979, 206266259, 205264019]),
  (4311255211, 204014185, [205200745, 204947305, 204014185]),
  (4285429117, 202850622, [203956542, 203726142, 202850622]),
  (4261384684, 201765556, [202796596, 202583476, 201765556]),
  (4238958658, 200754235, [201716155, 201520315, 200754235]),
  (4218066535, 199811884, [200710444, 200531884, 199811884]),
  (4198592206, 198932620, [199767820, 199595020, 198932620]),
  (4180427962, 198112860, [198890460, 198723420, 198112860]),
  (4163483272, 197348464, [198074224, 197918704, 197348464]),
  (4147701226, 196636167, [197310087, 197160327, 196636167]),
  (4132953199, 195970560, [196604160, 196477440, 195970560]),
  (4119215692, 195349471, [195936991, 195804511, 195349471]),
  (4106353003, 194768029, [195320989, 195211549, 194768029]),
  (4094352931, 194226041, [194738681, 194623481, 194226041]),
  (4083151363, 193719713, [194197793, 194088353, 193719713]),
  (4072668625, 193246296, [193695576, 193603416, 193246296]),
  (4062877018, 192804256, [193224736, 193138336, 192804256]),
  (4053744328, 192391206, [192782886, 192702246, 192391206]),
  (4045220428, 192005676, [192368556, 192282156, 192005676]),
  (4037244418, 191645518, [191985358, 191904718, 191645518]),
  (4029801220, 191308921, [191625721, 191550841, 191308921]),
  (4022822773, 190993657, [191293177, 191229817, 190993657]),
  (4016322349, 190699626, [190976106, 190906986, 190699626]),
  (4010237788, 190424595, [190683795, 190620435, 190424595]),
  (4004552227, 190167699, [190409619, 190352019, 190167699]),
  (3999247501, 189927804, [190152444, 190094844, 189927804]),
  (3994269766, 189702369, [189915489, 189869409, 189702369]),
  (3989625721, 189492535, [189688375, 189636535, 189492535]),
  (3985279267, 189295953, [189480273, 189434193, 189295953]),
  (3981211105, 189112108, [189284908, 189244588, 189112108]),
  (3977410420, 188940176, [189101456, 189061136, 188940176]),
  (3973859908, 188779588, [188929348, 188889028, 188779588]),
  (3970547620, 188629890, [188768130, 188722050, 188629890]),
  (3967433992, 188489080, [188621560, 188592760, 188489080]),
  (3964537042, 188358025, [188478985, 188438665, 188358025]),
  (3961814917, 188234802, [188350002, 188321202, 188234802]),
  (3959257264, 188118864, [188228304, 188205264, 188118864]),
  (3956882626, 188011442, [188109362, 188074802, 188011442]),
  (3955078600, 187929926, [187941446, 187929926])
]

def p2Chain22 : List (ℕ × ℕ × List ℕ) := [
  (25779348277, 1124514677, [1182523637, 1171395317, 1124514677]),
  (24476190971, 1070099548, [1122146908, 1112159068, 1070099548]),
  (23306265313, 1021141956, [1067970756, 1058990916, 1021141956]),
  (22253132199, 976985238, [1019223318, 1011130518, 976985238]),
  (21302795493, 937061415, [975250215, 967929255, 937061415]),
  (20443150047, 900881991, [935488071, 928852551, 900881991]),
  (19663779279, 868027259, [899453819, 893428859, 868027259]),
  (18955749935, 838130764, [866723404, 861222604, 838130764]),
  (18311180185, 810874666, [836944426, 831938986, 810874666]),
  (17723347819, 785984041, [809790121, 805216681, 785984041]),
  (17186324629, 763212940, [784991500, 780803980, 763212940]),
  (16694849887, 742346196, [762304596, 758474196, 742346196]),
  (16244340069, 723195657, [741512457, 737998857, 723195657]),
  (15830775951, 705596637, [722427357, 719190237, 705596637]),
  (15450564471, 689397756, [704892156, 701919996, 689397756]),
  (15100529247, 674470515, [688749555, 686013555, 674470515]),
  (14777891877, 660698360, [673871480, 671348600, 660698360]),
  (14480159717, 647978105, [660143225, 657804665, 647978105]),
  (14205088877, 636215260, [647464540, 645298780, 636215260]),
  (13950690667, 625329739, [635738059, 633727819, 625329739]),
  (13715203195, 615245253, [624887493, 623027013, 615245253]),
  (13496978133, 605893183, [614838463, 613121983, 605893183]),
  (13294595953, 597213853, [605514013, 603918493, 597213853]),
  (13106743783, 589152312, [596859192, 595367352, 589152312]),
  (12932212701, 581659451, [588824891, 587448251, 581659451]),
  (12769982369, 574689210, [581353530, 580063290, 574689210]),
  (12619039467, 568200715, [574404235, 573206155, 568200715]),
  (12478514797, 562157957, [567935237, 566817797, 562157957]),
  (12347616161, 556525112, [561910712, 560868152, 556525112]),
  (12225585461, 551272601, [556295321, 555327641, 551272601]),
  (12111798227, 546372215, [551060855, 550162295, 546372215]),
  (12005615117, 541797344, [546169184, 545316704, 541797344]),
  (11906469455, 537526081, [541609921, 540820801, 537526081]),
  (11813913079, 533535886, [537349006, 536605966, 533535886]),
  (11727420079, 529806060, [533371500, 532680300, 529806060]),
  (11646565107, 526317332, [529652372, 529007252, 526317332]),
  (11570954231, 523055090, [526171250, 525554930, 523055090]),
  (11500205927, 519999998, [522920318, 522355838, 519999998]),
  (11433954863, 517138757, [519874757, 519350597, 517138757]),
  (11371938491, 514461945, [517019385, 516518265, 514461945]),
  (11313889467, 511954773, [514350933, 513884373, 511954773]),
  (11259515983, 509606158, [511852558, 511420558, 509606158]),
  (11208593683, 507406776, [509509176, 509100216, 507406776]),
  (11160897969, 505345730, [507315650, 506935490, 505345730]),
  (11116215617, 503413933, [505257133, 504888493, 503413933]),
  (11074286653, 501600257, [503334017, 502999937, 501600257]),
  (11034956351, 499899689, [501524009, 501207209, 499899689]),
  (10998084395, 498305576, [499826216, 499520936, 498305576]),
  (10963494389, 496809065, [498237545, 497955305, 496809065]),
  (10931021597, 495405185, [496747265, 496488065, 495405185]),
  (10900586687, 494088095, [495343775, 495090335, 494088095]),
  (10872001097, 492851001, [494031801, 493795641, 492851001]),
  (10845175419, 491691419, [492797339, 492572699, 491691419]),
  (10820024975, 490603198, [491639998, 491426878, 490603198]),
  (10796414443, 489580720, [490554160, 490352560, 489580720]),
  (10774220227, 488619571, [489535411, 489345331, 488619571]),
  (10753345219, 487715565, [488579565, 488412525, 487715565]),
  (10733727357, 486865578, [487677738, 487522218, 486865578]),
  (10715297913, 486067860, [486828180, 486672660, 486067860]),
  (10697988357, 485318726, [486032966, 485888966, 485318726]),
  (10681741709, 484614506, [485288426, 485155946, 484614506]),
  (10666436331, 483951778, [484585378, 484464418, 483951778]),
  (10652065183, 483329846, [483923126, 483807926, 483329846]),
  (10638562859, 482745147, [483303867, 483194427, 482745147]),
  (10625879661, 482195281, [482719441, 482615761, 482195281]),
  (10613962789, 481679190, [482168790, 482059350, 481679190]),
  (10602758937, 481193981, [481654781, 481556861, 481193981]),
  (10592234489, 480737988, [481169988, 481072068, 480737988]),
  (10582322763, 480308480, [480717440, 480631040, 480308480]),
  (10572993707, 479903966, [480289886, 480215006, 479903966]),
  (10564214519, 479523267, [479886147, 479811267, 479523267]),
  (10555959261, 479165153, [479504993, 479430113, 479165153]),
  (10548200873, 478828952, [479145752, 479065112, 478828952]),
  (10540894541, 478512422, [478811942, 478742822, 478512422]),
  (10534020971, 478215337, [478497577, 478439977, 478215337]),
  (10527575191, 477936514, [478201474, 478143874, 477936514]),
  (10521531175, 477674522, [477922202, 477864602, 477674522]),
  (10515827411, 477427090, [477663250, 477617170, 477427090]),
  (10510473997, 477195316, [477414196, 477362356, 477195316]),
  (10505435029, 476977000, [477184360, 477138280, 476977000]),
  (10500715853, 476772683, [476968523, 476928203, 476772683]),
  (10496266199, 476579652, [476763972, 476729412, 476579652]),
  (10492070601, 476398008, [476570808, 476536248, 476398008]),
  (10488134493, 476227385, [476388665, 476354105, 476227385]),
  (10484440847, 476067496, [476217256, 476176936, 476067496]),
  (10480953319, 475916519, [476060519, 476031719, 475916519]),
  (10477691885, 475774969, [475907449, 475872889, 475774969]),
  (10474637845, 475642812, [475763772, 475717692, 475642812]),
  (10471760421, 475518160, [475633360, 475598800, 475518160]),
  (10469048107, 475400520, [475509960, 475475400, 475400520]),
  (10466490057, 475289317, [475392997, 475364197, 475289317]),
  (10464073621, 475184791, [475282711, 475259671, 475184791]),
  (10461804079, 475086509, [475178669, 475155629, 475086509]),
  (10459671905, 474994211, [475080611, 475057571, 474994211])
]

def tail21 : List (ℕ × ℕ) := [
  (3953425417, 187855095), (3951853966, 187783743), (3950355574, 187716051), (3948934042, 187651516),
  (3947578807, 187590109), (3946289260, 187531620), (3945060991, 187476019), (3943893370, 187423245),
  (3942785116, 187373229), (3941734780, 187325681), (3940736272, 187280461), (3939786652, 187237543),
  (3938885374, 187196672), (3938027083, 187157732), (3937209343, 187120575), (3936429046, 187085157),
  (3935685268, 187051628), (3934981159, 187019749), (3934311700, 186989568), (3933677899, 186960868),
  (3933075199, 186933564), (3932501815, 186907597), (3931956508, 186882871), (3931437262, 186859502),
  (3930946513, 186837318), (3930480649, 186816095), (3930034966, 186795909), (3929611060, 186776703),
  (3929207734, 186758394), (3928823245, 186741031), (3928458622, 186724547), (3928112458, 186708801),
  (3927781792, 186693922), (3927469333, 186679762), (3927171973, 186666432), (3926892043, 186653732),
  (3926625343, 186641649), (3926371600, 186630228), (3926131759, 186619378), (3925903909, 186608997),
  (3925685908, 186599172), (3925479583, 186589831), (3925283422, 186580872), (3925095283, 186572238),
  (3924913969, 186564036), (3924741727, 186556218), (3924577549, 186548766), (3924421057, 186541773),
  (3924274204, 186535045), (3924132916, 186528662), (3923998873, 186522624), (3923872075, 186516951),
  (3923752942, 186511593), (3923640424, 186506491), (3923533282, 186501624), (3923431075, 186496986),
  (3923333677, 186492624), (3923242075, 186488503), (3923155534, 186484605), (3923073676, 186480892),
  (3922995703, 186477340), (3922921111, 186473981), (3922850572, 186470792), (3922783603, 186467800),
  (3922720771, 186465006), (3922662097, 186462304), (3922605355, 186459697), (3922550608, 186457245),
  (3922499116, 186454890), (3922449661, 186452615), (3922401886, 186450470), (3922356841, 186448478),
  (3922315009, 186446589), (3922275340, 186444819), (3922238170, 186443126), (3922202617, 186441513),
  (3922168744, 186439949), (3922135900, 186438444), (3922104295, 186437002), (3922074013, 186435611),
  (3922044802, 186434300), (3922017271, 186433065), (3921991336, 186431881), (3921966472, 186430741),
  (3921942532, 186429668), (3921919999, 186428636), (3921898327, 186427639), (3921877390, 186426696),
  (3921857587, 186425814), (3921839065, 186424963), (3921821194, 186424184), (3921804835, 186423454),
  (3921789505, 186422758), (3921774889, 186422125), (3921761596, 186421539), (3921749290, 186421009),
  (3921738160, 186420508), (3921727639, 186420032), (3921717643, 186419570), (3921707941, 186419150),
  (3921699121, 186418761), (3921690952, 186418398), (3921683329, 186418057), (3921676168, 186417738),
  (3921669469, 186417425), (3921662896, 186417143), (3921656974, 186416881), (3921651472, 186416646),
  (3921646537, 186416407), (3921641518, 186416162), (3921636373, 186415916), (3921631207, 186415696),
  (3921626587, 186415509), (3921622660, 186415322), (3921618733, 186415139), (3921614890, 186414965),
  (3921611236, 186414786), (3921607477, 186414622), (3921604033, 186414470), (3921600841, 186414319),
  (3921597670, 186414170), (3921594541, 186414036), (3921591727, 186413901), (3921588892, 186413762),
  (3921585973, 186413626), (3921583117, 186413499), (3921580450, 186413386), (3921578077, 186413277),
  (3921575788, 186413168), (3921573499, 186413064), (3921571315, 186412975), (3921569446, 186412876),
  (3921567367, 186412779), (3921565330, 186412681), (3921563272, 186412598), (3921561529, 186412502),
  (3921559513, 186412412), (3921557623, 186412320), (3921555691, 186412247), (3921554158, 186412183),
  (3921552814, 186412128), (3921551659, 186412080), (3921550651, 186412028), (3921549559, 186411968),
  (3921548299, 186411919), (3921547270, 186411870), (3921546241, 186411830), (3921545401, 186411793),
  (3921544624, 186411755), (3921543826, 186411720), (3921543091, 186411683), (3921542314, 186411647),
  (3921541558, 186411612), (3921540823, 186411581), (3921540172, 186411548), (3921539479, 186411512),
  (3921538723, 186411479), (3921538030, 186411446), (3921537337, 186411409), (3921536560, 186411375),
  (3921535846, 186411341), (3921535132, 186411318), (3921534649, 186411297), (3921534208, 186411276),
  (3921533767, 186411257), (3921533368, 186411240), (3921533011, 186411226), (3921532717, 186411212),
  (3921532423, 186411197), (3921532108, 186411176), (3921531667, 186411165), (3921531436, 186411150),
  (3921531121, 186411135), (3921530806, 186411118), (3921530449, 186411105), (3921530176, 186411087),
  (3921529798, 186411070), (3921529441, 186411057), (3921529168, 186411047), (3921528958, 186411038),
  (3921528769, 186411029), (3921528580, 186411021), (3921528412, 186411009), (3921528160, 186410993),
  (3921527824, 186410978), (3921527509, 186410961), (3921527152, 186410944), (3921526795, 186410932),
  (3921526543, 186410920), (3921526291, 186410906), (3921525997, 186410895), (3921525766, 186410883),
  (3921525514, 186410873), (3921525304, 186410860), (3921525031, 186410847), (3921524758, 186410839),
  (3921524590, 186410833), (3921524464, 186410827), (3921524338, 186410823), (3921524254, 186410821),
  (3921524212, 186410819)
]

def tail22 : List (ℕ × ℕ) := [
  (10458091777, 474925763), (10456585921, 474860538), (10455150971, 474798406), (10453784067, 474739337),
  (10452484549, 474683118), (10451247731, 474629651), (10450071457, 474578577), (10448947829, 474529793),
  (10447874581, 474483241), (10446850437, 474438700), (10445870535, 474396100), (10444933335, 474355646),
  (10444043347, 474317075), (10443194785, 474280153), (10442382501, 474244769), (10441604053, 474211130),
  (10440863995, 474179177), (10440161029, 474148700), (10439490535, 474119747), (10438853569, 474092133),
  (10438246061, 474065828), (10437667351, 474040593), (10437112181, 474016552), (10436583279, 473993674),
  (10436079963, 473971862), (10435600099, 473951109), (10435143533, 473931293), (10434707581, 473912391),
  (10434291737, 473894307), (10433893889, 473877020), (10433513575, 473860445), (10433148925, 473844661),
  (10432801677, 473829435), (10432466705, 473814963), (10432148321, 473801035), (10431841905, 473787755),
  (10431549745, 473774996), (10431269047, 473762874), (10431002363, 473751237), (10430746349, 473740220),
  (10430503975, 473729662), (10430271699, 473719736), (10430053327, 473710288), (10429845471, 473701260),
  (10429646855, 473692587), (10429456049, 473684367), (10429275209, 473676525), (10429102685, 473668987),
  (10428936849, 473661857), (10428779989, 473655117), (10428631709, 473648738), (10428491371, 473642617),
  (10428356709, 473636775), (10428228185, 473631270), (10428107075, 473626083), (10427992961, 473621144),
  (10427884303, 473616429), (10427780573, 473611939), (10427681793, 473607691), (10427588337, 473603658),
  (10427499611, 473599807), (10427414889, 473596077), (10427332829, 473592537), (10427254949, 473589124),
  (10427179863, 473585860), (10427108055, 473582699), (10427038513, 473579664), (10426971743, 473576782),
  (10426908339, 473574052), (10426848279, 473571506), (10426792267, 473569058), (10426738411, 473566712),
  (10426686799, 473564483), (10426637761, 473562340), (10426590615, 473560309), (10426545933, 473558382),
  (10426503539, 473556440), (10426460815, 473554598), (10426420291, 473552855), (10426381945, 473551243),
  (10426346481, 473549655), (10426311545, 473548096), (10426277247, 473546618), (10426244731, 473545218),
  (10426213931, 473543898), (10426184891, 473542628), (10426156951, 473541427), (10426130529, 473540266),
  (10426104987, 473539153), (10426080501, 473538075), (10426056785, 473537067), (10426034609, 473536113),
  (10426013621, 473535229), (10425994173, 473534372), (10425975319, 473533577), (10425957829, 473532810),
  (10425940955, 473532096), (10425925247, 473531413), (10425910221, 473530764), (10425895943, 473530130),
  (10425881995, 473529542), (10425869059, 473528956), (10425856167, 473528391), (10425843737, 473527827),
  (10425831329, 473527292), (10425819559, 473526771), (10425808097, 473526277), (10425797229, 473525819),
  (10425787153, 473525386), (10425777627, 473524964), (10425768343, 473524567), (10425759609, 473524191),
  (10425751337, 473523843), (10425743681, 473523512), (10425736399, 473523191), (10425729337, 473522901),
  (10425722957, 473522621), (10425716797, 473522370), (10425711275, 473522124), (10425705863, 473521877),
  (10425700429, 473521642), (10425695259, 473521422), (10425690419, 473521227), (10425686129, 473521030),
  (10425681795, 473520824), (10425677263, 473520639), (10425673193, 473520461), (10425669277, 473520270),
  (10425665075, 473520095), (10425661225, 473519933), (10425657661, 473519770), (10425654075, 473519620),
  (10425650775, 473519486), (10425647827, 473519372), (10425645319, 473519266), (10425642987, 473519157),
  (10425640589, 473519052), (10425638279, 473518954), (10425636123, 473518867), (10425634209, 473518777),
  (10425632229, 473518685), (10425630205, 473518591), (10425628137, 473518506), (10425626267, 473518413),
  (10425624221, 473518325), (10425622285, 473518242), (10425620459, 473518151), (10425618457, 473518069),
  (10425616653, 473517979), (10425614673, 473517894), (10425612803, 473517806), (10425610867, 473517719),
  (10425608953, 473517629), (10425606973, 473517544), (10425605103, 473517476), (10425603607, 473517419),
  (10425602353, 473517378), (10425601451, 473517340), (10425600615, 473517308), (10425599911, 473517273),
  (10425599141, 473517233), (10425598261, 473517198), (10425597491, 473517157), (10425596589, 473517119),
  (10425595753, 473517080), (10425594895, 473517042), (10425594059, 473517012), (10425593399, 473516982),
  (10425592739, 473516953), (10425592101, 473516930), (10425591595, 473516906), (10425591067, 473516881),
  (10425590517, 473516861), (10425590077, 473516844), (10425589703, 473516827), (10425589329, 473516814),
  (10425589043, 473516799), (10425588713, 473516781), (10425588317, 473516759), (10425587833, 473516736),
  (10425587327, 473516716), (10425586887, 473516698), (10425586491, 473516677), (10425586029, 473516653),
  (10425585501, 473516636), (10425585127, 473516617), (10425584709, 473516604), (10425584423, 473516592),
  (10425584159, 473516586), (10425584027, 473516582), (10425583939, 473516577), (10425583829, 473516574),
  (10425583763, 473516571), (10425583697, 473516566), (10425583587, 473516563), (10425583521, 473516561)
]

theorem xs168_max : ∀ x ∈ xs168, x ≤ 25779348277 := by decide +kernel
theorem xs168_desc : xs168.Pairwise (· ≥ ·) := by decide +kernel

-- Kernel-verified computational certificates
theorem z1_21_ok : checkAnalyticChain 21 1748116320731 z1Chain21 444696778 = true := by decide +kernel
theorem z1_22_ok : checkAnalyticChain 22 1748116320731 z1Chain22 1185161875 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem p2_s1_ok : p2Run16 12 32 0 Q168 (List.replicate Q168.length 0) = p2Mid168 := by decide +kernel
set_option maxRecDepth 200000 in
theorem p2_s2_ok : p2Run16 12 368 131072 Q168 p2Mid168 = p2Vals168 := by decide +kernel

theorem p2Vals168_eq : p2Vals168 = p2State Q168 1638400 := by
  have hQ : ∀ e ∈ Q168, 4000 ≤ e.2 ∧ e.2 ≤ 81000 := by decide +kernel
  have h1 : p2Mid168 = p2State Q168 131072 :=
    p2_s1_ok.symm.trans (p2Run16_sound (by decide) hQ (p2State_zero Q168).symm)
  exact p2_s2_ok.symm.trans (p2Run16_sound (by decide) hQ h1)

set_option maxRecDepth 200000 in
theorem phi_s1_ok : phiRunF 14 1 0 25779348277 xs168 (List.replicate xs168.length (0, 0)) = phiStage1 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s2_ok : phiRunF 14 3 1048576 25779348277 xs168 phiStage1 = phiStage2 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s3_ok : phiRunF 15 4 4194304 25779348277 xs168 phiStage2 = phiStage3 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s4_ok : phiRunF 16 7 12582912 25779348277 xs168 phiStage3 = phiStage4 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s5_ok : phiRunF 17 11 41943040 25779348277 xs168 phiStage4 = phiStage5 := by decide +kernel

theorem phiStage5_eq : phiStage5 = phiPNState xs168 134217728 := by
  have h1 : phiStage1 = phiPNState xs168 1048576 :=
    phi_s1_ok.symm.trans (phiRunF_sound (by decide) xs168_max xs168_desc (phiPNState_zero xs168).symm)
  have h2 : phiStage2 = phiPNState xs168 4194304 :=
    phi_s2_ok.symm.trans (phiRunF_sound (by decide) xs168_max xs168_desc h1)
  have h3 : phiStage3 = phiPNState xs168 12582912 :=
    phi_s3_ok.symm.trans (phiRunF_sound (by decide) xs168_max xs168_desc h2)
  have h4 : phiStage4 = phiPNState xs168 41943040 :=
    phi_s4_ok.symm.trans (phiRunF_sound (by decide) xs168_max xs168_desc h3)
  exact phi_s5_ok.symm.trans (phiRunF_sound (by decide) xs168_max xs168_desc h4)

theorem meissel_ok : meisselCheckList 1638400 134217728 Q168 p2Vals168 phiStage5 us168 = true := by decide +kernel

theorem meissel_bounds : ∀ e ∈ xs168.zip us168, Nat.primeCounting e.1 ≤ e.2 :=
  meisselCheckList_sound Q168 p2Vals168 phiStage5 us168
    p2Vals168_eq
    phiStage5_eq
    meissel_ok

theorem anchor21_ub : Nat.primeCounting 3921524170 ≤ 186410819 :=
  meissel_bounds (3921524170, 186410819) (by decide +kernel)

theorem anchor22_ub : Nat.primeCounting 10425583477 ≤ 473516561 :=
  meissel_bounds (10425583477, 473516561) (by decide +kernel)

theorem primeCounting_even_succ {n : ℕ} (hn : 2 < n) (heven : n % 2 = 0) :
    Nat.primeCounting n = Nat.primeCounting (n - 1) := by
  have hnp : ¬ Nat.Prime n := by
    intro h; rcases h.eq_two_or_odd with h2 | hodd <;> omega
  have hsub : n - 1 + 1 = n := by omega
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_neg hnp, add_zero, hsub]

theorem anchor22_even_ub : Nat.primeCounting 10425583478 ≤ 473516561 := by
  rw [primeCounting_even_succ (n := 10425583478) (by decide) (by decide)]
  exact anchor22_ub

set_option maxRecDepth 200000 in
theorem tail21_ok : tailRunSmart 1960762085 18 186410819
    ((primesUpTo 31600 15).filter (fun p => Nat.ble 3 p)) tail21 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem tail22_ok : tailRunSmart 5212791739 18 473516561
    ((primesUpTo 51250 16).filter (fun p => Nat.ble 3 p)) tail22 = true := by decide +kernel

theorem tail21_bounds : ∀ e ∈ tail21, Nat.primeCounting e.1 ≤ e.2 :=
  tailRunSmart_sound (by decide) (by decide)
    (oddPrimesUpTo_valid (u := 31600) (d := 15) (A := 1960762085) (by decide) (by decide) (by decide) (by decide))
    anchor21_ub
    tail21_ok

theorem tail22_bounds : ∀ e ∈ tail22, Nat.primeCounting e.1 ≤ e.2 :=
  tailRunSmart_sound (by decide) (by decide)
    (oddPrimesUpTo_valid (u := 51250) (d := 16) (A := 5212791739) (by decide) (by decide) (by decide) (by decide))
    anchor22_even_ub
    tail22_ok

theorem chain21_p2_ok : wheelChainOK 21 (xs168.zip us168) 444696778 p2Chain21 = true := by decide +kernel
theorem chain21_p3_ok : exactChainOK 21 187929926 tail21 = true := by decide +kernel
theorem chain22_p2_ok : wheelChainOK 22 (xs168.zip us168) 1185161875 p2Chain22 = true := by decide +kernel
theorem chain22_p3_ok : exactChainOK 22 474994211 tail22 = true := by decide +kernel

theorem trap_21 : (backStep 21)^[850] 1748116320731 ≤ 186410819 := by
  have h1 : (backStep 21)^[150] 1748116320731 ≤ 444696778 :=
    checkAnalyticChain_sound_len 21 150 z1Chain21 1748116320731 1748116320731 444696778 rfl le_rfl z1_21_ok
  have h2 : (backStep 21)^[(p2Chain21.map (fun c => c.2.2.length)).sum] 444696778 ≤ 187929926 := by
    have h := wheelChain_sound meissel_bounds p2Chain21 444696778 chain21_p2_ok
    have hend : p2Chain21.foldl (fun acc c => c.2.2.foldl (fun _ b => b) acc) 444696778 = 187929926 := by decide +kernel
    rwa [hend] at h
  have h3 : (backStep 21)^[tail21.length] 187929926 ≤ 186410819 := by
    have h := exactChain_sound tail21 187929926 tail21_bounds chain21_p3_ok
    have hend : tail21.foldl (fun _ e => e.2) 187929926 = 186410819 := by decide +kernel
    rwa [hend] at h
  have h12 : (backStep 21)^[(p2Chain21.map (fun c => c.2.2.length)).sum + 150] 1748116320731 ≤ 187929926 := by
    rw [Function.iterate_add_apply]
    exact (backStep_iter_mono 21 _ h1).trans h2
  have h123 : (backStep 21)^[tail21.length + ((p2Chain21.map (fun c => c.2.2.length)).sum + 150)] 1748116320731 ≤ 186410819 := by
    rw [Function.iterate_add_apply]
    exact (backStep_iter_mono 21 _ h12).trans h3
  exact (backStep_iter_anti 21 1748116320731 (by decide +kernel)).trans h123

theorem trap_22 : (backStep 22)^[850] 1748116320731 ≤ 473516561 := by
  have h1 : (backStep 22)^[150] 1748116320731 ≤ 1185161875 :=
    checkAnalyticChain_sound_len 22 150 z1Chain22 1748116320731 1748116320731 1185161875 rfl le_rfl z1_22_ok
  have h2 : (backStep 22)^[(p2Chain22.map (fun c => c.2.2.length)).sum] 1185161875 ≤ 474994211 := by
    have h := wheelChain_sound meissel_bounds p2Chain22 1185161875 chain22_p2_ok
    have hend : p2Chain22.foldl (fun acc c => c.2.2.foldl (fun _ b => b) acc) 1185161875 = 474994211 := by decide +kernel
    rwa [hend] at h
  have h3 : (backStep 22)^[tail22.length] 474994211 ≤ 473516561 := by
    have h := exactChain_sound tail22 474994211 tail22_bounds chain22_p3_ok
    have hend : tail22.foldl (fun _ e => e.2) 474994211 = 473516561 := by decide +kernel
    rwa [hend] at h
  have h12 : (backStep 22)^[(p2Chain22.map (fun c => c.2.2.length)).sum + 150] 1748116320731 ≤ 474994211 := by
    rw [Function.iterate_add_apply]
    exact (backStep_iter_mono 22 _ h1).trans h2
  have h123 : (backStep 22)^[tail22.length + ((p2Chain22.map (fun c => c.2.2.length)).sum + 150)] 1748116320731 ≤ 473516561 := by
    rw [Function.iterate_add_apply]
    exact (backStep_iter_mono 22 _ h12).trans h3
  exact (backStep_iter_anti 22 1748116320731 (by decide +kernel)).trans h123

end OeisCerts
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1.H2 := by
  intro k hk1 hk2
  interval_cases k
  · exact OeisCerts.trap_21
  · exact OeisCerts.trap_22
