import OMAReductions.R_mo_491655_R1_H1_R1

-- Step mo-491655.R1.H1.R1.H1: hypothesis H1 of reduction mo-491655.R1.H1.R1
-- Credit: @seionwon
-- H1 := ∀ p : ℕ, p.Prime →     (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →     ((p : ℤ) ∣ ∑ n ∈ range p, OMA.S_mo_491655.a n) ∧       (¬ (p : ℤ) ∣ ∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n)


section Sec12
open Finset Polynomial PowerSeries
open scoped BigOperators

/-! ### Section 1: Arithmetic for inert primes mod 20 -/

private lemma inert_ge_11 {p : ℕ}
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) : 11 ≤ p := by
  rcases h20 with h | h | h | h <;> omega

private lemma inert_odd {p : ℕ}
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) : Odd p :=
  ⟨p / 2, by rcases h20 with h | h | h | h <;> omega⟩

private lemma inert_legendre_neg_five {p : ℕ} [Fact p.Prime]
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    legendreSym p (-5) = -1 := by
  have hp11 : 11 ≤ p := inert_ge_11 h20
  have hp2 : p ≠ 2 := by omega
  have h5prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (-5 : ℤ) = (-1) * 5 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2]
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    have h := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p)
      (by decide : 5 % 4 = 1) (by omega : p ≠ 2)
    simpa using h
  rw [hrec]
  have h5mod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod 5 (p : ℤ)]
    have : (p : ℤ) % (5 : ℕ) = ((p % 5 : ℕ) : ℤ) := by omega
    rw [this]
  rw [h5mod]
  have h5_1 : @legendreSym 5 ⟨by decide⟩ 1 = 1 := by decide
  have h5_2 : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by decide
  have h5_3 : @legendreSym 5 ⟨by decide⟩ 3 = -1 := by decide
  have h5_4 : @legendreSym 5 ⟨by decide⟩ 4 = 1 := by decide
  rcases h20 with h | h | h | h
  · have h4 : p % 4 = 3 := by omega
    have h5 : p % 5 = 1 := by omega
    rw [h5, ZMod.χ₄_nat_three_mod_four h4]
    change (-1 : ℤ) * @legendreSym 5 ⟨by decide⟩ 1 = -1
    rw [h5_1]; norm_num
  · have h4 : p % 4 = 1 := by omega
    have h5 : p % 5 = 3 := by omega
    rw [h5, ZMod.χ₄_nat_one_mod_four h4]
    change (1 : ℤ) * @legendreSym 5 ⟨by decide⟩ 3 = -1
    rw [h5_3]; norm_num
  · have h4 : p % 4 = 1 := by omega
    have h5 : p % 5 = 2 := by omega
    rw [h5, ZMod.χ₄_nat_one_mod_four h4]
    change (1 : ℤ) * @legendreSym 5 ⟨by decide⟩ 2 = -1
    rw [h5_2]; norm_num
  · have h4 : p % 4 = 3 := by omega
    have h5 : p % 5 = 4 := by omega
    rw [h5, ZMod.χ₄_nat_three_mod_four h4]
    change (-1 : ℤ) * @legendreSym 5 ⟨by decide⟩ 4 = -1
    rw [h5_4]; norm_num

private lemma inert_neg_five_pow {p : ℕ} [Fact p.Prime]
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (-5 : ZMod p) ^ (p / 2) = -1 := by
  have h := legendreSym.eq_pow p (-5)
  rw [inert_legendre_neg_five h20] at h
  simpa using h.symm

/-! ### Section 2: Ring (ZMod p)[sqrt 5], 5-endomorphism, and G(-1/4) = 0 -/

private structure Q5 (p : ℕ) where
  re : ZMod p
  im : ZMod p

namespace Q5

variable {p : ℕ}

private lemma ext_iff {a b : Q5 p} : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

private def zero : Q5 p := ⟨0, 0⟩
private def one : Q5 p := ⟨1, 0⟩
private def add (a b : Q5 p) : Q5 p := ⟨a.re + b.re, a.im + b.im⟩
private def neg (a : Q5 p) : Q5 p := ⟨-a.re, -a.im⟩
private def sub (a b : Q5 p) : Q5 p := ⟨a.re - b.re, a.im - b.im⟩
private def mul (a b : Q5 p) : Q5 p :=
  ⟨a.re * b.re + 5 * a.im * b.im, a.re * b.im + a.im * b.re⟩

private instance : Zero (Q5 p) := ⟨Q5.zero⟩
private instance : One (Q5 p) := ⟨Q5.one⟩
private instance : Add (Q5 p) := ⟨Q5.add⟩
private instance : Neg (Q5 p) := ⟨Q5.neg⟩
private instance : Sub (Q5 p) := ⟨Q5.sub⟩
private instance : Mul (Q5 p) := ⟨Q5.mul⟩

private lemma zero_re : (0 : Q5 p).re = 0 := rfl
private lemma zero_im : (0 : Q5 p).im = 0 := rfl
private lemma one_re : (1 : Q5 p).re = 1 := rfl
private lemma one_im : (1 : Q5 p).im = 0 := rfl
private lemma add_re (a b : Q5 p) : (a + b).re = a.re + b.re := rfl
private lemma add_im (a b : Q5 p) : (a + b).im = a.im + b.im := rfl
private lemma neg_re (a : Q5 p) : (-a).re = -a.re := rfl
private lemma neg_im (a : Q5 p) : (-a).im = -a.im := rfl
private lemma sub_re (a b : Q5 p) : (a - b).re = a.re - b.re := rfl
private lemma sub_im (a b : Q5 p) : (a - b).im = a.im - b.im := rfl
private lemma mul_re (a b : Q5 p) : (a * b).re = a.re * b.re + 5 * a.im * b.im := rfl
private lemma mul_im (a b : Q5 p) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance : CommRing (Q5 p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by rw [ext_iff]; simp only [add_re, add_im]; constructor <;> ring
  zero_add a := by rw [ext_iff]; simp only [add_re, add_im, zero_re, zero_im]; constructor <;> ring
  add_zero a := by rw [ext_iff]; simp only [add_re, add_im, zero_re, zero_im]; constructor <;> ring
  add_comm a b := by rw [ext_iff]; simp only [add_re, add_im]; constructor <;> ring
  neg_add_cancel a := by rw [ext_iff]; simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im]; constructor <;> ring
  sub_eq_add_neg a b := by rw [ext_iff]; simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im]; constructor <;> ring
  mul_assoc a b c := by rw [ext_iff]; simp only [mul_re, mul_im]; constructor <;> ring
  one_mul a := by rw [ext_iff]; simp only [mul_re, mul_im, one_re, one_im]; constructor <;> ring
  mul_one a := by rw [ext_iff]; simp only [mul_re, mul_im, one_re, one_im]; constructor <;> ring
  left_distrib a b c := by rw [ext_iff]; simp only [mul_re, mul_im, add_re, add_im]; constructor <;> ring
  right_distrib a b c := by rw [ext_iff]; simp only [mul_re, mul_im, add_re, add_im]; constructor <;> ring
  zero_mul a := by rw [ext_iff]; simp only [mul_re, mul_im, zero_re, zero_im]; constructor <;> ring
  mul_zero a := by rw [ext_iff]; simp only [mul_re, mul_im, zero_re, zero_im]; constructor <;> ring
  mul_comm a b := by rw [ext_iff]; simp only [mul_re, mul_im]; constructor <;> ring

private def ofZMod : ZMod p →+* Q5 p where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by rw [ext_iff]; simp only [mul_re, mul_im]; constructor <;> ring
  map_zero' := rfl
  map_add' a b := by rw [ext_iff]; exact ⟨rfl, (zero_add 0).symm⟩

private lemma ofZMod_injective : Function.Injective (ofZMod (p := p)) := by
  intro a b h
  exact (ext_iff.mp h).1

private def s5 : Q5 p := ⟨0, 1⟩

private lemma s5_sq : (s5 (p := p)) ^ 2 = 5 := by
  have h5 : (5 : Q5 p) = ⟨5, 0⟩ := (map_ofNat (ofZMod (p := p)) 5).symm
  rw [sq, h5, ext_iff]
  simp only [mul_re, mul_im, s5]
  constructor <;> ring

private instance [Fact p.Prime] : CharP (Q5 p) p :=
  charP_of_injective_ringHom ofZMod_injective p

end Q5

/-! ### PowerSeries helpers in characteristic p -/

private lemma ps_deriv_mul {R : Type} [CommRing R] (a b : PowerSeries R) :
    PowerSeries.derivative R (a * b) =
      PowerSeries.derivative R a * b + a * PowerSeries.derivative R b := by
  have h := (PowerSeries.derivative R).leibniz a b
  rw [smul_eq_mul, smul_eq_mul] at h
  rw [h]; ring

private lemma ps_coeff_derivative {R : Type} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative R f) =
      ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f := by
  rw [PowerSeries.coeff_derivative]; push_cast; ring

private lemma ps_coeff_derivative_pred_char {R : Type} [CommRing R] (p : ℕ) [CharP R p]
    (hp : 1 ≤ p) (f : PowerSeries R) :
    PowerSeries.coeff (p - 1) (PowerSeries.derivative R f) = 0 := by
  rw [ps_coeff_derivative, show p - 1 + 1 = p by omega, CharP.cast_eq_zero, zero_mul]

private lemma ps_pow_char_coeff {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : PowerSeries R) (k : ℕ) (hk : k < p) :
    PowerSeries.coeff k (f ^ p) = if k = 0 then (PowerSeries.constantCoeff f) ^ p else 0 := by
  have : CharP (PowerSeries R) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hdecomp : f = PowerSeries.C (PowerSeries.constantCoeff f) +
      PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [PowerSeries.coeff_succ_X_mul]
  have hpow : f ^ p = PowerSeries.C ((PowerSeries.constantCoeff f) ^ p) +
      PowerSeries.X ^ p * (PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f)) ^ p := by
    conv_lhs => rw [hdecomp]
    rw [add_pow_char, map_pow, mul_pow]
  rw [hpow, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (not_le_of_gt hk), add_zero]

private lemma ps_coeff_mul_pow_char {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (a b : PowerSeries R) (n : ℕ) (hn : n < p) :
    PowerSeries.coeff n (a * b ^ p) =
      PowerSeries.coeff n a * (PowerSeries.constantCoeff b) ^ p := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · rw [ps_pow_char_coeff p b 0 (by omega)]; simp
  · intro x hx hne
    have hsum : x.1 + x.2 = n := by simpa using hx
    have hx2 : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext <;> omega
    rw [ps_pow_char_coeff p b x.2 (by omega), if_neg hx2, mul_zero]
  · simp

private lemma ps_derivative_pow {R : Type} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.derivative R (f ^ (n + 1)) =
      ((n + 1 : ℕ) : PowerSeries R) * f ^ n * PowerSeries.derivative R f := by
  simpa using PowerSeries.derivative_pow f (n + 1)

/-! ### Exact 5-endomorphism polynomial identity -/

private lemma five_endo_poly_id {R : Type} [CommRing R] (s5 c5 t : R)
    (hs : s5 ^ 2 = 5) (hc : 5 * c5 = 1) :
    let fR := 1 + 4 * t + (2 + s5) * t ^ 2
    let qR := 1 + (1 + s5) * t + (1 + 2 * c5 * s5) * t ^ 2
    let qRp := (1 + s5) + 2 * (1 + 2 * c5 * s5) * t
    let PR := -c5 + (-2 - 2 * c5 * s5) * t + (-8 - 14 * c5 * s5) * t ^ 2 +
      (-14 - 6 * s5) * t ^ 3 + (-9 - 4 * s5) * t ^ 4
    let PRp := (-2 - 2 * c5 * s5) + 2 * (-8 - 14 * c5 * s5) * t +
      3 * (-14 - 6 * s5) * t ^ 2 + 4 * (-9 - 4 * s5) * t ^ 3
    let W := PR * qR - t * PRp * qR + 2 * t * PR * qRp
    PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4 = -c5 * fR * W ^ 2 := by
  intro fR qR qRp PR PRp W
  have hq : 5 * qR = (5 + 5 * t + 5 * t ^ 2) + (5 * t + 2 * t ^ 2) * s5 := by
    dsimp [qR]; linear_combination 2 * s5 * t ^ 2 * hc
  have hqp : 5 * qRp = (5 + 10 * t) + (5 + 4 * t) * s5 := by
    dsimp [qRp]; linear_combination 4 * s5 * t * hc
  have hP : 5 * PR = (-1 - 10 * t - 40 * t ^ 2 - 70 * t ^ 3 - 45 * t ^ 4) +
      (-2 * t - 14 * t ^ 2 - 30 * t ^ 3 - 20 * t ^ 4) * s5 := by
    dsimp [PR]; linear_combination (-1 - 2 * s5 * t - 14 * s5 * t ^ 2) * hc
  have hPp : 5 * PRp = (-10 - 80 * t - 210 * t ^ 2 - 180 * t ^ 3) +
      (-2 - 28 * t - 90 * t ^ 2 - 80 * t ^ 3) * s5 := by
    dsimp [PRp]; linear_combination (-2 * s5 - 28 * s5 * t) * hc
  -- Helper to reduce products (a + b s5) * (c + d s5)
  have hmul : ∀ a b c d : R, (a + b * s5) * (c + d * s5) = (a * c + 5 * b * d) + (a * d + b * c) * s5 := by
    intro a b c d; linear_combination b * d * hs
  have hq2 : (5 * qR) ^ 2 = (25 + 50 * t + 200 * t ^ 2 + 150 * t ^ 3 + 45 * t ^ 4) +
      (50 * t + 70 * t ^ 2 + 70 * t ^ 3 + 20 * t ^ 4) * s5 := by
    rw [sq, hq, hmul]; ring
  have hq4 : (5 * qR) ^ 4 =
      (625 + 2500 * t + 25000 * t ^ 2 + 62500 * t ^ 3 + 116750 * t ^ 4 + 123500 * t ^ 5 +
        79000 * t ^ 6 + 27500 * t ^ 7 + 4025 * t ^ 8) +
      (2500 * t + 8500 * t ^ 2 + 30500 * t ^ 3 + 51000 * t ^ 4 + 55500 * t ^ 5 +
        35300 * t ^ 6 + 12300 * t ^ 7 + 1800 * t ^ 8) * s5 := by
    rw [show (5 * qR) ^ 4 = (5 * qR) ^ 2 * (5 * qR) ^ 2 by ring, hq2, hmul]; ring
  have hP2 : (5 * PR) ^ 2 =
      (1 + 20 * t + 200 * t ^ 2 + 1220 * t ^ 3 + 4670 * t ^ 4 + 11100 * t ^ 5 +
        15800 * t ^ 6 + 12300 * t ^ 7 + 4025 * t ^ 8) +
      (4 * t + 68 * t ^ 2 + 500 * t ^ 3 + 2040 * t ^ 4 + 4940 * t ^ 5 +
        7060 * t ^ 6 + 5500 * t ^ 7 + 1800 * t ^ 8) * s5 := by
    rw [sq, hP, hmul]; ring
  have hP3 : (5 * PR) ^ 3 =
      (-1 - 30 * t - 480 * t ^ 2 - 5050 * t ^ 3 - 36675 * t ^ 4 - 187500 * t ^ 5 -
        682000 * t ^ 6 - 1768500 * t ^ 7 - 3240375 * t ^ 8 - 4093750 * t ^ 9 -
        3390000 * t ^ 10 - 1655250 * t ^ 11 - 361125 * t ^ 12) +
      (-6 * t - 162 * t ^ 2 - 2050 * t ^ 3 - 15900 * t ^ 4 - 83100 * t ^ 5 -
        304300 * t ^ 6 - 790500 * t ^ 7 - 1449000 * t ^ 8 - 1830750 * t ^ 9 -
        1516050 * t ^ 10 - 740250 * t ^ 11 - 161500 * t ^ 12) * s5 := by
    rw [show (5 * PR) ^ 3 = (5 * PR) ^ 2 * (5 * PR) by ring, hP2, hP, hmul]; ring
  have hW : 25 * W =
      ((-5 - 15 * t - 25 * t ^ 2 - 130 * t ^ 3 - 345 * t ^ 4 - 575 * t ^ 5 - 425 * t ^ 6) +
        (-15 * t - 60 * t ^ 2 - 90 * t ^ 3 - 150 * t ^ 4 - 255 * t ^ 5 - 190 * t ^ 6) * s5) := by
    have hw0 : 25 * W = (5 * PR) * (5 * qR) - t * ((5 * PRp) * (5 * qR)) + 2 * t * ((5 * PR) * (5 * qRp)) := by
      dsimp [W]; ring
    rw [hw0, hP, hPp, hq, hqp, hmul, hmul, hmul]; ring
  have hW2 : (25 * W) ^ 2 =
      (25 + 150 * t + 1600 * t ^ 2 + 11050 * t ^ 3 + 39475 * t ^ 4 + 99100 * t ^ 5 +
        224400 * t ^ 6 + 447700 * t ^ 7 + 745775 * t ^ 8 + 1060750 * t ^ 9 +
        1234000 * t ^ 10 + 973250 * t ^ 11 + 361125 * t ^ 12) +
      (150 * t + 1050 * t ^ 2 + 3450 * t ^ 3 + 11100 * t ^ 4 + 37500 * t ^ 5 +
        99100 * t ^ 6 + 201300 * t ^ 7 + 333800 * t ^ 8 + 474350 * t ^ 9 +
        551850 * t ^ 10 + 435250 * t ^ 11 + 161500 * t ^ 12) * s5 := by
    rw [sq, hW, hmul]; ring
  have hcleared : (5 * PR) ^ 3 * 625 + 4 * t * ((5 * PR) ^ 2 * (5 * qR) ^ 2) * 125 +
      t ^ 2 * ((2 + 1 * s5) * ((5 * PR) * (5 * qR) ^ 4)) * 25 =
      -25 * ((1 + 4 * t + 2 * t ^ 2 + t ^ 2 * s5) * (25 * W) ^ 2) := by
    rw [hP3, hP2, hq2, hP, hq4, hW2, hmul, hmul, hmul, hmul]; ring
  have h5_7 : (5 : R) ^ 7 * c5 ^ 7 = 1 := by
    calc (5 : R) ^ 7 * c5 ^ 7 = (5 * c5) ^ 7 := by ring
      _ = 1 := by rw [hc, one_pow]
  have hfR : fR = 1 + 4 * t + 2 * t ^ 2 + t ^ 2 * s5 := by dsimp [fR]; ring
  have hkey : (5 : R) ^ 7 * (PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4) =
      (5 : R) ^ 7 * (-c5 * fR * W ^ 2) := by
    have hlhs : (5 : R) ^ 7 * (PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4) =
        (5 * PR) ^ 3 * 625 + 4 * t * ((5 * PR) ^ 2 * (5 * qR) ^ 2) * 125 +
          t ^ 2 * ((2 + 1 * s5) * ((5 * PR) * (5 * qR) ^ 4)) * 25 := by ring
    have hrhs : (5 : R) ^ 7 * (-c5 * fR * W ^ 2) =
        -25 * ((1 + 4 * t + 2 * t ^ 2 + t ^ 2 * s5) * (25 * W) ^ 2) := by
      rw [hfR]
      linear_combination -15625 * (1 + 4 * t + 2 * t ^ 2 + t ^ 2 * s5) * W ^ 2 * hc
    rw [hlhs, hrhs, hcleared]
  calc PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4
      = ((5 : R) ^ 7 * c5 ^ 7) * (PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4) := by
        rw [h5_7, one_mul]
    _ = c5 ^ 7 * ((5 : R) ^ 7 * (PR ^ 3 + 4 * t * PR ^ 2 * qR ^ 2 + (2 + s5) * t ^ 2 * PR * qR ^ 4)) := by ring
    _ = c5 ^ 7 * ((5 : R) ^ 7 * (-c5 * fR * W ^ 2)) := by rw [hkey]
    _ = ((5 : R) ^ 7 * c5 ^ 7) * (-c5 * fR * W ^ 2) := by ring
    _ = -c5 * fR * W ^ 2 := by rw [h5_7, one_mul]

private lemma five_endo_H_eq_zero {p : ℕ} [Fact p.Prime]
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    let m := p / 2
    let fRev : PowerSeries (Q5 p) := 1 + 4 * PowerSeries.X + PowerSeries.C (2 + Q5.s5) * PowerSeries.X ^ 2
    PowerSeries.coeff m (fRev ^ m) = 0 := by
  intro m fRev
  have hp11 : 11 ≤ p := inert_ge_11 h20
  have hm : 2 * m + 1 = p := by rcases h20 with h | h | h | h <;> omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  let c5z : ZMod p := (5 : ZMod p)⁻¹
  have hc5z : (5 : ZMod p) * c5z = 1 := mul_inv_cancel₀ h5ne
  let c5 : Q5 p := Q5.ofZMod c5z
  have hc5 : (5 : Q5 p) * c5 = 1 := by
    have := congrArg (Q5.ofZMod (p := p)) hc5z
    simpa [c5, map_mul, map_ofNat, map_one] using this
  let s5 : Q5 p := Q5.s5
  have hs5 : s5 ^ 2 = 5 := Q5.s5_sq
  let t : PowerSeries (Q5 p) := PowerSeries.X
  let qRev : PowerSeries (Q5 p) :=
    1 + PowerSeries.C (1 + s5) * t + PowerSeries.C (1 + 2 * c5 * s5) * t ^ 2
  let PRev : PowerSeries (Q5 p) :=
    PowerSeries.C (-c5) + PowerSeries.C (-2 - 2 * c5 * s5) * t +
      PowerSeries.C (-8 - 14 * c5 * s5) * t ^ 2 +
      PowerSeries.C (-14 - 6 * s5) * t ^ 3 + PowerSeries.C (-9 - 4 * s5) * t ^ 4
  have hqRev_cc : PowerSeries.constantCoeff qRev = 1 := by simp [qRev, t]
  have hPRev_cc : PowerSeries.constantCoeff PRev = -c5 := by simp [PRev, t]
  have hu_c5 : IsUnit (-c5 : Q5 p) := IsUnit.of_mul_eq_one (-5) (by linear_combination hc5)
  have hq_unit : IsUnit qRev := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hqRev_cc]; exact isUnit_one)
  have hP_unit : IsUnit PRev := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hPRev_cc]; exact hu_c5)
  obtain ⟨qInv, hqInv⟩ := hq_unit.exists_right_inv
  obtain ⟨PInv, hPInv⟩ := hP_unit.exists_right_inv
  let U : PowerSeries (Q5 p) := PRev * qInv ^ 2
  let UInv : PowerSeries (Q5 p) := PInv * qRev ^ 2
  have hU_inv : U * UInv = 1 := by
    dsimp [U, UInv]
    calc PRev * qInv ^ 2 * (PInv * qRev ^ 2) = (PRev * PInv) * (qRev * qInv) ^ 2 := by ring
      _ = 1 := by rw [hPInv, hqInv]; ring
  let S : PowerSeries (Q5 p) := t * UInv
  -- Derivatives of qRev, PRev, U, S
  let D := PowerSeries.derivative (Q5 p)
  have hdmul : ∀ a b, D (a * b) = D a * b + a * D b := ps_deriv_mul
  have hdC : ∀ c : Q5 p, D (PowerSeries.C c) = 0 := fun _ => PowerSeries.derivative_C
  have hdt : D t = 1 := PowerSeries.derivative_X (R := Q5 p)
  have hd1 : D 1 = 0 := by rw [show (1 : PowerSeries (Q5 p)) = PowerSeries.C 1 by simp]; exact hdC 1
  have hdt_pow : ∀ k : ℕ, D (t ^ (k + 1)) = ((k + 1 : ℕ) : PowerSeries (Q5 p)) * t ^ k := by
    intro k; rw [ps_derivative_pow, hdt, mul_one]
  have hdq : D qRev =
      PowerSeries.C (1 + s5) + 2 * PowerSeries.C (1 + 2 * c5 * s5) * t := by
    dsimp only [qRev]
    simp only [map_add, hd1, zero_add, hdmul, hdC, zero_mul, hdt, mul_one, hdt_pow 1]
    push_cast; ring
  have hdP : D PRev =
      PowerSeries.C (-2 - 2 * c5 * s5) + 2 * PowerSeries.C (-8 - 14 * c5 * s5) * t +
      3 * PowerSeries.C (-14 - 6 * s5) * t ^ 2 + 4 * PowerSeries.C (-9 - 4 * s5) * t ^ 3 := by
    dsimp only [PRev]
    simp only [map_add, hdC, zero_add, hdmul, zero_mul, hdt, mul_one, hdt_pow 1, hdt_pow 2, hdt_pow 3]
    push_cast; ring
  have hdqInv : qRev * D qInv = -qInv * D qRev := by
    have h0 := congrArg D hqInv
    rw [hdmul, hd1] at h0
    linear_combination h0
  have hdUInv : U * D UInv = -UInv * D U := by
    have h0 := congrArg D hU_inv
    rw [hdmul, hd1] at h0
    linear_combination h0
  let W : PowerSeries (Q5 p) :=
    PRev * qRev - t * D PRev * qRev + 2 * t * PRev * D qRev
  have hdS_eq : U ^ 2 * D S = W * qInv ^ 3 := by
    have h1 : U * D S = U * UInv - t * UInv * D U := by
      dsimp only [S]
      rw [hdmul, hdt, one_mul, mul_add]
      have : U * (t * D UInv) = t * (U * D UInv) := by ring
      rw [this, hdUInv]; ring
    have h2 : U ^ 2 * D S = U - t * D U := by
      calc U ^ 2 * D S = U * (U * D S) := by ring
        _ = U * (U * UInv - t * UInv * D U) := by rw [h1]
        _ = U * (U * UInv) - t * (U * UInv) * D U := by ring
        _ = U - t * D U := by rw [hU_inv]; ring
    have hq3 : qRev ^ 3 * (U - t * D U) = W := by
      have hdU : qRev ^ 3 * D U = D PRev * qRev - 2 * PRev * D qRev := by
        dsimp only [U]
        rw [hdmul, ps_derivative_pow qInv 1]
        push_cast
        have hstep1 : qRev ^ 3 * (D PRev * qInv ^ 2) =
            D PRev * qRev * (qRev * qInv) ^ 2 := by ring
        have hstep2 : qRev ^ 3 * (PRev * (2 * qInv ^ 1 * D qInv)) =
            2 * PRev * (qRev * qInv) * (qRev * D qInv) * qRev := by ring
        rw [mul_add, hstep1, hstep2, hqInv, hdqInv]
        have hstep3 : 2 * PRev * 1 * (-qInv * D qRev) * qRev =
            -2 * PRev * D qRev * (qRev * qInv) := by ring
        rw [hstep3, hqInv]; ring
      have hU3 : qRev ^ 3 * U = PRev * qRev := by
        dsimp only [U]
        calc qRev ^ 3 * (PRev * qInv ^ 2) = PRev * qRev * (qRev * qInv) ^ 2 := by ring
          _ = PRev * qRev := by rw [hqInv]; ring
      rw [mul_sub, hU3, show qRev ^ 3 * (t * D U) = t * (qRev ^ 3 * D U) by ring, hdU]
      dsimp only [W]; ring
    rw [h2]
    calc U - t * D U
        = (qRev * qInv) ^ 3 * (U - t * D U) := by rw [hqInv]; ring
      _ = (qRev ^ 3 * (U - t * D U)) * qInv ^ 3 := by ring
      _ = W * qInv ^ 3 := by rw [hq3]
  -- Apply the exact polynomial identity five_endo_poly_id in PowerSeries (Q5 p)!
  have hpoly : PRev ^ 3 + 4 * t * PRev ^ 2 * qRev ^ 2 + PowerSeries.C (2 + s5) * t ^ 2 * PRev * qRev ^ 4 =
      PowerSeries.C (-c5) * fRev * W ^ 2 := by
    have hsC : (PowerSeries.C s5) ^ 2 = (5 : PowerSeries (Q5 p)) := by
      rw [← map_pow, hs5, map_ofNat]
    have hcC : (5 : PowerSeries (Q5 p)) * PowerSeries.C c5 = 1 := by
      rw [← map_ofNat PowerSeries.C 5, ← map_mul, hc5, map_one]
    have h := five_endo_poly_id (PowerSeries.C s5) (PowerSeries.C c5) t hsC hcC
    dsimp only at h
    have hP_eq : PRev = -PowerSeries.C c5 + (-2 - 2 * PowerSeries.C c5 * PowerSeries.C s5) * t +
        (-8 - 14 * PowerSeries.C c5 * PowerSeries.C s5) * t ^ 2 +
        (-14 - 6 * PowerSeries.C s5) * t ^ 3 + (-9 - 4 * PowerSeries.C s5) * t ^ 4 := by
      dsimp only [PRev]; simp only [map_sub, map_neg, map_mul, map_ofNat]
    have hq_eq : qRev = 1 + (1 + PowerSeries.C s5) * t + (1 + 2 * PowerSeries.C c5 * PowerSeries.C s5) * t ^ 2 := by
      dsimp only [qRev]; simp only [map_add, map_mul, map_one, map_ofNat]
    have hf_eq : fRev = 1 + 4 * t + (2 + PowerSeries.C s5) * t ^ 2 := by
      dsimp only [fRev, t, s5]; simp only [map_add, map_ofNat]
    have hdP_eq : D PRev = (-2 - 2 * PowerSeries.C c5 * PowerSeries.C s5) +
        2 * (-8 - 14 * PowerSeries.C c5 * PowerSeries.C s5) * t +
        3 * (-14 - 6 * PowerSeries.C s5) * t ^ 2 + 4 * (-9 - 4 * PowerSeries.C s5) * t ^ 3 := by
      rw [hdP]; simp only [map_sub, map_neg, map_mul, map_ofNat]
    have hdq_eq : D qRev = (1 + PowerSeries.C s5) + 2 * (1 + 2 * PowerSeries.C c5 * PowerSeries.C s5) * t := by
      rw [hdq]; simp only [map_add, map_mul, map_one, map_ofNat]
    have hW_eq : W = PRev * qRev - t * D PRev * qRev + 2 * t * PRev * D qRev := rfl
    rw [hW_eq, hdP_eq, hdq_eq, hP_eq, hq_eq, hf_eq]
    simp only [map_add, map_neg, map_ofNat]
    exact h
  -- Deduce S * (1 + 4 S + C (2+s5) S^2) = C (-c5) * (t * fRev) * (D S)^2
  have hmain1 : S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2) =
      PowerSeries.C (-c5) * (t * fRev) * (D S) ^ 2 := by
    have hmul1 : U ^ 4 * (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) =
        t * (PRev ^ 3 + 4 * t * PRev ^ 2 * qRev ^ 2 + PowerSeries.C (2 + s5) * t ^ 2 * PRev * qRev ^ 4) * qInv ^ 6 := by
      have hSU : U * S = t := by
        dsimp only [S]
        calc U * (t * UInv) = t * (U * UInv) := by ring
          _ = t := by rw [hU_inv, mul_one]
      have hl : U ^ 4 * (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) =
          t * (U ^ 3 + 4 * t * U ^ 2 + PowerSeries.C (2 + s5) * t ^ 2 * U) := by
        have hstep : U ^ 4 * (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) =
            (U * S) * U ^ 3 + 4 * (U * S) ^ 2 * U ^ 2 + PowerSeries.C (2 + s5) * (U * S) ^ 3 * U := by
          generalize U = u; generalize S = s; generalize PowerSeries.C (2 + s5) = c; ring
        rw [hstep, hSU]
        generalize U = u; generalize PowerSeries.C (2 + s5) = c; ring
      rw [hl]
      have hUdef : U = PRev * qInv ^ 2 := rfl
      rw [hUdef]
      generalize PRev = a; generalize qRev = b at hqInv ⊢; generalize qInv = bi at hqInv ⊢
      generalize PowerSeries.C (2 + s5) = c
      calc t * ((a * bi ^ 2) ^ 3 + 4 * t * (a * bi ^ 2) ^ 2 + c * t ^ 2 * (a * bi ^ 2))
          = t * (a ^ 3 * bi ^ 6 + 4 * t * a ^ 2 * bi ^ 4 * 1 ^ 2 +
              c * t ^ 2 * a * bi ^ 2 * 1 ^ 4) := by ring
        _ = t * (a ^ 3 * bi ^ 6 + 4 * t * a ^ 2 * bi ^ 4 * (b * bi) ^ 2 +
              c * t ^ 2 * a * bi ^ 2 * (b * bi) ^ 4) := by rw [hqInv]
        _ = t * (a ^ 3 + 4 * t * a ^ 2 * b ^ 2 + c * t ^ 2 * a * b ^ 4) * bi ^ 6 := by ring
    have hmul2 : U ^ 4 * (PowerSeries.C (-c5) * (t * fRev) * (D S) ^ 2) =
        t * (PowerSeries.C (-c5) * fRev * W ^ 2) * qInv ^ 6 := by
      have hstep : U ^ 4 * (PowerSeries.C (-c5) * (t * fRev) * (D S) ^ 2) =
          t * PowerSeries.C (-c5) * fRev * (U ^ 2 * D S) ^ 2 := by
        generalize U = u; generalize PowerSeries.C (-c5) = a; generalize fRev = b; generalize D S = d; ring
      rw [hstep, hdS_eq]
      generalize PowerSeries.C (-c5) = a; generalize fRev = b; generalize W = w; generalize qInv = bi; ring
    have hcomb : U ^ 4 * (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) =
        U ^ 4 * (PowerSeries.C (-c5) * (t * fRev) * (D S) ^ 2) := by
      rw [hmul1, hmul2, hpoly]
    have hcancel : ∀ a b : PowerSeries (Q5 p), U ^ 4 * a = U ^ 4 * b → a = b := by
      intro a b hab
      calc a = (UInv * U) ^ 4 * a := by rw [mul_comm UInv U, hU_inv, one_pow, one_mul]
        _ = UInv ^ 4 * (U ^ 4 * a) := by generalize UInv = ui; generalize U = u; ring
        _ = UInv ^ 4 * (U ^ 4 * b) := by rw [hab]
        _ = (UInv * U) ^ 4 * b := by generalize UInv = ui; generalize U = u; ring
        _ = b := by rw [mul_comm UInv U, hU_inv, one_pow, one_mul]
    exact hcancel _ _ hcomb
  -- Raise hmain1 to m and multiply by D S
  have hmain_m : (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) ^ m * D S =
      PowerSeries.C ((-c5) ^ m) * ((t * fRev) ^ m * (D S) ^ p) := by
    have hpow := congrArg (fun z => z ^ m * D S) hmain1
    rw [hpow, mul_pow, mul_pow, ← map_pow, ← pow_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← pow_succ, hm]
  -- Constant coefficients of UInv and D S
  have hUInv_cc : PowerSeries.constantCoeff UInv = -5 := by
    have hU_cc : PowerSeries.constantCoeff U = -c5 := by
      have hqI_cc : PowerSeries.constantCoeff qInv = 1 := by
        have := congrArg PowerSeries.constantCoeff hqInv
        simp only [map_mul, map_one, hqRev_cc, one_mul] at this
        exact this
      simp [U, hPRev_cc, hqI_cc]
    have h := congrArg PowerSeries.constantCoeff hU_inv
    simp only [map_mul, map_one, hU_cc] at h
    calc PowerSeries.constantCoeff UInv = (-5 * -c5) * PowerSeries.constantCoeff UInv := by
          linear_combination -PowerSeries.constantCoeff UInv * hc5
      _ = -5 * (-c5 * PowerSeries.constantCoeff UInv) := by ring
      _ = -5 * 1 := by rw [h]
      _ = -5 := by ring
  have hdS_cc : PowerSeries.constantCoeff (D S) = -5 := by
    have hS : S = t * UInv := rfl
    rw [hS, hdmul, hdt, one_mul, map_add, hUInv_cc, map_mul,
      show PowerSeries.constantCoeff t = 0 from PowerSeries.constantCoeff_X, zero_mul, add_zero]
  -- Evaluate coeff (p - 1) of RHS of hmain_m
  let H : Q5 p := PowerSeries.coeff m (fRev ^ m)
  have hRHS_coeff : PowerSeries.coeff (p - 1)
      (PowerSeries.C ((-c5) ^ m) * ((t * fRev) ^ m * (D S) ^ p)) =
      (-c5) ^ m * H * (-5 : Q5 p) ^ p := by
    rw [PowerSeries.coeff_C_mul, ps_coeff_mul_pow_char p ((t * fRev) ^ m) (D S) (p - 1) (by omega)]
    rw [hdS_cc, mul_pow, PowerSeries.coeff_X_pow_mul']
    have hle : m ≤ p - 1 := by omega
    rw [if_pos hle, show p - 1 - m = m by omega]
    ring
  -- Evaluate coeff (p - 1) of LHS of hmain_m
  let Pf : Polynomial (Q5 p) := (Polynomial.X * (1 + 4 * Polynomial.X + Polynomial.C (2 + s5) * Polynomial.X ^ 2)) ^ m
  have hPf_natDeg : Pf.natDegree ≤ 3 * m := by
    dsimp [Pf]
    have h1 : (1 + 4 * Polynomial.X + Polynomial.C (2 + s5) * Polynomial.X ^ 2 : Polynomial (Q5 p)).natDegree ≤ 2 := by
      compute_degree!
    have h2 : (Polynomial.X * (1 + 4 * Polynomial.X + Polynomial.C (2 + s5) * Polynomial.X ^ 2 : Polynomial (Q5 p))).natDegree ≤ 3 := by
      calc _ ≤ Polynomial.X.natDegree + (1 + 4 * Polynomial.X + Polynomial.C (2 + s5) * Polynomial.X ^ 2 : Polynomial (Q5 p)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 := Nat.add_le_add Polynomial.natDegree_X_le h1
        _ = 3 := rfl
    calc _ ≤ m * (Polynomial.X * (1 + 4 * Polynomial.X + Polynomial.C (2 + s5) * Polynomial.X ^ 2 : Polynomial (Q5 p))).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m h2
      _ = 3 * m := Nat.mul_comm _ _
  have hPf_expand : (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) ^ m =
      ∑ k ∈ range (3 * m + 1), PowerSeries.C (Pf.coeff k) * S ^ k := by
    have hev := Polynomial.aeval_eq_sum_range' (x := S) (p := Pf) (n := 3 * m + 1) (by omega)
    have hlhs : Polynomial.aeval S Pf = (S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) ^ m := by
      dsimp [Pf]
      simp [map_pow, map_mul, map_add, map_one, map_ofNat]
    rw [← hlhs, hev]
    apply sum_congr rfl
    intro k _
    simp [Algebra.smul_def]
  have hPf_coeff_p1 : Pf.coeff (p - 1) = H := by
    have hev : (t * fRev) ^ m = ∑ k ∈ range (3 * m + 1), PowerSeries.C (Pf.coeff k) * t ^ k := by
      have hev0 := Polynomial.aeval_eq_sum_range' (x := t) (p := Pf) (n := 3 * m + 1) (by omega)
      have hlhs : Polynomial.aeval t Pf = (t * fRev) ^ m := by
        dsimp only [Pf, fRev, t, s5]
        simp [map_pow, map_mul, map_add, map_one, map_ofNat]
      rw [← hlhs, hev0]
      apply sum_congr rfl
      intro k _
      simp [Algebra.smul_def]
    have h1 := congrArg (PowerSeries.coeff (p - 1)) hev
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_pos (by omega : m ≤ p - 1),
      show p - 1 - m = m by omega, map_sum] at h1
    rw [Finset.sum_eq_single (p - 1)] at h1
    · dsimp only [t] at h1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one] at h1
      exact h1.symm
    · intro k _ hne
      dsimp only [t]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne.symm, mul_zero]
    · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
  have hLHS_coeff : PowerSeries.coeff (p - 1)
      ((S * (1 + 4 * S + PowerSeries.C (2 + s5) * S ^ 2)) ^ m * D S) =
      H * (-5 : Q5 p) ^ p := by
    rw [hPf_expand, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single (p - 1)]
    · rw [hPf_coeff_p1, mul_assoc, PowerSeries.coeff_C_mul]
      rw [show S ^ (p - 1) = t ^ (p - 1) * UInv ^ (p - 1) by dsimp only [S]; rw [mul_pow],
        mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_pow, hUInv_cc, hdS_cc]
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    · intro k hk hne
      simp only [mem_range] at hk
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        intro hd
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h0; subst h0; omega
        have hq1 : q ≠ 1 := by intro h1; subst h1; omega
        have hq2 : 2 ≤ q := by omega
        have : 2 * p ≤ p * q := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hq2
        omega
      let invk : Q5 p := Q5.ofZMod ((k + 1 : ℕ) : ZMod p)⁻¹
      have hinvk : ((k + 1 : ℕ) : Q5 p) * invk = 1 := by
        have h := mul_inv_cancel₀ hk1_ne
        have h' := congrArg (Q5.ofZMod (p := p)) h
        simpa [invk, map_mul, map_natCast, map_one] using h'
      have hterm : S ^ k * D S = PowerSeries.C invk * D (S ^ (k + 1)) := by
        rw [ps_derivative_pow]
        have hC : PowerSeries.C invk * ((k + 1 : ℕ) : PowerSeries (Q5 p)) = 1 := by
          rw [show ((k + 1 : ℕ) : PowerSeries (Q5 p)) = PowerSeries.C ((k + 1 : ℕ) : Q5 p) by simp,
            ← map_mul, mul_comm, hinvk, map_one]
        calc S ^ k * D S = 1 * (S ^ k * D S) := by ring
          _ = (PowerSeries.C invk * ((k + 1 : ℕ) : PowerSeries (Q5 p))) * (S ^ k * D S) := by
              rw [hC]
          _ = PowerSeries.C invk * (((k + 1 : ℕ) : PowerSeries (Q5 p)) * S ^ k * D S) := by ring
      rw [hterm, PowerSeries.coeff_C_mul, ps_coeff_derivative_pred_char p (by omega), mul_zero, mul_zero]
    · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
  -- Combine LHS and RHS!
  have heq := congrArg (PowerSeries.coeff (p - 1)) hmain_m
  rw [hLHS_coeff, hRHS_coeff] at heq
  have h5p_inv : (-5 : Q5 p) ^ p * (-c5) ^ p = 1 := by
    rw [← mul_pow, show (-5 : Q5 p) * (-c5) = 5 * c5 by ring, hc5, one_pow]
  have hH_eq : H = (-c5) ^ m * H := by
    have h1 := congrArg (· * (-c5) ^ p) heq
    calc H = H * ((-5 : Q5 p) ^ p * (-c5) ^ p) := by rw [h5p_inv, mul_one]
      _ = H * (-5 : Q5 p) ^ p * (-c5) ^ p := by ring
      _ = (-c5) ^ m * H * (-5 : Q5 p) ^ p * (-c5) ^ p := h1
      _ = (-c5) ^ m * H * ((-5 : Q5 p) ^ p * (-c5) ^ p) := by ring
      _ = (-c5) ^ m * H := by rw [h5p_inv, mul_one]
  have hneg5m : (-5 : Q5 p) ^ m = -1 := by
    have h := congrArg (Q5.ofZMod (p := p)) (inert_neg_five_pow h20)
    simpa [m, map_pow, map_neg, map_ofNat, map_one] using h
  have hc5m : (-c5) ^ m = -1 := by
    have h1 : (-5 : Q5 p) ^ m * (-c5) ^ m = 1 := by
      rw [← mul_pow, show (-5 : Q5 p) * (-c5) = 5 * c5 by ring, hc5, one_pow]
    rw [hneg5m] at h1
    linear_combination -h1
  rw [hc5m] at hH_eq
  have h2H : (2 : Q5 p) * H = 0 := by linear_combination hH_eq
  let c2 : Q5 p := Q5.ofZMod (2 : ZMod p)⁻¹
  have hc2 : (2 : Q5 p) * c2 = 1 := by
    have h := congrArg (Q5.ofZMod (p := p)) (mul_inv_cancel₀ h2ne)
    simpa [c2, map_mul, map_ofNat, map_one] using h
  calc H = c2 * (2 * H) := by linear_combination -H * hc2
    _ = 0 := by rw [h2H, mul_zero]

/-! ### Clausen-Goursat polynomial identity F(y)^2 = G(4y(1-y)) and G(-1/4) = 0 -/

private noncomputable def Fpoly (p : ℕ) : Polynomial (ZMod p) :=
  let m := p / 2
  let d := m / 2
  ∑ k ∈ range (d + 1),
    Polynomial.C (((m.choose k * (m - k).choose k : ℕ) : ZMod p) * (4 : ZMod p)⁻¹ ^ k) *
      Polynomial.X ^ k

private noncomputable def Gpoly (p : ℕ) : Polynomial (ZMod p) :=
  let m := p / 2
  let d := m / 2
  ∑ k ∈ range (d + 1),
    Polynomial.C (((m.choose k ^ 2 * m.choose (2 * k) : ℕ) : ZMod p)) *
      Polynomial.X ^ k

private lemma Fpoly_coeff (p k : ℕ) :
    (Fpoly p).coeff k =
      (((p / 2).choose k * ((p / 2) - k).choose k : ℕ) : ZMod p) * (4 : ZMod p)⁻¹ ^ k := by
  dsimp only [Fpoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ p / 2 / 2
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
  · have hzero : ((p / 2) - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, mul_zero, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [mem_range] at hj
    have hne : k ≠ j := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]

private lemma Gpoly_coeff (p k : ℕ) :
    (Gpoly p).coeff k = (((p / 2).choose k ^ 2 * (p / 2).choose (2 * k) : ℕ) : ZMod p) := by
  dsimp only [Gpoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ p / 2 / 2
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
  · have hzero : (p / 2).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, mul_zero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [mem_range] at hj
    have hne : k ≠ j := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]

private lemma Fpoly_natDegree_le (p : ℕ) : (Fpoly p).natDegree ≤ p / 2 / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rw [Fpoly_coeff]
  have hzero : ((p / 2) - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

private lemma Gpoly_natDegree_le (p : ℕ) : (Gpoly p).natDegree ≤ p / 2 / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rw [Gpoly_coeff]
  have hzero : (p / 2).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

private lemma Fpoly_coeff_recurrence {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hodd : Odd p) (k : ℕ) :
    16 * ((k + 1 : ℕ) : ZMod p) ^ 2 * (Fpoly p).coeff (k + 1) =
      ((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) * (Fpoly p).coeff k := by
  set m := p / 2 with hm_def
  set d := m / 2 with hd_def
  have hm : 2 * m + 1 = p := by obtain ⟨r, hr⟩ := hodd; omega
  have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
    have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [hm]; exact CharP.cast_eq_zero (ZMod p) p
    push_cast at h0
    linear_combination h0
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (4 : ZMod p) = ((4 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd
    have h2dvd : p ∣ 2 ∨ p ∣ 2 := (Fact.out : p.Prime).dvd_mul.mp (by simpa using hd)
    rcases h2dvd with h2 | h2 <;> (have := Nat.le_of_dvd (by decide) h2; omega)
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4ne
  by_cases hkd : k < d
  · have hnat : (k + 1) ^ 2 * (m.choose (k + 1) * (m - (k + 1)).choose (k + 1)) =
        (m - 2 * k) * (m - 2 * k - 1) * (m.choose k * (m - k).choose k) := by
      have h1 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
        have := Nat.choose_succ_right_eq m k
        omega
      have h2 : (m - k).choose (k + 1) * (k + 1) = (m - k).choose k * (m - 2 * k) := by
        have := Nat.choose_succ_right_eq (m - k) k
        have hsub : m - k - k = m - 2 * k := by omega
        rw [hsub] at this; omega
      have h3 : (m - k) * (m - (k + 1)).choose (k + 1) = (m - 2 * k - 1) * (m - k).choose (k + 1) := by
        have hf1 : (m - (k + 1)).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 2).factorial) = (m - (k + 1)).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m - (k + 1) by omega)
          rw [show m - (k + 1) - (k + 1) = m - 2 * k - 2 by omega, mul_assoc] at this
          exact this
        have hf2 : (m - k).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 1).factorial) = (m - k).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m - k by omega)
          rw [show m - k - (k + 1) = m - 2 * k - 1 by omega, mul_assoc] at this
          exact this
        have hfac1 : (m - k).factorial = (m - k) * (m - (k + 1)).factorial := by
          rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ]
        have hfac2 : (m - 2 * k - 1).factorial = (m - 2 * k - 1) * (m - 2 * k - 2).factorial := by
          rw [show m - 2 * k - 1 = (m - 2 * k - 2) + 1 by omega, Nat.factorial_succ]
        have hpos : 0 < (k + 1).factorial * (m - 2 * k - 2).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (m - k) * (m - (k + 1)).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 2).factorial)
            = (m - k) * ((m - (k + 1)).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 2).factorial)) := by ring
          _ = (m - k) * (m - (k + 1)).factorial := by rw [hf1]
          _ = (m - k).factorial := hfac1.symm
          _ = (m - k).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 1).factorial) := hf2.symm
          _ = (m - k).choose (k + 1) * ((k + 1).factorial * ((m - 2 * k - 1) * (m - 2 * k - 2).factorial)) := by rw [hfac2]
          _ = (m - 2 * k - 1) * (m - k).choose (k + 1) * ((k + 1).factorial * (m - 2 * k - 2).factorial) := by ring
      have hpos_mk : 0 < m - k := by omega
      apply Nat.eq_of_mul_eq_mul_left hpos_mk
      calc (m - k) * ((k + 1) ^ 2 * (m.choose (k + 1) * (m - (k + 1)).choose (k + 1)))
          = (m.choose (k + 1) * (k + 1)) * ((m - k) * (m - (k + 1)).choose (k + 1)) * (k + 1) := by ring
        _ = (m.choose k * (m - k)) * ((m - 2 * k - 1) * (m - k).choose (k + 1)) * (k + 1) := by rw [h1, h3]
        _ = (m - k) * (m - 2 * k - 1) * m.choose k * ((m - k).choose (k + 1) * (k + 1)) := by ring
        _ = (m - k) * (m - 2 * k - 1) * m.choose k * ((m - k).choose k * (m - 2 * k)) := by rw [h2]
        _ = (m - k) * ((m - 2 * k) * (m - 2 * k - 1) * (m.choose k * (m - k).choose k)) := by ring
    have hcast : (((k + 1 : ℕ) : ZMod p) ^ 2) * ((m.choose (k + 1) * (m - (k + 1)).choose (k + 1) : ℕ) : ZMod p) =
        (((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p)) *
          ((m.choose k * (m - k).choose k : ℕ) : ZMod p) := by
      have := congrArg (fun n : ℕ => (n : ZMod p)) hnat
      simpa only [Nat.cast_mul, Nat.cast_pow] using this
    have h4prod : (4 : ZMod p) * (((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p)) =
        ((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) := by
      have hsub1 : ((m - 2 * k : ℕ) : ZMod p) = (m : ZMod p) - 2 * (k : ZMod p) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((m - 2 * k - 1 : ℕ) : ZMod p) = (m : ZMod p) - 2 * (k : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub1, hsub2]
      push_cast
      linear_combination (2 * (m : ZMod p) - 8 * (k : ZMod p) - 3) * h2m
    rw [Fpoly_coeff, Fpoly_coeff, ← hm_def, pow_succ (4 : ZMod p)⁻¹ k]
    calc 16 * ((k + 1 : ℕ) : ZMod p) ^ 2 *
          (((m.choose (k + 1) * (m - (k + 1)).choose (k + 1) : ℕ) : ZMod p) * ((4 : ZMod p)⁻¹ ^ k * (4 : ZMod p)⁻¹))
        = (4 * (4 * (4 : ZMod p)⁻¹)) * (((k + 1 : ℕ) : ZMod p) ^ 2 *
            ((m.choose (k + 1) * (m - (k + 1)).choose (k + 1) : ℕ) : ZMod p)) * (4 : ZMod p)⁻¹ ^ k := by ring
      _ = 4 * (((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p) *
            ((m.choose k * (m - k).choose k : ℕ) : ZMod p)) * (4 : ZMod p)⁻¹ ^ k := by rw [h4inv, mul_one, hcast]
      _ = (4 * (((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p))) *
            (((m.choose k * (m - k).choose k : ℕ) : ZMod p) * (4 : ZMod p)⁻¹ ^ k) := by ring
      _ = ((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) *
            (((m.choose k * (m - k).choose k : ℕ) : ZMod p) * (4 : ZMod p)⁻¹ ^ k) := by rw [h4prod]
  · by_cases hkeq : k = d
    · subst hkeq
      have hzero : (Fpoly p).coeff (d + 1) = 0 := by
        rw [Fpoly_coeff, ← hm_def]
        have hz : (m - (d + 1)).choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero, zero_mul]
      rw [hzero, mul_zero]
      have hprod0 : ((4 * d + 1 : ℕ) : ZMod p) * ((4 * d + 3 : ℕ) : ZMod p) = 0 := by
        have hcase : 4 * d + 1 = p ∨ 4 * d + 3 = p := by omega
        rcases hcase with h | h
        · rw [h, ZMod.natCast_self, zero_mul]
        · rw [h, ZMod.natCast_self, mul_zero]
      rw [hprod0, zero_mul]
    · have hgt : d < k := by omega
      have h1 : (Fpoly p).coeff (k + 1) = 0 := by
        rw [Fpoly_coeff, ← hm_def]
        have hz : (m - (k + 1)).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero, zero_mul]
      have h2 : (Fpoly p).coeff k = 0 := by
        rw [Fpoly_coeff, ← hm_def]
        have hz : (m - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero, zero_mul]
      rw [h1, h2, mul_zero, mul_zero]

private lemma Gpoly_coeff_recurrence {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hodd : Odd p) (k : ℕ) :
    32 * ((k + 1 : ℕ) : ZMod p) ^ 3 * (Gpoly p).coeff (k + 1) =
      ((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) * ((2 * k + 1 : ℕ) : ZMod p) *
        (Gpoly p).coeff k := by
  set m := p / 2 with hm_def
  set d := m / 2 with hd_def
  have hm : 2 * m + 1 = p := by obtain ⟨r, hr⟩ := hodd; omega
  have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
    have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [hm]; exact CharP.cast_eq_zero (ZMod p) p
    push_cast at h0
    linear_combination h0
  by_cases hkd : k < d
  · have hnat : 2 * (k + 1) ^ 3 * (2 * k + 1) * (m.choose (k + 1) ^ 2 * m.choose (2 * (k + 1))) =
        (m - k) ^ 2 * (m - 2 * k) * (m - 2 * k - 1) * (m.choose k ^ 2 * m.choose (2 * k)) := by
      have h1 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
        have := Nat.choose_succ_right_eq m k; omega
      have h2 : m.choose (2 * k + 1) * (2 * k + 1) = m.choose (2 * k) * (m - 2 * k) := by
        have := Nat.choose_succ_right_eq m (2 * k); omega
      have h3 : m.choose (2 * k + 2) * (2 * k + 2) = m.choose (2 * k + 1) * (m - 2 * k - 1) := by
        have := Nat.choose_succ_right_eq m (2 * k + 1)
        have hsub : m - (2 * k + 1) = m - 2 * k - 1 := by omega
        rw [hsub] at this; omega
      have h23 : m.choose (2 * (k + 1)) * (2 * (k + 1)) * (2 * k + 1) =
          m.choose (2 * k) * (m - 2 * k) * (m - 2 * k - 1) := by
        calc m.choose (2 * (k + 1)) * (2 * (k + 1)) * (2 * k + 1)
            = (m.choose (2 * k + 2) * (2 * k + 2)) * (2 * k + 1) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by ring]
          _ = m.choose (2 * k + 1) * (m - 2 * k - 1) * (2 * k + 1) := by rw [h3]
          _ = (m.choose (2 * k + 1) * (2 * k + 1)) * (m - 2 * k - 1) := by ring
          _ = m.choose (2 * k) * (m - 2 * k) * (m - 2 * k - 1) := by rw [h2]
      calc 2 * (k + 1) ^ 3 * (2 * k + 1) * (m.choose (k + 1) ^ 2 * m.choose (2 * (k + 1)))
          = (m.choose (k + 1) * (k + 1)) ^ 2 * (m.choose (2 * (k + 1)) * (2 * (k + 1)) * (2 * k + 1)) := by ring
        _ = (m.choose k * (m - k)) ^ 2 * (m.choose (2 * k) * (m - 2 * k) * (m - 2 * k - 1)) := by rw [h1, h23]
        _ = (m - k) ^ 2 * (m - 2 * k) * (m - 2 * k - 1) * (m.choose k ^ 2 * m.choose (2 * k)) := by ring
    have hcast : ((2 * k + 1 : ℕ) : ZMod p) * (32 * ((k + 1 : ℕ) : ZMod p) ^ 3 * (Gpoly p).coeff (k + 1)) =
        ((2 * k + 1 : ℕ) : ZMod p) *
          (((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) * ((2 * k + 1 : ℕ) : ZMod p) *
            (Gpoly p).coeff k) := by
      have hc := congrArg (fun n : ℕ => (16 : ZMod p) * (n : ZMod p)) hnat
      push_cast at hc
      rw [Gpoly_coeff, Gpoly_coeff]
      have hsub0 : ((m - k : ℕ) : ZMod p) = (m : ZMod p) - (k : ZMod p) := by
        rw [Nat.cast_sub (by omega)]
      have hsub1 : ((m - 2 * k : ℕ) : ZMod p) = (m : ZMod p) - 2 * (k : ZMod p) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((m - 2 * k - 1 : ℕ) : ZMod p) = (m : ZMod p) - 2 * (k : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have h16 : (16 : ZMod p) * (((m - k : ℕ) : ZMod p) ^ 2 * ((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p)) =
          ((2 * k + 1 : ℕ) : ZMod p) ^ 2 * ((4 * k + 1 : ℕ) : ZMod p) * ((4 * k + 3 : ℕ) : ZMod p) := by
        rw [hsub0, hsub1, hsub2]
        push_cast
        have hA : (2 * ((m : ZMod p) - (k : ZMod p))) ^ 2 = (2 * (k : ZMod p) + 1) ^ 2 := by
          linear_combination (2 * (m : ZMod p) - 4 * (k : ZMod p) - 1) * h2m
        have hB : (4 : ZMod p) * (((m : ZMod p) - 2 * (k : ZMod p)) * ((m : ZMod p) - 2 * (k : ZMod p) - 1)) =
            (4 * (k : ZMod p) + 1) * (4 * (k : ZMod p) + 3) := by
          linear_combination (2 * (m : ZMod p) - 8 * (k : ZMod p) - 3) * h2m
        calc (16 : ZMod p) * (((m : ZMod p) - (k : ZMod p)) ^ 2 *
              ((m : ZMod p) - 2 * (k : ZMod p)) * ((m : ZMod p) - 2 * (k : ZMod p) - 1))
            = (2 * ((m : ZMod p) - (k : ZMod p))) ^ 2 *
                (4 * (((m : ZMod p) - 2 * (k : ZMod p)) * ((m : ZMod p) - 2 * (k : ZMod p) - 1))) := by ring
          _ = (2 * (k : ZMod p) + 1) ^ 2 * ((4 * (k : ZMod p) + 1) * (4 * (k : ZMod p) + 3)) := by rw [hA, hB]
          _ = _ := by ring
      have hlhs : ((2 * k + 1 : ℕ) : ZMod p) * (32 * ((k + 1 : ℕ) : ZMod p) ^ 3 *
            ((m.choose (k + 1) ^ 2 * m.choose (2 * (k + 1)) : ℕ) : ZMod p)) =
          16 * (2 * ((k : ZMod p) + 1) ^ 3 * (2 * (k : ZMod p) + 1) *
            ((m.choose (k + 1) : ZMod p) ^ 2 * (m.choose (2 * (k + 1)) : ZMod p))) := by
        push_cast; ring
      rw [hlhs, hc]
      have hrhs : 16 * (((m - k : ℕ) : ZMod p) ^ 2 * ((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p) *
            ((m.choose k : ZMod p) ^ 2 * (m.choose (2 * k) : ZMod p))) =
          (16 * (((m - k : ℕ) : ZMod p) ^ 2 * ((m - 2 * k : ℕ) : ZMod p) * ((m - 2 * k - 1 : ℕ) : ZMod p))) *
            ((m.choose k ^ 2 * m.choose (2 * k) : ℕ) : ZMod p) := by
        push_cast; ring
      rw [hrhs, h16]
      ring
    have h2k1_ne : ((2 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact mul_left_cancel₀ h2k1_ne hcast
  · by_cases hkeq : k = d
    · subst hkeq
      have hzero : (Gpoly p).coeff (d + 1) = 0 := by
        rw [Gpoly_coeff, ← hm_def]
        have hz : m.choose (2 * (d + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero]
      rw [hzero, mul_zero]
      have hprod0 : ((4 * d + 1 : ℕ) : ZMod p) * ((4 * d + 3 : ℕ) : ZMod p) = 0 := by
        have hcase : 4 * d + 1 = p ∨ 4 * d + 3 = p := by omega
        rcases hcase with h | h
        · rw [h, ZMod.natCast_self, zero_mul]
        · rw [h, ZMod.natCast_self, mul_zero]
      rw [hprod0, zero_mul, zero_mul]
    · have hgt : d < k := by omega
      have h1 : (Gpoly p).coeff (k + 1) = 0 := by
        rw [Gpoly_coeff, ← hm_def]
        have hz : m.choose (2 * (k + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero]
      have h2 : (Gpoly p).coeff k = 0 := by
        rw [Gpoly_coeff, ← hm_def]
        have hz : m.choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, mul_zero, Nat.cast_zero]
      rw [h1, h2, mul_zero, mul_zero]

private lemma Fpoly_ode {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hodd : Odd p) :
    let F := Fpoly p
    16 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative F) +
      16 * (1 - 2 * Polynomial.X) * Polynomial.derivative F - 3 * F = 0 := by
  intro F
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero]
  have h1 : (16 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative F)).coeff k =
      (16 * (Polynomial.X * Polynomial.derivative (Polynomial.derivative F)) -
        16 * (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative F))).coeff k := by
    congr 1; ring
  have h2 : (16 * (1 - 2 * Polynomial.X) * Polynomial.derivative F).coeff k =
      (16 * Polynomial.derivative F - 32 * (Polynomial.X * Polynomial.derivative F)).coeff k := by
    congr 1; ring
  rw [h1, h2]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_mul']
  have hrec := Fpoly_coeff_recurrence hp3 hodd k
  cases k with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, Nat.cast_zero, zero_add,
      Nat.cast_one, mul_zero, sub_zero, Nat.not_le_of_lt (by decide : 0 < 2), ↓reduceIte] at hrec ⊢
    linear_combination hrec
  | succ k =>
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, zero_add, Nat.cast_one,
        Nat.not_le_of_lt (by decide : 1 < 2), ↓reduceIte] at hrec ⊢
      push_cast at hrec ⊢
      linear_combination hrec
    | succ k =>
      have hle : 2 ≤ k + 1 + 1 := by omega
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hle, ↓reduceIte,
        show k + 1 + 1 - 2 = k by omega]
      push_cast at hrec ⊢
      linear_combination hrec

private lemma Gpoly_ode {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hodd : Odd p) :
    let G := Gpoly p
    let G1 := Polynomial.derivative G
    let G2 := Polynomial.derivative G1
    let G3 := Polynomial.derivative G2
    32 * Polynomial.X ^ 2 * (1 - Polynomial.X) * G3 +
      48 * Polynomial.X * (2 - 3 * Polynomial.X) * G2 +
      (32 - 102 * Polynomial.X) * G1 - 3 * G = 0 := by
  intro G G1 G2 G3
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero]
  have h1 : (32 * Polynomial.X ^ 2 * (1 - Polynomial.X) * G3).coeff k =
      (32 * (Polynomial.X ^ 2 * G3) - 32 * (Polynomial.X ^ 3 * G3)).coeff k := by
    congr 1; ring
  have h2 : (48 * Polynomial.X * (2 - 3 * Polynomial.X) * G2).coeff k =
      (96 * (Polynomial.X * G2) - 144 * (Polynomial.X ^ 2 * G2)).coeff k := by
    congr 1; ring
  have h3 : ((32 - 102 * Polynomial.X) * G1).coeff k =
      (32 * G1 - 102 * (Polynomial.X * G1)).coeff k := by
    congr 1; ring
  rw [h1, h2, h3]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_mul']
  have hrec := Gpoly_coeff_recurrence hp3 hodd k
  rcases k with _ | _ | _ | k
  · simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, G1, G2,
      Nat.not_le_of_lt (by decide : 0 < 2), Nat.not_le_of_lt (by decide : 0 < 3), ↓reduceIte]
    push_cast at hrec ⊢; linear_combination hrec
  · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, G1, G2,
      Nat.not_le_of_lt (by decide : 1 < 2), Nat.not_le_of_lt (by decide : 1 < 3), ↓reduceIte]
    push_cast at hrec ⊢; linear_combination hrec
  · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, G1, G2, G3,
      le_refl, Nat.not_le_of_lt (by decide : 2 < 3), ↓reduceIte, Nat.sub_self]
    push_cast at hrec ⊢; linear_combination hrec
  · have hle2 : 2 ≤ k + 3 := by omega
    have hle3 : 3 ≤ k + 3 := by omega
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, G1, G2, G3,
      hle2, hle3, ↓reduceIte, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
    push_cast at hrec ⊢; linear_combination hrec

private noncomputable def L3F {R : Type} [CommRing R] (Z : Polynomial R) : Polynomial R :=
  let Z1 := Polynomial.derivative Z
  let Z2 := Polynomial.derivative Z1
  let Z3 := Polynomial.derivative Z2
  16 * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 * Z3 +
    48 * Polynomial.X * (1 - Polynomial.X) * (1 - 2 * Polynomial.X) * Z2 +
    (16 - 108 * Polynomial.X + 108 * Polynomial.X ^ 2) * Z1 +
    (-6 + 12 * Polynomial.X) * Z

private lemma L3F_sq {R : Type} [CommRing R] (F : Polynomial R) :
    let F1 := Polynomial.derivative F
    let F2 := Polynomial.derivative F1
    let E := 16 * Polynomial.X * (1 - Polynomial.X) * F2 + 16 * (1 - 2 * Polynomial.X) * F1 - 3 * F
    L3F (F ^ 2) = 2 * Polynomial.X * (1 - Polynomial.X) * F * Polynomial.derivative E +
      (6 * Polynomial.X * (1 - Polynomial.X) * F1 + 2 * (1 - 2 * Polynomial.X) * F) * E := by
  intro F1 F2 E
  set F3 := Polynomial.derivative F2
  have hZ1 : Polynomial.derivative (F ^ 2) = 2 * F * F1 := by
    rw [sq, Polynomial.derivative_mul]; ring
  have hZ2 : Polynomial.derivative (Polynomial.derivative (F ^ 2)) = 2 * F1 ^ 2 + 2 * F * F2 := by
    rw [hZ1, Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_ofNat, zero_mul, zero_add]; ring
  have hZ3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (F ^ 2))) =
      6 * F1 * F2 + 2 * F * F3 := by
    rw [hZ2, map_add, sq, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_ofNat, zero_mul, zero_add]; ring
  have hE1 : Polynomial.derivative E =
      16 * Polynomial.X * (1 - Polynomial.X) * F3 +
        32 * (1 - 2 * Polynomial.X) * F2 - 35 * F1 := by
    dsimp [E]
    simp only [map_sub, map_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, Polynomial.derivative_one, zero_mul, zero_add, mul_one,
      zero_sub, mul_neg]
    ring
  dsimp only [L3F]
  rw [hZ3, hZ2, hZ1, hE1]
  dsimp only [E]
  ring

private lemma L3F_comp {R : Type} [CommRing R] (G : Polynomial R) :
    let u : Polynomial R := 4 * Polynomial.X * (1 - Polynomial.X)
    let G1 := Polynomial.derivative G
    let G2 := Polynomial.derivative G1
    let G3 := Polynomial.derivative G2
    let L3G := 32 * Polynomial.X ^ 2 * (1 - Polynomial.X) * G3 +
      48 * Polynomial.X * (2 - 3 * Polynomial.X) * G2 +
      (32 - 102 * Polynomial.X) * G1 - 3 * G
    L3F (G.comp u) = (2 - 4 * Polynomial.X) * L3G.comp u := by
  intro u G1 G2 G3 L3G
  have hu1 : Polynomial.derivative u = 4 - 8 * Polynomial.X := by
    dsimp [u]
    simp only [Polynomial.derivative_mul, map_sub, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, Polynomial.derivative_one, zero_mul, zero_add, mul_one,
      zero_sub, mul_neg]
    ring
  have hu2 : Polynomial.derivative (4 - 8 * Polynomial.X : Polynomial R) = -8 := by
    simp only [map_sub, Polynomial.derivative_ofNat, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, zero_sub]
  have hZ1 : Polynomial.derivative (G.comp u) = G1.comp u * (4 - 8 * Polynomial.X) := by
    rw [Polynomial.derivative_comp, hu1]; ring
  have hZ2 : Polynomial.derivative (Polynomial.derivative (G.comp u)) =
      G2.comp u * (4 - 8 * Polynomial.X) ^ 2 + G1.comp u * (-8) := by
    rw [hZ1, Polynomial.derivative_mul, Polynomial.derivative_comp, hu1, hu2]
    ring
  have hZ3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (G.comp u))) =
      G3.comp u * (4 - 8 * Polynomial.X) ^ 3 + G2.comp u * (3 * (4 - 8 * Polynomial.X) * (-8)) := by
    rw [hZ2, map_add, Polynomial.derivative_mul, Polynomial.derivative_comp, hu1,
      sq, Polynomial.derivative_mul, hu2, Polynomial.derivative_mul, Polynomial.derivative_comp, hu1]
    simp only [map_neg, Polynomial.derivative_ofNat, neg_zero, mul_zero, add_zero]
    ring
  dsimp only [L3F, L3G]
  rw [hZ3, hZ2, hZ1]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp]
  dsimp only [u]
  ring

private lemma L3F_coeff_min {p : ℕ} [Fact p.Prime] (Z : Polynomial (ZMod p))
    (n : ℕ) (hn1 : 1 ≤ n) (hlow : ∀ j < n, Z.coeff j = 0) :
    (L3F Z).coeff (n - 1) = 16 * (n : ZMod p) ^ 3 * Z.coeff n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hZ : ∀ j ≤ m, Z.coeff j = 0 := fun j hj => hlow j (by omega)
  have hZ1 : ∀ j, j < m → (Polynomial.derivative Z).coeff j = 0 := fun j hj => by
    rw [Polynomial.coeff_derivative, hZ (j + 1) (by omega), zero_mul]
  have hZ2 : ∀ j, j + 1 < m → (Polynomial.derivative (Polynomial.derivative Z)).coeff j = 0 := fun j hj => by
    rw [Polynomial.coeff_derivative, hZ1 (j + 1) (by omega), zero_mul]
  have hZ3 : ∀ j, j + 2 < m →
      (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative Z))).coeff j = 0 := fun j hj => by
    rw [Polynomial.coeff_derivative, hZ2 (j + 1) (by omega), zero_mul]
  set Z1 := Polynomial.derivative Z
  set Z2 := Polynomial.derivative Z1
  set Z3 := Polynomial.derivative Z2
  have hexp : L3F Z =
      16 * (Polynomial.X ^ 2 * Z3) - 32 * (Polynomial.X ^ 3 * Z3) + 16 * (Polynomial.X ^ 4 * Z3) +
      48 * (Polynomial.X * Z2) - 144 * (Polynomial.X ^ 2 * Z2) + 96 * (Polynomial.X ^ 3 * Z2) +
      16 * Z1 - 108 * (Polynomial.X * Z1) + 108 * (Polynomial.X ^ 2 * Z1) -
      6 * Z + 12 * (Polynomial.X * Z) := by
    dsimp only [L3F, Z1, Z2, Z3]; ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow_mul']
  have hZ_m : Z.coeff m = 0 := hZ m le_rfl
  have hXZ : (Polynomial.X * Z).coeff m = 0 := by
    cases m with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ r => rw [Polynomial.coeff_X_mul]; exact hZ r (by omega)
  have hX1Z1 : (Polynomial.X * Z1).coeff m = 0 := by
    cases m with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ r => rw [Polynomial.coeff_X_mul]; exact hZ1 r (by omega)
  have hX2Z1 : (if 2 ≤ m then Z1.coeff (m - 2) else 0) = 0 := by
    split_ifs with h
    · exact hZ1 (m - 2) (by omega)
    · rfl
  have hX2Z2 : (if 2 ≤ m then Z2.coeff (m - 2) else 0) = 0 := by
    split_ifs with h
    · exact hZ2 (m - 2) (by omega)
    · rfl
  have hX3Z2 : (if 3 ≤ m then Z2.coeff (m - 3) else 0) = 0 := by
    split_ifs with h
    · exact hZ2 (m - 3) (by omega)
    · rfl
  have hX3Z3 : (if 3 ≤ m then Z3.coeff (m - 3) else 0) = 0 := by
    split_ifs with h
    · exact hZ3 (m - 3) (by omega)
    · rfl
  have hX4Z3 : (if 4 ≤ m then Z3.coeff (m - 4) else 0) = 0 := by
    split_ifs with h
    · exact hZ3 (m - 4) (by omega)
    · rfl
  have hZ1_val : Z1.coeff m = ((m + 1 : ℕ) : ZMod p) * Z.coeff (m + 1) := by
    rw [Polynomial.coeff_derivative]; push_cast; ring
  have hXZ2_val : (Polynomial.X * Z2).coeff m =
      ((m + 1 : ℕ) : ZMod p) * (m : ZMod p) * Z.coeff (m + 1) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Polynomial.coeff_X_mul]
      simp only [Z2, Z1, Polynomial.coeff_derivative]
      push_cast; ring
  have hX2Z3_val : (if 2 ≤ m then Z3.coeff (m - 2) else 0) =
      ((m + 1 : ℕ) : ZMod p) * (m : ZMod p) * ((m : ZMod p) - 1) * Z.coeff (m + 1) := by
    rcases m with _ | _ | r
    · simp
    · simp
    · rw [if_pos (by omega : 2 ≤ r + 2), show r + 2 - 2 = r by omega]
      simp only [Z3, Z2, Z1, Polynomial.coeff_derivative]
      push_cast; ring
  rw [hX2Z3_val, hX3Z3, hX4Z3, hXZ2_val, hX2Z2, hX3Z2, hZ1_val, hX1Z1, hX2Z1, hZ_m, hXZ]
  push_cast; ring

private lemma Fpoly_sq_eq_Gpoly_comp {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hodd : Odd p) :
    (Fpoly p) ^ 2 = (Gpoly p).comp (4 * Polynomial.X * (1 - Polynomial.X)) := by
  set u : Polynomial (ZMod p) := 4 * Polynomial.X * (1 - Polynomial.X)
  set Z : Polynomial (ZMod p) := (Fpoly p) ^ 2 - (Gpoly p).comp u
  have hL3Z : L3F Z = 0 := by
    have hL3F2 : L3F ((Fpoly p) ^ 2) = 0 := by
      rw [L3F_sq, Fpoly_ode hp3 hodd]
      simp
    have hL3G : L3F ((Gpoly p).comp u) = 0 := by
      rw [L3F_comp, Gpoly_ode hp3 hodd]
      simp
    have hlin : L3F Z = L3F ((Fpoly p) ^ 2) - L3F ((Gpoly p).comp u) := by
      dsimp only [L3F, Z]
      simp only [map_sub]
      ring
    rw [hlin, hL3F2, hL3G, sub_self]
  have hdegZ : Z.natDegree ≤ 2 * (p / 2 / 2) := by
    have hu_deg : u.natDegree ≤ 2 := by dsimp [u]; compute_degree!
    have hF2_deg : ((Fpoly p) ^ 2).natDegree ≤ 2 * (p / 2 / 2) := by
      calc ((Fpoly p) ^ 2).natDegree ≤ 2 * (Fpoly p).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * (p / 2 / 2) := Nat.mul_le_mul_left 2 (Fpoly_natDegree_le p)
    have hGu_deg : ((Gpoly p).comp u).natDegree ≤ 2 * (p / 2 / 2) := by
      calc ((Gpoly p).comp u).natDegree ≤ (Gpoly p).natDegree * u.natDegree := Polynomial.natDegree_comp_le
        _ ≤ (p / 2 / 2) * 2 := Nat.mul_le_mul (Gpoly_natDegree_le p) hu_deg
        _ = 2 * (p / 2 / 2) := Nat.mul_comm _ _
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hF2_deg hGu_deg)
  have hZ0 : Z.coeff 0 = 0 := by
    have hu0 : u.eval 0 = 0 := by simp [u]
    have hF0 : (Fpoly p).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Fpoly_coeff]; simp
    have hG0 : (Gpoly p).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Gpoly_coeff]; simp
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Z, Polynomial.eval_comp, hu0, hF0, hG0]
  have h16ne : (16 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (16 : ZMod p) = ((16 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd
    have hp2 : p ∣ 2 := by
      have : p ∣ 2 ^ 4 := by simpa using hd
      exact (Fact.out : p.Prime).dvd_of_dvd_pow this
    have := Nat.le_of_dvd (by decide) hp2
    omega
  have hcoeff0 : ∀ n : ℕ, Z.coeff n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0; exact hZ0
      · by_cases hbig : 2 * (p / 2 / 2) < n
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegZ hbig)
        · have hmin := L3F_coeff_min Z n (by omega) ih
          rw [hL3Z, Polynomial.coeff_zero] at hmin
          have hn_ne : (n : ZMod p) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff]
            intro hd
            have := Nat.le_of_dvd (by omega) hd
            omega
          have h16n3 : 16 * (n : ZMod p) ^ 3 ≠ 0 := mul_ne_zero h16ne (pow_ne_zero 3 hn_ne)
          exact (mul_eq_zero.mp hmin.symm).resolve_left h16n3
  have hZeq : Z = 0 := Polynomial.ext fun n => by rw [hcoeff0 n, Polynomial.coeff_zero]
  exact sub_eq_zero.mp hZeq

private lemma Fpoly_eval_y0_eq_H {p : ℕ} [Fact p.Prime]
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    let m := p / 2
    let fRev : PowerSeries (Q5 p) := 1 + 4 * PowerSeries.X + PowerSeries.C (2 + Q5.s5) * PowerSeries.X ^ 2
    let y0 : Q5 p := (2 + Q5.s5) * Q5.ofZMod (4 : ZMod p)⁻¹
    (Polynomial.map Q5.ofZMod (Fpoly p)).eval y0 = PowerSeries.coeff m (fRev ^ m) := by
  intro m fRev y0
  have hp11 : 11 ≤ p := inert_ge_11 h20
  have hm : 2 * m + 1 = p := by rcases h20 with h | h | h | h <;> omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h4m : (4 : ZMod p) ^ m = 1 := by
    have : (4 : ZMod p) ^ m = (2 : ZMod p) ^ (p - 1) := by
      rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, show 2 * m = p - 1 by omega]
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4ne
  have h4m_Q5 : (4 : Q5 p) ^ m = 1 := by
    have := congrArg (Q5.ofZMod (p := p)) h4m
    simpa [map_pow, map_ofNat, map_one] using this
  have h4inv_Q5 : (4 : Q5 p) * Q5.ofZMod (4 : ZMod p)⁻¹ = 1 := by
    have := congrArg (Q5.ofZMod (p := p)) h4inv
    simpa [map_mul, map_ofNat, map_one] using this
  -- Expand fRev ^ m = ((1 + 4 X) + C (2 + s5) X ^ 2) ^ m
  have hf_pow : fRev ^ m =
      ∑ k ∈ range (m + 1),
        PowerSeries.C ((2 + Q5.s5 : Q5 p) ^ k * (m.choose k : Q5 p)) *
          PowerSeries.X ^ (2 * k) * (1 + 4 * PowerSeries.X) ^ (m - k) := by
    have hsplit : fRev = PowerSeries.C (2 + Q5.s5) * PowerSeries.X ^ 2 + (1 + 4 * PowerSeries.X) := by
      dsimp [fRev]; ring
    rw [hsplit, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← map_pow, ← pow_mul]
    rw [show (m.choose k : PowerSeries (Q5 p)) = PowerSeries.C (m.choose k : Q5 p) by simp, map_mul]
    ring
  have hlin_pow : ∀ r j : ℕ, PowerSeries.coeff j ((1 + 4 * PowerSeries.X : PowerSeries (Q5 p)) ^ r) =
      (r.choose j : Q5 p) * (4 : Q5 p) ^ j := by
    intro r j
    have hterm : ∀ i : ℕ,
        (4 * PowerSeries.X : PowerSeries (Q5 p)) ^ i * 1 ^ (r - i) * (r.choose i : PowerSeries (Q5 p)) =
          PowerSeries.C ((r.choose i : Q5 p) * (4 : Q5 p) ^ i) * PowerSeries.X ^ i := by
      intro i
      rw [one_pow, mul_one, mul_pow,
        show (4 : PowerSeries (Q5 p)) ^ i = PowerSeries.C ((4 : Q5 p) ^ i) by rw [map_pow, map_ofNat],
        show (r.choose i : PowerSeries (Q5 p)) = PowerSeries.C (r.choose i : Q5 p) by simp,
        map_mul]
      ring
    rw [show (1 + 4 * PowerSeries.X : PowerSeries (Q5 p)) = 4 * PowerSeries.X + 1 by ring, add_pow, map_sum]
    by_cases hj : j ≤ r
    · rw [Finset.sum_eq_single j]
      · rw [hterm j, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
      · intro i _ hne
        rw [hterm i, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro i hi
      simp only [mem_range] at hi
      have hne : j ≠ i := by omega
      rw [hterm i, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]
  rw [hf_pow, map_sum]
  -- Evaluate LHS
  dsimp only [Fpoly]
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  -- Restrict RHS sum from range (m + 1) to range (m / 2 + 1)
  have hrhs_restrict :
      ∑ k ∈ range (m + 1),
        PowerSeries.coeff m (PowerSeries.C ((2 + Q5.s5 : Q5 p) ^ k * (m.choose k : Q5 p)) *
          PowerSeries.X ^ (2 * k) * (1 + 4 * PowerSeries.X) ^ (m - k)) =
      ∑ k ∈ range (m / 2 + 1),
        PowerSeries.coeff m (PowerSeries.C ((2 + Q5.s5 : Q5 p) ^ k * (m.choose k : Q5 p)) *
          PowerSeries.X ^ (2 * k) * (1 + 4 * PowerSeries.X) ^ (m - k)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk1 hk2
    simp only [mem_range] at hk1 hk2
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [hrhs_restrict]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega), hlin_pow]
  have hsymm : (m - k).choose (m - 2 * k) = (m - k).choose k := by
    have := Nat.choose_symm (show k ≤ m - k by omega)
    rwa [show m - k - k = m - 2 * k by omega] at this
  rw [hsymm]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, map_natCast, Nat.cast_mul]
  have h4pow : (4 : Q5 p) ^ (m - 2 * k) = (Q5.ofZMod (4 : ZMod p)⁻¹) ^ (2 * k) := by
    calc (4 : Q5 p) ^ (m - 2 * k)
        = (4 : Q5 p) ^ (m - 2 * k) * ((4 : Q5 p) * Q5.ofZMod (4 : ZMod p)⁻¹) ^ (2 * k) := by
            rw [h4inv_Q5, one_pow, mul_one]
      _ = (4 : Q5 p) ^ ((m - 2 * k) + 2 * k) * (Q5.ofZMod (4 : ZMod p)⁻¹) ^ (2 * k) := by
            rw [mul_pow, pow_add]; ring
      _ = (4 : Q5 p) ^ m * (Q5.ofZMod (4 : ZMod p)⁻¹) ^ (2 * k) := by
            rw [Nat.sub_add_cancel (by omega)]
      _ = (Q5.ofZMod (4 : ZMod p)⁻¹) ^ (2 * k) := by rw [h4m_Q5, one_mul]
  rw [h4pow]
  dsimp only [y0]
  rw [mul_pow, pow_mul, sq]
  ring

private lemma Gpoly_eval_neg_inv_four_eq_zero {p : ℕ} [Fact p.Prime]
    (h20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (Gpoly p).eval (-(4 : ZMod p)⁻¹) = 0 := by
  have hp11 : 11 ≤ p := inert_ge_11 h20
  have hodd : Odd p := inert_odd h20
  let y0 : Q5 p := (2 + Q5.s5) * Q5.ofZMod (4 : ZMod p)⁻¹
  have hF_y0 : (Polynomial.map Q5.ofZMod (Fpoly p)).eval y0 = 0 := by
    rw [Fpoly_eval_y0_eq_H h20]
    exact five_endo_H_eq_zero h20
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h4inv_Q5 : (4 : Q5 p) * Q5.ofZMod (4 : ZMod p)⁻¹ = 1 := by
    have := congrArg (Q5.ofZMod (p := p)) (mul_inv_cancel₀ h4ne)
    simpa [map_mul, map_ofNat, map_one] using this
  have hu_y0 : 4 * y0 * (1 - y0) = Q5.ofZMod (-(4 : ZMod p)⁻¹) := by
    rw [map_neg]
    have h4y0 : 4 * y0 = 2 + Q5.s5 := by
      dsimp only [y0]
      linear_combination (2 + Q5.s5) * h4inv_Q5
    have h4y1 : 4 * (1 - y0) = 2 - Q5.s5 := by linear_combination -h4y0
    have h4prod : 4 * (4 * y0 * (1 - y0)) = -1 := by
      calc 4 * (4 * y0 * (1 - y0)) = (4 * y0) * (4 * (1 - y0)) := by ring
        _ = (2 + Q5.s5) * (2 - Q5.s5) := by rw [h4y0, h4y1]
        _ = 4 - (Q5.s5 (p := p)) ^ 2 := by ring
        _ = -1 := by rw [Q5.s5_sq]; ring
    calc 4 * y0 * (1 - y0) = Q5.ofZMod (4 : ZMod p)⁻¹ * (4 * (4 * y0 * (1 - y0))) := by
          linear_combination -(4 * y0 * (1 - y0)) * h4inv_Q5
      _ = Q5.ofZMod (4 : ZMod p)⁻¹ * (-1) := by rw [h4prod]
      _ = -Q5.ofZMod (4 : ZMod p)⁻¹ := by ring
  have hclausen := congrArg (Polynomial.map (Q5.ofZMod (p := p))) (Fpoly_sq_eq_Gpoly_comp (by omega) hodd)
  have heval := congrArg (Polynomial.eval y0) hclausen
  simp only [Polynomial.map_pow, Polynomial.eval_pow, Polynomial.map_comp, Polynomial.eval_comp,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X] at heval
  rw [hF_y0, zero_pow (by decide), hu_y0, Polynomial.eval_map_apply] at heval
  exact Q5.ofZMod_injective (heval.symm.trans (map_zero _).symm)

end Sec12

section Sec3
open Finset
open scoped BigOperators

/-! ### Section 3: Finite-field character sum helpers and S_D = Sigma + 6 + p * chi(-1) -/

private lemma zmod_ne_zero_of_pos_lt {p : ℕ} [Fact p.Prime] (k : ℕ) (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd hk0 hd
  omega

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_pos_lt 2 (by decide) (by omega)

private lemma zmod_four_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (4 : ZMod p) ≠ 0 := by
  have h2 := zmod_two_ne_zero hp3
  rw [show (4 : ZMod p) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

private lemma zmod_five_ne_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) : (5 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_pos_lt 5 (by decide) (by omega)

private lemma zmod_eight_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (8 : ZMod p) ≠ 0 := by
  rw [show (8 : ZMod p) = 4 * 2 by ring]
  exact mul_ne_zero (zmod_four_ne_zero hp3) (zmod_two_ne_zero hp3)

private lemma zmod_sixteen_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (16 : ZMod p) ≠ 0 := by
  rw [show (16 : ZMod p) = 4 * 4 by ring]
  exact mul_ne_zero (zmod_four_ne_zero hp3) (zmod_four_ne_zero hp3)

private lemma zmod_32_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (32 : ZMod p) ≠ 0 := by
  rw [show (32 : ZMod p) = 16 * 2 by ring]
  exact mul_ne_zero (zmod_sixteen_ne_zero hp3) (zmod_two_ne_zero hp3)

private lemma zmod_64_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (64 : ZMod p) ≠ 0 := by
  rw [show (64 : ZMod p) = 16 * 4 by ring]
  exact mul_ne_zero (zmod_sixteen_ne_zero hp3) (zmod_four_ne_zero hp3)

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private lemma chi_sq_mul {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0) :
    quadraticChar (ZMod p) (a ^ 2 * b) = quadraticChar (ZMod p) b := by
  rw [map_mul, map_pow, quadraticChar_sq_one ha, one_mul]

private lemma chi_cast_eq_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : ZMod p) :
    (quadraticChar (ZMod p) a : ZMod p) = a ^ (p / 2) := by
  by_cases ha : a = 0
  · subst ha
    have hpos : p / 2 ≠ 0 := by omega
    simp [zero_pow hpos]
  · have h := quadraticChar_eq_pow_of_char_ne_two (F := ZMod p) (ringChar_zmod_ne_two hp3) ha
    rw [ZMod.card] at h
    have hsq : (a ^ (p / 2)) ^ 2 = 1 := by
      have hpodd : 2 * (p / 2) = p - 1 := by
        have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := this; omega
      rw [← pow_mul, mul_comm, hpodd]
      exact ZMod.pow_card_sub_one_eq_one ha
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [h, if_pos h1, h1]; simp
    · have hne1 : a ^ (p / 2) ≠ 1 := by
        intro heq
        rw [heq] at hm1
        have h2 : (2 : ZMod p) = 0 := by linear_combination hm1
        exact zmod_two_ne_zero hp3 h2
      rw [h, if_neg hne1, hm1]; simp

private lemma card_sq_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter fun w : ZMod p => w ^ 2 = a).card : ℤ) =
      1 + quadraticChar (ZMod p) a := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  by_cases ha : a = 0
  · subst ha
    have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = 0) = {0} := by
      ext w; simp
    rw [hfilt, Finset.card_singleton, MulChar.map_zero]; norm_num
  · by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact ha hr
      have hne : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        exact mul_ne_zero h2ne hr0 h2r
      have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = a) = {r, -r} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hr, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hfilt, Finset.card_pair hne, hr, ← sq, map_pow, quadraticChar_sq_one hr0]
      norm_num
    · have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = a) = ∅ := by
        ext w
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hw
        exact hsq ⟨w, by rw [← hw, sq]⟩
      rw [hfilt, Finset.card_empty]
      have hchi : quadraticChar (ZMod p) a = -1 := by
        rw [quadraticChar_apply, quadraticCharFun]
        simp [ha, hsq]
      rw [hchi]; norm_num

private lemma card_quad_roots {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b c : ZMod p) (ha : a ≠ 0) :
    ((Finset.univ.filter fun w : ZMod p => a * w ^ 2 + b * w + c = 0).card : ℤ) =
      1 + quadraticChar (ZMod p) (b ^ 2 - 4 * a * c) := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h2ane : 2 * a ≠ 0 := mul_ne_zero h2ne ha
  have h4ane : 4 * a ≠ 0 := mul_ne_zero (zmod_four_ne_zero hp3) ha
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun w => 2 * a * w + b
      invFun := fun u => (u - b) * (2 * a)⁻¹
      left_inv := fun w => by field_simp [h2ane]; ring
      right_inv := fun u => by field_simp [h2ane]; ring }
  have hcard : (Finset.univ.filter fun w : ZMod p => a * w ^ 2 + b * w + c = 0).card =
      (Finset.univ.filter fun u : ZMod p => u ^ 2 = b ^ 2 - 4 * a * c).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      simp only [e, Equiv.coe_fn_mk]
      linear_combination 4 * a * hw
    · intro w1 _ w2 _ h; exact e.injective h
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [mem_filter, mem_univ, true_and]
      have heq : (2 * a * e.symm u + b) ^ 2 = b ^ 2 - 4 * a * c := by
        have h1 : 2 * a * e.symm u + b = u := e.apply_symm_apply u
        rw [h1]; exact hu
      have h4 : 4 * a * (a * (e.symm u) ^ 2 + b * e.symm u + c) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp h4).resolve_left h4ane
  rw [hcard]
  exact card_sq_eq hp3 (b ^ 2 - 4 * a * c)

private lemma sum_chi_sq_sub {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (d : ZMod p) :
    ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 2 - d) =
      if d = 0 then (p - 1 : ℤ) else -1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl]
    have hsum : ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 2 - 0) =
        ∑ u : ZMod p, if u = 0 then (0 : ℤ) else 1 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [sub_zero]
      by_cases hu : u = 0
      · subst hu; simp
      · rw [if_neg hu, map_pow, quadraticChar_sq_one hu]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun u : ZMod p => ¬u = 0).card = p - 1 := by
      have h1 : (Finset.univ.filter fun u : ZMod p => u ≠ 0) = Finset.univ.erase 0 := by
        ext u; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_sub (by omega)]; simp
  · rw [if_neg hd]
    let S : Finset (ZMod p × ZMod p) := Finset.univ.filter fun uv => uv.2 ^ 2 = uv.1 ^ 2 - d
    have hcount1 : (S.card : ℤ) = (p : ℤ) + ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 2 - d) := by
      have hfib' : (S.card : ℤ) =
          ∑ u : ZMod p, ((Finset.univ.filter fun v : ZMod p => v ^ 2 = u ^ 2 - d).card : ℤ) := by
        have h1 : S.card = ∑ u : ZMod p, (Finset.univ.filter fun v : ZMod p => v ^ 2 = u ^ 2 - d).card := by
          simp only [S, Finset.card_filter, Fintype.sum_prod_type]
        exact_mod_cast h1
      rw [hfib']
      simp_rw [card_sq_eq hp3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    have hcount2 : S.card = p - 1 := by
      have hbij : S.card = (Finset.univ.erase (0 : ZMod p)).card := by
        refine Finset.card_bij (fun uv _ => uv.1 + uv.2) ?_ ?_ ?_
        · intro uv huv
          simp only [S, mem_filter, mem_univ, true_and] at huv
          rw [mem_erase]
          refine ⟨?_, mem_univ _⟩
          intro h0
          have hprod : (uv.1 + uv.2) * (uv.1 - uv.2) = d := by linear_combination -huv
          rw [h0, zero_mul] at hprod
          exact hd hprod.symm
        · intro uv1 h1 uv2 h2 heq
          simp only [S, mem_filter, mem_univ, true_and] at h1 h2
          have hp1 : (uv1.1 + uv1.2) * (uv1.1 - uv1.2) = d := by linear_combination -h1
          have hp2 : (uv2.1 + uv2.2) * (uv2.1 - uv2.2) = d := by linear_combination -h2
          have hs0 : uv1.1 + uv1.2 ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hp1; exact hd hp1.symm
          have hdiff : uv1.1 - uv1.2 = uv2.1 - uv2.2 := by
            apply mul_left_cancel₀ hs0
            rw [hp1, heq, hp2]
          have h2u : (2 : ZMod p) * uv1.1 = 2 * uv2.1 := by linear_combination heq + hdiff
          have h2v : (2 : ZMod p) * uv1.2 = 2 * uv2.2 := by linear_combination heq - hdiff
          exact Prod.ext (mul_left_cancel₀ h2ne h2u) (mul_left_cancel₀ h2ne h2v)
        · intro s hs
          rw [mem_erase] at hs
          let u : ZMod p := (s + d * s⁻¹) * (2 : ZMod p)⁻¹
          let v : ZMod p := (s - d * s⁻¹) * (2 : ZMod p)⁻¹
          refine ⟨(u, v), ?_, ?_⟩
          · simp only [S, mem_filter, mem_univ, true_and, u, v]
            field_simp [h2ne, hs.1]; ring
          · dsimp only [u, v]
            have hsum : (s + d * s⁻¹) * (2 : ZMod p)⁻¹ + (s - d * s⁻¹) * (2 : ZMod p)⁻¹ =
                s * (2 * (2 : ZMod p)⁻¹) := by ring
            rw [hsum, mul_inv_cancel₀ h2ne, mul_one]
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have h2 : (S.card : ℤ) = (p : ℤ) - 1 := by
      rw [hcount2, Nat.cast_sub (by omega)]; simp
    linarith

private lemma sum_chi_quad {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b c : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (a * x ^ 2 + b * x + c) =
      if b ^ 2 - 4 * a * c = 0 then (p - 1 : ℤ) * quadraticChar (ZMod p) a
      else -quadraticChar (ZMod p) a := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h2ane : 2 * a ≠ 0 := mul_ne_zero h2ne ha
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => 2 * a * x + b
      invFun := fun u => (u - b) * (2 * a)⁻¹
      left_inv := fun x => by field_simp [h2ane]; ring
      right_inv := fun u => by field_simp [h2ane]; ring }
  have hmul : quadraticChar (ZMod p) a * ∑ x : ZMod p, quadraticChar (ZMod p) (a * x ^ 2 + b * x + c) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 2 - (b ^ 2 - 4 * a * c)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have h4 : (2 : ZMod p) ^ 2 * (a * (a * x ^ 2 + b * x + c)) =
        (e x) ^ 2 - (b ^ 2 - 4 * a * c) := by
      simp only [e, Equiv.coe_fn_mk]; ring
    rw [← map_mul, ← chi_sq_mul h2ne, h4]
  rw [sum_chi_sq_sub hp3] at hmul
  have hsq : quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
    rw [← sq, quadraticChar_sq_one ha]
  have hstep := congrArg (quadraticChar (ZMod p) a * ·) hmul
  rw [← mul_assoc, hsq, one_mul] at hstep
  rw [hstep]
  split_ifs <;> ring

private lemma sum_chi_two_isog {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (A B : ZMod p) (hB : B ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + A * x + B)) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u * (u ^ 2 - 2 * A * u + (A ^ 2 - 4 * B))) := by
  have hLHS : ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + A * x + B)) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (x + B * x⁻¹ + A) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_mul, MulChar.map_zero, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have heq : x * (x ^ 2 + A * x + B) = x ^ 2 * (x + B * x⁻¹ + A) := by
      field_simp [hx0]; ring
    rw [heq, chi_sq_mul hx0]
  rw [hLHS]
  have hfiber : ∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (x + B * x⁻¹ + A) =
      ∑ w : ZMod p,
        (((Finset.univ.erase (0 : ZMod p)).filter fun x => x + B * x⁻¹ = w).card : ℤ) *
          quadraticChar (ZMod p) (w + A) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x + B * x⁻¹)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro w _
    have hcongr : ∑ x ∈ (Finset.univ.erase 0).filter (fun x => x + B * x⁻¹ = w),
        quadraticChar (ZMod p) (x + B * x⁻¹ + A) =
        ∑ _x ∈ (Finset.univ.erase 0).filter (fun x => x + B * x⁻¹ = w),
          quadraticChar (ZMod p) (w + A) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have hcard : ∀ w : ZMod p,
      (((Finset.univ.erase (0 : ZMod p)).filter fun x => x + B * x⁻¹ = w).card : ℤ) =
        1 + quadraticChar (ZMod p) (w ^ 2 - 4 * B) := by
    intro w
    have hset : (Finset.univ.erase (0 : ZMod p)).filter (fun x => x + B * x⁻¹ = w) =
        Finset.univ.filter (fun x => 1 * x ^ 2 + (-w) * x + B = 0) := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hx0, hwx⟩
        have := congrArg (x * ·) hwx
        have hmul : x * (x + B * x⁻¹) = x ^ 2 + B := by field_simp [hx0]
        rw [hmul] at this
        linear_combination this
      · intro hq
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hq; exact hB hq
        refine ⟨hx0, ?_⟩
        field_simp [hx0]
        linear_combination hq
    rw [hset, card_quad_roots hp3 1 (-w) B one_ne_zero]
    congr 2; ring
  simp_rw [hcard, add_mul, one_mul, Finset.sum_add_distrib]
  have hzero : ∑ w : ZMod p, quadraticChar (ZMod p) (w + A) = 0 := by
    let e : ZMod p ≃ ZMod p := Equiv.addRight A
    have h1 : ∑ w : ZMod p, quadraticChar (ZMod p) (w + A) = ∑ u : ZMod p, quadraticChar (ZMod p) u :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1]
    exact quadraticChar_sum_zero (ringChar_zmod_ne_two hp3)
  rw [hzero, zero_add]
  let e : ZMod p ≃ ZMod p := Equiv.addRight A
  refine Fintype.sum_equiv e _ _ (fun w => ?_)
  change quadraticChar (ZMod p) (w ^ 2 - 4 * B) * quadraticChar (ZMod p) (w + A) =
      quadraticChar (ZMod p) ((w + A) * ((w + A) ^ 2 - 2 * A * (w + A) + (A ^ 2 - 4 * B)))
  rw [← map_mul]
  congr 1; ring

private lemma sum_pow_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    ∑ x : ZMod p, x ^ k = if (p - 1) ∣ k then -1 else 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h0 : ∑ x : ZMod p, x ^ k = ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add]
  rw [h0]
  by_cases hd : (p - 1) ∣ k
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    have hall : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * q) =
        ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [hall, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
    simp
  · rw [if_neg hd]
    -- Use a generator g of (ZMod p)ˣ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hg_ne : (g : ZMod p) ^ k ≠ 1 := by
      intro h1
      have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
      have hord : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgu
      have hcard : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      rw [hcard] at hord
      exact hd hord
    have hshift : (g : ZMod p) ^ k * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_erase] at hx ⊢
        exact ⟨mul_ne_zero g.ne_zero hx.1, mem_univ _⟩
      · intro x1 _ x2 _ h; exact mul_left_cancel₀ g.ne_zero h
      · intro y hy
        rw [mem_erase] at hy
        refine ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, ?_, ?_⟩
        · rw [mem_erase]; exact ⟨mul_ne_zero g⁻¹.ne_zero hy.1, mem_univ _⟩
        · rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      · intro x _; rw [mul_pow]
    have hsub : ((g : ZMod p) ^ k - 1) * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg_ne)

/-! ### Binomial expansion of Sigma mod p -/

private def SigmaZ (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ s : ZMod p, ∑ V : ZMod p,
    quadraticChar (ZMod p) (s * (s + 1) * V * (V - 1) * (4 * V + s ^ 2))

private lemma Sigma_mod_p_eq_Gsum {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ((SigmaZ p : ZMod p) - 1) =
      (-1 : ZMod p) ^ (p / 2) *
        ∑ j ∈ range (p / 2 / 2 + 1),
          (((p / 2).choose j ^ 2 * (p / 2).choose (2 * j) : ℕ) : ZMod p) *
            (-(4 : ZMod p)⁻¹) ^ j := by
  set m := p / 2 with hm_def
  set d := m / 2 with hd_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  have hm1 : 1 ≤ m := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h4ne : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp3
  have h4m : (4 : ZMod p) ^ m = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, show 2 * m = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4ne
  -- Cast SigmaZ to ZMod p via Euler's criterion and substitute s = -u
  have hcast : (SigmaZ p : ZMod p) =
      ∑ u : ZMod p, ∑ V : ZMod p,
        u ^ m * (u - 1) ^ m * V ^ m * (V - 1) ^ m * (4 * V + u ^ 2) ^ m := by
    dsimp only [SigmaZ]
    push_cast
    let eneg : ZMod p ≃ ZMod p := Equiv.neg (ZMod p)
    refine Fintype.sum_equiv eneg _ _ (fun s => ?_)
    apply Finset.sum_congr rfl
    intro V _
    rw [chi_cast_eq_pow hp3]
    have hprod : s * (s + 1) * V * (V - 1) * (4 * V + s ^ 2) =
        (-s) * (-s - 1) * V * (V - 1) * (4 * V + (-s) ^ 2) := by ring
    rw [hprod]
    simp only [eneg, Equiv.neg_apply, ← hm_def, mul_pow]
  -- Expand (4 * V + u ^ 2) ^ m
  have hexp : (SigmaZ p : ZMod p) =
      ∑ k ∈ range (m + 1),
        (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
          (∑ V : ZMod p, V ^ (m + k) * (V - 1) ^ m) *
          (∑ u : ZMod p, u ^ (3 * m - 2 * k) * (u - 1) ^ m) := by
    rw [hcast]
    have hinner : ∀ u V : ZMod p,
        u ^ m * (u - 1) ^ m * V ^ m * (V - 1) ^ m * (4 * V + u ^ 2) ^ m =
        ∑ k ∈ range (m + 1),
          (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
            (V ^ (m + k) * (V - 1) ^ m) * (u ^ (3 * m - 2 * k) * (u - 1) ^ m) := by
      intro u V
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [mul_pow, ← pow_mul]
      calc u ^ m * (u - 1) ^ m * V ^ m * (V - 1) ^ m *
            ((4 : ZMod p) ^ k * V ^ k * u ^ (2 * (m - k)) * (m.choose k : ZMod p))
          = (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
              ((V ^ m * V ^ k) * (V - 1) ^ m) * ((u ^ m * u ^ (2 * (m - k))) * (u - 1) ^ m) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, show m + 2 * (m - k) = 3 * m - 2 * k by omega]
    simp_rw [hinner]
    have hswap1 : ∑ u : ZMod p, ∑ V : ZMod p, ∑ k ∈ range (m + 1),
          (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
            (V ^ (m + k) * (V - 1) ^ m) * (u ^ (3 * m - 2 * k) * (u - 1) ^ m) =
        ∑ u : ZMod p, ∑ k ∈ range (m + 1), ∑ V : ZMod p,
          (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
            (V ^ (m + k) * (V - 1) ^ m) * (u ^ (3 * m - 2 * k) * (u - 1) ^ m) := by
      apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Compute V-sum: ∑ V, V^(m+k) * (V - 1)^m = -(-1)^k * C(m, k)
  have hVsum : ∀ k ≤ m,
      ∑ V : ZMod p, V ^ (m + k) * (V - 1) ^ m = -((-1 : ZMod p) ^ k) * (m.choose k : ZMod p) := by
    intro k hk
    have h1 : ∀ V : ZMod p, V ^ (m + k) * (V - 1) ^ m =
        ∑ r ∈ range (m + 1), (m.choose r : ZMod p) * (-1 : ZMod p) ^ (m - r) * V ^ (m + k + r) := by
      intro V
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_add (V) (m + k) r]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single (m - k)]
    · rw [sum_pow_zmod (m + k + (m - k)) (by omega)]
      have hdvd : (p - 1) ∣ (m + k + (m - k)) := by
        rw [show m + k + (m - k) = p - 1 by omega]
      rw [if_pos hdvd, show m - (m - k) = k by omega, Nat.choose_symm hk]
      ring
    · intro r hr hne
      simp only [mem_range] at hr
      rw [sum_pow_zmod (m + k + r) (by omega)]
      have hndvd : ¬((p - 1) ∣ (m + k + r)) := by
        rintro ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; subst h0; omega
        have hq1 : q ≠ 1 := by intro h1; subst h1; omega
        have hq2 : 2 ≤ q := by omega
        have : 2 * (p - 1) ≤ (p - 1) * q := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq2
        omega
      rw [if_neg hndvd, mul_zero]
    · intro hmem; exfalso; apply hmem; simp only [mem_range]; omega
  -- Compute u-sum: ∑ u, u^(3m - 2k) * (u - 1)^m = -(if k = 0 then 1 else 0) - (if m ≤ 2k then C(m, 2*(m-k)) else 0)
  have husum : ∀ k ≤ m,
      ∑ u : ZMod p, u ^ (3 * m - 2 * k) * (u - 1) ^ m =
        -(if k = 0 then (1 : ZMod p) else 0) -
          if m ≤ 2 * k then (m.choose (2 * (m - k)) : ZMod p) else 0 := by
    intro k hk
    have h1 : ∀ u : ZMod p, u ^ (3 * m - 2 * k) * (u - 1) ^ m =
        ∑ r ∈ range (m + 1), (m.choose r : ZMod p) * (-1 : ZMod p) ^ (m - r) * u ^ (3 * m - 2 * k + r) := by
      intro u
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_add u (3 * m - 2 * k) r]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hterm : ∀ r ∈ range (m + 1),
        (m.choose r : ZMod p) * (-1 : ZMod p) ^ (m - r) * ∑ u : ZMod p, u ^ (3 * m - 2 * k + r) =
        (if k = 0 ∧ r = m then (-1 : ZMod p) else 0) +
          (if m ≤ 2 * k ∧ r = 2 * k - m then -(m.choose (2 * (m - k)) : ZMod p) else 0) := by
      intro r hr
      simp only [mem_range] at hr
      rw [sum_pow_zmod (3 * m - 2 * k + r) (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        have hnot2k : ¬(m ≤ 2 * 0) := by omega
        simp only [true_and, hnot2k, false_and, ↓reduceIte, add_zero]
        by_cases hrm : r = m
        · subst hrm
          have hdvd : (p - 1) ∣ (3 * m - 2 * 0 + m) := ⟨2, by omega⟩
          rw [if_pos hdvd, if_pos rfl]; simp
        · have hndvd : ¬((p - 1) ∣ (3 * m - 2 * 0 + r)) := by
            rintro ⟨q, hq⟩
            have hq0 : q ≠ 0 := by intro h0; subst h0; omega
            have hq1 : q ≠ 1 := by intro h1; subst h1; omega
            have hq2 : q ≠ 2 := by intro h2; subst h2; omega
            have hq3 : 3 ≤ q := by omega
            have : 3 * (p - 1) ≤ (p - 1) * q := by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ hq3
            omega
          rw [if_neg hndvd, if_neg hrm, mul_zero]
      · simp only [hk0, false_and, ↓reduceIte, zero_add]
        by_cases hcond : m ≤ 2 * k ∧ r = 2 * k - m
        · rcases hcond with ⟨hle, rfl⟩
          have hdvd : (p - 1) ∣ (3 * m - 2 * k + (2 * k - m)) := ⟨1, by omega⟩
          rw [if_pos hdvd, if_pos ⟨hle, rfl⟩]
          have hsub : m - (2 * k - m) = 2 * (m - k) := by omega
          rw [hsub, pow_mul, neg_one_sq, one_pow, mul_one, ← Nat.choose_symm (show 2 * k - m ≤ m by omega), hsub]
          ring
        · have hndvd : ¬((p - 1) ∣ (3 * m - 2 * k + r)) := by
            rintro ⟨q, hq⟩
            have hq0 : q ≠ 0 := by intro h0; subst h0; omega
            have hq1 : q ≠ 1 := by
              intro h1; subst h1
              exact hcond ⟨by omega, by omega⟩
            have hq2 : 2 ≤ q := by omega
            have : 2 * (p - 1) ≤ (p - 1) * q := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq2
            omega
          rw [if_neg hndvd, if_neg hcond, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hs1 : ∑ r ∈ range (m + 1), (if k = 0 ∧ r = m then (-1 : ZMod p) else 0) =
        -(if k = 0 then (1 : ZMod p) else 0) := by
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, Finset.sum_eq_single m]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exfalso; apply h; simp
      · simp [hk0]
    have hs2 : ∑ r ∈ range (m + 1),
        (if m ≤ 2 * k ∧ r = 2 * k - m then -(m.choose (2 * (m - k)) : ZMod p) else 0) =
        -(if m ≤ 2 * k then (m.choose (2 * (m - k)) : ZMod p) else 0) := by
      by_cases hle : m ≤ 2 * k
      · rw [if_pos hle, Finset.sum_eq_single (2 * k - m)]
        · simp [hle]
        · intro r _ hne; simp [hle, hne]
        · intro h; exfalso; apply h; simp only [mem_range]; omega
      · simp [hle]
    rw [hs1, hs2]; ring
  -- Combine hexp, hVsum, husum
  rw [hexp]
  have hcomb : ∑ k ∈ range (m + 1),
        (m.choose k : ZMod p) * (4 : ZMod p) ^ k *
          (∑ V : ZMod p, V ^ (m + k) * (V - 1) ^ m) *
          (∑ u : ZMod p, u ^ (3 * m - 2 * k) * (u - 1) ^ m) =
      (∑ k ∈ range (m + 1), if k = 0 then (1 : ZMod p) else 0) +
      ∑ k ∈ range (m + 1),
        if m ≤ 2 * k then
          (m.choose k : ZMod p) ^ 2 * (m.choose (2 * (m - k)) : ZMod p) *
            (4 : ZMod p) ^ k * (-1 : ZMod p) ^ k
        else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [hVsum k (by omega), husum k (by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    · by_cases hle : m ≤ 2 * k
      · simp only [hk0, hle, ↓reduceIte, neg_zero, zero_sub, zero_add]
        ring
      · simp [hk0, hle]
  rw [hcomb]
  have h1sum : ∑ k ∈ range (m + 1), (if k = 0 then (1 : ZMod p) else 0) = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp
  rw [h1sum, add_sub_cancel_left]
  -- Reindex k = m - j for j ∈ range (d + 1)
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj _; simp only [mem_range] at hj ⊢; omega
  · intro j1 hj1 _ j2 hj2 _ heq
    simp only [mem_range] at hj1 hj2; omega
  · intro k hk hne
    simp only [mem_range] at hk
    have hle : m ≤ 2 * k := by
      by_contra h; simp [h] at hne
    refine ⟨m - k, by simp only [mem_range]; omega, ?_, by omega⟩
    intro hz
    apply hne
    rw [if_pos hle]
    have h4pow : (4 : ZMod p) ^ k = (4 : ZMod p)⁻¹ ^ (m - k) := by
      calc (4 : ZMod p) ^ k = (4 : ZMod p) ^ k * ((4 : ZMod p) * (4 : ZMod p)⁻¹) ^ (m - k) := by
            rw [h4inv, one_pow, mul_one]
        _ = (4 : ZMod p) ^ (k + (m - k)) * (4 : ZMod p)⁻¹ ^ (m - k) := by rw [mul_pow, pow_add]; ring
        _ = (4 : ZMod p) ^ m * (4 : ZMod p)⁻¹ ^ (m - k) := by rw [Nat.add_sub_of_le (by omega)]
        _ = (4 : ZMod p)⁻¹ ^ (m - k) := by rw [h4m, one_mul]
    have hnegpow : (-1 : ZMod p) ^ k = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ (m - k) := by
      calc (-1 : ZMod p) ^ k = (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ 2) ^ (m - k) := by simp
        _ = (-1 : ZMod p) ^ (k + (m - k)) * (-1 : ZMod p) ^ (m - k) := by
            rw [sq, mul_pow, pow_add]; ring
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ (m - k) := by rw [Nat.add_sub_of_le (by omega)]
    rw [← Nat.choose_symm (show k ≤ m by omega), h4pow, hnegpow]
    have heq0 : (-1 : ZMod p) ^ m *
        (((m.choose (m - k) ^ 2 * m.choose (2 * (m - k)) : ℕ) : ZMod p) * (-(4 : ZMod p)⁻¹) ^ (m - k)) =
        (m.choose (m - k) : ZMod p) ^ 2 * (m.choose (2 * (m - k)) : ZMod p) *
          (4 : ZMod p)⁻¹ ^ (m - k) * ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ (m - k)) := by
      rw [show -(4 : ZMod p)⁻¹ = (-1 : ZMod p) * (4 : ZMod p)⁻¹ by ring, mul_pow]
      push_cast; ring
    rw [← heq0]
    exact hz
  · intro j hj _
    simp only [mem_range] at hj
    have hle : m ≤ 2 * (m - j) := by omega
    rw [if_pos hle, show m - (m - j) = j by omega, Nat.choose_symm (by omega : j ≤ m)]
    have h4pow : (4 : ZMod p) ^ (m - j) = (4 : ZMod p)⁻¹ ^ j := by
      calc (4 : ZMod p) ^ (m - j) = (4 : ZMod p) ^ (m - j) * ((4 : ZMod p) * (4 : ZMod p)⁻¹) ^ j := by
            rw [h4inv, one_pow, mul_one]
        _ = (4 : ZMod p) ^ ((m - j) + j) * (4 : ZMod p)⁻¹ ^ j := by rw [mul_pow, pow_add]; ring
        _ = (4 : ZMod p) ^ m * (4 : ZMod p)⁻¹ ^ j := by rw [Nat.sub_add_cancel (by omega)]
        _ = (4 : ZMod p)⁻¹ ^ j := by rw [h4m, one_mul]
    have hnegpow : (-1 : ZMod p) ^ (m - j) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ j := by
      calc (-1 : ZMod p) ^ (m - j) = (-1 : ZMod p) ^ (m - j) * ((-1 : ZMod p) ^ 2) ^ j := by simp
        _ = (-1 : ZMod p) ^ ((m - j) + j) * (-1 : ZMod p) ^ j := by rw [sq, mul_pow, pow_add]; ring
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ j := by rw [Nat.sub_add_cancel (by omega)]
    rw [h4pow, hnegpow, show -(4 : ZMod p)⁻¹ = (-1 : ZMod p) * (4 : ZMod p)⁻¹ by ring, mul_pow]
    push_cast; ring

/-! ### Character sum chain: S_D = Cross + 1 = Sigma + 6 + p * chi(-1) -/

private def D2f {p : ℕ} (x y : ZMod p) : ZMod p :=
  let xu := (1 + x) * (1 + 2 * x⁻¹)
  let xv := (1 + x) * 2 * x⁻¹
  let yu := (1 + y) * (1 + 2 * y⁻¹)
  let yv := (1 + y) * 2 * y⁻¹
  let A := xu * yu + xv * yv - 1
  let B := xv * yu
  let E := xu * yv
  A ^ 2 - 4 * B * E

private def fzt {p : ℕ} (z t : ZMod p) : ZMod p :=
  (t - 3 - 2 * z) ^ 2 - 8 * (1 + z)

private def lamf {p : ℕ} (x y z : ZMod p) : ZMod p :=
  (1 + x) * (1 + 2 * (1 + z) * x⁻¹) * ((1 + y) * (1 + 2 * (1 + z⁻¹) * y⁻¹))

private def S_D_sum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.univ.erase (0 : ZMod p),
    ∑ y ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (D2f x y)

private def Cross_sum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ t ∈ Finset.univ.erase (0 : ZMod p),
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹)

private def N_lam_card (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.univ.erase (0 : ZMod p),
    ∑ y ∈ Finset.univ.erase (0 : ZMod p),
      (((Finset.univ.erase (0 : ZMod p)).filter fun z => lamf x y z = 1).card : ℤ)

private lemma N_lam_eq_S_D {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    N_lam_card p = ((p : ℤ) - 1) ^ 2 + S_D_sum p - 5 * ((p : ℤ) - 2) := by
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have hneg1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hneg2_ne0 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2ne
  have hneg1_ne_neg2 : (-1 : ZMod p) ≠ -2 := by
    intro h; have : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero this
  -- Pointwise difference for each (x, y) in F_p* x F_p*
  have hdiff : ∀ x ∈ Finset.univ.erase (0 : ZMod p), ∀ y ∈ Finset.univ.erase (0 : ZMod p),
      (((Finset.univ.erase (0 : ZMod p)).filter fun z => lamf x y z = 1).card : ℤ) -
        (1 + quadraticChar (ZMod p) (D2f x y)) =
      if x = -1 ∨ y = -1 then -2
      else if x = -2 ∧ y = -2 then (p : ℤ) - 2
      else if x = -2 ∨ y = -2 then -1
      else 0 := by
    intro x hx y hy
    have hx0 : x ≠ 0 := (mem_erase.mp hx).1
    have hy0 : y ≠ 0 := (mem_erase.mp hy).1
    set xu : ZMod p := (1 + x) * (1 + 2 * x⁻¹)
    set xv : ZMod p := (1 + x) * 2 * x⁻¹
    set yu : ZMod p := (1 + y) * (1 + 2 * y⁻¹)
    set yv : ZMod p := (1 + y) * 2 * y⁻¹
    set A : ZMod p := xu * yu + xv * yv - 1
    set B : ZMod p := xv * yu
    set E : ZMod p := xu * yv
    have hD : D2f x y = A ^ 2 - 4 * B * E := rfl
    have hlam : ∀ z : ZMod p, z ≠ 0 → (lamf x y z = 1 ↔ B * z ^ 2 + A * z + E = 0) := by
      intro z hz0
      have h1 : lamf x y z - 1 = (B * z ^ 2 + A * z + E) * z⁻¹ := by
        dsimp only [lamf, A, B, E, xu, xv, yu, yv]
        field_simp [hx0, hy0, hz0]; ring
      constructor
      · intro hl
        have : (B * z ^ 2 + A * z + E) * z⁻¹ = 0 := by rw [← h1, hl, sub_self]
        exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero hz0)
      · intro hq
        have : lamf x y z - 1 = 0 := by rw [h1, hq, zero_mul]
        exact sub_eq_zero.mp this
    have hxu0 : xu = 0 ↔ x = -1 ∨ x = -2 := by
      dsimp only [xu]
      rw [mul_eq_zero]
      constructor
      · rintro (h1 | h2)
        · left; linear_combination h1
        · right
          have := congrArg (x * ·) h2
          have hm : x * (1 + 2 * x⁻¹) = x + 2 := by field_simp [hx0]
          rw [hm, mul_zero] at this; linear_combination this
      · rintro (rfl | rfl)
        · left; ring
        · right; field_simp [hneg2_ne0]; ring
    have hyu0 : yu = 0 ↔ y = -1 ∨ y = -2 := by
      dsimp only [yu]
      rw [mul_eq_zero]
      constructor
      · rintro (h1 | h2)
        · left; linear_combination h1
        · right
          have := congrArg (y * ·) h2
          have hm : y * (1 + 2 * y⁻¹) = y + 2 := by field_simp [hy0]
          rw [hm, mul_zero] at this; linear_combination this
      · rintro (rfl | rfl)
        · left; ring
        · right; field_simp [hneg2_ne0]; ring
    have hxv0 : xv = 0 ↔ x = -1 := by
      dsimp only [xv]
      constructor
      · intro h
        have h1 : 1 + x = 0 := by
          have : (1 + x) * (2 * x⁻¹) = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero h2ne (inv_ne_zero hx0))
        linear_combination h1
      · rintro rfl; ring
    have hyv0 : yv = 0 ↔ y = -1 := by
      dsimp only [yv]
      constructor
      · intro h
        have h1 : 1 + y = 0 := by
          have : (1 + y) * (2 * y⁻¹) = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero h2ne (inv_ne_zero hy0))
        linear_combination h1
      · rintro rfl; ring
    by_cases h1 : x = -1 ∨ y = -1
    · rw [if_pos h1]
      have hlam0 : ∀ z : ZMod p, lamf x y z = 0 := by
        intro z; rcases h1 with rfl | rfl <;> simp [lamf]
      have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf x y z = 1) = ∅ := by
        ext z; simp [hlam0]
      have hD1 : D2f x y = 1 := by
        rw [hD]; rcases h1 with rfl | rfl
        · have hx1 : xu = 0 := hxu0.2 (Or.inl rfl)
          have hx2 : xv = 0 := hxv0.2 rfl
          simp [A, B, E, hx1, hx2]
        · have hy1 : yu = 0 := hyu0.2 (Or.inl rfl)
          have hy2 : yv = 0 := hyv0.2 rfl
          simp [A, B, E, hy1, hy2]
      rw [hfilt, Finset.card_empty, hD1, map_one]; norm_num
    · rw [if_neg h1]
      push Not at h1
      by_cases h2 : x = -2 ∧ y = -2
      · rw [if_pos h2]
        rcases h2 with ⟨rfl, rfl⟩
        have hlam1 : ∀ z ∈ Finset.univ.erase (0 : ZMod p), lamf (-2 : ZMod p) (-2 : ZMod p) z = 1 := by
          intro z hz
          have hz0 : z ≠ 0 := (mem_erase.mp hz).1
          dsimp only [lamf]; field_simp [hneg2_ne0, hz0]; ring
        have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf (-2 : ZMod p) (-2 : ZMod p) z = 1) =
            Finset.univ.erase 0 := Finset.filter_true_of_mem hlam1
        have hD0 : D2f (-2 : ZMod p) (-2 : ZMod p) = 0 := by
          have hxu : xu = 0 := hxu0.2 (Or.inr rfl)
          have hyu : yu = 0 := hyu0.2 (Or.inr rfl)
          have hxv : xv = 1 := by dsimp only [xv]; field_simp [hneg2_ne0]; ring
          have hyv : yv = 1 := by dsimp only [yv]; field_simp [hneg2_ne0]; ring
          rw [hD]; simp [A, B, E, hxu, hyu, hxv, hyv]
        rw [hfilt, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card,
          Nat.cast_sub (by omega), hD0, MulChar.map_zero]
        simp; ring
      · rw [if_neg h2]
        by_cases h3 : x = -2 ∨ y = -2
        · rw [if_pos h3]
          rcases h3 with rfl | rfl
          · have hy_ne2 : y ≠ -2 := fun h => h2 ⟨rfl, h⟩
            have hxu : xu = 0 := hxu0.2 (Or.inr rfl)
            have hxv : xv ≠ 0 := fun h => h1.1 (hxv0.1 h)
            have hyu : yu ≠ 0 := fun h => by rcases hyu0.1 h with rfl | rfl; exact h1.2 rfl; exact hy_ne2 rfl
            have hB : B ≠ 0 := mul_ne_zero hxv hyu
            have hE : E = 0 := by simp [E, hxu]
            have hDsq : D2f (-2 : ZMod p) y = A ^ 2 := by rw [hD, hE]; ring
            have hset : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf (-2 : ZMod p) y z = 1) =
                (Finset.univ.filter fun z => B * z ^ 2 + A * z + E = 0).erase 0 := by
              ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
              constructor
              · rintro ⟨hz0, hl⟩; exact ⟨hz0, (hlam z hz0).1 hl⟩
              · rintro ⟨hz0, hq⟩; exact ⟨hz0, (hlam z hz0).2 hq⟩
            have h0mem : (0 : ZMod p) ∈ Finset.univ.filter fun z => B * z ^ 2 + A * z + E = 0 := by
              simp [hE]
            rw [hset, Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0mem⟩),
              card_quad_roots hp3 B A E hB, hDsq, hE]
            simp only [mul_zero, sub_zero, Nat.cast_one]
            ring
          · have hx_ne2 : x ≠ -2 := fun h => h2 ⟨h, rfl⟩
            have hyu : yu = 0 := hyu0.2 (Or.inr rfl)
            have hyv : yv ≠ 0 := fun h => h1.2 (hyv0.1 h)
            have hxu : xu ≠ 0 := fun h => by rcases hxu0.1 h with rfl | rfl; exact h1.1 rfl; exact hx_ne2 rfl
            have hB : B = 0 := by simp [B, hyu]
            have hE : E ≠ 0 := mul_ne_zero hxu hyv
            have hDsq : D2f x (-2 : ZMod p) = A ^ 2 := by rw [hD, hB]; ring
            by_cases hA : A = 0
            · have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf x (-2 : ZMod p) z = 1) = ∅ := by
                ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, notMem_empty, iff_false]
                rintro ⟨hz0, hl⟩
                have hq := (hlam z hz0).1 hl
                rw [hB, hA] at hq; simp at hq; exact hE hq
              rw [hfilt, Finset.card_empty, hDsq, hA]; simp
            · have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf x (-2 : ZMod p) z = 1) =
                  {-E * A⁻¹} := by
                ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
                constructor
                · rintro ⟨hz0, hl⟩
                  have hq := (hlam z hz0).1 hl
                  rw [hB, zero_mul, zero_add] at hq
                  apply mul_left_cancel₀ hA
                  calc A * z = -E := by linear_combination hq
                    _ = A * (-E * A⁻¹) := by field_simp [hA]
                · rintro rfl
                  have hz0 : -E * A⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hE) (inv_ne_zero hA)
                  refine ⟨hz0, (hlam _ hz0).2 ?_⟩
                  rw [hB, zero_mul, zero_add]; field_simp [hA]; ring
              rw [hfilt, Finset.card_singleton, hDsq, map_pow, quadraticChar_sq_one hA]; norm_num
        · rw [if_neg h3]
          push Not at h3
          have hxu : xu ≠ 0 := fun h => by rcases hxu0.1 h with rfl | rfl; exact h1.1 rfl; exact h3.1 rfl
          have hxv : xv ≠ 0 := fun h => h1.1 (hxv0.1 h)
          have hyu : yu ≠ 0 := fun h => by rcases hyu0.1 h with rfl | rfl; exact h1.2 rfl; exact h3.2 rfl
          have hyv : yv ≠ 0 := fun h => h1.2 (hyv0.1 h)
          have hB : B ≠ 0 := mul_ne_zero hxv hyu
          have hE : E ≠ 0 := mul_ne_zero hxu hyv
          have hset : (Finset.univ.erase (0 : ZMod p)).filter (fun z => lamf x y z = 1) =
              Finset.univ.filter (fun z => B * z ^ 2 + A * z + E = 0) := by
            ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
            constructor
            · rintro ⟨hz0, hl⟩; exact (hlam z hz0).1 hl
            · intro hq
              have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hq; exact hE hq
              exact ⟨hz0, (hlam z hz0).2 hq⟩
          rw [hset, card_quad_roots hp3 B A E hB, hD]; ring
  -- Sum hdiff over F_p* x F_p*
  have hsum_diff : N_lam_card p - (((p : ℤ) - 1) ^ 2 + S_D_sum p) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (if x = -1 ∨ y = -1 then (-2 : ℤ)
           else if x = -2 ∧ y = -2 then (p : ℤ) - 2
           else if x = -2 ∨ y = -2 then -1
           else 0) := by
    have hcard_star : ((Finset.univ.erase (0 : ZMod p)).card : ℤ) = (p : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card, Nat.cast_sub (by omega)]; simp
    have h1 : ((p : ℤ) - 1) ^ 2 + S_D_sum p =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p),
          ∑ y ∈ Finset.univ.erase (0 : ZMod p), (1 + quadraticChar (ZMod p) (D2f x y)) := by
      dsimp only [S_D_sum]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_star]
      ring
    rw [h1]
    dsimp only [N_lam_card]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    exact hdiff x hx y hy
  -- Evaluate the finite sum of constants!
  have hconst_sum :
      ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (if x = -1 ∨ y = -1 then (-2 : ℤ)
           else if x = -2 ∧ y = -2 then (p : ℤ) - 2
           else if x = -2 ∨ y = -2 then -1
           else 0) = -5 * ((p : ℤ) - 2) := by
    let S : Finset (ZMod p) := Finset.univ.erase 0
    have hScard : (S.card : ℤ) = (p : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card, Nat.cast_sub (by omega)]; simp
    have hm1 : (-1 : ZMod p) ∈ S := mem_erase.mpr ⟨hneg1_ne0, mem_univ _⟩
    have hm2 : (-2 : ZMod p) ∈ S := mem_erase.mpr ⟨hneg2_ne0, mem_univ _⟩
    have hm2' : (-2 : ZMod p) ∈ S.erase (-1) := mem_erase.mpr ⟨hneg1_ne_neg2.symm, hm2⟩
    have hinner : ∀ x ∈ S,
        ∑ y ∈ S,
          (if x = -1 ∨ y = -1 then (-2 : ℤ)
           else if x = -2 ∧ y = -2 then (p : ℤ) - 2
           else if x = -2 ∨ y = -2 then -1
           else 0) =
        if x = -1 then -2 * ((p : ℤ) - 1)
        else if x = -2 then -2 + ((p : ℤ) - 2) - ((p : ℤ) - 3)
        else -3 := by
      intro x hx
      by_cases hx1 : x = -1
      · subst hx1
        simp only [true_or, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, hScard]
        ring
      · rw [if_neg hx1]
        rw [← Finset.add_sum_erase _ _ hm1]
        simp only [or_true, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hm2']
        have hrem_card : (((S.erase (-1)).erase (-2)).card : ℤ) = (p : ℤ) - 3 := by
          rw [Finset.card_erase_of_mem hm2', Finset.card_erase_of_mem hm1]
          have hge : 2 ≤ S.card := by
            have := Finset.card_le_card (show ({-1, -2} : Finset (ZMod p)) ⊆ S by
              intro a ha; simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
            rw [Finset.card_pair hneg1_ne_neg2] at this; exact this
          have : S.card = p - 1 := by
            rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
          omega
        by_cases hx2 : x = -2
        · subst hx2
          rw [if_pos rfl, if_neg (by simp [hneg1_ne_neg2.symm]), if_pos ⟨rfl, rfl⟩]
          have hrem : ∑ y ∈ (S.erase (-1)).erase (-2),
              (if (-2 : ZMod p) = -1 ∨ y = -1 then (-2 : ℤ)
               else if (-2 : ZMod p) = -2 ∧ y = -2 then (p : ℤ) - 2
               else if (-2 : ZMod p) = -2 ∨ y = -2 then -1
               else 0) = ∑ _y ∈ (S.erase (-1)).erase (-2), (-1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro y hy
            have hy2 : y ≠ -2 := (mem_erase.mp hy).1
            have hy1 : y ≠ -1 := (mem_erase.mp (mem_erase.mp hy).2).1
            simp [hneg1_ne_neg2.symm, hy1, hy2]
          rw [hrem, Finset.sum_const, nsmul_eq_mul, hrem_card]; ring
        · rw [if_neg hx2, if_neg (by simp [hx1, hneg1_ne_neg2.symm]),
            if_neg (by simp [hx2]), if_pos (Or.inr rfl)]
          have hrem : ∑ y ∈ (S.erase (-1)).erase (-2),
              (if x = -1 ∨ y = -1 then (-2 : ℤ)
               else if x = -2 ∧ y = -2 then (p : ℤ) - 2
               else if x = -2 ∨ y = -2 then -1
               else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            have hy2 : y ≠ -2 := (mem_erase.mp hy).1
            have hy1 : y ≠ -1 := (mem_erase.mp (mem_erase.mp hy).2).1
            simp [hx1, hx2, hy1, hy2]
          rw [hrem]; ring
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.add_sum_erase _ _ hm1, if_pos rfl]
    rw [← Finset.add_sum_erase _ _ hm2', if_neg hneg1_ne_neg2.symm, if_pos rfl]
    have hrem : ∑ x ∈ (S.erase (-1)).erase (-2),
        (if x = -1 then -2 * ((p : ℤ) - 1)
         else if x = -2 then -2 + ((p : ℤ) - 2) - ((p : ℤ) - 3)
         else (-3 : ℤ)) = ∑ _x ∈ (S.erase (-1)).erase (-2), (-3 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx2 : x ≠ -2 := (mem_erase.mp hx).1
      have hx1 : x ≠ -1 := (mem_erase.mp (mem_erase.mp hx).2).1
      simp [hx1, hx2]
    have hrem_card : (((S.erase (-1)).erase (-2)).card : ℤ) = (p : ℤ) - 3 := by
      rw [Finset.card_erase_of_mem hm2', Finset.card_erase_of_mem hm1]
      have : S.card = p - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      omega
    rw [hrem, Finset.sum_const, nsmul_eq_mul, hrem_card]; ring
  linarith

private lemma N_lam_eq_Cross {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    N_lam_card p = ((p : ℤ) - 1) ^ 2 + Cross_sum p - 5 * ((p : ℤ) - 2) + 1 := by
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hScard : (S.card : ℤ) = (p : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card, Nat.cast_sub (by omega)]; simp
  -- Step 1: Express N_lam_card as sum over z, t in S of (#x) * (#y)
  let fx (z x : ZMod p) : ZMod p := (1 + x) * (1 + 2 * (1 + z) * x⁻¹)
  have hN_zt : N_lam_card p =
      ∑ z ∈ S, ∑ t ∈ S,
        ((S.filter fun x => fx z x = t).card : ℤ) *
          ((S.filter fun y => fx z⁻¹ y = t⁻¹).card : ℤ) := by
    have hprod : ∀ z ∈ S,
        ∑ t ∈ S,
          ((S.filter fun x => fx z x = t).card : ℤ) *
            ((S.filter fun y => fx z⁻¹ y = t⁻¹).card : ℤ) =
        ∑ x ∈ S, ∑ y ∈ S, if lamf x y z = 1 then (1 : ℤ) else 0 := by
      intro z _
      have hlhs :
          ∑ t ∈ S,
            ((S.filter fun x => fx z x = t).card : ℤ) *
              ((S.filter fun y => fx z⁻¹ y = t⁻¹).card : ℤ) =
          ∑ x ∈ S, ∑ y ∈ S,
            ∑ t ∈ S, if fx z x = t ∧ fx z⁻¹ y = t⁻¹ then (1 : ℤ) else 0 := by
        have hstep : ∀ t ∈ S,
            ((S.filter fun x => fx z x = t).card : ℤ) *
              ((S.filter fun y => fx z⁻¹ y = t⁻¹).card : ℤ) =
            ∑ x ∈ S, ∑ y ∈ S, if fx z x = t ∧ fx z⁻¹ y = t⁻¹ then (1 : ℤ) else 0 := by
          intro t _
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          by_cases h1 : fx z x = t <;> by_cases h2 : fx z⁻¹ y = t⁻¹ <;> simp [h1, h2]
        rw [Finset.sum_congr rfl hstep]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
      rw [hlhs]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      by_cases hl : lamf x y z = 1
      · rw [if_pos hl]
        have hxne : fx z x ≠ 0 := by
          intro h0
          have : lamf x y z = fx z x * fx z⁻¹ y := rfl
          rw [h0, zero_mul] at this
          exact one_ne_zero (hl.symm.trans this)
        have hmem : fx z x ∈ S := mem_erase.mpr ⟨hxne, mem_univ _⟩
        rw [Finset.sum_eq_single (fx z x)]
        · have hy : fx z⁻¹ y = (fx z x)⁻¹ := by
            have : fx z x * fx z⁻¹ y = 1 := hl
            apply mul_left_cancel₀ hxne
            rw [this, mul_inv_cancel₀ hxne]
          simp [hy]
        · intro t _ hne; simp [hne.symm]
        · intro h; exact absurd hmem h
      · rw [if_neg hl]
        apply Finset.sum_eq_zero
        intro t ht
        have ht0 : t ≠ 0 := (mem_erase.mp ht).1
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hl
        change fx z x * fx z⁻¹ y = 1
        rw [h1, h2, mul_inv_cancel₀ ht0]
    rw [Finset.sum_congr rfl hprod]
    dsimp only [N_lam_card]
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    exact Finset.sum_comm
  -- Step 2: Count solutions to fx z x = t
  have hfx_card : ∀ z ∈ S, ∀ t ∈ S, z ≠ -1 →
      ((S.filter fun x => fx z x = t).card : ℤ) = 1 + quadraticChar (ZMod p) (fzt z t) := by
    intro z hz t ht hz1
    have h1z : 1 + z ≠ 0 := fun h => hz1 (by linear_combination h)
    have hset : S.filter (fun x => fx z x = t) =
        Finset.univ.filter (fun x => 1 * x ^ 2 + (3 + 2 * z - t) * x + 2 * (1 + z) = 0) := by
      ext x; simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hx0, hfx⟩
        have h1 : x * (fx z x - t) = 1 * x ^ 2 + (3 + 2 * z - t) * x + 2 * (1 + z) := by
          dsimp only [fx]; field_simp [hx0]; ring
        rw [← h1, hfx, sub_self, mul_zero]
      · intro hq
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hq
          rcases hq with h2 | h1
          · exact h2ne h2
          · exact h1z h1
        refine ⟨hx0, ?_⟩
        have h1 : x * (fx z x - t) = 1 * x ^ 2 + (3 + 2 * z - t) * x + 2 * (1 + z) := by
          dsimp only [fx]; field_simp [hx0]; ring
        rw [hq] at h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx0)
    rw [hset, card_quad_roots hp3 1 (3 + 2 * z - t) (2 * (1 + z)) one_ne_zero]
    congr 2; dsimp only [fzt]; ring
  -- Step 3: Compute ∑_{z, t ∈ S} chi(fzt z t) = 3 - p
  have hSf1 : ∑ z ∈ S, ∑ t ∈ S, quadraticChar (ZMod p) (fzt z t) = 3 - (p : ℤ) := by
    have hm1 : (-1 : ZMod p) ∈ S := mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hneg1_slice : ∑ t ∈ S, quadraticChar (ZMod p) (fzt (-1 : ZMod p) t) = (p : ℤ) - 2 := by
      have h1 : ∀ t ∈ S, quadraticChar (ZMod p) (fzt (-1 : ZMod p) t) = if t = 1 then 0 else 1 := by
        intro t _
        have hf : fzt (-1 : ZMod p) t = (t - 1) ^ 2 := by dsimp only [fzt]; ring
        rw [hf]
        by_cases ht1 : t = 1
        · subst ht1; simp
        · rw [if_neg ht1, map_pow, quadraticChar_sq_one (sub_ne_zero.mpr ht1)]
      rw [Finset.sum_congr rfl h1]
      have h1mem : (1 : ZMod p) ∈ S := mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem, if_pos rfl, zero_add]
      have hrem : ∑ t ∈ S.erase 1, (if t = 1 then (0 : ℤ) else 1) = ∑ _t ∈ S.erase 1, (1 : ℤ) := by
        apply Finset.sum_congr rfl; intro t ht; rw [if_neg (mem_erase.mp ht).1]
      rw [hrem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem h1mem]
      have : S.card = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      omega
    have hother_slice : ∀ z ∈ S.erase (-1),
        ∑ t ∈ S, quadraticChar (ZMod p) (fzt z t) =
          if 2 * z + 1 = 0 then (-1 : ℤ) else -2 := by
      intro z hz
      have hz1 : z ≠ -1 := (mem_erase.mp hz).1
      have h1z : 1 + z ≠ 0 := fun h => hz1 (by linear_combination h)
      have hfull : ∑ t : ZMod p, quadraticChar (ZMod p) (fzt z t) = -1 := by
        have hq : ∀ t : ZMod p, fzt z t = 1 * t ^ 2 + (-2 * (3 + 2 * z)) * t + ((3 + 2 * z) ^ 2 - 8 * (1 + z)) := by
          intro t; dsimp only [fzt]; ring
        simp_rw [hq]
        rw [sum_chi_quad hp3 1 _ _ one_ne_zero]
        have hdisc : (-2 * (3 + 2 * z)) ^ 2 - 4 * 1 * ((3 + 2 * z) ^ 2 - 8 * (1 + z)) = 32 * (1 + z) := by ring
        rw [hdisc]
        have h32 : (32 : ZMod p) ≠ 0 := by
          have : (32 : ZMod p) = 2 ^ 5 := by ring
          rw [this]; exact pow_ne_zero 5 h2ne
        rw [if_neg (mul_ne_zero h32 h1z), map_one]
      have h0 : fzt z 0 = (2 * z + 1) ^ 2 := by dsimp only [fzt]; ring
      have hsplit : ∑ t : ZMod p, quadraticChar (ZMod p) (fzt z t) =
          quadraticChar (ZMod p) (fzt z 0) + ∑ t ∈ S, quadraticChar (ZMod p) (fzt z t) := by
        exact (Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))).symm
      rw [hfull, h0] at hsplit
      by_cases h2z : 2 * z + 1 = 0
      · rw [if_pos h2z]
        rw [h2z, zero_pow (by decide), MulChar.map_zero, zero_add] at hsplit
        linarith
      · rw [if_neg h2z]
        rw [map_pow, quadraticChar_sq_one h2z] at hsplit
        linarith
    rw [hneg1_slice, Finset.sum_congr rfl hother_slice]
    let z0 : ZMod p := -(2 : ZMod p)⁻¹
    have hz0_eq : 2 * z0 + 1 = 0 := by dsimp only [z0]; field_simp [h2ne]; ring
    have hz0_ne0 : z0 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2ne)
    have hz0_ne1 : z0 ≠ -1 := by
      intro h
      have h1 : (2 : ZMod p) * (-1) + 1 = 0 := by rw [← h]; exact hz0_eq
      have : (-1 : ZMod p) = 0 := by linear_combination h1
      exact neg_ne_zero.mpr one_ne_zero this
    have hz0_mem : z0 ∈ S.erase (-1) := mem_erase.mpr ⟨hz0_ne1, mem_erase.mpr ⟨hz0_ne0, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hz0_mem, if_pos hz0_eq]
    have hrem : ∑ z ∈ (S.erase (-1)).erase z0, (if 2 * z + 1 = 0 then (-1 : ℤ) else -2) =
        ∑ _z ∈ (S.erase (-1)).erase z0, (-2 : ℤ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hnez0 : z ≠ z0 := (mem_erase.mp hz).1
      rw [if_neg]
      intro h2z
      apply hnez0
      apply mul_left_cancel₀ h2ne
      linear_combination h2z - hz0_eq
    have hrem_card : (((S.erase (-1)).erase z0).card : ℤ) = (p : ℤ) - 3 := by
      rw [Finset.card_erase_of_mem hz0_mem, Finset.card_erase_of_mem hm1]
      have : S.card = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      omega
    rw [hrem, Finset.sum_const, nsmul_eq_mul, hrem_card]; ring
  have hSf2 : ∑ z ∈ S, ∑ t ∈ S, quadraticChar (ZMod p) (fzt z⁻¹ t⁻¹) = 3 - (p : ℤ) := by
    rw [← hSf1]
    refine Finset.sum_bij (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
    · intro z hz; rw [mem_erase] at hz ⊢; exact ⟨inv_ne_zero hz.1, mem_univ _⟩
    · intro z1 _ z2 _ h; exact inv_injective h
    · intro z hz; rw [mem_erase] at hz; exact ⟨z⁻¹, mem_erase.mpr ⟨inv_ne_zero hz.1, mem_univ _⟩, inv_inv z⟩
    · intro z _
      refine Finset.sum_bij (fun t _ => t⁻¹) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_erase] at ht ⊢; exact ⟨inv_ne_zero ht.1, mem_univ _⟩
      · intro t1 _ t2 _ h; exact inv_injective h
      · intro t ht; rw [mem_erase] at ht; exact ⟨t⁻¹, mem_erase.mpr ⟨inv_ne_zero ht.1, mem_univ _⟩, inv_inv t⟩
      · intro t _; rfl
  -- Step 4: Compare N_lam_card with ∑_{z, t ∈ S} (1 + chi(fzt z t)) * (1 + chi(fzt z⁻¹ t⁻¹))
  have hexpand : ∑ z ∈ S, ∑ t ∈ S,
      (1 + quadraticChar (ZMod p) (fzt z t)) * (1 + quadraticChar (ZMod p) (fzt z⁻¹ t⁻¹)) =
      ((p : ℤ) - 1) ^ 2 + 2 * (3 - (p : ℤ)) + Cross_sum p := by
    have hmul : ∀ z t : ZMod p,
        (1 + quadraticChar (ZMod p) (fzt z t)) * (1 + quadraticChar (ZMod p) (fzt z⁻¹ t⁻¹)) =
        1 + quadraticChar (ZMod p) (fzt z t) + quadraticChar (ZMod p) (fzt z⁻¹ t⁻¹) +
          quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹) := by
      intro z t; rw [map_mul]; ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
    rw [hSf1, hSf2]
    have hCr : ∑ z ∈ S, ∑ t ∈ S, quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹) = Cross_sum p := by
      dsimp only [Cross_sum]; exact Finset.sum_comm
    rw [hCr]; ring
  -- Difference comes ONLY from z = -1!
  have hm1 : (-1 : ZMod p) ∈ S := mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩
  rw [hN_zt, ← Finset.add_sum_erase _ _ hm1]
  rw [← Finset.add_sum_erase _ _ hm1] at hexpand
  have hother_eq :
      ∑ z ∈ S.erase (-1), ∑ t ∈ S,
        ((S.filter fun x => fx z x = t).card : ℤ) *
          ((S.filter fun y => fx z⁻¹ y = t⁻¹).card : ℤ) =
      ∑ z ∈ S.erase (-1), ∑ t ∈ S,
        (1 + quadraticChar (ZMod p) (fzt z t)) * (1 + quadraticChar (ZMod p) (fzt z⁻¹ t⁻¹)) := by
    apply Finset.sum_congr rfl; intro z hz
    have hz1 : z ≠ -1 := (mem_erase.mp hz).1
    have hz0 : z ≠ 0 := (mem_erase.mp (mem_erase.mp hz).2).1
    have hzi_mem : z⁻¹ ∈ S := mem_erase.mpr ⟨inv_ne_zero hz0, mem_univ _⟩
    have hzi1 : z⁻¹ ≠ -1 := by
      intro h; apply hz1
      have := congrArg Inv.inv h; simp at this; exact this
    apply Finset.sum_congr rfl; intro t ht
    have ht0 : t ≠ 0 := (mem_erase.mp ht).1
    have hti_mem : t⁻¹ ∈ S := mem_erase.mpr ⟨inv_ne_zero ht0, mem_univ _⟩
    rw [hfx_card z (mem_erase.mp hz).2 t ht hz1, hfx_card z⁻¹ hzi_mem t⁻¹ hti_mem hzi1]
  -- Evaluate the z = -1 slice on both sides!
  have h1mem : (1 : ZMod p) ∈ S := mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
  have hneg1_actual :
      ∑ t ∈ S,
        ((S.filter fun x => fx (-1 : ZMod p) x = t).card : ℤ) *
          ((S.filter fun y => fx (-1 : ZMod p)⁻¹ y = t⁻¹).card : ℤ) = (p : ℤ) - 2 := by
    rw [inv_neg, inv_one]
    have hterm : ∀ t ∈ S,
        ((S.filter fun x => fx (-1 : ZMod p) x = t).card : ℤ) *
          ((S.filter fun y => fx (-1 : ZMod p) y = t⁻¹).card : ℤ) =
        if t = 1 then 0 else 1 := by
      intro t ht
      have ht0 : t ≠ 0 := (mem_erase.mp ht).1
      have hfx1 : ∀ u : ZMod p, fx (-1 : ZMod p) u = 1 + u := by
        intro u; dsimp only [fx]; ring
      by_cases ht1 : t = 1
      · subst ht1
        have hf : S.filter (fun x => fx (-1 : ZMod p) x = 1) = ∅ := by
          ext x; simp only [S, hfx1, mem_filter, mem_erase, mem_univ, and_true, notMem_empty, iff_false]
          rintro ⟨hx0, h1⟩; exact hx0 (by linear_combination h1)
        rw [if_pos rfl, hf, Finset.card_empty]; simp
      · rw [if_neg ht1]
        have hf1 : S.filter (fun x => fx (-1 : ZMod p) x = t) = {t - 1} := by
          ext x; simp only [S, hfx1, mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
          constructor
          · rintro ⟨_, h⟩; linear_combination h
          · rintro rfl; exact ⟨sub_ne_zero.mpr ht1, by ring⟩
        have hti1 : t⁻¹ ≠ 1 := by
          intro h; apply ht1; have := congrArg Inv.inv h; simp at this; exact this
        have hf2 : S.filter (fun y => fx (-1 : ZMod p) y = t⁻¹) = {t⁻¹ - 1} := by
          ext y; simp only [S, hfx1, mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
          constructor
          · rintro ⟨_, h⟩; linear_combination h
          · rintro rfl; exact ⟨sub_ne_zero.mpr hti1, by ring⟩
        rw [hf1, hf2, Finset.card_singleton, Finset.card_singleton]; norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ h1mem, if_pos rfl, zero_add]
    have hrem : ∑ t ∈ S.erase 1, (if t = 1 then (0 : ℤ) else 1) = ∑ _t ∈ S.erase 1, (1 : ℤ) := by
      apply Finset.sum_congr rfl; intro t ht; rw [if_neg (mem_erase.mp ht).1]
    rw [hrem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem h1mem]
    have : S.card = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  have hneg1_approx :
      ∑ t ∈ S,
        (1 + quadraticChar (ZMod p) (fzt (-1 : ZMod p) t)) *
          (1 + quadraticChar (ZMod p) (fzt (-1 : ZMod p)⁻¹ t⁻¹)) =
      1 + 4 * ((p : ℤ) - 2) := by
    rw [inv_neg, inv_one, ← Finset.add_sum_erase _ _ h1mem]
    have h1 : fzt (-1 : ZMod p) 1 = 0 := by dsimp only [fzt]; ring
    rw [inv_one, h1, MulChar.map_zero]
    have hrem : ∑ t ∈ S.erase 1,
        (1 + quadraticChar (ZMod p) (fzt (-1 : ZMod p) t)) *
          (1 + quadraticChar (ZMod p) (fzt (-1 : ZMod p) t⁻¹)) =
        ∑ _t ∈ S.erase 1, (4 : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht1 : t ≠ 1 := (mem_erase.mp ht).1
      have hti1 : t⁻¹ ≠ 1 := by
        intro h; apply ht1; have := congrArg Inv.inv h; simp at this; exact this
      have hf1 : fzt (-1 : ZMod p) t = (t - 1) ^ 2 := by dsimp only [fzt]; ring
      have hf2 : fzt (-1 : ZMod p) t⁻¹ = (t⁻¹ - 1) ^ 2 := by dsimp only [fzt]; ring
      rw [hf1, hf2, map_pow, map_pow, quadraticChar_sq_one (sub_ne_zero.mpr ht1),
        quadraticChar_sq_one (sub_ne_zero.mpr hti1)]
      norm_num
    rw [hrem, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h1mem]
    have : S.card = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    have hcast : ((S.card - 1 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
    rw [hcast]; ring
  rw [hother_eq, hneg1_actual]
  rw [hneg1_approx] at hexpand
  linarith

private lemma S_D_eq_Cross_add_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    S_D_sum p = Cross_sum p + 1 := by
  have h1 := N_lam_eq_S_D hp11
  have h2 := N_lam_eq_Cross hp11
  linarith

/-! ### Step 3c: Slice identity for every t ∈ F_p \ {0, 1} -/

private def eu (p : ℕ) [Fact p.Prime] (u : ZMod p) : ℤ :=
  ∑ Z : ZMod p, quadraticChar (ZMod p) (Z * (Z - 1) * (Z + u ^ 2))

private lemma Cross_slice_neg_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    (∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (fzt z (-1 : ZMod p) * fzt z⁻¹ (-1 : ZMod p)⁻¹)) +
      2 * quadraticChar (ZMod p) ((-1 : ZMod p) ^ 2 - 6 * (-1) + 1) =
    eu p (((-1 : ZMod p) - 1) ^ 2 * (8 * (-1 : ZMod p))⁻¹) := by
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h4ne : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp3
  have h5ne : (5 : ZMod p) ≠ 0 := zmod_five_ne_zero hp11
  have h16ne : (16 : ZMod p) ≠ 0 := zmod_sixteen_ne_zero hp3
  have h64ne : (64 : ZMod p) ≠ 0 := zmod_64_ne_zero hp3
  rw [inv_neg, inv_one]
  -- Group z ∈ F_p* by s = z + z⁻¹
  have hstep1 : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (fzt z (-1 : ZMod p) * fzt z⁻¹ (-1 : ZMod p)) =
      ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) (2 * (z + z⁻¹) ^ 2 + 6 * (z + z⁻¹) + 5) := by
    apply Finset.sum_congr rfl
    intro z hz
    have hz0 : z ≠ 0 := (mem_erase.mp hz).1
    have h4z : 4 * z ≠ 0 := mul_ne_zero h4ne hz0
    have heq : fzt z (-1 : ZMod p) * fzt z⁻¹ (-1 : ZMod p) =
        (4 : ZMod p) ^ 2 * (2 * (z + z⁻¹) ^ 2 + 6 * (z + z⁻¹) + 5) := by
      dsimp only [fzt]; field_simp [hz0]; ring
    rw [heq, chi_sq_mul h4ne]
  rw [hstep1]
  have hfiber : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (2 * (z + z⁻¹) ^ 2 + 6 * (z + z⁻¹) + 5) =
      ∑ s : ZMod p,
        (1 + quadraticChar (ZMod p) (s ^ 2 - 4)) *
          quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ZMod p => z + z⁻¹)
      (t := Finset.univ) (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl
    intro s _
    have hc : ∑ z ∈ (Finset.univ.erase 0).filter (fun z => z + z⁻¹ = s),
        quadraticChar (ZMod p) (2 * (z + z⁻¹) ^ 2 + 6 * (z + z⁻¹) + 5) =
        ∑ _z ∈ (Finset.univ.erase 0).filter (fun z => z + z⁻¹ = s),
          quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5) := by
      apply Finset.sum_congr rfl; intro z hz; rw [(mem_filter.mp hz).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hset : (Finset.univ.erase (0 : ZMod p)).filter (fun z => z + z⁻¹ = s) =
        Finset.univ.filter (fun z => 1 * z ^ 2 + (-s) * z + 1 = 0) := by
      ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hz0, hs⟩
        have := congrArg (z * ·) hs
        have hm : z * (z + z⁻¹) = z ^ 2 + 1 := by field_simp [hz0]
        rw [hm] at this; linear_combination this
      · intro hq
        have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hq
        refine ⟨hz0, ?_⟩; field_simp [hz0]; linear_combination hq
    rw [hset, card_quad_roots hp3 1 (-s) 1 one_ne_zero]
    congr 2; ring
  rw [hfiber]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  -- Evaluate ∑_s chi(2 s^2 + 6 s + 5) = -chi(2)
  have hquad : ∑ s : ZMod p, quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5) =
      -quadraticChar (ZMod p) 2 := by
    rw [sum_chi_quad hp3 2 6 5 h2ne]
    have hd : (6 : ZMod p) ^ 2 - 4 * 2 * 5 = -4 := by ring
    rw [hd, if_neg (neg_ne_zero.mpr h4ne)]
  have h8 : quadraticChar (ZMod p) ((-1 : ZMod p) ^ 2 - 6 * (-1) + 1) = quadraticChar (ZMod p) 2 := by
    have : (-1 : ZMod p) ^ 2 - 6 * (-1) + 1 = 2 ^ 2 * 2 := by ring
    rw [this, chi_sq_mul h2ne]
  rw [hquad, h8]
  -- Now LHS = chi(2) + ∑_s chi((s^2 - 4)(2 s^2 + 6 s + 5)) = ∑_r chi((1 - 4r)(r^2 - 2r + 2))
  have hstep2 : quadraticChar (ZMod p) 2 +
      ∑ s : ZMod p, quadraticChar (ZMod p) (s ^ 2 - 4) *
        quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5) =
      ∑ r : ZMod p, quadraticChar (ZMod p) ((1 - 4 * r) * (r ^ 2 - 2 * r + 2)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (-2 : ZMod p))]
    have hsm2 : quadraticChar (ZMod p) ((-2 : ZMod p) ^ 2 - 4) *
        quadraticChar (ZMod p) (2 * (-2 : ZMod p) ^ 2 + 6 * (-2) + 5) = 0 := by
      have : (-2 : ZMod p) ^ 2 - 4 = 0 := by ring
      rw [this, MulChar.map_zero, zero_mul]
    rw [hsm2, zero_add]
    symm
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    have hr0 : quadraticChar (ZMod p) ((1 - 4 * (0 : ZMod p)) * ((0 : ZMod p) ^ 2 - 2 * 0 + 2)) =
        quadraticChar (ZMod p) 2 := by congr 1; ring
    rw [hr0]
    congr 1
    refine Finset.sum_bij (fun r _ => -2 + r⁻¹) ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_erase] at hr ⊢
      exact ⟨fun h => inv_ne_zero hr.1 (by linear_combination h), mem_univ _⟩
    · intro r1 _ r2 _ h; exact inv_injective (by linear_combination h)
    · intro s hs
      rw [mem_erase] at hs
      have hs2 : s + 2 ≠ 0 := fun h => hs.1 (by linear_combination h)
      refine ⟨(s + 2)⁻¹, mem_erase.mpr ⟨inv_ne_zero hs2, mem_univ _⟩, ?_⟩
      rw [inv_inv]; ring
    · intro r hr
      have hr0 : r ≠ 0 := (mem_erase.mp hr).1
      rw [← map_mul]
      have hr2 : (r ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hr0)
      have heq : ((-2 + r⁻¹) ^ 2 - 4) * (2 * (-2 + r⁻¹) ^ 2 + 6 * (-2 + r⁻¹) + 5) =
          ((r ^ 2)⁻¹) ^ 2 * ((1 - 4 * r) * (r ^ 2 - 2 * r + 2)) := by
        field_simp [hr0]; ring
      rw [heq, chi_sq_mul hr2]
  have hlin : -quadraticChar (ZMod p) 2 +
      (∑ s : ZMod p, quadraticChar (ZMod p) (s ^ 2 - 4) *
        quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5)) +
      2 * quadraticChar (ZMod p) 2 =
      quadraticChar (ZMod p) 2 +
      ∑ s : ZMod p, quadraticChar (ZMod p) (s ^ 2 - 4) *
        quadraticChar (ZMod p) (2 * s ^ 2 + 6 * s + 5) := by ring
  rw [hlin, hstep2]
  -- Put X = 1 - 4r
  have hstep3 : ∑ r : ZMod p, quadraticChar (ZMod p) ((1 - 4 * r) * (r ^ 2 - 2 * r + 2)) =
      ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 + 6 * X + 25)) := by
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun r => 1 - 4 * r
        invFun := fun X => (1 - X) * (4 : ZMod p)⁻¹
        left_inv := fun r => by field_simp [h4ne]; ring
        right_inv := fun X => by field_simp [h4ne]; ring }
    refine Fintype.sum_equiv e _ _ (fun r => ?_)
    simp only [e, Equiv.coe_fn_mk]
    have heq : (1 - 4 * r) * ((1 - 4 * r) ^ 2 + 6 * (1 - 4 * r) + 25) =
        (4 : ZMod p) ^ 2 * ((1 - 4 * r) * (r ^ 2 - 2 * r + 2)) := by ring
    rw [heq, chi_sq_mul h4ne]
  rw [hstep3]
  -- Apply 2-isogeny with A = 6, B = 25 != 0
  have h25ne : (25 : ZMod p) ≠ 0 := by
    rw [show (25 : ZMod p) = 5 * 5 by ring]
    exact mul_ne_zero h5ne h5ne
  rw [sum_chi_two_isog hp3 6 25 h25ne]
  -- Scale U = 16 * Z
  let e16 : ZMod p ≃ ZMod p :=
    { toFun := fun Z => 16 * Z
      invFun := fun U => U * (16 : ZMod p)⁻¹
      left_inv := fun Z => by field_simp [h16ne]
      right_inv := fun U => by field_simp [h16ne] }
  symm
  dsimp only [eu]
  refine Fintype.sum_equiv e16 _ _ (fun Z => ?_)
  simp only [e16, Equiv.coe_fn_mk]
  have hu : ((-1 : ZMod p) - 1) ^ 2 * (8 * (-1 : ZMod p))⁻¹ = -(2 : ZMod p)⁻¹ := by
    have h8ne : (8 : ZMod p) ≠ 0 := zmod_eight_ne_zero hp3
    field_simp [h8ne, h2ne]; ring
  rw [hu]
  have heq : 16 * Z * ((16 * Z) ^ 2 - 2 * 6 * (16 * Z) + (6 ^ 2 - 4 * 25)) =
      (64 : ZMod p) ^ 2 * (Z * (Z - 1) * (Z + (-(2 : ZMod p)⁻¹) ^ 2)) := by
    field_simp [h2ne]; ring
  rw [heq, chi_sq_mul h64ne]

private lemma Cross_slice_ne_neg_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (t : ZMod p) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    (∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹)) +
      2 * quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) =
    eu p ((t - 1) ^ 2 * (8 * t)⁻¹) := by
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h4ne : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp3
  have h8ne : (8 : ZMod p) ≠ 0 := zmod_eight_ne_zero hp3
  have htm1_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have htp1_ne : t + 1 ≠ 0 := fun h => htm1 (by linear_combination h)
  set u : ZMod p := (t - 1) ^ 2 * (8 * t)⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero 2 htm1_ne) (inv_ne_zero (mul_ne_zero h8ne ht0))
  set a : ZMod p := 2 * (t ^ 2 + 6 * t + 1) * ((t - 1) ^ 2)⁻¹
  let Pw (w : ZMod p) : ZMod p := (w ^ 2 + a * w + 1) * (w ^ 2 - a * t * w + t ^ 2)
  -- Step 1: Relate z-sum to Sw = ∑_w chi(Pw w) via w = (z - t) / (z + 1)
  have hSw : (∑ z ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹)) +
      2 * quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) =
      (∑ w : ZMod p, quadraticChar (ZMod p) (Pw w)) + 1 := by
    have hm1_mem : (-1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm1_mem]
    have hz_m1 : quadraticChar (ZMod p) (fzt (-1 : ZMod p) t * fzt (-1 : ZMod p)⁻¹ t⁻¹) = 1 := by
      rw [inv_neg, inv_one]
      have heq : fzt (-1 : ZMod p) t * fzt (-1 : ZMod p) t⁻¹ = ((t - 1) ^ 2 * t⁻¹) ^ 2 := by
        dsimp only [fzt]; field_simp [ht0]; ring
      rw [heq, map_pow, quadraticChar_sq_one (mul_ne_zero (pow_ne_zero 2 htm1_ne) (inv_ne_zero ht0))]
    rw [hz_m1]
    -- On RHS, peel off w = 1 and w = -t (distinct since t != -1)
    have h1_ne_nt : (1 : ZMod p) ≠ -t := fun h => htm1 (by linear_combination h)
    have hnt_mem : (-t : ZMod p) ∈ Finset.univ.erase (1 : ZMod p) :=
      mem_erase.mpr ⟨h1_ne_nt.symm, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (mem_univ (1 : ZMod p)),
      ← Finset.add_sum_erase _ _ hnt_mem]
    have hPw1 : quadraticChar (ZMod p) (Pw 1) = quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) := by
      have hfac : (2 * (t + 1) ^ 2 * ((t - 1) ^ 2)⁻¹) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2ne (pow_ne_zero 2 htp1_ne)) (inv_ne_zero (pow_ne_zero 2 htm1_ne))
      have heq : Pw 1 = (2 * (t + 1) ^ 2 * ((t - 1) ^ 2)⁻¹) ^ 2 * (t ^ 2 - 6 * t + 1) := by
        dsimp only [Pw, a]; field_simp [htm1_ne]; ring
      rw [heq, chi_sq_mul hfac]
    have hPwnt : quadraticChar (ZMod p) (Pw (-t)) = quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) := by
      have hfac : (2 * t * (t + 1) ^ 2 * ((t - 1) ^ 2)⁻¹) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne ht0) (pow_ne_zero 2 htp1_ne))
          (inv_ne_zero (pow_ne_zero 2 htm1_ne))
      have heq : Pw (-t) = (2 * t * (t + 1) ^ 2 * ((t - 1) ^ 2)⁻¹) ^ 2 * (t ^ 2 - 6 * t + 1) := by
        dsimp only [Pw, a]; field_simp [htm1_ne]; ring
      rw [heq, chi_sq_mul hfac]
    rw [hPw1, hPwnt]
    -- Bijection between z ∈ F_p \ {0, -1} and w ∈ F_p \ {1, -t}: w = (z - t) / (z + 1)
    have hbij : ∑ z ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1),
        quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹) =
        ∑ w ∈ (Finset.univ.erase (1 : ZMod p)).erase (-t),
          quadraticChar (ZMod p) (Pw w) := by
      refine Finset.sum_bij (fun z _ => (z - t) * (z + 1)⁻¹) ?_ ?_ ?_ ?_
      · intro z hz
        have hz1 : z ≠ -1 := (mem_erase.mp hz).1
        have hz0 : z ≠ 0 := (mem_erase.mp (mem_erase.mp hz).2).1
        have hzp1 : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
        rw [mem_erase, mem_erase]
        refine ⟨?_, ?_, mem_univ _⟩
        · intro heq
          have hmul := congrArg (· * (z + 1)) heq
          rw [inv_mul_cancel_right₀ hzp1] at hmul
          have : z * (1 + t) = 0 := by linear_combination hmul
          exact mul_ne_zero hz0 (by rwa [add_comm] : 1 + t ≠ 0) this
        · intro heq
          have hmul := congrArg (· * (z + 1)) heq
          rw [inv_mul_cancel_right₀ hzp1, one_mul] at hmul
          exact htp1_ne (by linear_combination -hmul)
      · intro z1 hz1 z2 hz2 heq
        have hz1p : z1 + 1 ≠ 0 := fun h => (mem_erase.mp hz1).1 (by linear_combination h)
        have hz2p : z2 + 1 ≠ 0 := fun h => (mem_erase.mp hz2).1 (by linear_combination h)
        have hcross : (z1 - t) * (z2 + 1) = (z2 - t) * (z1 + 1) := by
          have := congrArg (· * ((z1 + 1) * (z2 + 1))) heq
          field_simp [hz1p, hz2p] at this; linear_combination this
        have : (z1 - z2) * (1 + t) = 0 := by linear_combination hcross
        have h1t : 1 + t ≠ 0 := by rwa [add_comm]
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1t)
      · intro w hw
        have hwnt : w ≠ -t := (mem_erase.mp hw).1
        have hw1 : w ≠ 1 := (mem_erase.mp (mem_erase.mp hw).2).1
        have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        let z : ZMod p := -(w + t) * (w - 1)⁻¹
        have hz0 : z ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (fun h => hwnt (by linear_combination h))) (inv_ne_zero hwm1)
        have hzp1 : z + 1 ≠ 0 := by
          have : z + 1 = -(t + 1) * (w - 1)⁻¹ := by dsimp only [z]; field_simp [hwm1]; ring
          rw [this]; exact mul_ne_zero (neg_ne_zero.mpr htp1_ne) (inv_ne_zero hwm1)
        have hz1 : z ≠ -1 := fun h => hzp1 (by linear_combination h)
        refine ⟨z, mem_erase.mpr ⟨hz1, mem_erase.mpr ⟨hz0, mem_univ _⟩⟩, ?_⟩
        have hnum : z - t = -w * (t + 1) * (w - 1)⁻¹ := by dsimp only [z]; field_simp [hwm1]; ring
        have hden : z + 1 = -(t + 1) * (w - 1)⁻¹ := by dsimp only [z]; field_simp [hwm1]; ring
        rw [hnum, hden]; field_simp [hwm1, htp1_ne]
      · intro z hz
        have hz1 : z ≠ -1 := (mem_erase.mp hz).1
        have hz0 : z ≠ 0 := (mem_erase.mp (mem_erase.mp hz).2).1
        have hzp1 : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
        have hfac : ((t - 1) ^ 2 * (z + 1) ^ 2 * (z * t * (t + 1) ^ 2)⁻¹) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 htm1_ne) (pow_ne_zero 2 hzp1))
            (inv_ne_zero (mul_ne_zero (mul_ne_zero hz0 ht0) (pow_ne_zero 2 htp1_ne)))
        have heq : fzt z t * fzt z⁻¹ t⁻¹ =
            ((t - 1) ^ 2 * (z + 1) ^ 2 * (z * t * (t + 1) ^ 2)⁻¹) ^ 2 * Pw ((z - t) * (z + 1)⁻¹) := by
          dsimp only [fzt, Pw, a]
          field_simp [hz0, ht0, hzp1, htm1_ne, htp1_ne]; ring
        rw [heq, chi_sq_mul hfac]
    rw [hbij]; ring
  rw [hSw]
  -- Step 2: Mordell substitution Y = w^2 + (pc/2) w + V on Y^2 = Pw(w)
  set pc : ZMod p := a * (1 - t)
  set qc : ZMod p := t ^ 2 + 1 - a ^ 2 * t
  set rc : ZMod p := a * t * (t - 1)
  set sc : ZMod p := t ^ 2
  have hPw_poly : ∀ w : ZMod p, Pw w = w ^ 4 + pc * w ^ 3 + qc * w ^ 2 + rc * w + sc := by
    intro w; dsimp only [Pw, pc, qc, rc, sc]; ring
  let Dw (V : ZMod p) : ZMod p :=
    (pc * V - rc) ^ 2 - 4 * (2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * (V ^ 2 - sc)
  have hMordell : (∑ w : ZMod p, quadraticChar (ZMod p) (Pw w)) + 1 =
      ∑ V : ZMod p, quadraticChar (ZMod p) (Dw V) := by
    -- Count C = {(w, Y) : Y^2 = Pw(w)} in two ways
    let Cset : Finset (ZMod p × ZMod p) := Finset.univ.filter fun wY => wY.2 ^ 2 = Pw wY.1
    have hC1 : (Cset.card : ℤ) = (p : ℤ) + ∑ w : ZMod p, quadraticChar (ZMod p) (Pw w) := by
      have h1 : (Cset.card : ℤ) =
          ∑ w : ZMod p, ((Finset.univ.filter fun Y : ZMod p => Y ^ 2 = Pw w).card : ℤ) := by
        have h : Cset.card = ∑ w : ZMod p, (Finset.univ.filter fun Y : ZMod p => Y ^ 2 = Pw w).card := by
          simp only [Cset, Finset.card_filter, Fintype.sum_prod_type]
        exact_mod_cast h
      rw [h1]
      simp_rw [card_sq_eq hp3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    -- Parameterize Y = w^2 + (pc/2) w + V => (2V - qc + pc^2/4) w^2 + (pc V - rc) w + (V^2 - sc) = 0
    have hC2 : (Cset.card : ℤ) =
        ∑ V : ZMod p,
          ((Finset.univ.filter fun w : ZMod p =>
            (2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 + (pc * V - rc) * w + (V ^ 2 - sc) = 0).card : ℤ) := by
      let eV : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
        { toFun := fun wY => (wY.1, wY.2 - wY.1 ^ 2 - pc * (2 : ZMod p)⁻¹ * wY.1)
          invFun := fun wV => (wV.1, wV.2 + wV.1 ^ 2 + pc * (2 : ZMod p)⁻¹ * wV.1)
          left_inv := fun ⟨w, Y⟩ => Prod.ext rfl (by ring)
          right_inv := fun ⟨w, V⟩ => Prod.ext rfl (by ring) }
      have hbij : Cset.card =
          (Finset.univ.filter fun wV : ZMod p × ZMod p =>
            (2 * wV.2 - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * wV.1 ^ 2 +
              (pc * wV.2 - rc) * wV.1 + (wV.2 ^ 2 - sc) = 0).card := by
        refine Finset.card_bij (fun wY _ => eV wY) ?_ ?_ ?_
        · intro ⟨w, Y⟩ h
          simp only [Cset, mem_filter, mem_univ, true_and, eV, Equiv.coe_fn_mk] at h ⊢
          rw [hPw_poly] at h
          have hid : (Y - w ^ 2 - pc * (2 : ZMod p)⁻¹ * w) ^ 2 - sc +
              (pc * (Y - w ^ 2 - pc * (2 : ZMod p)⁻¹ * w) - rc) * w +
              (2 * (Y - w ^ 2 - pc * (2 : ZMod p)⁻¹ * w) - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 =
              Y ^ 2 - (w ^ 4 + pc * w ^ 3 + qc * w ^ 2 + rc * w + sc) := by
            field_simp [h2ne, h4ne]; ring
          linear_combination hid + h
        · intro x1 _ x2 _ h; exact eV.injective h
        · intro ⟨w, V⟩ h
          simp only [mem_filter, mem_univ, true_and] at h
          refine ⟨eV.symm (w, V), ?_, eV.apply_symm_apply (w, V)⟩
          simp only [Cset, mem_filter, mem_univ, true_and, eV, Equiv.coe_fn_symm_mk]
          rw [hPw_poly]
          have hid : (V + w ^ 2 + pc * (2 : ZMod p)⁻¹ * w) ^ 2 -
              (w ^ 4 + pc * w ^ 3 + qc * w ^ 2 + rc * w + sc) =
              (2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 + (pc * V - rc) * w + (V ^ 2 - sc) := by
            field_simp [h2ne, h4ne]; ring
          linear_combination hid + h
      have hsum : (Finset.univ.filter fun wV : ZMod p × ZMod p =>
            (2 * wV.2 - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * wV.1 ^ 2 +
              (pc * wV.2 - rc) * wV.1 + (wV.2 ^ 2 - sc) = 0).card =
          ∑ V : ZMod p,
            (Finset.univ.filter fun w : ZMod p =>
              (2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 + (pc * V - rc) * w + (V ^ 2 - sc) = 0).card := by
        simp only [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_comm
      rw [hbij, hsum, Nat.cast_sum]
    set V0 : ZMod p := (qc - pc ^ 2 * (4 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹
    have hV0_zero : 2 * V0 - qc + pc ^ 2 * (4 : ZMod p)⁻¹ = 0 := by
      dsimp only [V0]; field_simp [h2ne]; ring
    have hV0_term :
        ((Finset.univ.filter fun w : ZMod p =>
          (2 * V0 - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 + (pc * V0 - rc) * w + (V0 ^ 2 - sc) = 0).card : ℤ) =
        quadraticChar (ZMod p) (Dw V0) := by
      have hDwV0 : Dw V0 = (pc * V0 - rc) ^ 2 := by dsimp only [Dw]; rw [hV0_zero]; ring
      rw [hV0_zero, hDwV0]
      by_cases hc1 : pc * V0 - rc = 0
      · rw [hc1, zero_pow (by decide), MulChar.map_zero]
        -- Show V0^2 - sc != 0!
        have hV0t : 2 * (V0 + t) = -16 * t * (t + 1) ^ 4 * ((t - 1) ^ 4)⁻¹ := by
          dsimp only [V0, qc, pc, a]
          field_simp [h2ne, h4ne, htm1_ne]; ring
        have h16ne : (16 : ZMod p) ≠ 0 := zmod_sixteen_ne_zero hp3
        have hV0t_ne : V0 + t ≠ 0 := by
          intro h0
          have : 2 * (V0 + t) = 0 := by rw [h0, mul_zero]
          rw [hV0t] at this
          have hnz : -16 * t * (t + 1) ^ 4 * ((t - 1) ^ 4)⁻¹ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16ne) ht0) (pow_ne_zero 4 htp1_ne))
              (inv_ne_zero (pow_ne_zero 4 htm1_ne))
          exact hnz this
        have hc1_fac : pc * V0 - rc = pc * (V0 + t) := by dsimp only [pc, rc]; ring
        have hpc0 : pc = 0 := (mul_eq_zero.mp (hc1_fac.symm.trans hc1)).resolve_right hV0t_ne
        have ha0 : a = 0 := (mul_eq_zero.mp hpc0).resolve_right (sub_ne_zero.mpr ht1.symm)
        have hc0_ne : V0 ^ 2 - sc ≠ 0 := by
          have hval : V0 ^ 2 - sc = ((t ^ 2 - 1) * (2 : ZMod p)⁻¹) ^ 2 := by
            dsimp only [V0, sc, qc, pc]; rw [ha0]; field_simp [h2ne]; ring
          rw [hval]
          have ht2 : t ^ 2 - 1 ≠ 0 := by
            rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
            exact mul_ne_zero htm1_ne htp1_ne
          exact pow_ne_zero 2 (mul_ne_zero ht2 (inv_ne_zero h2ne))
        have hfilt : (Finset.univ.filter fun w : ZMod p =>
            0 * w ^ 2 + 0 * w + (V0 ^ 2 - sc) = 0) = ∅ := by
          ext w; simp [hc0_ne]
        rw [hfilt, Finset.card_empty]; simp
      · have hfilt : (Finset.univ.filter fun w : ZMod p =>
            0 * w ^ 2 + (pc * V0 - rc) * w + (V0 ^ 2 - sc) = 0) =
            {-(V0 ^ 2 - sc) * (pc * V0 - rc)⁻¹} := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, zero_mul, zero_add]
          constructor
          · intro h
            apply mul_left_cancel₀ hc1
            calc (pc * V0 - rc) * w = -(V0 ^ 2 - sc) := by linear_combination h
              _ = (pc * V0 - rc) * (-(V0 ^ 2 - sc) * (pc * V0 - rc)⁻¹) := by
                  rw [mul_comm (-(V0 ^ 2 - sc)), ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
          · rintro rfl
            rw [mul_comm (-(V0 ^ 2 - sc)), ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]; ring
        rw [hfilt, Finset.card_singleton, map_pow, quadraticChar_sq_one hc1]; norm_num
    rw [← Finset.add_sum_erase _ _ (mem_univ V0)] at hC2
    rw [hV0_term] at hC2
    have hother : ∑ V ∈ Finset.univ.erase V0,
        ((Finset.univ.filter fun w : ZMod p =>
          (2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹) * w ^ 2 + (pc * V - rc) * w + (V ^ 2 - sc) = 0).card : ℤ) =
        ∑ V ∈ Finset.univ.erase V0, (1 + quadraticChar (ZMod p) (Dw V)) := by
      apply Finset.sum_congr rfl
      intro V hV
      have hne : V ≠ V0 := (mem_erase.mp hV).1
      have ha_ne : 2 * V - qc + pc ^ 2 * (4 : ZMod p)⁻¹ ≠ 0 := by
        intro h0
        apply hne
        have : 2 * (V - V0) = 0 := by linear_combination h0 - hV0_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
      exact card_quad_roots hp3 _ _ _ ha_ne
    rw [hother, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (mem_univ V0),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hC2
    have hVsum : quadraticChar (ZMod p) (Dw V0) +
        ∑ V ∈ Finset.univ.erase V0, quadraticChar (ZMod p) (Dw V) =
        ∑ V : ZMod p, quadraticChar (ZMod p) (Dw V) :=
      Finset.add_sum_erase Finset.univ (fun V => quadraticChar (ZMod p) (Dw V)) (mem_univ V0)
    have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hpm1] at hC2
    linarith
  rw [hMordell]
  -- Step 3: Factor Dw(V) and substitute V + t = ((t + 1)^2 / 2) / Z
  have hDw_fac : ∀ V : ZMod p,
      Dw V = -8 * (V + t) * (V + t - (t + 1) ^ 2 * (2 : ZMod p)⁻¹) *
        (V + t + (t + 1) ^ 2 * (2 * u ^ 2)⁻¹) := by
    intro V
    dsimp only [Dw, pc, qc, rc, sc, a, u]
    field_simp [h2ne, h4ne, h8ne, ht0, htm1_ne]; ring
  dsimp only [eu]
  rw [← Finset.add_sum_erase _ _ (mem_univ (-t : ZMod p))]
  symm
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hV_nt : quadraticChar (ZMod p) (Dw (-t)) = 0 := by rw [hDw_fac]; simp
  have hZ_0 : quadraticChar (ZMod p) ((0 : ZMod p) * (0 - 1) * (0 + u ^ 2)) = 0 := by simp
  rw [hV_nt, hZ_0, zero_add, zero_add]
  refine Finset.sum_bij (fun Z _ => -t + (t + 1) ^ 2 * (2 * Z)⁻¹) ?_ ?_ ?_ ?_
  · intro Z hZ
    have hZ0 : Z ≠ 0 := (mem_erase.mp hZ).1
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro heq
    have h0 : (t + 1) ^ 2 * (2 * Z)⁻¹ = 0 := by linear_combination heq
    exact mul_ne_zero (pow_ne_zero 2 htp1_ne) (inv_ne_zero (mul_ne_zero h2ne hZ0)) h0
  · intro Z1 hZ1 Z2 hZ2 heq
    have hZ10 : Z1 ≠ 0 := (mem_erase.mp hZ1).1
    have hZ20 : Z2 ≠ 0 := (mem_erase.mp hZ2).1
    have h1 : (t + 1) ^ 2 * (2 * Z1)⁻¹ = (t + 1) ^ 2 * (2 * Z2)⁻¹ := by linear_combination heq
    have h2 := mul_left_cancel₀ (pow_ne_zero 2 htp1_ne) h1
    exact mul_left_cancel₀ h2ne (inv_injective h2)
  · intro V hV
    have hVt : V + t ≠ 0 := fun h => (mem_erase.mp hV).1 (by linear_combination h)
    let Z : ZMod p := (t + 1) ^ 2 * (2 * (V + t))⁻¹
    have hZ0 : Z ≠ 0 := mul_ne_zero (pow_ne_zero 2 htp1_ne) (inv_ne_zero (mul_ne_zero h2ne hVt))
    refine ⟨Z, mem_erase.mpr ⟨hZ0, mem_univ _⟩, ?_⟩
    dsimp only [Z]; field_simp [h2ne, hVt, htp1_ne]; ring
  · intro Z hZ
    have hZ0 : Z ≠ 0 := (mem_erase.mp hZ).1
    rw [hDw_fac]
    have hfac : (t + 1) ^ 3 * (u * Z ^ 2)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 htp1_ne) (inv_ne_zero (mul_ne_zero hu0 (pow_ne_zero 2 hZ0)))
    have heq : -8 * (-t + (t + 1) ^ 2 * (2 * Z)⁻¹ + t) *
        (-t + (t + 1) ^ 2 * (2 * Z)⁻¹ + t - (t + 1) ^ 2 * (2 : ZMod p)⁻¹) *
        (-t + (t + 1) ^ 2 * (2 * Z)⁻¹ + t + (t + 1) ^ 2 * (2 * u ^ 2)⁻¹) =
        ((t + 1) ^ 3 * (u * Z ^ 2)⁻¹) ^ 2 * (Z * (Z - 1) * (Z + u ^ 2)) := by
      field_simp [h2ne, hZ0, hu0]; ring
    rw [heq, chi_sq_mul hfac]

/-! ### Step 3d: Sum over t to get Cross = Sigma + 5 + p * chi(-1) -/

private lemma Cross_eq_Sigma {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    Cross_sum p = SigmaZ p + 5 + (p : ℤ) * quadraticChar (ZMod p) (-1) := by
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have h4ne : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp3
  have h8ne : (8 : ZMod p) ≠ 0 := zmod_eight_ne_zero hp3
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have h1mem : (1 : ZMod p) ∈ S := mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
  dsimp only [Cross_sum]
  rw [← Finset.add_sum_erase _ _ h1mem]
  -- 1. t = 1 slice = chi(-1) * (p - 3)
  have ht1_slice : ∑ z ∈ S, quadraticChar (ZMod p) (fzt z 1 * fzt z⁻¹ (1 : ZMod p)⁻¹) =
      quadraticChar (ZMod p) (-1) * ((p : ℤ) - 3) := by
    rw [inv_one]
    have hterm : ∀ z ∈ S, quadraticChar (ZMod p) (fzt z 1 * fzt z⁻¹ 1) =
        if z = 1 ∨ z = -1 then 0 else quadraticChar (ZMod p) (-1) := by
      intro z hz
      have hz0 : z ≠ 0 := (mem_erase.mp hz).1
      have heq : fzt z 1 * fzt z⁻¹ 1 = (4 * (z + 1) * (z - 1) * z⁻¹) ^ 2 * (-1) := by
        dsimp only [fzt]; field_simp [hz0]; ring
      rw [heq]
      by_cases h1m1 : z = 1 ∨ z = -1
      · rw [if_pos h1m1]
        rcases h1m1 with rfl | rfl <;> simp
      · rw [if_neg h1m1]
        push Not at h1m1
        have hfac : 4 * (z + 1) * (z - 1) * z⁻¹ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne (fun h => h1m1.2 (by linear_combination h)))
            (sub_ne_zero.mpr h1m1.1)) (inv_ne_zero hz0)
        exact chi_sq_mul hfac
    rw [Finset.sum_congr rfl hterm]
    have h1_ne_m1 : (1 : ZMod p) ≠ -1 := by
      intro h; exact h2ne (by linear_combination h)
    have hm1_mem : (-1 : ZMod p) ∈ S.erase 1 :=
      mem_erase.mpr ⟨h1_ne_m1.symm, mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ h1mem, if_pos (Or.inl rfl), zero_add,
      ← Finset.add_sum_erase _ _ hm1_mem, if_pos (Or.inr rfl), zero_add]
    have hrem : ∑ z ∈ (S.erase 1).erase (-1),
        (if z = 1 ∨ z = -1 then (0 : ℤ) else quadraticChar (ZMod p) (-1)) =
        ∑ _z ∈ (S.erase 1).erase (-1), quadraticChar (ZMod p) (-1) := by
      apply Finset.sum_congr rfl; intro z hz
      have hzm1 : z ≠ -1 := (mem_erase.mp hz).1
      have hz1 : z ≠ 1 := (mem_erase.mp (mem_erase.mp hz).2).1
      simp [hz1, hzm1]
    have hrem_card : (((S.erase 1).erase (-1)).card : ℤ) = (p : ℤ) - 3 := by
      rw [Finset.card_erase_of_mem hm1_mem, Finset.card_erase_of_mem h1mem]
      have : S.card = p - 1 := by rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      omega
    rw [hrem, Finset.sum_const, nsmul_eq_mul, hrem_card]; ring
  rw [ht1_slice]
  -- 2. Combine slice identities for t ∈ S.erase 1
  have hslice_all : ∀ t ∈ S.erase 1,
      ∑ z ∈ S, quadraticChar (ZMod p) (fzt z t * fzt z⁻¹ t⁻¹) =
      eu p ((t - 1) ^ 2 * (8 * t)⁻¹) - 2 * quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) := by
    intro t ht
    have ht1 : t ≠ 1 := (mem_erase.mp ht).1
    have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
    by_cases htm1 : t = -1
    · subst htm1; linarith [Cross_slice_neg_one hp11]
    · linarith [Cross_slice_ne_neg_one hp11 t ht0 ht1 htm1]
  rw [Finset.sum_congr rfl hslice_all, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- 3. Evaluate ∑_{t ∈ S.erase 1} chi(t^2 - 6t + 1) = -2 - chi(-1)
  have hqsum : ∑ t ∈ S.erase 1, quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) =
      -2 - quadraticChar (ZMod p) (-1) := by
    have hfull : ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 2 - 6 * t + 1) = -1 := by
      have hq : ∀ t : ZMod p, t ^ 2 - 6 * t + 1 = 1 * t ^ 2 + (-6) * t + 1 := fun _ => by ring
      simp_rw [hq]
      rw [sum_chi_quad hp3 1 (-6) 1 one_ne_zero]
      have hd : (-6 : ZMod p) ^ 2 - 4 * 1 * 1 = 32 := by ring
      rw [hd]
      have h32 : (32 : ZMod p) ≠ 0 := zmod_32_ne_zero hp3
      rw [if_neg h32, map_one]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase _ _ h1mem] at hfull
    have h0 : (0 : ZMod p) ^ 2 - 6 * 0 + 1 = 1 := by ring
    have h1 : (1 : ZMod p) ^ 2 - 6 * 1 + 1 = 2 ^ 2 * (-1) := by ring
    rw [h0, h1, map_one, chi_sq_mul h2ne] at hfull
    linarith
  rw [hqsum]
  -- 4. Evaluate ∑_{t ∈ S.erase 1} eu((t-1)^2 / (8t)) = 1 + chi(-1) + SigmaZ p
  have heu_sum : ∑ t ∈ S.erase 1, eu p ((t - 1) ^ 2 * (8 * t)⁻¹) =
      1 + quadraticChar (ZMod p) (-1) + SigmaZ p := by
    -- Fiber over u = (t - 1)^2 / (8t) ∈ S
    have hmaps : ∀ t ∈ S.erase 1, (t - 1) ^ 2 * (8 * t)⁻¹ ∈ S := by
      intro t ht
      have ht1 : t ≠ 1 := (mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
      exact mem_erase.mpr ⟨mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
        (inv_ne_zero (mul_ne_zero h8ne ht0)), mem_univ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ u ∈ S,
        ∑ t ∈ (S.erase 1).filter (fun t => (t - 1) ^ 2 * (8 * t)⁻¹ = u),
          eu p ((t - 1) ^ 2 * (8 * t)⁻¹) =
        (1 + quadraticChar (ZMod p) (2 * u * (2 * u + 1))) * eu p u := by
      intro u hu
      have hu0 : u ≠ 0 := (mem_erase.mp hu).1
      have hc : ∑ t ∈ (S.erase 1).filter (fun t => (t - 1) ^ 2 * (8 * t)⁻¹ = u),
          eu p ((t - 1) ^ 2 * (8 * t)⁻¹) =
          ∑ _t ∈ (S.erase 1).filter (fun t => (t - 1) ^ 2 * (8 * t)⁻¹ = u), eu p u := by
        apply Finset.sum_congr rfl; intro t ht; rw [(mem_filter.mp ht).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hset : (S.erase 1).filter (fun t => (t - 1) ^ 2 * (8 * t)⁻¹ = u) =
          Finset.univ.filter (fun t => 1 * t ^ 2 + (-(2 + 8 * u)) * t + 1 = 0) := by
        ext t; simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨_, ht0⟩, heq⟩
          have h8t : 8 * t ≠ 0 := mul_ne_zero h8ne ht0
          have hm := congrArg (· * (8 * t)) heq
          rw [inv_mul_cancel_right₀ h8t] at hm
          linear_combination hm
        · intro hq
          have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hq
          have ht1 : t ≠ 1 := by
            intro h1; subst h1
            have : -8 * u = 0 := by linear_combination hq
            exact mul_ne_zero (neg_ne_zero.mpr h8ne) hu0 this
          refine ⟨⟨ht1, ht0⟩, ?_⟩
          have h8t : 8 * t ≠ 0 := mul_ne_zero h8ne ht0
          field_simp [h8t]; linear_combination hq
      rw [hset, card_quad_roots hp3 1 (-(2 + 8 * u)) 1 one_ne_zero]
      have hd : (-(2 + 8 * u)) ^ 2 - 4 * 1 * 1 = 4 ^ 2 * (2 * u * (2 * u + 1)) := by ring
      rw [hd, chi_sq_mul h4ne]
    rw [Finset.sum_congr rfl hfib]
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    -- Part A: ∑_{u ∈ S} eu(u) = (∑_u eu(u)) - eu(0) = 1 - (-chi(-1)) = 1 + chi(-1)
    have heu0 : eu p 0 = -quadraticChar (ZMod p) (-1) := by
      dsimp only [eu]
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
      simp only [zero_mul, MulChar.map_zero, zero_add, zero_pow (by decide : 2 ≠ 0), add_zero]
      have hterm : ∀ Z ∈ S, quadraticChar (ZMod p) (Z * (Z - 1) * Z) =
          quadraticChar (ZMod p) (Z - 1) := by
        intro Z hZ
        have hZ0 : Z ≠ 0 := (mem_erase.mp hZ).1
        rw [show Z * (Z - 1) * Z = Z ^ 2 * (Z - 1) by ring, chi_sq_mul hZ0]
      rw [Finset.sum_congr rfl hterm]
      have hfull : ∑ Z : ZMod p, quadraticChar (ZMod p) (Z - 1) = 0 := by
        let e : ZMod p ≃ ZMod p := Equiv.subRight (1 : ZMod p)
        have h1 : ∑ Z : ZMod p, quadraticChar (ZMod p) (Z - 1) = ∑ w : ZMod p, quadraticChar (ZMod p) w :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [h1]
        exact quadraticChar_sum_zero (ringChar_zmod_ne_two hp3)
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_sub] at hfull
      linarith
    have heu_all : ∑ u : ZMod p, eu p u = 1 := by
      dsimp only [eu]
      rw [Finset.sum_comm]
      have hinner : ∀ Z : ZMod p,
          ∑ u : ZMod p, quadraticChar (ZMod p) (Z * (Z - 1) * (Z + u ^ 2)) =
          -quadraticChar (ZMod p) (Z * (Z - 1)) := by
        intro Z
        simp_rw [map_mul, ← Finset.mul_sum]
        by_cases hZ0 : Z = 0
        · subst hZ0; simp
        · have hq : ∀ u : ZMod p, Z + u ^ 2 = 1 * u ^ 2 + 0 * u + Z := fun _ => by ring
          simp_rw [hq]
          rw [sum_chi_quad hp3 1 0 Z one_ne_zero]
          have hd : (0 : ZMod p) ^ 2 - 4 * 1 * Z = -(4 * Z) := by ring
          rw [hd, if_neg (neg_ne_zero.mpr (mul_ne_zero h4ne hZ0)), map_one]; ring
      rw [Finset.sum_congr rfl (fun Z _ => hinner Z), Finset.sum_neg_distrib]
      have hqZ : ∀ Z : ZMod p, Z * (Z - 1) = 1 * Z ^ 2 + (-1) * Z + 0 := fun _ => by ring
      simp_rw [hqZ]
      rw [sum_chi_quad hp3 1 (-1) 0 one_ne_zero]
      have hd : (-1 : ZMod p) ^ 2 - 4 * 1 * 0 = 1 := by ring
      rw [hd, if_neg one_ne_zero, map_one]; ring
    have hPartA : ∑ u ∈ S, eu p u = 1 + quadraticChar (ZMod p) (-1) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))] at heu_all
      rw [heu0] at heu_all
      linarith
    -- Part B: ∑_{u ∈ S} chi(2u(2u+1)) * eu(u) = SigmaZ p
    have hPartB : ∑ u ∈ S, quadraticChar (ZMod p) (2 * u * (2 * u + 1)) * eu p u = SigmaZ p := by
      have h0add : ∑ u : ZMod p, quadraticChar (ZMod p) (2 * u * (2 * u + 1)) * eu p u =
          ∑ u ∈ S, quadraticChar (ZMod p) (2 * u * (2 * u + 1)) * eu p u := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
        rw [mul_zero, zero_mul, MulChar.map_zero, zero_mul, zero_add]
      rw [← h0add]
      let e2 : ZMod p ≃ ZMod p :=
        { toFun := fun u => 2 * u
          invFun := fun s => s * (2 : ZMod p)⁻¹
          left_inv := fun u => by field_simp [h2ne]
          right_inv := fun s => by field_simp [h2ne] }
      dsimp only [SigmaZ]
      refine Fintype.sum_equiv e2 _ _ (fun u => ?_)
      dsimp only [eu]
      simp only [e2, Equiv.coe_fn_mk]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro V _
      rw [← map_mul]
      have heq : 2 * u * (2 * u + 1) * (V * (V - 1) * (V + u ^ 2)) =
          ((2 : ZMod p)⁻¹) ^ 2 * (2 * u * (2 * u + 1) * V * (V - 1) * (4 * V + (2 * u) ^ 2)) := by
        field_simp [h2ne]; ring
      rw [heq, chi_sq_mul (inv_ne_zero h2ne)]
    rw [hPartA, hPartB]
  rw [heu_sum]; ring

private lemma S_D_mod_p_eq_Gsum {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    ((S_D_sum p : ZMod p) - 7) =
      (-1 : ZMod p) ^ (p / 2) *
        ∑ j ∈ range (p / 2 / 2 + 1),
          (((p / 2).choose j ^ 2 * (p / 2).choose (2 * j) : ℕ) : ZMod p) *
            (-(4 : ZMod p)⁻¹) ^ j := by
  have h1 : S_D_sum p = SigmaZ p + 6 + (p : ℤ) * quadraticChar (ZMod p) (-1) := by
    linarith [S_D_eq_Cross_add_one hp11, Cross_eq_Sigma hp11]
  have hcast : (S_D_sum p : ZMod p) = (SigmaZ p : ZMod p) + 6 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) h1
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, add_zero] at this
    exact this
  rw [hcast, show (SigmaZ p : ZMod p) + 6 - 7 = (SigmaZ p : ZMod p) - 1 by ring]
  exact Sigma_mod_p_eq_Gsum (by omega)

end Sec3

section Sec45
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

/-! ### Section 4: Parametric Laurent period and boundary evaluation at t = 2 -/

private noncomputable def ctL {R : Type} [CommRing R] : LaurentPolynomial R →+ R :=
  (Finsupp.applyAddHom (0 : ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma ctL_apply {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    ctL f = f.coeff 0 := rfl

private lemma ctL_C_right {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) :
    ctL (f * C r) = ctL f * r := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _

private lemma ctL_C_left {R : Type} [CommRing R] (r : R) (f : LaurentPolynomial R) :
    ctL (C r * f) = r * ctL f := by
  rw [mul_comm, ctL_C_right, mul_comm]

private lemma coeff_one_add_T1_pow {R : Type} [CommRing R] (n i : ℕ) :
    (((1 + T 1 : LaurentPolynomial R) ^ n).coeff (i : ℤ)) = (n.choose i : R) := by
  let q : Polynomial R := (1 + Polynomial.X) ^ n
  have h : (Polynomial.toLaurent q : LaurentPolynomial R) = (1 + T 1) ^ n := by simp [q]
  rw [← h, coeff_toLaurent]
  change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) q.toFinsupp.coeff) (Nat.castEmbedding i) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  exact Polynomial.coeff_one_add_X_pow R n i

private lemma ctL_shift {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) (i : ℕ) :
    ctL (f * (C r * T (-(i : ℤ)))) = f.coeff i * r := by
  rw [← single_eq_C_mul_T, ctL_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

private noncomputable def binBlockL {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (1 + C u * T (-1))

private lemma block_ctL {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ctL ((binBlockL u) ^ n) = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [binBlockL]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)),
    add_pow (C u * T (-1)) 1, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, T_pow, mul_neg_one, one_pow, mul_one]
  have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
  rw [hc]
  rw [show C u ^ i * T (-(i : ℤ)) * C (n.choose i : R) =
      C (u ^ i * (n.choose i : R)) * T (-(i : ℤ)) by rw [map_mul, map_pow]; ring,
    ctL_shift, coeff_one_add_T1_pow]
  ring

private lemma mixed_ctL {R : Type} [CommRing R] (i j : ℕ) :
    ctL ((1 + T 1 : LaurentPolynomial R) ^ i * (1 + T (-1)) ^ j) = ((i + j).choose i : R) := by
  have hm : (1 + T (-1) : LaurentPolynomial R) = (1 + T 1) * T (-1) := by
    rw [add_mul, one_mul, ← T_add]
    norm_num [T_zero, add_comm]
  rw [hm, mul_pow, T_pow, mul_neg_one, ← mul_assoc, ← pow_add]
  have hh := ctL_shift (R := R) ((1 + T 1) ^ (i + j)) 1 j
  simp only [map_one, one_mul, mul_one] at hh
  rw [hh, coeff_one_add_T1_pow, Nat.choose_symm_add (a := i) (b := j)]

private noncomputable def swapL2 {R : Type} [CommRing R] :
    LaurentPolynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (LaurentPolynomial R) :=
  (AddMonoidAlgebra.curryRingEquiv (R := R) (M := ℤ) (N := ℤ)).symm.trans
    ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm : (ℤ × ℤ) ≃+ (ℤ × ℤ))).toRingEquiv.trans
      AddMonoidAlgebra.curryRingEquiv)

private lemma swapL2_single {R : Type} [CommRing R] (i j : ℤ) (v : R) :
    swapL2 (single i (single j v)) = single j (single i v) := by
  simp [swapL2, -single_eq_C_mul_T]

private lemma coeff_swapL2 {R : Type} [CommRing R]
    (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
    (((swapL2 f).coeff i).coeff j) = (f.coeff j).coeff i := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a u =>
    induction u using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh =>
      simpa only [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using
        congrArg₂ (· + ·) hg hh
    | single b r =>
      rw [swapL2_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases bi : b = i <;> by_cases aj : a = j <;>
        simp [bi, aj, -single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

private lemma swapL2_T {R : Type} [CommRing R] (i : ℤ) :
    swapL2 (T i : LaurentPolynomial (LaurentPolynomial R)) = C (T i) := by
  change swapL2 (single i (single 0 1)) = single 0 (single i 1)
  exact swapL2_single ..

private lemma swapL2_CT {R : Type} [CommRing R] (i : ℤ) :
    swapL2 (C (T i) : LaurentPolynomial (LaurentPolynomial R)) = T i := by
  change swapL2 (single 0 (single i 1)) = single i (single 0 1)
  exact swapL2_single ..

private lemma swapL2_CC {R : Type} [CommRing R] (r : R) :
    swapL2 (C (C r)) = C (C r) := swapL2_single 0 0 r

private noncomputable def triL {R : Type} [CommRing R] (a b c : R) : LaurentPolynomial R :=
  C a + (C b * T 1 + C c * T (-1))

private lemma ctL_mono {R : Type} [CommRing R] (r : R) (v : ℤ) :
    ctL (C r * T v) = if v = 0 then r else 0 := by
  rw [← single_eq_C_mul_T, ctL_apply]
  exact Finsupp.single_apply

private lemma triL_ct {R : Type} [CommRing R] (a b c : R) (n : ℕ) :
    ctL ((triL a b c) ^ n) =
      ∑ j ∈ range (n / 2 + 1),
        (n.choose (2 * j) : R) * (Nat.centralBinom j : R) * (b * c) ^ j * a ^ (n - 2 * j) := by
  have pairTerm : ∀ m i : ℕ, i ≤ m →
      ctL ((C b * T 1) ^ i * (C c * T (-1)) ^ (m - i) * (m.choose i : LaurentPolynomial R)) =
      if 2 * i = m then (m.choose i : R) * (b * c) ^ i else 0 := by
    intro m i hi
    have hc : ((m.choose i : ℕ) : LaurentPolynomial R) = C (m.choose i : R) := by simp
    have z : ((m - i : ℕ) : ℤ) = (m : ℤ) - i := Nat.cast_sub hi
    rw [hc]
    have he : (C b * T 1) ^ i * (C c * T (-1)) ^ (m - i) * C (m.choose i : R) =
        C ((m.choose i : R) * b ^ i * c ^ (m - i)) * T ((i : ℤ) - (m - i : ℕ)) := by
      simp only [mul_pow, T_pow, mul_one, mul_neg_one, T_sub, map_mul, map_pow]
      ring
    rw [he, ctL_mono]
    by_cases hm : 2 * i = m
    · have hzero : (i : ℤ) - (m - i : ℕ) = 0 := by omega
      rw [if_pos hzero, if_pos hm, show m - i = i by omega, mul_pow]
      ring
    · rw [if_neg (by omega), if_neg hm]
  have sided : ∀ m : ℕ, ctL ((C b * T 1 + C c * T (-1)) ^ m) =
      if 2 * (m / 2) = m then (m.choose (m / 2) : R) * (b * c) ^ (m / 2) else 0 := by
    intro m
    rw [add_pow, map_sum, sum_eq_single (m / 2)]
    · exact pairTerm m (m / 2) (Nat.div_le_self _ _)
    · intro i hi hne
      rw [pairTerm m i (by simpa using hi), if_neg (by omega)]
    · simp [Nat.lt_succ_of_le (Nat.div_le_self m 2)]
  dsimp only [triL]; rw [add_comm, add_pow, map_sum]
  let f (m : ℕ) : R :=
    (if 2 * (m / 2) = m then (m.choose (m / 2) : R) * (b * c) ^ (m / 2) else 0) *
      a ^ (n - m) * (n.choose m : R)
  trans ∑ m ∈ range (n + 1), f m
  · apply sum_congr rfl
    intro m _
    have hc : ((n.choose m : ℕ) : LaurentPolynomial R) = C (n.choose m : R) := by simp
    rw [hc, ctL_C_right, ← map_pow, ctL_C_right, sided]
  · symm
    apply Finset.sum_bij_ne_zero (fun j _ _ => 2 * j)
    · intro j hj _; simp only [mem_range] at *; omega
    · intro i _ _ j _ _ e; omega
    · intro m hm hn
      have he : 2 * (m / 2) = m := by
        by_contra h
        simp [f, h] at hn
      exact ⟨m / 2, by simp only [mem_range] at *; omega, by
        intro h
        apply hn
        simp only [f, if_pos he]
        rw [← he] at *
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at *
        simpa [Nat.centralBinom, mul_assoc, mul_comm, mul_left_comm] using h, he⟩
    · intro j hj _
      dsimp [f]
      simp [Nat.centralBinom, mul_comm, mul_left_comm]

private lemma disc_topL {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
    (m : ℕ) (hm : 2 * m + 1 = p) (a b c : R) :
    ctL ((triL a b c) ^ (p - 1)) = (a ^ 2 - 4 * b * c) ^ m := by
  rw [triL_ct, show p - 1 = 2 * m by omega]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show a ^ 2 - 4 * b * c = (-4 * (b * c)) + a ^ 2 by ring, add_pow]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by simpa using hj
  have ht := congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.choose_top (p := p) (2 * j) (by omega))
  have hc := congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.central_half m hm j hjm)
  rw [show p - 1 = 2 * m by omega] at ht
  simp only [map_natCast, map_mul, map_pow, map_neg, map_one, map_ofNat, pow_mul, neg_one_sq, one_pow] at ht hc
  rw [ht, hc, show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul, mul_pow]
  ring

private noncomputable def xuP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  (1 + T 1) * (1 + C (C t) * T (-1))

private noncomputable def xvP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  (1 + T 1) * C (C t) * T (-1)

private noncomputable def yuP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  C ((1 + T 1) * (1 + C t * T (-1)))

private noncomputable def yvP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  C ((1 + T 1) * C t * T (-1))

private noncomputable def AP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  xuP t * yuP t + xvP t * yvP t - 1

private noncomputable def BP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  xvP t * yuP t

private noncomputable def EP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  xuP t * yvP t

private noncomputable def DP {R : Type} [CommRing R] (t : R) :
    LaurentPolynomial (LaurentPolynomial R) :=
  AP t ^ 2 - 4 * BP t * EP t

private lemma param_sum_eq_ct_DP_pow {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
    (hp3 : 3 ≤ p) (t : R) :
    (∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : R) * t ^ (i + j)) =
    ctL (ctL ((DP t) ^ (p / 2))) := by
  set m := p / 2 with hm_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  let zp : LaurentPolynomial R := C t * (1 + T 1)
  let zm : LaurentPolynomial R := C t * (1 + T (-1))
  let lam : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) :=
    binBlockL (C zp) * C (binBlockL zm)
  let period : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) →+ R :=
    ctL.comp (ctL.comp ctL)
  have hperiod_pow : ∀ n : ℕ,
      period (lam ^ n) = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : R) * t ^ (i + j) := by
    intro n
    have hlayer : ctL (lam ^ n) =
        ∑ i ∈ range (n + 1), C ((n.choose i : LaurentPolynomial R) ^ 2 * zp ^ i) * (binBlockL zm) ^ n := by
      dsimp only [lam]
      rw [show (binBlockL (C zp) * C (binBlockL zm)) ^ n = binBlockL (C zp) ^ n * C (binBlockL zm) ^ n by ring,
        ← map_pow, ctL_C_right, block_ctL, Finset.sum_mul]
      apply sum_congr rfl; intro i _; simp
    change ctL (ctL (ctL (lam ^ n))) = _
    rw [hlayer, map_sum, map_sum]
    apply sum_congr rfl; intro i _
    rw [ctL_C_left, block_ctL, Finset.mul_sum, map_sum]
    apply sum_congr rfl; intro j _
    let c : R := ((n.choose i ^ 2 * n.choose j ^ 2 : ℕ) : R) * t ^ (i + j)
    have hmul : ((n.choose i : LaurentPolynomial R) ^ 2 * zp ^ i) *
        ((n.choose j : LaurentPolynomial R) ^ 2 * zm ^ j) =
        C c * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [c, zp, zm, mul_pow, pow_add, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hmul, ctL_C_left, mixed_ctL]
    simp only [c, Nat.cast_mul, Nat.cast_pow]
    ring
  -- Rotate variables so z is outermost
  let innerSwap : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) →+*
      LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) :=
    AddMonoidAlgebra.mapRingHom ℤ swapL2.toRingHom
  let rotateV : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) →+*
      LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)) :=
    swapL2.toRingHom.comp innerSwap
  have hrot_period : ∀ f, period (rotateV f) = period f := by
    intro f
    change ((((swapL2 (innerSwap f)).coeff 0).coeff 0).coeff 0) = _
    rw [coeff_swapL2]
    change (((AddMonoidAlgebra.mapRingHom ℤ swapL2.toRingHom f).coeff 0).coeff 0).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact coeff_swapL2 _ _ _
  have hinner_C : ∀ f : LaurentPolynomial (LaurentPolynomial R), innerSwap (C f) = C (swapL2 f) :=
    fun _ => AddMonoidAlgebra.mapRingHom_single ..
  have hinner_T : ∀ i : ℤ, innerSwap (T i) = T i := fun i => by
    simp [innerSwap, T, -single_eq_C_mul_T]
  have hrot_lam : rotateV (lam - 1) = triL (AP t) (BP t) (EP t) := by
    have hcross : ∀ a b d e : LaurentPolynomial (LaurentPolynomial R),
        (C a + C b * T 1) * (C d + C e * T (-1)) - 1 = triL (a * d + b * e - 1) (b * d) (a * e) := by
      intro a b d e
      have hT : (T 1 : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R))) * T (-1) = 1 := by
        rw [← T_add]; norm_num [T_zero]
      have hb : C b * T 1 * (C e * T (-1)) = C b * C e := by
        calc _ = C b * C e * (T 1 * T (-1)) := by ring
          _ = _ := by rw [hT, mul_one]
      rw [add_mul, mul_add, mul_add, hb]
      simp only [triL, map_sub, map_add, map_mul, map_one]
      ring
    have h1 : rotateV (lam - 1) = (C (xuP t) + C (xvP t) * T 1) * (C (yuP t) + C (yvP t) * T (-1)) - 1 := by
      simp only [rotateV, RingHom.comp_apply, lam, map_sub, map_mul, map_one, binBlockL, map_add,
        hinner_C, hinner_T, zp, zm, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        swapL2_T, swapL2_CT, swapL2_CC, xuP, xvP, yuP, yvP]
      ring
    rw [h1, hcross]; rfl
  -- Use ∑_{n<p} lam^n = (lam - 1)^(p - 1) in char p!
  have hgeom : ∑ n ∈ range p, lam ^ n = (lam - 1) ^ (p - 1) := by
    have h1 : (Polynomial.X : Polynomial (ZMod p)) - 1 ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
    have hpoly : ∑ n ∈ range p, (Polynomial.X : Polynomial (ZMod p)) ^ n =
        (Polynomial.X - 1) ^ (p - 1) := by
      apply mul_right_cancel₀ h1
      rw [geom_sum_mul, ← pow_succ, show p - 1 + 1 = p by omega, sub_pow_char, one_pow]
    let R3 := LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R))
    let ev := Polynomial.eval₂RingHom (algebraMap (ZMod p) R3) lam
    have heq := congrArg ev hpoly
    simpa [ev, map_sum, map_pow, map_sub, map_one, Polynomial.eval₂_X] using heq
  simp_rw [← hperiod_pow]
  rw [← map_sum, hgeom, ← hrot_period, map_pow, hrot_lam]
  change ctL (ctL (ctL ((triL (AP t) (BP t) (EP t)) ^ (p - 1)))) = _
  rw [disc_topL m hm]
  rfl

/-! ### Boundary evaluation of (DP 2)^m at t = 2 -/

private lemma laurent_coeff_pow_top {R : Type} [CommRing R] (f : LaurentPolynomial R) (d : ℤ)
    (htop : ∀ k : ℤ, d < k → f.coeff k = 0) (n : ℕ) :
    (∀ k : ℤ, (n : ℤ) * d < k → (f ^ n).coeff k = 0) ∧
    (f ^ n).coeff ((n : ℤ) * d) = (f.coeff d) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, by simp⟩
    simp only [Nat.cast_zero, zero_mul] at hk
    rw [pow_zero, show (1 : LaurentPolynomial R) = single 0 1 from rfl, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg (ne_of_lt hk)]
  | succ n ih =>
    have hd_eq : ((n + 1 : ℕ) : ℤ) * d = (n : ℤ) * d + d := by push_cast; ring
    have hmul_coeff : ∀ k : ℤ, (f ^ (n + 1)).coeff k =
        ∑ x ∈ (f ^ n).coeff.support ×ˢ f.coeff.support, if x.1 + x.2 = k then (f ^ n).coeff x.1 * f.coeff x.2 else 0 := by
      intro k
      rw [pow_succ, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      simp_rw [Finsupp.sum]
      rw [← Finset.sum_product']
    constructor
    · intro k hk
      rw [hmul_coeff]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_product] at hx
      have hx1 : x.1 ≤ (n : ℤ) * d := by
        by_contra hlt; push Not at hlt
        exact (Finsupp.mem_support_iff.mp hx.1) (ih.1 x.1 hlt)
      have hx2 : x.2 ≤ d := by
        by_contra hlt; push Not at hlt
        exact (Finsupp.mem_support_iff.mp hx.2) (htop x.2 hlt)
      have hne : x.1 + x.2 ≠ k := by omega
      rw [if_neg hne]
    · rw [hmul_coeff, pow_succ, ← ih.2]
      by_cases hmem : ((n : ℤ) * d, d) ∈ (f ^ n).coeff.support ×ˢ f.coeff.support
      · rw [Finset.sum_eq_single ((n : ℤ) * d, d)]
        · rw [if_pos hd_eq.symm]
        · intro x hx hne
          rw [Finset.mem_product] at hx
          have hx1 : x.1 ≤ (n : ℤ) * d := by
            by_contra hlt; push Not at hlt
            exact (Finsupp.mem_support_iff.mp hx.1) (ih.1 x.1 hlt)
          have hx2 : x.2 ≤ d := by
            by_contra hlt; push Not at hlt
            exact (Finsupp.mem_support_iff.mp hx.2) (htop x.2 hlt)
          have hsum_ne : x.1 + x.2 ≠ ((n + 1 : ℕ) : ℤ) * d := by
            intro heq
            apply hne
            ext <;> omega
          rw [if_neg hsum_ne]
        · intro h; exact absurd hmem h
      · have hzero : (f ^ n).coeff ((n : ℤ) * d) * f.coeff d = 0 := by
          rw [Finset.mem_product, not_and_or, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
            not_not, not_not] at hmem
          rcases hmem with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hzero]
        apply Finset.sum_eq_zero
        intro x hx
        have hx' := Finset.mem_product.mp hx
        have hx1 : x.1 ≤ (n : ℤ) * d := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp hx'.1) (ih.1 x.1 hlt)
        have hx2 : d ≥ x.2 := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp hx'.2) (htop x.2 hlt)
        have hne : x ≠ ((n : ℤ) * d, d) := fun h => hmem (h ▸ hx)
        have hsum_ne : x.1 + x.2 ≠ ((n + 1 : ℕ) : ℤ) * d := by
          intro heq; apply hne; ext <;> omega
        rw [if_neg hsum_ne]

private lemma laurent_coeff_pow_bot {R : Type} [CommRing R] (f : LaurentPolynomial R) (d : ℤ)
    (hbot : ∀ k : ℤ, k < d → f.coeff k = 0) (n : ℕ) :
    (∀ k : ℤ, k < (n : ℤ) * d → (f ^ n).coeff k = 0) ∧
    (f ^ n).coeff ((n : ℤ) * d) = (f.coeff d) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, by simp⟩
    simp only [Nat.cast_zero, zero_mul] at hk
    rw [pow_zero, show (1 : LaurentPolynomial R) = single 0 1 from rfl, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg (ne_of_gt hk)]
  | succ n ih =>
    have hd_eq : ((n + 1 : ℕ) : ℤ) * d = (n : ℤ) * d + d := by push_cast; ring
    have hmul_coeff : ∀ k : ℤ, (f ^ (n + 1)).coeff k =
        ∑ x ∈ (f ^ n).coeff.support ×ˢ f.coeff.support, if x.1 + x.2 = k then (f ^ n).coeff x.1 * f.coeff x.2 else 0 := by
      intro k
      rw [pow_succ, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      simp_rw [Finsupp.sum]
      rw [← Finset.sum_product']
    constructor
    · intro k hk
      rw [hmul_coeff]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_product] at hx
      have hx1 : (n : ℤ) * d ≤ x.1 := by
        by_contra hlt; push Not at hlt
        exact (Finsupp.mem_support_iff.mp hx.1) (ih.1 x.1 hlt)
      have hx2 : d ≤ x.2 := by
        by_contra hlt; push Not at hlt
        exact (Finsupp.mem_support_iff.mp hx.2) (hbot x.2 hlt)
      have hne : x.1 + x.2 ≠ k := by omega
      rw [if_neg hne]
    · rw [hmul_coeff, pow_succ, ← ih.2]
      by_cases hmem : ((n : ℤ) * d, d) ∈ (f ^ n).coeff.support ×ˢ f.coeff.support
      · rw [Finset.sum_eq_single ((n : ℤ) * d, d)]
        · rw [if_pos hd_eq.symm]
        · intro x hx hne
          rw [Finset.mem_product] at hx
          have hx1 : (n : ℤ) * d ≤ x.1 := by
            by_contra hlt; push Not at hlt
            exact (Finsupp.mem_support_iff.mp hx.1) (ih.1 x.1 hlt)
          have hx2 : d ≤ x.2 := by
            by_contra hlt; push Not at hlt
            exact (Finsupp.mem_support_iff.mp hx.2) (hbot x.2 hlt)
          have hsum_ne : x.1 + x.2 ≠ ((n + 1 : ℕ) : ℤ) * d := by
            intro heq; apply hne; ext <;> omega
          rw [if_neg hsum_ne]
        · intro h; exact absurd hmem h
      · have hzero : (f ^ n).coeff ((n : ℤ) * d) * f.coeff d = 0 := by
          rw [Finset.mem_product, not_and_or, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
            not_not, not_not] at hmem
          rcases hmem with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hzero]
        apply Finset.sum_eq_zero
        intro x hx
        have hx' := Finset.mem_product.mp hx
        have hx1 : (n : ℤ) * d ≤ x.1 := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp hx'.1) (ih.1 x.1 hlt)
        have hx2 : d ≤ x.2 := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp hx'.2) (hbot x.2 hlt)
        have hne : x ≠ ((n : ℤ) * d, d) := fun h => hmem (h ▸ hx)
        have hsum_ne : x.1 + x.2 ≠ ((n + 1 : ℕ) : ℤ) * d := by
          intro heq; apply hne; ext <;> omega
        rw [if_neg hsum_ne]

private lemma swapL2_DP {R : Type} [CommRing R] (t : R) :
    swapL2 (DP t) = DP t := by
  have hxu : swapL2 (xuP t) = yuP t := by
    simp [xuP, yuP, swapL2_T, swapL2_CC]
  have hxv : swapL2 (xvP t) = yvP t := by
    simp [xvP, yvP, swapL2_T, swapL2_CC]
  have hyu : swapL2 (yuP t) = xuP t := by
    simp [xuP, yuP, swapL2_CT, swapL2_CC]
  have hyv : swapL2 (yvP t) = xvP t := by
    simp [xvP, yvP, swapL2_CT, swapL2_CC]
  dsimp only [DP, AP, BP, EP]
  simp only [map_sub, map_pow, map_mul, map_add, map_one, map_ofNat, hxu, hxv, hyu, hyv]
  ring

private lemma DP_expand_x {R : Type} [CommRing R] (t : R) :
    let u : LaurentPolynomial R := (1 + T 1) * (1 + C t * T (-1))
    let v : LaurentPolynomial R := (1 + T 1) * C t * T (-1)
    let c2 : LaurentPolynomial R := u ^ 2
    let c1 : LaurentPolynomial R := 2 * u * ((1 + C t) * u + C t * v - 1) - 4 * C t * u * v
    let c0 : LaurentPolynomial R := ((1 + C t) * u + C t * v - 1) ^ 2 +
        2 * u * (C t * u + C t * v) - 4 * (C t ^ 2 * u * v + 2 * C t * u * v)
    let cm1 : LaurentPolynomial R := 2 * (C t * u + C t * v) * ((1 + C t) * u + C t * v - 1) -
        4 * C t ^ 2 * u * v - 4 * C t * (1 + C t) * u * v
    let cm2 : LaurentPolynomial R := C t ^ 2 * (u - v) ^ 2
    DP t = C c2 * T 2 + C c1 * T 1 + C c0 + C cm1 * T (-1) + C cm2 * T (-2) := by
  intro u v c2 c1 c0 cm1 cm2
  have hT2 : (T 1 : LaurentPolynomial (LaurentPolynomial R)) ^ 2 = T 2 := by
    rw [T_pow]; norm_num
  have hTm2 : (T (-1) : LaurentPolynomial (LaurentPolynomial R)) ^ 2 = T (-2) := by
    rw [T_pow]; norm_num
  have hT1m1 : (T 1 : LaurentPolynomial (LaurentPolynomial R)) * T (-1) = 1 := by
    rw [← T_add]; norm_num [T_zero]
  have hxu : xuP t = T 1 + C (1 + C t) + C (C t) * T (-1) := by
    dsimp only [xuP]
    simp only [add_mul, mul_add, one_mul, mul_one, map_add, map_one]
    rw [show T 1 * (C (C t) * T (-1)) = C (C t) * (T 1 * T (-1)) by ring, hT1m1]
    ring
  have hxv : xvP t = C (C t) + C (C t) * T (-1) := by
    dsimp only [xvP]
    rw [add_mul, add_mul, one_mul, show T 1 * C (C t) * T (-1) = C (C t) * (T 1 * T (-1)) by ring,
      hT1m1, mul_one]
    ring
  have hyu : yuP t = C u := rfl
  have hyv : yvP t = C v := rfl
  dsimp only [DP, AP, BP, EP]
  rw [hxu, hxv, hyu, hyv]
  dsimp only [c2, c1, c0, cm1, cm2]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  have hA : (T 1 + (1 + C (C t)) + C (C t) * T (-1)) * C u + (C (C t) + C (C t) * T (-1)) * C v - 1 =
      C u * T 1 + ((1 + C (C t)) * C u + C (C t) * C v - 1) + (C (C t) * C u + C (C t) * C v) * T (-1) := by
    ring
  have hBE : (C (C t) + C (C t) * T (-1)) * C u *
        ((T 1 + (1 + C (C t)) + C (C t) * T (-1)) * C v) =
      C (C t) * C u * C v * T 1 + (C (C t) * (1 + C (C t)) * C u * C v + C (C t) * C u * C v * (T 1 * T (-1))) +
        (C (C t) ^ 2 * C u * C v + C (C t) * (1 + C (C t)) * C u * C v) * T (-1) +
        C (C t) ^ 2 * C u * C v * T (-1) ^ 2 := by ring
  rw [mul_assoc 4, hA, hBE, hT1m1, hTm2, mul_one]
  have hsq : (C u * T 1 + ((1 + C (C t)) * C u + C (C t) * C v - 1) +
        (C (C t) * C u + C (C t) * C v) * T (-1)) ^ 2 =
      C u ^ 2 * T 1 ^ 2 +
        2 * C u * ((1 + C (C t)) * C u + C (C t) * C v - 1) * T 1 +
        (((1 + C (C t)) * C u + C (C t) * C v - 1) ^ 2 +
          2 * C u * (C (C t) * C u + C (C t) * C v) * (T 1 * T (-1))) +
        2 * (C (C t) * C u + C (C t) * C v) * ((1 + C (C t)) * C u + C (C t) * C v - 1) * T (-1) +
        (C (C t) * C u + C (C t) * C v) ^ 2 * T (-1) ^ 2 := by ring
  rw [hsq, hT2, hTm2, hT1m1, mul_one]
  ring

private lemma coeff_five {R : Type} [CommRing R] (a b c d e : R) (k : ℤ) :
    (C a * T 2 + C b * T 1 + C c + C d * T (-1) + C e * T (-2)).coeff k =
      (if (2 : ℤ) = k then a else 0) + (if (1 : ℤ) = k then b else 0) +
      (if (0 : ℤ) = k then c else 0) + (if (-1 : ℤ) = k then d else 0) +
      (if (-2 : ℤ) = k then e else 0) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
    ← single_eq_C]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply]

private lemma DP_support_and_edges {R : Type} [CommRing R] (t : R) :
    (∀ k : ℤ, 2 < k → (DP t).coeff k = 0) ∧
    (∀ k : ℤ, k < -2 → (DP t).coeff k = 0) ∧
    (DP t).coeff 2 = ((1 + T 1) * (1 + C t * T (-1))) ^ 2 ∧
    (DP t).coeff (-2) = C (t ^ 2) * (1 + T 1) ^ 2 := by
  have hexp := DP_expand_x t
  dsimp only at hexp
  have huv : (1 + T 1 : LaurentPolynomial R) * (1 + C t * T (-1)) - (1 + T 1) * C t * T (-1) = 1 + T 1 := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hexp, coeff_five]
    have h2 : (2 : ℤ) ≠ k := by omega
    have h1 : (1 : ℤ) ≠ k := by omega
    have h0 : (0 : ℤ) ≠ k := by omega
    have hm1 : (-1 : ℤ) ≠ k := by omega
    have hm2 : (-2 : ℤ) ≠ k := by omega
    simp [h2, h1, h0, hm1, hm2]
  · intro k hk
    rw [hexp, coeff_five]
    have h2 : (2 : ℤ) ≠ k := by omega
    have h1 : (1 : ℤ) ≠ k := by omega
    have h0 : (0 : ℤ) ≠ k := by omega
    have hm1 : (-1 : ℤ) ≠ k := by omega
    have hm2 : (-2 : ℤ) ≠ k := by omega
    simp [h2, h1, h0, hm1, hm2]
  · rw [hexp, coeff_five]
    norm_num
  · rw [hexp, coeff_five]
    norm_num [huv, map_pow]

-- Evaluate bivariate Laurent polynomial at nonzero (x, y) in ZMod p
private noncomputable def eval1 {p : ℕ} [Fact p.Prime] (y : ZMod p) (f : LaurentPolynomial (ZMod p)) : ZMod p :=
  f.coeff.sum fun k c => c * y ^ k

private noncomputable def eval2 {p : ℕ} [Fact p.Prime] (x y : ZMod p)
    (f : LaurentPolynomial (LaurentPolynomial (ZMod p))) : ZMod p :=
  f.coeff.sum fun i g => eval1 y g * x ^ i

private lemma eval1_zero {p : ℕ} [Fact p.Prime] (y : ZMod p) : eval1 y 0 = 0 := by
  dsimp only [eval1]; rw [AddMonoidAlgebra.coeff_zero]; exact Finsupp.sum_zero_index

private lemma eval1_add {p : ℕ} [Fact p.Prime] (y : ZMod p) (f g : LaurentPolynomial (ZMod p)) :
    eval1 y (f + g) = eval1 y f + eval1 y g := by
  dsimp only [eval1]
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma eval1_single {p : ℕ} [Fact p.Prime] (y : ZMod p) (k : ℤ) (c : ZMod p) :
    eval1 y (single k c) = c * y ^ k := by
  dsimp only [eval1]
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

private lemma eval1_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) (hy : y ≠ 0)
    (f g : LaurentPolynomial (ZMod p)) :
    eval1 y (f * g) = eval1 y f * eval1 y g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [eval1_zero]
  | add a b ha hb => rw [add_mul, eval1_add, eval1_add, ha, hb, add_mul]
  | single k1 c1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [eval1_zero]
    | add a b ha hb => rw [mul_add, eval1_add, eval1_add, ha, hb, mul_add]
    | single k2 c2 =>
      rw [AddMonoidAlgebra.single_mul_single, eval1_single, eval1_single, eval1_single, zpow_add₀ hy]
      ring

private lemma eval2_zero {p : ℕ} [Fact p.Prime] (x y : ZMod p) : eval2 x y 0 = 0 := by
  dsimp only [eval2]; rw [AddMonoidAlgebra.coeff_zero]; exact Finsupp.sum_zero_index

private lemma eval2_add {p : ℕ} [Fact p.Prime] (x y : ZMod p)
    (f g : LaurentPolynomial (LaurentPolynomial (ZMod p))) :
    eval2 x y (f + g) = eval2 x y f + eval2 x y g := by
  dsimp only [eval2]
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by rw [eval1_zero, zero_mul]) (fun _ _ _ => by rw [eval1_add, add_mul])

private lemma eval2_single {p : ℕ} [Fact p.Prime] (x y : ZMod p) (i : ℤ) (g : LaurentPolynomial (ZMod p)) :
    eval2 x y (single i g) = eval1 y g * x ^ i := by
  dsimp only [eval2]
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by rw [eval1_zero, zero_mul])

private lemma eval2_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hx : x ≠ 0) (hy : y ≠ 0)
    (f g : LaurentPolynomial (LaurentPolynomial (ZMod p))) :
    eval2 x y (f * g) = eval2 x y f * eval2 x y g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [eval2_zero]
  | add a b ha hb => rw [add_mul, eval2_add, eval2_add, ha, hb, add_mul]
  | single k1 g1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [eval2_zero]
    | add a b ha hb => rw [mul_add, eval2_add, eval2_add, ha, hb, mul_add]
    | single k2 g2 =>
      rw [AddMonoidAlgebra.single_mul_single, eval2_single, eval2_single, eval2_single,
        eval1_mul y hy, zpow_add₀ hx]
      ring

private lemma eval2_pow {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : LaurentPolynomial (LaurentPolynomial (ZMod p))) (n : ℕ) :
    eval2 x y (f ^ n) = (eval2 x y f) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : LaurentPolynomial (LaurentPolynomial (ZMod p))) = single 0 1 from rfl,
      eval2_single, show (1 : LaurentPolynomial (ZMod p)) = single 0 1 from rfl, eval1_single,
      zpow_zero, zpow_zero, mul_one, mul_one]
  | succ n ih => rw [pow_succ, pow_succ, eval2_mul x y hx hy, ih]

private lemma eval2_DP_two {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hx : x ≠ 0) (hy : y ≠ 0) :
    eval2 x y (DP (2 : ZMod p)) =
      let xu := (1 + x) * (1 + 2 * x⁻¹)
      let xv := (1 + x) * 2 * x⁻¹
      let yu := (1 + y) * (1 + 2 * y⁻¹)
      let yv := (1 + y) * 2 * y⁻¹
      let A := xu * yu + xv * yv - 1
      let B := xv * yu
      let E := xu * yv
      A ^ 2 - 4 * B * E := by
  have h1 : eval2 x y 1 = 1 := by
    rw [show (1 : LaurentPolynomial (LaurentPolynomial (ZMod p))) = single 0 1 from rfl, eval2_single,
      show (1 : LaurentPolynomial (ZMod p)) = single 0 1 from rfl, eval1_single]; simp
  have hT : ∀ k : ℤ, eval2 x y (T k) = x ^ k := fun k => by
    rw [T, eval2_single, show (1 : LaurentPolynomial (ZMod p)) = single 0 1 from rfl, eval1_single]; simp
  have hC : ∀ g : LaurentPolynomial (ZMod p), eval2 x y (C g) = eval1 y g := fun g => by
    rw [← single_eq_C, eval2_single]; simp
  have h1y : eval1 y 1 = 1 := by
    rw [show (1 : LaurentPolynomial (ZMod p)) = single 0 1 from rfl, eval1_single]; simp
  have hTy : ∀ k : ℤ, eval1 y (T k) = y ^ k := fun k => by
    rw [T, eval1_single]; simp
  have hCy : ∀ c : ZMod p, eval1 y (C c) = c := fun c => by
    rw [← single_eq_C, eval1_single]; simp
  have hneg : ∀ f, eval2 x y (-f) = -eval2 x y f := fun f => by
    have := eval2_add x y f (-f); rw [add_neg_cancel, eval2_zero] at this
    linear_combination -this
  have hsub : ∀ f g, eval2 x y (f - g) = eval2 x y f - eval2 x y g := fun f g => by
    rw [sub_eq_add_neg, eval2_add, hneg]; ring
  have h4 : eval2 x y (4 : LaurentPolynomial (LaurentPolynomial (ZMod p))) = 4 := by
    rw [show (4 : LaurentPolynomial (LaurentPolynomial (ZMod p))) = C (C 4) by simp only [map_ofNat], hC, hCy]
  have hxu : eval2 x y (xuP (2 : ZMod p)) = (1 + x) * (1 + 2 * x⁻¹) := by
    dsimp only [xuP]
    rw [eval2_mul x y hx hy, eval2_add, eval2_add, eval2_mul x y hx hy, h1, hT, hT, hC, hCy]
    simp
  have hxv : eval2 x y (xvP (2 : ZMod p)) = (1 + x) * 2 * x⁻¹ := by
    dsimp only [xvP]
    rw [eval2_mul x y hx hy, eval2_mul x y hx hy, eval2_add, h1, hT, hT, hC, hCy]
    simp
  have hyu : eval2 x y (yuP (2 : ZMod p)) = (1 + y) * (1 + 2 * y⁻¹) := by
    dsimp only [yuP]
    rw [hC, eval1_mul y hy, eval1_add, eval1_add, eval1_mul y hy, h1y, hTy, hTy, hCy]
    simp
  have hyv : eval2 x y (yvP (2 : ZMod p)) = (1 + y) * 2 * y⁻¹ := by
    dsimp only [yvP]
    rw [hC, eval1_mul y hy, eval1_mul y hy, eval1_add, h1y, hTy, hTy, hCy]
    simp
  dsimp only [DP, AP, BP, EP]
  rw [hsub, eval2_pow x y hx hy, hsub, eval2_add, eval2_mul x y hx hy, eval2_mul x y hx hy,
    eval2_mul x y hx hy, eval2_mul x y hx hy, eval2_mul x y hx hy, eval2_mul x y hx hy,
    h1, h4, hxu, hxv, hyu, hyv]

private lemma sum_zpow_star {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℤ)
    (hk1 : -(p - 1 : ℤ) ≤ k) (hk2 : k ≤ (p - 1 : ℤ)) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k =
      if k = -(p - 1 : ℤ) ∨ k = 0 ∨ k = (p - 1 : ℤ) then -1 else 0 := by
  have hp2 : 2 ≤ p := by omega
  have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ZMod p) = -1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card, Nat.cast_sub (by omega)]
    simp
  by_cases hcase : k = -(p - 1 : ℤ) ∨ k = 0 ∨ k = (p - 1 : ℤ)
  · rw [if_pos hcase]
    have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k = 1 := by
      intro x hx
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      rcases hcase with rfl | rfl | rfl
      · rw [zpow_neg, show (p - 1 : ℤ) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          ZMod.pow_card_sub_one_eq_one hx0, inv_one]
      · exact zpow_zero x
      · rw [show (p - 1 : ℤ) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          ZMod.pow_card_sub_one_eq_one hx0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  · rw [if_neg hcase]
    -- Use generator g of (ZMod p)ˣ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
      intro h1
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
      have hdvd : (orderOf g : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hgu
      rw [hord] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hqcase : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [hp1] at hq
        have hpos : (0 : ℤ) < (p : ℤ) - 1 := by omega
        have hq1 : -1 ≤ q := by nlinarith
        have hq2 : q ≤ 1 := by nlinarith
        omega
      apply hcase
      rcases hqcase with rfl | rfl | rfl
      · left; omega
      · right; left; omega
      · right; right; omega
    have hshift : (g : ZMod p) ^ k * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_erase] at hx ⊢
        exact ⟨mul_ne_zero g.ne_zero hx.1, mem_univ _⟩
      · intro x1 _ x2 _ h; exact mul_left_cancel₀ g.ne_zero h
      · intro y hy
        rw [mem_erase] at hy
        refine ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, ?_, ?_⟩
        · rw [mem_erase]; exact ⟨mul_ne_zero g⁻¹.ne_zero hy.1, mem_univ _⟩
        · rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      · intro x _; rw [mul_zpow]
    have hsub : ((g : ZMod p) ^ k - 1) * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

private lemma ct_DP_two_add_seven_eq_S_D {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    ctL (ctL ((DP (2 : ZMod p)) ^ (p / 2))) + 7 =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (eval2 x y (DP (2 : ZMod p))) ^ (p / 2) := by
  set m := p / 2 with hm_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h4m : (4 : ZMod p) ^ m = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, show 2 * m = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  set F : LaurentPolynomial (LaurentPolynomial (ZMod p)) := (DP (2 : ZMod p)) ^ m
  have hswapF : swapL2 F = F := by
    dsimp only [F]; rw [map_pow, swapL2_DP]
  have hedge := DP_support_and_edges (2 : ZMod p)
  have htopF := laurent_coeff_pow_top (DP (2 : ZMod p)) 2 hedge.1 m
  have hbotF := laurent_coeff_pow_bot (DP (2 : ZMod p)) (-2) hedge.2.1 m
  have hF_x_supp : ∀ i : ℤ, i ∉ Finset.Icc (-(p - 1 : ℤ)) (p - 1) → F.coeff i = 0 := by
    intro i hi
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hlt | hgt
    · exact hbotF.1 i (by omega)
    · exact htopF.1 i (by omega)
  have hF_y_supp : ∀ i j : ℤ, j ∉ Finset.Icc (-(p - 1 : ℤ)) (p - 1) → (F.coeff i).coeff j = 0 := by
    intro i j hj
    rw [← coeff_swapL2 F j i, hswapF, hF_x_supp j hj]
    rfl
  -- Expand ∑_{x, y ∈ S} eval2 x y F into coefficient sum on {-2m, 0, 2m}^2
  let I : Finset ℤ := Finset.Icc (-(p - 1 : ℤ)) (p - 1)
  have heval_sum : ∀ x y : ZMod p,
      eval2 x y F = ∑ i ∈ I, ∑ j ∈ I, (F.coeff i).coeff j * y ^ j * x ^ i := by
    intro x y
    dsimp only [eval2]
    rw [Finsupp.sum]
    have hsub1 : F.coeff.support ⊆ I := fun i hi => by
      by_contra hnot; exact (Finsupp.mem_support_iff.mp hi) (hF_x_supp i hnot)
    rw [Finset.sum_subset hsub1 (fun i _ hi => by
      have : F.coeff i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [this, eval1_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [eval1]
    rw [Finsupp.sum]
    have hsub2 : (F.coeff i).coeff.support ⊆ I := fun j hj => by
      by_contra hnot; exact (Finsupp.mem_support_iff.mp hj) (hF_y_supp i j hnot)
    rw [Finset.sum_subset hsub2 (fun j _ hj => by
      have : (F.coeff i).coeff j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [this, zero_mul]), Finset.sum_mul]
  have hS_eq : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
      ∑ y ∈ Finset.univ.erase (0 : ZMod p), (eval2 x y (DP (2 : ZMod p))) ^ m =
      ∑ i ∈ ({-(p - 1 : ℤ), 0, (p - 1 : ℤ)} : Finset ℤ),
        ∑ j ∈ ({-(p - 1 : ℤ), 0, (p - 1 : ℤ)} : Finset ℤ), (F.coeff i).coeff j := by
    have h1 : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), (eval2 x y (DP (2 : ZMod p))) ^ m =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p),
          ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ i ∈ I, ∑ j ∈ I, (F.coeff i).coeff j * y ^ j * x ^ i := by
      apply Finset.sum_congr rfl; intro x hx
      apply Finset.sum_congr rfl; intro y hy
      rw [← eval2_pow x y (mem_erase.mp hx).1 (mem_erase.mp hy).1, heval_sum x y]
    rw [h1]
    -- Swap sums so i, j are outer and x, y are inner
    have hswap_all :
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          ∑ i ∈ I, ∑ j ∈ I, (F.coeff i).coeff j * y ^ j * x ^ i =
        ∑ i ∈ I, ∑ j ∈ I,
          (F.coeff i).coeff j * (∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ i) *
            (∑ y ∈ Finset.univ.erase (0 : ZMod p), y ^ j) := by
      have hinner : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
          ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ i ∈ I, ∑ j ∈ I, (F.coeff i).coeff j * y ^ j * x ^ i =
          ∑ i ∈ I, ∑ j ∈ I, (F.coeff i).coeff j * (∑ y ∈ Finset.univ.erase (0 : ZMod p), y ^ j) * x ^ i := by
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum]
      ring
    rw [hswap_all]
    let B : Finset ℤ := {-(p - 1 : ℤ), 0, (p - 1 : ℤ)}
    have hBI : B ⊆ I := by
      intro k hk
      simp only [B, mem_insert, mem_singleton] at hk
      simp only [I, mem_Icc]
      rcases hk with rfl | rfl | rfl <;> omega
    have hterm : ∀ i ∈ I, ∀ j ∈ I,
        (F.coeff i).coeff j * (∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ i) *
          (∑ y ∈ Finset.univ.erase (0 : ZMod p), y ^ j) =
        if i ∈ B ∧ j ∈ B then (F.coeff i).coeff j else 0 := by
      intro i hi j hj
      simp only [I, mem_Icc] at hi hj
      rw [sum_zpow_star hp3 i hi.1 hi.2, sum_zpow_star hp3 j hj.1 hj.2]
      have hiB : (i = -(p - 1 : ℤ) ∨ i = 0 ∨ i = (p - 1 : ℤ)) ↔ i ∈ B := by
        simp [B]
      have hjB : (j = -(p - 1 : ℤ) ∨ j = 0 ∨ j = (p - 1 : ℤ)) ↔ j ∈ B := by
        simp [B]
      by_cases h1 : i ∈ B <;> by_cases h2 : j ∈ B
      · rw [if_pos (hiB.2 h1), if_pos (hjB.2 h2), if_pos ⟨h1, h2⟩]; ring
      · rw [if_pos (hiB.2 h1), if_neg (fun h => h2 (hjB.1 h)), if_neg (by simp [h2])]; ring
      · rw [if_neg (fun h => h1 (hiB.1 h)), mul_zero, zero_mul, if_neg (by simp [h1])]
      · rw [if_neg (fun h => h1 (hiB.1 h)), mul_zero, zero_mul, if_neg (by simp [h1])]
    trans ∑ i ∈ I, ∑ j ∈ I, if i ∈ B ∧ j ∈ B then (F.coeff i).coeff j else 0
    · apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      exact hterm i hi j hj
    · rw [← Finset.sum_subset hBI]
      · apply Finset.sum_congr rfl; intro i hi
        rw [← Finset.sum_subset hBI]
        · apply Finset.sum_congr rfl; intro j hj; simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _; simp [hi]
  rw [hS_eq]
  -- Now evaluate the 9 entries of F on {- (p-1), 0, p-1}^2!
  have hp1_eq : (p - 1 : ℤ) = (m : ℤ) * 2 := by omega
  have hnegp1_eq : -(p - 1 : ℤ) = (m : ℤ) * (-2) := by omega
  -- Top row: F.coeff (p - 1) = ((1 + T 1) * (1 + C 2 * T (-1))) ^ (p - 1)
  have htop_row : F.coeff (p - 1 : ℤ) = ((1 + T 1 : LaurentPolynomial (ZMod p)) * (1 + C 2 * T (-1))) ^ (p - 1) := by
    rw [hp1_eq, htopF.2, hedge.2.2.1, ← pow_mul, show 2 * m = p - 1 by omega]
  -- Bottom row: F.coeff (-(p - 1)) = (1 + T 1) ^ (p - 1)
  have hbot_row : F.coeff (-(p - 1 : ℤ)) = (1 + T 1 : LaurentPolynomial (ZMod p)) ^ (p - 1) := by
    rw [hnegp1_eq, hbotF.2, hedge.2.2.2, mul_pow, ← map_pow, show (2 : ZMod p) ^ 2 = 4 by ring,
      h4m, map_one, one_mul, ← pow_mul, show 2 * m = p - 1 by omega]
  -- Compute the 3 entries of htop_row
  let yu2 : LaurentPolynomial (ZMod p) := (1 + T 1) * (1 + C 2 * T (-1))
  have hyu2_exp : yu2 = T 1 + C 3 + C 2 * T (-1) := by
    dsimp only [yu2]
    have hT : (T 1 : LaurentPolynomial (ZMod p)) * T (-1) = 1 := by rw [← T_add]; norm_num [T_zero]
    simp only [add_mul, mul_add, one_mul, mul_one]
    rw [show (T 1 : LaurentPolynomial (ZMod p)) * (C 2 * T (-1)) = C 2 * (T 1 * T (-1)) by ring, hT, mul_one]
    have h3 : (1 : LaurentPolynomial (ZMod p)) + C 2 = C 3 := by
      rw [← map_one C, ← map_add]; norm_num
    linear_combination h3
  have hyu2_top : ∀ k : ℤ, 1 < k → yu2.coeff k = 0 := by
    intro k hk; rw [hyu2_exp, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [AddMonoidAlgebra.coeff_add, T, AddMonoidAlgebra.coeff_single]
    have h1 : (1 : ℤ) ≠ k := by omega
    have h0 : (0 : ℤ) ≠ k := by omega
    have hm1 : (-1 : ℤ) ≠ k := by omega
    simp [h1, h0, hm1]
  have hyu2_bot : ∀ k : ℤ, k < -1 → yu2.coeff k = 0 := by
    intro k hk; rw [hyu2_exp, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [AddMonoidAlgebra.coeff_add, T, AddMonoidAlgebra.coeff_single]
    have h1 : (1 : ℤ) ≠ k := by omega
    have h0 : (0 : ℤ) ≠ k := by omega
    have hm1 : (-1 : ℤ) ≠ k := by omega
    simp [h1, h0, hm1]
  have hyu2_c1 : yu2.coeff 1 = 1 := by
    rw [hyu2_exp, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [AddMonoidAlgebra.coeff_add, T, AddMonoidAlgebra.coeff_single]; norm_num
  have hyu2_cm1 : yu2.coeff (-1) = 2 := by
    rw [hyu2_exp, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [AddMonoidAlgebra.coeff_add, T, AddMonoidAlgebra.coeff_single]; norm_num
  have hc_pp : (F.coeff (p - 1 : ℤ)).coeff (p - 1 : ℤ) = 1 := by
    rw [htop_row]
    have h := (laurent_coeff_pow_top yu2 1 hyu2_top (p - 1)).2
    rw [hyu2_c1, one_pow, mul_one] at h
    simpa [yu2, show ((p - 1 : ℕ) : ℤ) = (p - 1 : ℤ) by omega] using h
  have hc_pm : (F.coeff (p - 1 : ℤ)).coeff (-(p - 1 : ℤ)) = 1 := by
    rw [htop_row]
    have h := (laurent_coeff_pow_bot yu2 (-1) hyu2_bot (p - 1)).2
    rw [hyu2_cm1, ZMod.pow_card_sub_one_eq_one h2ne] at h
    simpa [yu2, show ((p - 1 : ℕ) : ℤ) * (-1) = -(p - 1 : ℤ) by omega] using h
  have hc_p0 : (F.coeff (p - 1 : ℤ)).coeff 0 = 1 := by
    rw [htop_row, ← ctL_apply]
    change ctL ((binBlockL (2 : ZMod p)) ^ (p - 1)) = 1
    rw [block_ctL]
    have h1 : ∑ i ∈ range (p - 1 + 1), (((p - 1).choose i : ZMod p) ^ 2) * (2 : ZMod p) ^ i =
        ∑ i ∈ range p, (2 : ZMod p) ^ i := by
      rw [show p - 1 + 1 = p by omega]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [OMA.R_mo_491655_R1.choose_top i hi, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h1]
    have h21 : (2 : ZMod p) - 1 = 1 := by ring
    have hg := geom_sum_mul (2 : ZMod p) p
    rw [h21, mul_one, ZMod.pow_card] at hg
    linear_combination hg
  -- Compute the 3 entries of hbot_row: (1 + T 1)^(p - 1)
  have h1T_bot : ∀ k : ℤ, k < 0 → (1 + T 1 : LaurentPolynomial (ZMod p)).coeff k = 0 := by
    intro k hk
    rw [AddMonoidAlgebra.coeff_add, show (1 : LaurentPolynomial (ZMod p)) = single 0 1 from rfl,
      T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    have h0 : (0 : ℤ) ≠ k := by omega
    have h1 : (1 : ℤ) ≠ k := by omega
    simp [h0, h1]
  have hc_mm : (F.coeff (-(p - 1 : ℤ))).coeff (-(p - 1 : ℤ)) = 0 := by
    rw [hbot_row]
    exact (laurent_coeff_pow_bot (1 + T 1 : LaurentPolynomial (ZMod p)) 0 h1T_bot (p - 1)).1 (-(p - 1 : ℤ)) (by omega)
  have hc_m0 : (F.coeff (-(p - 1 : ℤ))).coeff 0 = 1 := by
    rw [hbot_row]
    have := coeff_one_add_T1_pow (R := ZMod p) (p - 1) 0
    simpa using this
  have hc_mp : (F.coeff (-(p - 1 : ℤ))).coeff (p - 1 : ℤ) = 1 := by
    rw [hbot_row]
    have := coeff_one_add_T1_pow (R := ZMod p) (p - 1) (p - 1)
    rw [Nat.choose_self, Nat.cast_one] at this
    simpa [show ((p - 1 : ℕ) : ℤ) = (p - 1 : ℤ) by omega] using this
  -- Remaining two by symmetry (swapL2 F = F)
  have hc_0p : (F.coeff 0).coeff (p - 1 : ℤ) = 1 := by
    rw [← coeff_swapL2 F (p - 1 : ℤ) 0, hswapF]; exact hc_p0
  have hc_0m : (F.coeff 0).coeff (-(p - 1 : ℤ)) = 1 := by
    rw [← coeff_swapL2 F (-(p - 1 : ℤ)) 0, hswapF]; exact hc_m0
  -- Expand the 3x3 sum!
  have hmem1 : -(p - 1 : ℤ) ∉ ({0, (p - 1 : ℤ)} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton, not_or]; omega
  have hmem2 : (0 : ℤ) ∉ ({(p - 1 : ℤ)} : Finset ℤ) := by
    simp only [mem_singleton]; omega
  simp only [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
  rw [hc_mm, hc_m0, hc_mp, hc_0m, hc_0p, hc_pm, hc_p0, hc_pp]
  change ctL (ctL F) + 7 = _
  rw [ctL_apply, ctL_apply]
  ring

/-! ### Section 5: Degree, divisibility by X^m, and nonvanishing of Xpoly p -/

private noncomputable def Xpoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    Polynomial.C (((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : ZMod p)) *
      Polynomial.X ^ (i + j)

private lemma Xpoly_eq_ct_DP_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    Xpoly p = ctL (ctL ((DP (Polynomial.X : Polynomial (ZMod p))) ^ (p / 2))) := by
  have h := param_sum_eq_ct_DP_pow (p := p) (R := Polynomial (ZMod p)) hp3 Polynomial.X
  rw [← h]
  dsimp only [Xpoly]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp

private lemma Xpoly_eval_two {p : ℕ} :
    (Xpoly p).eval 2 = ((∑ n ∈ range p, OMA.S_mo_491655.a n : ℤ) : ZMod p) := by
  dsimp only [Xpoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, OMA.S_mo_491655.a]
  push_cast
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma Xpoly_coeff_zero_of_ge {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : p ≤ k) :
    (Xpoly p).coeff k = 0 := by
  dsimp only [Xpoly]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero; intro n hn
  simp only [mem_range] at hn
  apply Finset.sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  apply Finset.sum_eq_zero; intro j hj
  simp only [mem_range] at hj
  split_ifs with heq
  · have hdvd : p ∣ (i + j).choose i := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + j by omega)
      rw [Nat.add_sub_cancel_left] at hfac
      have hp_dvd_fac : p ∣ (i + j).factorial := (Fact.out : p.Prime).dvd_factorial.mpr (by omega)
      rw [← hfac] at hp_dvd_fac
      have hnd1 : ¬p ∣ i.factorial := by
        rw [(Fact.out : p.Prime).dvd_factorial]; omega
      have hnd2 : ¬p ∣ j.factorial := by
        rw [(Fact.out : p.Prime).dvd_factorial]; omega
      rcases (Fact.out : p.Prime).dvd_mul.mp hp_dvd_fac with h1 | h2
      · rcases (Fact.out : p.Prime).dvd_mul.mp h1 with h1a | h1b
        · exact h1a
        · exact absurd h1b hnd1
      · exact absurd h2 hnd2
    have h0 : (((i + j).choose i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast; rw [h0, mul_zero]
  · rfl

private lemma Xpoly_natDegree_le {p : ℕ} [Fact p.Prime] (hp2 : 2 ≤ p) :
    (Xpoly p).natDegree ≤ p - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  exact Xpoly_coeff_zero_of_ge k (by omega)

private lemma Xpoly_coeff_eq {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (Xpoly p).coeff k =
      ∑ i ∈ range (k + 1), (k.choose i : ZMod p) *
        ∑ n ∈ range p, (n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2 := by
  dsimp only [Xpoly]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hinner : ∀ n ∈ range p,
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if k = i + j then ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : ZMod p) else 0) =
      ∑ i ∈ range (k + 1),
        (k.choose i : ZMod p) * ((n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2) := by
    intro n _
    have hstep1 : ∀ i ∈ range (n + 1),
        ∑ j ∈ range (n + 1),
          (if k = i + j then ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : ZMod p) else 0) =
        if i ≤ k ∧ k - i ≤ n then
          (k.choose i : ZMod p) * ((n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2)
        else 0 := by
      intro i _
      by_cases hcond : i ≤ k ∧ k - i ≤ n
      · rw [if_pos hcond, Finset.sum_eq_single (k - i)]
        · rw [if_pos (by omega), show i + (k - i) = k by omega]; push_cast; ring
        · intro j _ hne; rw [if_neg (by omega)]
        · intro h; exfalso; apply h; simp only [mem_range]; omega
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero; intro j hj
        simp only [mem_range] at hj
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hstep1]
    -- Both sides equal sum over i ∈ range (min n k + 1)
    have h1 : ∑ i ∈ range (n + 1),
        (if i ≤ k ∧ k - i ≤ n then
          (k.choose i : ZMod p) * ((n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2)
        else 0) =
        ∑ i ∈ range (n + 1),
          if i ≤ k then
            (k.choose i : ZMod p) * ((n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2)
          else 0 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hik : i ≤ k
      · by_cases hkn : k - i ≤ n
        · simp [hik, hkn]
        · have hz : n.choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hik, hkn, hz]
      · simp [hik]
    rw [h1]
    by_cases hnk : n ≤ k
    · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k + 1))]
      · apply Finset.sum_congr rfl; intro i hi
        simp only [mem_range] at hi; rw [if_pos (by omega)]
      · intro i hi1 hi2
        simp only [mem_range] at hi1 hi2
        have hz : n.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
      · apply Finset.sum_congr rfl; intro i hi
        simp only [mem_range] at hi; rw [if_pos (by omega)]
      · intro i hi1 hi2
        simp only [mem_range] at hi1 hi2; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.mul_sum]

-- Express C(n, i) in ZMod p as (i!)⁻¹ * ∏_{r < i} (n - r)
private lemma choose_eq_falling_zmod {p : ℕ} [Fact p.Prime] (n i : ℕ) (hi : i < p) :
    (n.choose i : ZMod p) =
      (i.factorial : ZMod p)⁻¹ * ∏ r ∈ range i, ((n : ZMod p) - (r : ZMod p)) := by
  have hfac_ne : (i.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]; omega
  apply mul_left_cancel₀ hfac_ne
  rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]
  have hnat : i.factorial * n.choose i = n.descFactorial i := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hcast := congrArg (fun a : ℕ => (a : ZMod p)) hnat
  push_cast at hcast
  rw [hcast]
  clear hcast hnat hfac_ne hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hni : i ≤ n
    · rw [Nat.cast_sub hni]; ring
    · have hz1 : n.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have hz2 : ∏ r ∈ range i, ((n : ZMod p) - (r : ZMod p)) = 0 := by
        rw [← ih, hz1, Nat.cast_zero]
      rw [hz2]; simp

-- Polynomial sum over ZMod p: ∑ x : ZMod p, Q.eval x
private lemma sum_pow_zmod' {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∑ x : ZMod p, x ^ k = if 1 ≤ k ∧ (p - 1) ∣ k then -1 else 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ZMod.natCast_self]
    rw [if_neg (by omega)]
  · have hk1 : 1 ≤ k := by omega
    simp only [hk1, true_and]
    have h0 : ∑ x : ZMod p, x ^ k = ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hk0, zero_add]
    rw [h0]
    by_cases hd : (p - 1) ∣ k
    · rw [if_pos hd]
      obtain ⟨q, rfl⟩ := hd
      have hall : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * q) =
          ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
        apply Finset.sum_congr rfl; intro x hx
        rw [pow_mul, ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx).1, one_pow]
      rw [hall, Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
      simp
    · rw [if_neg hd]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg_ne : (g : ZMod p) ^ k ≠ 1 := by
        intro h1
        have hord : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units] at hord
        exact hd hord
      have hshift : (g : ZMod p) ^ k * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k =
          ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
        · intro x hx; rw [mem_erase] at hx ⊢; exact ⟨mul_ne_zero g.ne_zero hx.1, mem_univ _⟩
        · intro x1 _ x2 _ h; exact mul_left_cancel₀ g.ne_zero h
        · intro y hy; rw [mem_erase] at hy
          refine ⟨((g⁻¹ : (ZMod p)ˣ) : ZMod p) * y, mem_erase.mpr ⟨mul_ne_zero g⁻¹.ne_zero hy.1, mem_univ _⟩, ?_⟩
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        · intro x _; rw [mul_pow]
      have hsub : ((g : ZMod p) ^ k - 1) * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg_ne)

private lemma sum_poly_eval_lt_2p2 {p : ℕ} [Fact p.Prime]
    (Q : Polynomial (ZMod p)) (hdeg : Q.natDegree < 2 * (p - 1)) :
    ∑ n ∈ range p, Q.eval (n : ZMod p) = -Q.coeff (p - 1) := by
  have hbij : ∑ n ∈ range p, Q.eval (n : ZMod p) = ∑ x : ZMod p, Q.eval x := by
    refine Finset.sum_bij (fun n _ => (n : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb heq
      simp only [mem_range] at ha hb
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
      exact this
    · intro x _; exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [hbij]
  have hexp : ∀ x : ZMod p, Q.eval x = ∑ r ∈ range (2 * (p - 1)), Q.coeff r * x ^ r := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hdeg]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pow_zmod']
  rw [Finset.sum_eq_single (p - 1)]
  · rw [if_pos ⟨by omega, dvd_refl _⟩]; ring
  · intro r hr hne
    simp only [mem_range] at hr
    have hnot : ¬(1 ≤ r ∧ (p - 1) ∣ r) := by
      rintro ⟨hr1, ⟨q, hq⟩⟩
      have hq0 : q ≠ 0 := by intro h0; subst h0; omega
      have hq1 : q ≠ 1 := by intro h1; subst h1; omega
      have hq2 : 2 ≤ q := by omega
      have : 2 * (p - 1) ≤ (p - 1) * q := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq2
      omega
    rw [if_neg hnot, mul_zero]
  · intro h; exfalso; apply h; simp only [mem_range]; omega

-- Top three coefficients of a product of linear factors ∏_{s ∈ l} (X - C s)
private lemma list_prod_linear_coeffs {R : Type} [CommRing R] (l : List R) :
    let P : Polynomial R := (l.map fun a => Polynomial.X - Polynomial.C a).prod
    (∀ k > l.length, P.coeff k = 0) ∧
    P.coeff l.length = 1 ∧
    (1 ≤ l.length → P.coeff (l.length - 1) = -l.sum) ∧
    (2 ≤ l.length → 2 * P.coeff (l.length - 2) = l.sum ^ 2 - (l.map (· ^ 2)).sum) := by
  induction l with
  | nil =>
    refine ⟨fun k hk => ?_, by simp, fun h => by simp at h, fun h => by simp at h⟩
    simp only [List.length_nil] at hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  | cons a t ih =>
    rcases ih with ⟨ih_gt, ih_top, ih_m1, ih_m2⟩
    set Q : Polynomial R := (t.map fun b => Polynomial.X - Polynomial.C b).prod
    have hP : ((a :: t).map fun b => Polynomial.X - Polynomial.C b).prod =
        (Polynomial.X - Polynomial.C a) * Q := by simp [Q]
    have hcoeff : ∀ k : ℕ, ((Polynomial.X - Polynomial.C a) * Q).coeff k =
        (Polynomial.X * Q).coeff k - a * Q.coeff k := by
      intro k; rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      simp only [List.length_cons] at hk
      rw [hP, hcoeff]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Polynomial.coeff_X_mul, ih_gt k' (by omega), ih_gt (k' + 1) (by omega)]; ring
    · simp only [List.length_cons]
      rw [hP, hcoeff, Polynomial.coeff_X_mul, ih_top, ih_gt (t.length + 1) (by omega)]; ring
    · intro _
      simp only [List.length_cons, Nat.add_sub_cancel, List.sum_cons]
      rw [hP, hcoeff]
      cases hlen : t.length with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, ← hlen, ih_top]
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero hlen
        subst ht0; simp
      | succ r =>
        rw [Polynomial.coeff_X_mul]
        have h1 : Q.coeff r = -t.sum := by
          have := ih_m1 (by omega); rwa [hlen, Nat.add_sub_cancel] at this
        rw [h1, ← hlen, ih_top]; ring
    · intro hlen2
      rw [hP, hcoeff]
      simp only [List.length_cons, List.sum_cons, List.map_cons]
      cases hlen : t.length with
      | zero => simp [hlen] at hlen2
      | succ r =>
        have hsub : r + 1 + 1 - 2 = r := by omega
        rw [hsub]
        cases r with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero]
          have ht1 : ∃ b, t = [b] := by
            cases t with
            | nil => simp at hlen
            | cons b t' =>
              simp at hlen
              exact ⟨b, by rw [hlen]⟩
          obtain ⟨b, rfl⟩ := ht1
          have hq0 : Q.coeff 0 = -b := by simpa using ih_m1 (by simp)
          rw [hq0]; simp; ring
        | succ r' =>
          rw [Polynomial.coeff_X_mul]
          have h1 : Q.coeff (r' + 1) = -t.sum := by
            have := ih_m1 (by omega); rwa [hlen, Nat.add_sub_cancel] at this
          have h2 : 2 * Q.coeff r' = t.sum ^ 2 - (t.map (· ^ 2)).sum := by
            have := ih_m2 (by omega)
            rwa [hlen, show r' + 1 + 1 - 2 = r' by omega] at this
          linear_combination h2 - 2 * a * h1

private lemma sum_range_id_int (n : ℕ) :
    2 * ∑ r ∈ range n, (r : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_sq_int (n : ℕ) :
    6 * ∑ r ∈ range n, (r : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private def S2_6 (i j : ℤ) : ℤ :=
  3 * (i * (i - 1) + j * (j - 1)) ^ 2 - (i * (i - 1) * (2 * i - 1) + j * (j - 1) * (2 * j - 1))

private def franel (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℤ) ^ 3

private def s6sum (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℤ) ^ 3 * S2_6 i ((n : ℤ) - i)

private lemma list_range_map_prod {R : Type} [CommRing R] (f : ℕ → R) (r : ℕ) :
    ((List.range r).map f).prod = ∏ s ∈ range r, f s := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ, ih]; simp

private lemma list_range_map_sum {R : Type} [CommRing R] (f : ℕ → R) (r : ℕ) :
    ((List.range r).map f).sum = ∑ s ∈ range r, f s := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma Xpoly_coeff_lt_m {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (k : ℕ) (hk : k < p / 2) :
    (Xpoly p).coeff k = 0 := by
  rw [Xpoly_coeff_eq]
  apply Finset.sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  have hi_lt : i < p := by omega
  have hj_lt : k - i < p := by omega
  let l : List (ZMod p) :=
    (List.range i).map (Nat.cast : ℕ → ZMod p) ++ (List.range i).map (Nat.cast : ℕ → ZMod p) ++
    (List.range (k - i)).map (Nat.cast : ℕ → ZMod p) ++ (List.range (k - i)).map (Nat.cast : ℕ → ZMod p)
  let Q : Polynomial (ZMod p) := (l.map fun a => Polynomial.X - Polynomial.C a).prod
  have hlen : l.length = 2 * k := by simp [l]; omega
  have hQ_eval : ∀ n : ℕ,
      (n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2 =
      ((i.factorial : ZMod p)⁻¹ ^ 2 * ((k - i).factorial : ZMod p)⁻¹ ^ 2) * Q.eval (n : ZMod p) := by
    intro n
    rw [choose_eq_falling_zmod n i hi_lt, choose_eq_falling_zmod n (k - i) hj_lt]
    have hprod_eq : ∀ r : ℕ,
        (((List.range r).map (Nat.cast : ℕ → ZMod p)).map fun a => Polynomial.X - Polynomial.C a).prod.eval (n : ZMod p) =
        ∏ s ∈ range r, ((n : ZMod p) - (s : ZMod p)) := by
      intro r
      rw [Polynomial.eval_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact list_range_map_prod (fun s : ℕ => (n : ZMod p) - (s : ZMod p)) r
    have hQ : Q.eval (n : ZMod p) =
        (∏ s ∈ range i, ((n : ZMod p) - (s : ZMod p))) ^ 2 *
          (∏ s ∈ range (k - i), ((n : ZMod p) - (s : ZMod p))) ^ 2 := by
      dsimp only [Q, l]
      simp only [List.map_append, List.prod_append, Polynomial.eval_mul, hprod_eq]
      ring
    rw [hQ]; ring
  have hQ_deg : Q.natDegree < 2 * (p - 1) := by
    have hle : Q.natDegree ≤ 2 * k := by
      rw [← hlen]; exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 (list_prod_linear_coeffs l).1
    omega
  have hQ_cp1 : Q.coeff (p - 1) = 0 := by
    have := (list_prod_linear_coeffs l).1 (p - 1) (by omega)
    exact this
  have hsum0 : ∑ n ∈ range p, (n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2 = 0 := by
    simp_rw [hQ_eval, ← Finset.mul_sum, sum_poly_eval_lt_2p2 Q hQ_deg, hQ_cp1, neg_zero, mul_zero]
  rw [hsum0, mul_zero]

private lemma X_pow_m_dvd_Xpoly {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    Polynomial.X ^ (p / 2) ∣ Xpoly p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  exact Xpoly_coeff_lt_m hp7 k hk

private lemma Xpoly_coeff_m {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ((p / 2).factorial : ZMod p) ^ 2 * (Xpoly p).coeff (p / 2) = -(franel (p / 2) : ZMod p) := by
  set m := p / 2 with hm_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  rw [Xpoly_coeff_eq, Finset.mul_sum]
  dsimp only [franel]; push_cast; rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have hi_lt : i < p := by omega
  have hj_lt : m - i < p := by omega
  let l : List (ZMod p) :=
    (List.range i).map (Nat.cast : ℕ → ZMod p) ++ (List.range i).map (Nat.cast : ℕ → ZMod p) ++
    (List.range (m - i)).map (Nat.cast : ℕ → ZMod p) ++ (List.range (m - i)).map (Nat.cast : ℕ → ZMod p)
  let Q : Polynomial (ZMod p) := (l.map fun a => Polynomial.X - Polynomial.C a).prod
  have hlen : l.length = p - 1 := by simp [l]; omega
  have hQ_eval : ∀ n : ℕ,
      (n.choose i : ZMod p) ^ 2 * (n.choose (m - i) : ZMod p) ^ 2 =
      ((i.factorial : ZMod p)⁻¹ ^ 2 * ((m - i).factorial : ZMod p)⁻¹ ^ 2) * Q.eval (n : ZMod p) := by
    intro n
    rw [choose_eq_falling_zmod n i hi_lt, choose_eq_falling_zmod n (m - i) hj_lt]
    have hprod_eq : ∀ r : ℕ,
        (((List.range r).map (Nat.cast : ℕ → ZMod p)).map fun a => Polynomial.X - Polynomial.C a).prod.eval (n : ZMod p) =
        ∏ s ∈ range r, ((n : ZMod p) - (s : ZMod p)) := by
      intro r
      rw [Polynomial.eval_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact list_range_map_prod (fun s : ℕ => (n : ZMod p) - (s : ZMod p)) r
    have hQ : Q.eval (n : ZMod p) =
        (∏ s ∈ range i, ((n : ZMod p) - (s : ZMod p))) ^ 2 *
          (∏ s ∈ range (m - i), ((n : ZMod p) - (s : ZMod p))) ^ 2 := by
      dsimp only [Q, l]
      simp only [List.map_append, List.prod_append, Polynomial.eval_mul, hprod_eq]
      ring
    rw [hQ]; ring
  have hQ_deg : Q.natDegree < 2 * (p - 1) := by
    have hle : Q.natDegree ≤ p - 1 := by
      rw [← hlen]; exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 (list_prod_linear_coeffs l).1
    omega
  have hQ_cp1 : Q.coeff (p - 1) = 1 := by
    rw [← hlen]; exact (list_prod_linear_coeffs l).2.1
  simp_rw [hQ_eval, ← Finset.mul_sum, sum_poly_eval_lt_2p2 Q hQ_deg, hQ_cp1]
  have hfac_eq : (m.factorial : ZMod p) = (m.choose i : ZMod p) * (i.factorial : ZMod p) * ((m - i).factorial : ZMod p) := by
    have := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.choose_mul_factorial_mul_factorial (show i ≤ m by omega))
    push_cast at this; exact this.symm
  have hifac : (i.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]; omega
  have hjfac : ((m - i).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]; omega
  rw [hfac_eq]
  field_simp [hifac, hjfac]

private lemma Xpoly_coeff_m_succ {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    6 * (((p / 2 + 1).factorial : ZMod p) ^ 2) * (Xpoly p).coeff (p / 2 + 1) =
      -(s6sum (p / 2 + 1) : ZMod p) := by
  set m := p / 2 with hm_def
  set k := m + 1 with hk_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  rw [Xpoly_coeff_eq, Finset.mul_sum]
  dsimp only [s6sum]; push_cast; rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have hi_lt : i < p := by omega
  have hj_lt : k - i < p := by omega
  let l : List (ZMod p) :=
    (List.range i).map (Nat.cast : ℕ → ZMod p) ++ (List.range i).map (Nat.cast : ℕ → ZMod p) ++
    (List.range (k - i)).map (Nat.cast : ℕ → ZMod p) ++ (List.range (k - i)).map (Nat.cast : ℕ → ZMod p)
  let Q : Polynomial (ZMod p) := (l.map fun a => Polynomial.X - Polynomial.C a).prod
  have hlen : l.length = p + 1 := by simp [l]; omega
  have hQ_eval : ∀ n : ℕ,
      (n.choose i : ZMod p) ^ 2 * (n.choose (k - i) : ZMod p) ^ 2 =
      ((i.factorial : ZMod p)⁻¹ ^ 2 * ((k - i).factorial : ZMod p)⁻¹ ^ 2) * Q.eval (n : ZMod p) := by
    intro n
    rw [choose_eq_falling_zmod n i hi_lt, choose_eq_falling_zmod n (k - i) hj_lt]
    have hprod_eq : ∀ r : ℕ,
        (((List.range r).map (Nat.cast : ℕ → ZMod p)).map fun a => Polynomial.X - Polynomial.C a).prod.eval (n : ZMod p) =
        ∏ s ∈ range r, ((n : ZMod p) - (s : ZMod p)) := by
      intro r
      rw [Polynomial.eval_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact list_range_map_prod (fun s : ℕ => (n : ZMod p) - (s : ZMod p)) r
    have hQ : Q.eval (n : ZMod p) =
        (∏ s ∈ range i, ((n : ZMod p) - (s : ZMod p))) ^ 2 *
          (∏ s ∈ range (k - i), ((n : ZMod p) - (s : ZMod p))) ^ 2 := by
      dsimp only [Q, l]
      simp only [List.map_append, List.prod_append, Polynomial.eval_mul, hprod_eq]
      ring
    rw [hQ]; ring
  have hQ_deg : Q.natDegree < 2 * (p - 1) := by
    have hle : Q.natDegree ≤ p + 1 := by
      rw [← hlen]; exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 (list_prod_linear_coeffs l).1
    omega
  have hQ_cp1 : 6 * Q.coeff (p - 1) = (S2_6 i ((k : ℤ) - i) : ZMod p) := by
    have h2 := (list_prod_linear_coeffs l).2.2.2 (by omega)
    rw [hlen, show p + 1 - 2 = p - 1 by omega] at h2
    -- Compute l.sum and (l.map (·^2)).sum!
    have hsum1 : ∀ r : ℕ, ((List.range r).map (Nat.cast : ℕ → ZMod p)).sum =
        ∑ s ∈ range r, (s : ZMod p) := fun r => list_range_map_sum (Nat.cast : ℕ → ZMod p) r
    have hsum2 : ∀ r : ℕ, (((List.range r).map (Nat.cast : ℕ → ZMod p)).map (· ^ 2)).sum =
        ∑ s ∈ range r, (s : ZMod p) ^ 2 := fun r => by
      rw [List.map_map]; exact list_range_map_sum (fun s : ℕ => (s : ZMod p) ^ 2) r
    have hl1 : l.sum = ((i : ZMod p) * ((i : ZMod p) - 1) + ((k - i : ℕ) : ZMod p) * (((k - i : ℕ) : ZMod p) - 1)) := by
      dsimp only [l]
      simp only [List.sum_append, hsum1]
      have hA := congrArg (fun z : ℤ => (z : ZMod p)) (sum_range_id_int i)
      have hB := congrArg (fun z : ℤ => (z : ZMod p)) (sum_range_id_int (k - i))
      push_cast at hA hB
      linear_combination hA + hB
    have hl2 : 3 * (l.map (· ^ 2)).sum =
        ((i : ZMod p) * ((i : ZMod p) - 1) * (2 * (i : ZMod p) - 1) +
          ((k - i : ℕ) : ZMod p) * (((k - i : ℕ) : ZMod p) - 1) * (2 * ((k - i : ℕ) : ZMod p) - 1)) := by
      dsimp only [l]
      simp only [List.map_append, List.sum_append, hsum2]
      have hA := congrArg (fun z : ℤ => (z : ZMod p)) (sum_range_sq_int i)
      have hB := congrArg (fun z : ℤ => (z : ZMod p)) (sum_range_sq_int (k - i))
      push_cast at hA hB
      linear_combination hA + hB
    have hsubk : ((k - i : ℕ) : ZMod p) = (k : ZMod p) - (i : ZMod p) := by
      rw [Nat.cast_sub (by omega)]
    dsimp only [S2_6]; push_cast
    rw [hsubk] at hl1 hl2
    linear_combination 3 * h2 + 3 * (l.sum + ((i : ZMod p) * ((i : ZMod p) - 1) + ((k : ZMod p) - (i : ZMod p)) * ((k : ZMod p) - (i : ZMod p) - 1))) * hl1 - hl2
  simp_rw [hQ_eval, ← Finset.mul_sum, sum_poly_eval_lt_2p2 Q hQ_deg]
  have hfac_eq : (k.factorial : ZMod p) = (k.choose i : ZMod p) * (i.factorial : ZMod p) * ((k - i).factorial : ZMod p) := by
    have := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega))
    push_cast at this; exact this.symm
  have hifac : (i.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]; omega
  have hjfac : ((k - i).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]; omega
  rw [hfac_eq]
  calc 6 * ((k.choose i : ZMod p) * (i.factorial : ZMod p) * ((k - i).factorial : ZMod p)) ^ 2 *
        ((k.choose i : ZMod p) * ((i.factorial : ZMod p)⁻¹ ^ 2 * ((k - i).factorial : ZMod p)⁻¹ ^ 2 * -Q.coeff (p - 1)))
      = -((k.choose i : ZMod p) ^ 3 *
          ((i.factorial : ZMod p) * (i.factorial : ZMod p)⁻¹) ^ 2 *
          (((k - i).factorial : ZMod p) * ((k - i).factorial : ZMod p)⁻¹) ^ 2 *
          (6 * Q.coeff (p - 1))) := by ring
    _ = -((k.choose i : ZMod p) ^ 3 * (S2_6 i ((k : ℤ) - i) : ZMod p)) := by
          rw [mul_inv_cancel₀ hifac, mul_inv_cancel₀ hjfac, hQ_cp1]; ring

-- Two tiny WZ telescoping identities for franel and s6sum
private lemma choose_pred_mul (n i : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * ((n - 1).choose i : ℤ) = ((n : ℤ) - i) * (n.choose i : ℤ) := by
  by_cases hi : i ≤ n
  · have hnat := Nat.choose_mul_succ_eq (n - 1) i
    rw [Nat.sub_add_cancel hn] at hnat
    have hc := congrArg (fun a : ℕ => (a : ℤ)) hnat
    push_cast [Nat.cast_sub hi] at hc
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma choose_succ_mul (n i : ℕ) :
    ((i : ℤ) + 1) * (n.choose (i + 1) : ℤ) = ((n : ℤ) - i) * (n.choose i : ℤ) := by
  by_cases hi : i ≤ n
  · have hnat := Nat.choose_succ_right_eq n i
    have hc := congrArg (fun a : ℕ => (a : ℤ)) hnat
    push_cast [Nat.cast_sub hi] at hc
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma s6sum_recurrence (n : ℕ) (hn : 1 ≤ n) :
    s6sum n = ((n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - (n : ℤ)) * franel n +
      (-2 * (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2) * franel (n - 1) := by
  let Gb (i : ℕ) : ℤ := (n.choose i : ℤ) ^ 3 * (i : ℤ) ^ 3 *
    (4 * (n : ℤ) ^ 2 - 6 * (n : ℤ) * (i : ℤ) + 6 * (n : ℤ) - 2)
  have hterm : ∀ i : ℕ,
      (n : ℤ) * ((S2_6 i ((n : ℤ) - i) - ((n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - (n : ℤ))) *
        (n.choose i : ℤ) ^ 3) -
      (n : ℤ) * ((-2 * (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2) * ((n - 1).choose i : ℤ) ^ 3) =
      Gb (i + 1) - Gb i := by
    intro i
    have h1 : (n.choose (i + 1) : ℤ) ^ 3 * ((i : ℤ) + 1) ^ 3 = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by
      have h := choose_succ_mul n i
      calc (n.choose (i + 1) : ℤ) ^ 3 * ((i : ℤ) + 1) ^ 3 = (((i : ℤ) + 1) * (n.choose (i + 1) : ℤ)) ^ 3 := by ring
        _ = (((n : ℤ) - i) * (n.choose i : ℤ)) ^ 3 := by rw [h]
        _ = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by ring
    have h2 : (n : ℤ) ^ 3 * ((n - 1).choose i : ℤ) ^ 3 = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by
      have h := choose_pred_mul n i hn
      calc (n : ℤ) ^ 3 * ((n - 1).choose i : ℤ) ^ 3 = ((n : ℤ) * ((n - 1).choose i : ℤ)) ^ 3 := by ring
        _ = (((n : ℤ) - i) * (n.choose i : ℤ)) ^ 3 := by rw [h]
        _ = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by ring
    dsimp only [Gb, S2_6]
    push_cast
    linear_combination (2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) - 4) * h2 -
      (4 * (n : ℤ) ^ 2 - 6 * (n : ℤ) * ((i : ℤ) + 1) + 6 * (n : ℤ) - 2) * h1
  have hsum := Finset.sum_congr (s₁ := range (n + 1)) rfl (fun i _ => hterm i)
  rw [Finset.sum_range_sub Gb (n + 1)] at hsum
  have hGb0 : Gb 0 = 0 := by simp [Gb]
  have hGbn1 : Gb (n + 1) = 0 := by simp [Gb]
  rw [hGbn1, hGb0, sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hfr1 : ∑ i ∈ range (n + 1), ((n - 1).choose i : ℤ) ^ 3 = franel (n - 1) := by
    dsimp only [franel]
    rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by omega : n - 1 < n - 1 + 1)]
    simp
  have hA : ∑ i ∈ range (n + 1),
      (S2_6 i ((n : ℤ) - i) - ((n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - (n : ℤ))) *
        (n.choose i : ℤ) ^ 3 =
      s6sum n - ((n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - (n : ℤ)) * franel n := by
    dsimp only [s6sum, franel]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hB : ∑ i ∈ range (n + 1),
      (-2 * (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2) * ((n - 1).choose i : ℤ) ^ 3 =
      (-2 * (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2) * franel (n - 1) := by
    rw [← Finset.mul_sum, hfr1]
  rw [hA, hB] at hsum
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hmul : (n : ℤ) * (s6sum n - (((n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - (n : ℤ)) * franel n +
      (-2 * (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2) * franel (n - 1))) = 0 := by
    linear_combination hsum
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn0)

private lemma franel_recurrence (n : ℕ) (hn : 2 ≤ n) :
    (n : ℤ) ^ 2 * franel n = (7 * (n : ℤ) ^ 2 - 7 * (n : ℤ) + 2) * franel (n - 1) +
      8 * ((n : ℤ) - 1) ^ 2 * franel (n - 2) := by
  let Ga (i : ℕ) : ℤ := (n.choose i : ℤ) ^ 3 * (i : ℤ) ^ 3 *
    (-14 * (n : ℤ) ^ 3 + 27 * (n : ℤ) ^ 2 * (i : ℤ) + 10 * (n : ℤ) ^ 2 -
      18 * (n : ℤ) * (i : ℤ) ^ 2 - 15 * (n : ℤ) * (i : ℤ) + 4 * (i : ℤ) ^ 3 + 6 * (i : ℤ) ^ 2)
  have hterm : ∀ i : ℕ,
      (n : ℤ) ^ 3 * ((n : ℤ) - 1) *
        ((n : ℤ) ^ 2 * (n.choose i : ℤ) ^ 3 -
          (7 * (n : ℤ) ^ 2 - 7 * (n : ℤ) + 2) * ((n - 1).choose i : ℤ) ^ 3 -
          8 * ((n : ℤ) - 1) ^ 2 * ((n - 2).choose i : ℤ) ^ 3) =
      Ga (i + 1) - Ga i := by
    intro i
    have h1 : (n.choose (i + 1) : ℤ) ^ 3 * ((i : ℤ) + 1) ^ 3 = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by
      have h := choose_succ_mul n i
      calc (n.choose (i + 1) : ℤ) ^ 3 * ((i : ℤ) + 1) ^ 3 = (((i : ℤ) + 1) * (n.choose (i + 1) : ℤ)) ^ 3 := by ring
        _ = (((n : ℤ) - i) * (n.choose i : ℤ)) ^ 3 := by rw [h]
        _ = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by ring
    have h2 : (n : ℤ) ^ 3 * ((n - 1).choose i : ℤ) ^ 3 = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by
      have h := choose_pred_mul n i (by omega)
      calc (n : ℤ) ^ 3 * ((n - 1).choose i : ℤ) ^ 3 = ((n : ℤ) * ((n - 1).choose i : ℤ)) ^ 3 := by ring
        _ = (((n : ℤ) - i) * (n.choose i : ℤ)) ^ 3 := by rw [h]
        _ = ((n : ℤ) - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by ring
    have h3 : (n : ℤ) ^ 3 * ((n : ℤ) - 1) ^ 3 * ((n - 2).choose i : ℤ) ^ 3 =
        ((n : ℤ) - i) ^ 3 * ((n : ℤ) - 1 - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by
      have hA := choose_pred_mul n i (by omega)
      have hB := choose_pred_mul (n - 1) i (by omega)
      rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hB
      have hAB : (n : ℤ) * ((n : ℤ) - 1) * ((n - 2).choose i : ℤ) =
          ((n : ℤ) - i) * ((n : ℤ) - 1 - i) * (n.choose i : ℤ) := by
        calc (n : ℤ) * ((n : ℤ) - 1) * ((n - 2).choose i : ℤ)
            = (n : ℤ) * (((n : ℤ) - 1) * ((n - 2).choose i : ℤ)) := by ring
          _ = (n : ℤ) * (((n : ℤ) - 1 - i) * ((n - 1).choose i : ℤ)) := by rw [hB]
          _ = ((n : ℤ) - 1 - i) * ((n : ℤ) * ((n - 1).choose i : ℤ)) := by ring
          _ = ((n : ℤ) - 1 - i) * (((n : ℤ) - i) * (n.choose i : ℤ)) := by rw [hA]
          _ = ((n : ℤ) - i) * ((n : ℤ) - 1 - i) * (n.choose i : ℤ) := by ring
      calc (n : ℤ) ^ 3 * ((n : ℤ) - 1) ^ 3 * ((n - 2).choose i : ℤ) ^ 3
          = ((n : ℤ) * ((n : ℤ) - 1) * ((n - 2).choose i : ℤ)) ^ 3 := by ring
        _ = (((n : ℤ) - i) * ((n : ℤ) - 1 - i) * (n.choose i : ℤ)) ^ 3 := by rw [hAB]
        _ = ((n : ℤ) - i) ^ 3 * ((n : ℤ) - 1 - i) ^ 3 * (n.choose i : ℤ) ^ 3 := by ring
    dsimp only [Ga]
    push_cast
    linear_combination -((n : ℤ) - 1) * (7 * (n : ℤ) ^ 2 - 7 * (n : ℤ) + 2) * h2 -
      8 * h3 -
      (-14 * (n : ℤ) ^ 3 + 27 * (n : ℤ) ^ 2 * ((i : ℤ) + 1) + 10 * (n : ℤ) ^ 2 -
        18 * (n : ℤ) * ((i : ℤ) + 1) ^ 2 - 15 * (n : ℤ) * ((i : ℤ) + 1) +
        4 * ((i : ℤ) + 1) ^ 3 + 6 * ((i : ℤ) + 1) ^ 2) * h1
  have hsum := Finset.sum_congr (s₁ := range (n + 1)) rfl (fun i _ => hterm i)
  rw [Finset.sum_range_sub Ga (n + 1)] at hsum
  have hGa0 : Ga 0 = 0 := by simp [Ga]
  have hGan1 : Ga (n + 1) = 0 := by simp [Ga]
  rw [hGan1, hGa0, sub_zero, ← Finset.mul_sum] at hsum
  have hfr1 : ∑ i ∈ range (n + 1), ((n - 1).choose i : ℤ) ^ 3 = franel (n - 1) := by
    dsimp only [franel]
    rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by omega : n - 1 < n - 1 + 1)]; simp
  have hfr2 : ∑ i ∈ range (n + 1), ((n - 2).choose i : ℤ) ^ 3 = franel (n - 2) := by
    dsimp only [franel]
    rw [show n + 1 = (n - 2 + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 2 + 1),
      Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 2 + 1 + 1)]; simp
  have hinner : ∑ i ∈ range (n + 1),
      ((n : ℤ) ^ 2 * (n.choose i : ℤ) ^ 3 -
        (7 * (n : ℤ) ^ 2 - 7 * (n : ℤ) + 2) * ((n - 1).choose i : ℤ) ^ 3 -
        8 * ((n : ℤ) - 1) ^ 2 * ((n - 2).choose i : ℤ) ^ 3) =
      (n : ℤ) ^ 2 * franel n - (7 * (n : ℤ) ^ 2 - 7 * (n : ℤ) + 2) * franel (n - 1) -
        8 * ((n : ℤ) - 1) ^ 2 * franel (n - 2) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfr1, hfr2]
    rfl
  rw [hinner] at hsum
  have hfac_ne : (n : ℤ) ^ 3 * ((n : ℤ) - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (by omega)) (by omega)
  linear_combination (mul_eq_zero.mp hsum).resolve_left hfac_ne

private lemma Xpoly_ne_zero {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    Xpoly p ≠ 0 := by
  intro hX0
  set m := p / 2 with hm_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  have hfm : (franel m : ZMod p) = 0 := by
    have h := Xpoly_coeff_m hp7
    rw [hX0, Polynomial.coeff_zero, mul_zero] at h
    exact neg_eq_zero.mp h.symm
  have hs6m1 : (s6sum (m + 1) : ZMod p) = 0 := by
    have h := Xpoly_coeff_m_succ hp7
    rw [hX0, Polynomial.coeff_zero, mul_zero] at h
    exact neg_eq_zero.mp h.symm
  have hrec_m1 := congrArg (fun z : ℤ => (z : ZMod p)) (s6sum_recurrence (m + 1) (by omega))
  push_cast at hrec_m1
  rw [hs6m1, hfm, mul_zero, add_zero] at hrec_m1
  have h2m1 : (2 : ZMod p) * ((m : ZMod p) + 1) = 1 := by
    have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [hm, ZMod.natCast_self]
    push_cast at h0; linear_combination h0
  have hcoeff16 : (16 : ZMod p) * (((m : ZMod p) + 1) ^ 4 - 2 * ((m : ZMod p) + 1) ^ 3 +
      4 * ((m : ZMod p) + 1) ^ 2 - ((m : ZMod p) + 1)) = 5 := by
    have h1 : (16 : ZMod p) * (((m : ZMod p) + 1) ^ 4 - 2 * ((m : ZMod p) + 1) ^ 3 +
        4 * ((m : ZMod p) + 1) ^ 2 - ((m : ZMod p) + 1)) =
        (2 * ((m : ZMod p) + 1)) ^ 4 - 4 * (2 * ((m : ZMod p) + 1)) ^ 3 +
          16 * (2 * ((m : ZMod p) + 1)) ^ 2 - 8 * (2 * ((m : ZMod p) + 1)) := by ring
    rw [h1, h2m1]; ring
  have h5fm1 : (5 : ZMod p) * (franel (m + 1) : ZMod p) = 0 := by
    calc (5 : ZMod p) * (franel (m + 1) : ZMod p)
        = (16 : ZMod p) * ((((m : ZMod p) + 1) ^ 4 - 2 * ((m : ZMod p) + 1) ^ 3 +
            4 * ((m : ZMod p) + 1) ^ 2 - ((m : ZMod p) + 1)) * (franel (m + 1) : ZMod p)) := by
            rw [← mul_assoc, hcoeff16]
      _ = 16 * 0 := by rw [← hrec_m1]
      _ = 0 := mul_zero _
  have h5ne : (5 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have hfm1 : (franel (m + 1) : ZMod p) = 0 := (mul_eq_zero.mp h5fm1).resolve_left h5ne
  -- Downward induction: for all d ≤ m, franel (m - d) = 0 and franel (m + 1 - d) = 0 in ZMod p!
  have hdown : ∀ d : ℕ, d ≤ m →
      (franel (m - d) : ZMod p) = 0 ∧ (franel (m + 1 - d) : ZMod p) = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using ⟨hfm, hfm1⟩
    | succ d ih =>
      intro hle
      obtain ⟨hcur, hnext⟩ := ih (by omega)
      refine ⟨?_, by rw [show m + 1 - (d + 1) = m - d by omega]; exact hcur⟩
      have hrec := congrArg (fun z : ℤ => (z : ZMod p)) (franel_recurrence (m + 1 - d) (by omega))
      push_cast at hrec
      rw [show m + 1 - d - 1 = m - d by omega, show m + 1 - d - 2 = m - (d + 1) by omega,
        hnext, hcur, mul_zero, mul_zero, zero_add] at hrec
      have h8ne : (8 : ZMod p) ≠ 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
          intro hd; have := Nat.le_of_dvd (by decide) hd; omega
        rw [show (8 : ZMod p) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2ne
      have hk_ne : ((m + 1 - d : ℕ) : ZMod p) - 1 ≠ 0 := by
        rw [show ((m + 1 - d : ℕ) : ZMod p) - 1 = ((m - d : ℕ) : ZMod p) by
          rw [show m + 1 - d = (m - d) + 1 by omega]; push_cast; ring]
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have hcoef_ne : (8 : ZMod p) * (((m + 1 - d : ℕ) : ZMod p) - 1) ^ 2 ≠ 0 :=
        mul_ne_zero h8ne (pow_ne_zero 2 hk_ne)
      exact (mul_eq_zero.mp hrec.symm).resolve_left hcoef_ne
  have hf0 : (franel 0 : ZMod p) = 0 := by
    have := (hdown m le_rfl).1
    rwa [Nat.sub_self] at this
  have hf0_one : (franel 0 : ZMod p) = 1 := by simp [franel]
  rw [hf0_one] at hf0
  exact one_ne_zero hf0

end Sec45

section Sec6
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

/-! ### Section 6: Generic Euler derivations and lifted derivations -/

private noncomputable def derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k ((k : R) * f.coeff k)

private lemma derivL_coeff {R : Type} [CommRing R] (f : LaurentPolynomial R) (m : ℤ) :
    (derivL f).coeff m = (m : R) * f.coeff m := by
  classical
  dsimp only [derivL]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma derivL_add {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f + g) = derivL f + derivL g := by
  ext m; simp only [derivL_coeff, coeff_add, Finsupp.add_apply, mul_add]

private lemma derivL_zero {R : Type} [CommRing R] : derivL (0 : LaurentPolynomial R) = 0 := by
  ext m; simp [derivL_coeff, coeff_zero]

private lemma derivL_single {R : Type} [CommRing R] (k : ℤ) (r : R) :
    derivL (single k r) = single k ((k : R) * r) := by
  ext m
  rw [derivL_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma T_eq_singleL {R : Type} [CommRing R] (k : ℤ) :
    (T k : LaurentPolynomial R) = single k 1 := by
  rw [single_eq_C_mul_T, map_one, one_mul]

private lemma derivL_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f * g) = derivL f * g + f * derivL g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivL_zero]
  | add f1 f2 ih1 ih2 => rw [add_mul, derivL_add, derivL_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [derivL_zero]
    | add g1 g2 ih1 ih2 => rw [mul_add, derivL_add, derivL_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      ext m
      rw [single_mul_single, derivL_coeff, coeff_add,
        derivL_single, derivL_single, single_mul_single, single_mul_single,
        Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; push_cast; ring
      · simp

private lemma derivL_T {R : Type} [CommRing R] (k : ℤ) :
    derivL (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := by
  conv_lhs => rw [T_eq_singleL]
  rw [derivL_single, mul_one, show (k : LaurentPolynomial R) = C (k : R) by simp, single_eq_C_mul_T]

private lemma derivL_C {R : Type} [CommRing R] (r : R) : derivL (C r) = 0 := by
  rw [← single_eq_C, derivL_single]; simp

private lemma derivL_one {R : Type} [CommRing R] : derivL (1 : LaurentPolynomial R) = 0 := by
  rw [← map_one C]; exact derivL_C 1

private lemma ctL_derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) : ctL (derivL f) = 0 := by
  rw [ctL_apply, derivL_coeff]; simp

private noncomputable def derivLHom {R : Type} [CommRing R] :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := derivL
  map_zero' := derivL_zero
  map_add' := derivL_add

private noncomputable def liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k (d (f.coeff k))

private lemma liftD_coeff {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) (m : ℤ) :
    (liftD d f).coeff m = d (f.coeff m) := by
  classical
  dsimp only [liftD]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma liftD_add {R : Type} [CommRing R] (d : R →+ R) (f g : LaurentPolynomial R) :
    liftD d (f + g) = liftD d f + liftD d g := by
  ext m; simp [liftD_coeff, d.map_add, coeff_add]

private lemma liftD_zero {R : Type} [CommRing R] (d : R →+ R) :
    liftD d (0 : LaurentPolynomial R) = 0 := by
  ext m; simp [liftD_coeff, coeff_zero]

private noncomputable def liftDHom {R : Type} [CommRing R] (d : R →+ R) :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := liftD d
  map_zero' := liftD_zero d
  map_add' := liftD_add d

private lemma liftD_single {R : Type} [CommRing R] (d : R →+ R) (k : ℤ) (r : R) :
    liftD d (single k r) = single k (d r) := by
  ext m
  rw [liftD_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp [map_zero]

private lemma liftD_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftD d (f * g) = liftD d f * g + f * liftD d g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [liftD_zero]
  | add f1 f2 ih1 ih2 => rw [add_mul, liftD_add, liftD_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [liftD_zero]
    | add g1 g2 ih1 ih2 => rw [mul_add, liftD_add, liftD_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      rw [single_mul_single, liftD_single, liftD_single, liftD_single,
        single_mul_single, single_mul_single, hleib]
      ext m
      rw [coeff_add, Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp

private lemma liftD_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftD d (T k) = 0 := by
  rw [T_eq_singleL, liftD_single, hd1]; simp

private lemma liftD_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftD d (C r) = C (d r) := by
  rw [← single_eq_C, ← single_eq_C, liftD_single]

private lemma ctL_liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    ctL (liftD d f) = d (ctL f) :=
  liftD_coeff d f 0

private lemma deriv_pow_gen {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b, d (a * b) = d a * b + a * d b) (f : R) (n : ℕ) :
    d (f ^ (n + 1)) = ((n + 1 : ℕ) : R) * d f * f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' f (n + 1), hleib, ih]
    push_cast; ring

private lemma deriv_nat_zero {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (n : ℕ) :
    d (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih, hd1]

private lemma deriv_ofNat_zero {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0)
    (n : ℕ) [n.AtLeastTwo] : d (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat]; exact deriv_nat_zero d hd1 n

private lemma deriv_x_pow {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0)
    (hleib : ∀ a b, d (a * b) = d a * b + a * d b) {x : R} (hx : d x = x) (a : ℕ) :
    d (x ^ a) = (a : R) * x ^ a := by
  cases a with
  | zero => simp [hd1]
  | succ a => rw [deriv_pow_gen d hleib x a, hx, pow_succ' x a]; ring

private lemma deriv_const_pow {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0)
    (hleib : ∀ a b, d (a * b) = d a * b + a * d b) {y : R} (hy : d y = 0) (b : ℕ) :
    d (y ^ b) = 0 := by
  cases b with
  | zero => simp [hd1]
  | succ b => rw [deriv_pow_gen d hleib y b, hy, mul_zero, zero_mul]

/-! ### Griffiths-Dwork certificate polynomials and 9 t-layers -/

section GDCert
variable {R : Type} [CommRing R]
private def D0 (x y : R) : R := x ^ 2 * y ^ 4 + 2 * x ^ 3 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + x ^ 4 * y ^ 2 + 2 * x ^ 4 * y ^ 3 + x ^ 4 * y ^ 4
private def Dx0 (x y : R) : R := 2 * x ^ 3 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 2 * x ^ 4 * y ^ 2 + 4 * x ^ 4 * y ^ 3 + 2 * x ^ 4 * y ^ 4
private def D1 (x y : R) : R := 2 * x * y ^ 3 + 2 * x * y ^ 4 + 4 * x ^ 2 * y ^ 2 + 8 * x ^ 2 * y ^ 3 + 4 * x ^ 2 * y ^ 4 + 2 * x ^ 3 * y + 8 * x ^ 3 * y ^ 2 + 8 * x ^ 3 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 2 * x ^ 4 * y + 4 * x ^ 4 * y ^ 2 + 2 * x ^ 4 * y ^ 3
private def Dx1 (x y : R) : R := -2 * x * y ^ 3 - 2 * x * y ^ 4 + 2 * x ^ 3 * y + 8 * x ^ 3 * y ^ 2 + 8 * x ^ 3 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 4 * x ^ 4 * y + 8 * x ^ 4 * y ^ 2 + 4 * x ^ 4 * y ^ 3
private def D2 (x y : R) : R := y ^ 2 + 2 * y ^ 3 + y ^ 4 - 2 * x * y + 2 * x * y ^ 2 + 6 * x * y ^ 3 + 2 * x * y ^ 4 + x ^ 2 + 2 * x ^ 2 * y + 6 * x ^ 2 * y ^ 2 + 6 * x ^ 2 * y ^ 3 + x ^ 2 * y ^ 4 + 2 * x ^ 3 + 6 * x ^ 3 * y + 6 * x ^ 3 * y ^ 2 + 2 * x ^ 3 * y ^ 3 + x ^ 4 + 2 * x ^ 4 * y + x ^ 4 * y ^ 2
private def Dx2 (x y : R) : R := -2 * y ^ 2 - 4 * y ^ 3 - 2 * y ^ 4 + 2 * x * y - 2 * x * y ^ 2 - 6 * x * y ^ 3 - 2 * x * y ^ 4 + 2 * x ^ 3 + 6 * x ^ 3 * y + 6 * x ^ 3 * y ^ 2 + 2 * x ^ 3 * y ^ 3 + 2 * x ^ 4 + 4 * x ^ 4 * y + 2 * x ^ 4 * y ^ 2
private def P0 (x y : R) : R := x ^ 2 * y ^ 8 - 67 * x ^ 3 * y ^ 7 + 72 * x ^ 3 * y ^ 8 + 7 * x ^ 4 * y ^ 6 - 117 * x ^ 4 * y ^ 7 + 188 * x ^ 4 * y ^ 8 + 267 * x ^ 5 * y ^ 5 + 131 * x ^ 5 * y ^ 6 + 121 * x ^ 5 * y ^ 7 + 169 * x ^ 5 * y ^ 8 + 238 * x ^ 6 * y ^ 4 + 400 * x ^ 6 * y ^ 5 + 462 * x ^ 6 * y ^ 6 + 384 * x ^ 6 * y ^ 7 + 63 * x ^ 6 * y ^ 8 + 44 * x ^ 7 * y ^ 3 + 39 * x ^ 7 * y ^ 4 + 34 * x ^ 7 * y ^ 5 + 378 * x ^ 7 * y ^ 6 + 293 * x ^ 7 * y ^ 7 + 17 * x ^ 7 * y ^ 8 - 2 * x ^ 8 * y ^ 2 - 41 * x ^ 8 * y ^ 3 - 199 * x ^ 8 * y ^ 4 - 152 * x ^ 8 * y ^ 5 + 82 * x ^ 8 * y ^ 6 + 80 * x ^ 8 * y ^ 7 + 6 * x ^ 8 * y ^ 8
private def Px0 (x y : R) : R := -2 * x ^ 2 * y ^ 8 + 67 * x ^ 3 * y ^ 7 - 72 * x ^ 3 * y ^ 8 + 267 * x ^ 5 * y ^ 5 + 131 * x ^ 5 * y ^ 6 + 121 * x ^ 5 * y ^ 7 + 169 * x ^ 5 * y ^ 8 + 476 * x ^ 6 * y ^ 4 + 800 * x ^ 6 * y ^ 5 + 924 * x ^ 6 * y ^ 6 + 768 * x ^ 6 * y ^ 7 + 126 * x ^ 6 * y ^ 8 + 132 * x ^ 7 * y ^ 3 + 117 * x ^ 7 * y ^ 4 + 102 * x ^ 7 * y ^ 5 + 1134 * x ^ 7 * y ^ 6 + 879 * x ^ 7 * y ^ 7 + 51 * x ^ 7 * y ^ 8 - 8 * x ^ 8 * y ^ 2 - 164 * x ^ 8 * y ^ 3 - 796 * x ^ 8 * y ^ 4 - 608 * x ^ 8 * y ^ 5 + 328 * x ^ 8 * y ^ 6 + 320 * x ^ 8 * y ^ 7 + 24 * x ^ 8 * y ^ 8
private def P1 (x y : R) : R := -x * y ^ 7 + 2 * x * y ^ 8 - 44 * x ^ 2 * y ^ 6 - 284 * x ^ 2 * y ^ 7 - 140 * x ^ 2 * y ^ 8 - 28 * x ^ 3 * y ^ 5 - 1007 * x ^ 3 * y ^ 6 - 929 * x ^ 3 * y ^ 7 - 824 * x ^ 3 * y ^ 8 + 5 * x ^ 4 * y ^ 4 - 725 * x ^ 4 * y ^ 5 - 2239 * x ^ 4 * y ^ 6 - 1568 * x ^ 4 * y ^ 7 - 1794 * x ^ 4 * y ^ 8 - 78 * x ^ 5 * y ^ 3 - 200 * x ^ 5 * y ^ 4 - 1582 * x ^ 5 * y ^ 5 - 2050 * x ^ 5 * y ^ 6 - 1794 * x ^ 5 * y ^ 7 - 1911 * x ^ 5 * y ^ 8 - 69 * x ^ 6 * y ^ 2 - 186 * x ^ 6 * y ^ 3 + 252 * x ^ 6 * y ^ 4 + 72 * x ^ 6 * y ^ 5 - 177 * x ^ 6 * y ^ 6 - 1200 * x ^ 6 * y ^ 7 - 1060 * x ^ 6 * y ^ 8 - x ^ 7 * y + 9 * x ^ 7 * y ^ 2 + 1174 * x ^ 7 * y ^ 3 + 2936 * x ^ 7 * y ^ 4 + 3012 * x ^ 7 * y ^ 5 + 1251 * x ^ 7 * y ^ 6 - 328 * x ^ 7 * y ^ 7 - 297 * x ^ 7 * y ^ 8 - x ^ 8 * y + 450 * x ^ 8 * y ^ 2 + 1598 * x ^ 8 * y ^ 3 + 2479 * x ^ 8 * y ^ 4 + 2020 * x ^ 8 * y ^ 5 + 724 * x ^ 8 * y ^ 6 - 36 * x ^ 8 * y ^ 8
private def Px1 (x y : R) : R := 3 * x * y ^ 7 - 6 * x * y ^ 8 + 88 * x ^ 2 * y ^ 6 + 568 * x ^ 2 * y ^ 7 + 280 * x ^ 2 * y ^ 8 + 28 * x ^ 3 * y ^ 5 + 1007 * x ^ 3 * y ^ 6 + 929 * x ^ 3 * y ^ 7 + 824 * x ^ 3 * y ^ 8 - 78 * x ^ 5 * y ^ 3 - 200 * x ^ 5 * y ^ 4 - 1582 * x ^ 5 * y ^ 5 - 2050 * x ^ 5 * y ^ 6 - 1794 * x ^ 5 * y ^ 7 - 1911 * x ^ 5 * y ^ 8 - 138 * x ^ 6 * y ^ 2 - 372 * x ^ 6 * y ^ 3 + 504 * x ^ 6 * y ^ 4 + 144 * x ^ 6 * y ^ 5 - 354 * x ^ 6 * y ^ 6 - 2400 * x ^ 6 * y ^ 7 - 2120 * x ^ 6 * y ^ 8 - 3 * x ^ 7 * y + 27 * x ^ 7 * y ^ 2 + 3522 * x ^ 7 * y ^ 3 + 8808 * x ^ 7 * y ^ 4 + 9036 * x ^ 7 * y ^ 5 + 3753 * x ^ 7 * y ^ 6 - 984 * x ^ 7 * y ^ 7 - 891 * x ^ 7 * y ^ 8 - 4 * x ^ 8 * y + 1800 * x ^ 8 * y ^ 2 + 6392 * x ^ 8 * y ^ 3 + 9916 * x ^ 8 * y ^ 4 + 8080 * x ^ 8 * y ^ 5 + 2896 * x ^ 8 * y ^ 6 - 144 * x ^ 8 * y ^ 8
private def P2 (x y : R) : R := -2 * y ^ 6 - y ^ 7 + y ^ 8 + x * y ^ 5 - 366 * x * y ^ 6 - 299 * x * y ^ 7 - 496 * x * y ^ 8 - 200 * x ^ 2 * y ^ 4 + 83 * x ^ 2 * y ^ 5 - 473 * x ^ 2 * y ^ 6 - 1258 * x ^ 2 * y ^ 7 - 2006 * x ^ 2 * y ^ 8 + 265 * x ^ 3 * y ^ 3 + 5 * x ^ 3 * y ^ 4 - 85 * x ^ 3 * y ^ 5 + 394 * x ^ 3 * y ^ 6 - 2615 * x ^ 3 * y ^ 7 - 3023 * x ^ 3 * y ^ 8 - 3 * x ^ 4 * y ^ 2 + 287 * x ^ 4 * y ^ 3 - 485 * x ^ 4 * y ^ 4 - 1162 * x ^ 4 * y ^ 5 + 1054 * x ^ 4 * y ^ 6 - 2671 * x ^ 4 * y ^ 7 - 1586 * x ^ 4 * y ^ 8 - 142 * x ^ 5 * y - 509 * x ^ 5 * y ^ 2 + 550 * x ^ 5 * y ^ 3 - 5 * x ^ 5 * y ^ 4 + 1881 * x ^ 5 * y ^ 6 - 473 * x ^ 5 * y ^ 7 + 872 * x ^ 5 * y ^ 8 + x ^ 6 - 229 * x ^ 6 * y + 522 * x ^ 6 * y ^ 2 + 3547 * x ^ 6 * y ^ 3 + 3140 * x ^ 6 * y ^ 4 + 1622 * x ^ 6 * y ^ 5 + 1220 * x ^ 6 * y ^ 6 + 879 * x ^ 6 * y ^ 7 + 1547 * x ^ 6 * y ^ 8 + 2 * x ^ 7 + 156 * x ^ 7 * y + 1873 * x ^ 7 * y ^ 2 + 3150 * x ^ 7 * y ^ 3 + 335 * x ^ 7 * y ^ 4 - 2119 * x ^ 7 * y ^ 5 - 1551 * x ^ 7 * y ^ 6 + 120 * x ^ 7 * y ^ 7 + 693 * x ^ 7 * y ^ 8 + x ^ 8 + 243 * x ^ 8 * y + 717 * x ^ 8 * y ^ 2 - 147 * x ^ 8 * y ^ 3 - 2120 * x ^ 8 * y ^ 4 - 2533 * x ^ 8 * y ^ 5 - 1341 * x ^ 8 * y ^ 6 - 216 * x ^ 8 * y ^ 7 + 90 * x ^ 8 * y ^ 8
private def Px2 (x y : R) : R := 8 * y ^ 6 + 4 * y ^ 7 - 4 * y ^ 8 - 3 * x * y ^ 5 + 1098 * x * y ^ 6 + 897 * x * y ^ 7 + 1488 * x * y ^ 8 + 400 * x ^ 2 * y ^ 4 - 166 * x ^ 2 * y ^ 5 + 946 * x ^ 2 * y ^ 6 + 2516 * x ^ 2 * y ^ 7 + 4012 * x ^ 2 * y ^ 8 - 265 * x ^ 3 * y ^ 3 - 5 * x ^ 3 * y ^ 4 + 85 * x ^ 3 * y ^ 5 - 394 * x ^ 3 * y ^ 6 + 2615 * x ^ 3 * y ^ 7 + 3023 * x ^ 3 * y ^ 8 - 142 * x ^ 5 * y - 509 * x ^ 5 * y ^ 2 + 550 * x ^ 5 * y ^ 3 - 5 * x ^ 5 * y ^ 4 + 1881 * x ^ 5 * y ^ 6 - 473 * x ^ 5 * y ^ 7 + 872 * x ^ 5 * y ^ 8 + 2 * x ^ 6 - 458 * x ^ 6 * y + 1044 * x ^ 6 * y ^ 2 + 7094 * x ^ 6 * y ^ 3 + 6280 * x ^ 6 * y ^ 4 + 3244 * x ^ 6 * y ^ 5 + 2440 * x ^ 6 * y ^ 6 + 1758 * x ^ 6 * y ^ 7 + 3094 * x ^ 6 * y ^ 8 + 6 * x ^ 7 + 468 * x ^ 7 * y + 5619 * x ^ 7 * y ^ 2 + 9450 * x ^ 7 * y ^ 3 + 1005 * x ^ 7 * y ^ 4 - 6357 * x ^ 7 * y ^ 5 - 4653 * x ^ 7 * y ^ 6 + 360 * x ^ 7 * y ^ 7 + 2079 * x ^ 7 * y ^ 8 + 4 * x ^ 8 + 972 * x ^ 8 * y + 2868 * x ^ 8 * y ^ 2 - 588 * x ^ 8 * y ^ 3 - 8480 * x ^ 8 * y ^ 4 - 10132 * x ^ 8 * y ^ 5 - 5364 * x ^ 8 * y ^ 6 - 864 * x ^ 8 * y ^ 7 + 360 * x ^ 8 * y ^ 8
private def P3 (x y : R) : R := -36 * y ^ 4 - 144 * y ^ 5 + 94 * y ^ 6 - 82 * y ^ 7 - 284 * y ^ 8 + 159 * x * y ^ 3 + 147 * x * y ^ 4 - 1953 * x * y ^ 5 - 125 * x * y ^ 6 - 280 * x * y ^ 7 - 788 * x * y ^ 8 - 241 * x ^ 2 * y ^ 2 - 4 * x ^ 2 * y ^ 3 + 1036 * x ^ 2 * y ^ 4 - 3265 * x ^ 2 * y ^ 5 - 175 * x ^ 2 * y ^ 6 + 182 * x ^ 2 * y ^ 7 + 96 * x ^ 2 * y ^ 8 + 149 * x ^ 3 * y - 112 * x ^ 3 * y ^ 2 - 413 * x ^ 3 * y ^ 3 + 1038 * x ^ 3 * y ^ 4 - 2393 * x ^ 3 * y ^ 5 - 193 * x ^ 3 * y ^ 6 + 2024 * x ^ 3 * y ^ 7 + 2873 * x ^ 3 * y ^ 8 - 31 * x ^ 4 + 188 * x ^ 4 * y + 499 * x ^ 4 * y ^ 2 - 451 * x ^ 4 * y ^ 3 - 531 * x ^ 4 * y ^ 5 - 421 * x ^ 4 * y ^ 6 + 4082 * x ^ 4 * y ^ 7 + 4450 * x ^ 4 * y ^ 8 - 155 * x ^ 5 - 726 * x ^ 5 * y - 904 * x ^ 5 * y ^ 2 - 1825 * x ^ 5 * y ^ 3 - 1553 * x ^ 5 * y ^ 4 + 6 * x ^ 5 * y ^ 5 - 1612 * x ^ 5 * y ^ 6 + 3203 * x ^ 5 * y ^ 7 + 2742 * x ^ 5 * y ^ 8 - 465 * x ^ 6 - 1870 * x ^ 6 * y - 3736 * x ^ 6 * y ^ 2 - 6495 * x ^ 6 * y ^ 3 - 5696 * x ^ 6 * y ^ 4 - 2589 * x ^ 6 * y ^ 5 - 2618 * x ^ 6 * y ^ 6 + 639 * x ^ 6 * y ^ 7 + 352 * x ^ 6 * y ^ 8 - 589 * x ^ 7 - 1991 * x ^ 7 * y - 4364 * x ^ 7 * y ^ 2 - 6963 * x ^ 7 * y ^ 3 - 4316 * x ^ 7 * y ^ 4 - 387 * x ^ 7 * y ^ 5 + 156 * x ^ 7 * y ^ 7 - 267 * x ^ 7 * y ^ 8 - 248 * x ^ 8 - 886 * x ^ 8 * y - 1952 * x ^ 8 * y ^ 2 - 2133 * x ^ 8 * y ^ 3 + 12 * x ^ 8 * y ^ 4 + 1551 * x ^ 8 * y ^ 5 + 1056 * x ^ 8 * y ^ 6 + 282 * x ^ 8 * y ^ 7 - 54 * x ^ 8 * y ^ 8
private def Px3 (x y : R) : R := 144 * y ^ 4 + 576 * y ^ 5 - 376 * y ^ 6 + 328 * y ^ 7 + 1136 * y ^ 8 - 477 * x * y ^ 3 - 441 * x * y ^ 4 + 5859 * x * y ^ 5 + 375 * x * y ^ 6 + 840 * x * y ^ 7 + 2364 * x * y ^ 8 + 482 * x ^ 2 * y ^ 2 + 8 * x ^ 2 * y ^ 3 - 2072 * x ^ 2 * y ^ 4 + 6530 * x ^ 2 * y ^ 5 + 350 * x ^ 2 * y ^ 6 - 364 * x ^ 2 * y ^ 7 - 192 * x ^ 2 * y ^ 8 - 149 * x ^ 3 * y + 112 * x ^ 3 * y ^ 2 + 413 * x ^ 3 * y ^ 3 - 1038 * x ^ 3 * y ^ 4 + 2393 * x ^ 3 * y ^ 5 + 193 * x ^ 3 * y ^ 6 - 2024 * x ^ 3 * y ^ 7 - 2873 * x ^ 3 * y ^ 8 - 155 * x ^ 5 - 726 * x ^ 5 * y - 904 * x ^ 5 * y ^ 2 - 1825 * x ^ 5 * y ^ 3 - 1553 * x ^ 5 * y ^ 4 + 6 * x ^ 5 * y ^ 5 - 1612 * x ^ 5 * y ^ 6 + 3203 * x ^ 5 * y ^ 7 + 2742 * x ^ 5 * y ^ 8 - 930 * x ^ 6 - 3740 * x ^ 6 * y - 7472 * x ^ 6 * y ^ 2 - 12990 * x ^ 6 * y ^ 3 - 11392 * x ^ 6 * y ^ 4 - 5178 * x ^ 6 * y ^ 5 - 5236 * x ^ 6 * y ^ 6 + 1278 * x ^ 6 * y ^ 7 + 704 * x ^ 6 * y ^ 8 - 1767 * x ^ 7 - 5973 * x ^ 7 * y - 13092 * x ^ 7 * y ^ 2 - 20889 * x ^ 7 * y ^ 3 - 12948 * x ^ 7 * y ^ 4 - 1161 * x ^ 7 * y ^ 5 + 468 * x ^ 7 * y ^ 7 - 801 * x ^ 7 * y ^ 8 - 992 * x ^ 8 - 3544 * x ^ 8 * y - 7808 * x ^ 8 * y ^ 2 - 8532 * x ^ 8 * y ^ 3 + 48 * x ^ 8 * y ^ 4 + 6204 * x ^ 8 * y ^ 5 + 4224 * x ^ 8 * y ^ 6 + 1128 * x ^ 8 * y ^ 7 - 216 * x ^ 8 * y ^ 8
private def P4 (x y : R) : R := 12 * y ^ 4 - 30 * y ^ 5 - 82 * y ^ 6 + 166 * y ^ 7 + 206 * y ^ 8 - 6 * x * y ^ 3 + 576 * x * y ^ 4 + 1529 * x * y ^ 5 + 522 * x * y ^ 6 + 1124 * x * y ^ 7 + 1240 * x * y ^ 8 + 2 * x ^ 2 * y ^ 2 + 86 * x ^ 2 * y ^ 3 + 1098 * x ^ 2 * y ^ 4 + 4731 * x ^ 2 * y ^ 5 + 1519 * x ^ 2 * y ^ 6 + 1733 * x ^ 2 * y ^ 7 + 2361 * x ^ 2 * y ^ 8 - 34 * x ^ 3 * y - 412 * x ^ 3 * y ^ 2 - 574 * x ^ 3 * y ^ 3 + 69 * x ^ 3 * y ^ 4 + 6416 * x ^ 3 * y ^ 5 + 1647 * x ^ 3 * y ^ 6 + 1014 * x ^ 3 * y ^ 7 + 1338 * x ^ 3 * y ^ 8 + 26 * x ^ 4 + 500 * x ^ 4 * y + 682 * x ^ 4 * y ^ 2 + 198 * x ^ 4 * y ^ 3 + 4929 * x ^ 4 * y ^ 5 + 1084 * x ^ 4 * y ^ 6 - 326 * x ^ 4 * y ^ 7 - 1199 * x ^ 4 * y ^ 8 + 208 * x ^ 5 + 2071 * x ^ 5 * y + 4205 * x ^ 5 * y ^ 2 + 3215 * x ^ 5 * y ^ 3 + 1091 * x ^ 5 * y ^ 4 + 102 * x ^ 5 * y ^ 5 + 88 * x ^ 5 * y ^ 6 - 1161 * x ^ 5 * y ^ 7 - 2074 * x ^ 5 * y ^ 8 + 532 * x ^ 6 + 3313 * x ^ 6 * y + 6276 * x ^ 6 * y ^ 2 + 7988 * x ^ 6 * y ^ 3 + 5638 * x ^ 6 * y ^ 4 + 302 * x ^ 6 * y ^ 5 + 670 * x ^ 6 * y ^ 6 - 563 * x ^ 6 * y ^ 7 - 1006 * x ^ 6 * y ^ 8 + 544 * x ^ 7 + 2686 * x ^ 7 * y + 5306 * x ^ 7 * y ^ 2 + 8766 * x ^ 7 * y ^ 3 + 7605 * x ^ 7 * y ^ 4 + 2411 * x ^ 7 * y ^ 5 + 783 * x ^ 7 * y ^ 6 - 61 * x ^ 7 * y ^ 7 - 142 * x ^ 7 * y ^ 8 + 194 * x ^ 8 + 910 * x ^ 8 * y + 1993 * x ^ 8 * y ^ 2 + 3224 * x ^ 8 * y ^ 3 + 2593 * x ^ 8 * y ^ 4 + 651 * x ^ 8 * y ^ 5 - 89 * x ^ 8 * y ^ 6 - 94 * x ^ 8 * y ^ 7
private def Px4 (x y : R) : R := -48 * y ^ 4 + 120 * y ^ 5 + 328 * y ^ 6 - 664 * y ^ 7 - 824 * y ^ 8 + 18 * x * y ^ 3 - 1728 * x * y ^ 4 - 4587 * x * y ^ 5 - 1566 * x * y ^ 6 - 3372 * x * y ^ 7 - 3720 * x * y ^ 8 - 4 * x ^ 2 * y ^ 2 - 172 * x ^ 2 * y ^ 3 - 2196 * x ^ 2 * y ^ 4 - 9462 * x ^ 2 * y ^ 5 - 3038 * x ^ 2 * y ^ 6 - 3466 * x ^ 2 * y ^ 7 - 4722 * x ^ 2 * y ^ 8 + 34 * x ^ 3 * y + 412 * x ^ 3 * y ^ 2 + 574 * x ^ 3 * y ^ 3 - 69 * x ^ 3 * y ^ 4 - 6416 * x ^ 3 * y ^ 5 - 1647 * x ^ 3 * y ^ 6 - 1014 * x ^ 3 * y ^ 7 - 1338 * x ^ 3 * y ^ 8 + 208 * x ^ 5 + 2071 * x ^ 5 * y + 4205 * x ^ 5 * y ^ 2 + 3215 * x ^ 5 * y ^ 3 + 1091 * x ^ 5 * y ^ 4 + 102 * x ^ 5 * y ^ 5 + 88 * x ^ 5 * y ^ 6 - 1161 * x ^ 5 * y ^ 7 - 2074 * x ^ 5 * y ^ 8 + 1064 * x ^ 6 + 6626 * x ^ 6 * y + 12552 * x ^ 6 * y ^ 2 + 15976 * x ^ 6 * y ^ 3 + 11276 * x ^ 6 * y ^ 4 + 604 * x ^ 6 * y ^ 5 + 1340 * x ^ 6 * y ^ 6 - 1126 * x ^ 6 * y ^ 7 - 2012 * x ^ 6 * y ^ 8 + 1632 * x ^ 7 + 8058 * x ^ 7 * y + 15918 * x ^ 7 * y ^ 2 + 26298 * x ^ 7 * y ^ 3 + 22815 * x ^ 7 * y ^ 4 + 7233 * x ^ 7 * y ^ 5 + 2349 * x ^ 7 * y ^ 6 - 183 * x ^ 7 * y ^ 7 - 426 * x ^ 7 * y ^ 8 + 776 * x ^ 8 + 3640 * x ^ 8 * y + 7972 * x ^ 8 * y ^ 2 + 12896 * x ^ 8 * y ^ 3 + 10372 * x ^ 8 * y ^ 4 + 2604 * x ^ 8 * y ^ 5 - 356 * x ^ 8 * y ^ 6 - 376 * x ^ 8 * y ^ 7
private def P5 (x y : R) : R := -77 * y ^ 5 - 145 * y ^ 6 + 16 * y ^ 7 + 84 * y ^ 8 - 27 * x * y ^ 3 + 250 * x * y ^ 4 + 557 * x * y ^ 5 - 399 * x * y ^ 6 - 1056 * x * y ^ 7 - 308 * x * y ^ 8 + 45 * x ^ 2 * y ^ 2 - 124 * x ^ 2 * y ^ 3 - 1010 * x ^ 2 * y ^ 4 + 13 * x ^ 2 * y ^ 5 - 528 * x ^ 2 * y ^ 6 - 2485 * x ^ 2 * y ^ 7 - 1784 * x ^ 2 * y ^ 8 - 9 * x ^ 3 * y + 378 * x ^ 3 * y ^ 2 + 405 * x ^ 3 * y ^ 3 - 850 * x ^ 3 * y ^ 4 - 1806 * x ^ 3 * y ^ 5 - 23 * x ^ 3 * y ^ 6 - 2321 * x ^ 3 * y ^ 7 - 2915 * x ^ 3 * y ^ 8 - 9 * x ^ 4 - 27 * x ^ 4 * y + 14 * x ^ 4 * y ^ 2 - 357 * x ^ 4 * y ^ 3 - 130 * x ^ 4 * y ^ 4 - 3395 * x ^ 4 * y ^ 5 + x ^ 4 * y ^ 6 - 1771 * x ^ 4 * y ^ 7 - 2252 * x ^ 4 * y ^ 8 + 32 * x ^ 5 - 524 * x ^ 5 * y - 1269 * x ^ 5 * y ^ 2 - 551 * x ^ 5 * y ^ 3 - 15 * x ^ 5 * y ^ 4 - 2195 * x ^ 5 * y ^ 5 - 218 * x ^ 5 * y ^ 6 - 1274 * x ^ 5 * y ^ 7 - 851 * x ^ 5 * y ^ 8 + 175 * x ^ 6 - 1096 * x ^ 6 * y - 1603 * x ^ 6 * y ^ 2 + 6 * x ^ 6 * y ^ 3 - 20 * x ^ 6 * y ^ 4 - x ^ 6 * y ^ 5 - 5 * x ^ 6 * y ^ 6 - 511 * x ^ 6 * y ^ 7 - 122 * x ^ 6 * y ^ 8 + 218 * x ^ 7 - 706 * x ^ 7 * y - 940 * x ^ 7 * y ^ 2 - 882 * x ^ 7 * y ^ 3 - 1415 * x ^ 7 * y ^ 4 - 467 * x ^ 7 * y ^ 5 - 111 * x ^ 7 * y ^ 6 - 100 * x ^ 7 * y ^ 7 + 84 * x ^ 8 - 116 * x ^ 8 * y - 287 * x ^ 8 * y ^ 2 - 580 * x ^ 8 * y ^ 3 - 870 * x ^ 8 * y ^ 4 - 451 * x ^ 8 * y ^ 5 - 74 * x ^ 8 * y ^ 6
private def Px5 (x y : R) : R := 308 * y ^ 5 + 580 * y ^ 6 - 64 * y ^ 7 - 336 * y ^ 8 + 81 * x * y ^ 3 - 750 * x * y ^ 4 - 1671 * x * y ^ 5 + 1197 * x * y ^ 6 + 3168 * x * y ^ 7 + 924 * x * y ^ 8 - 90 * x ^ 2 * y ^ 2 + 248 * x ^ 2 * y ^ 3 + 2020 * x ^ 2 * y ^ 4 - 26 * x ^ 2 * y ^ 5 + 1056 * x ^ 2 * y ^ 6 + 4970 * x ^ 2 * y ^ 7 + 3568 * x ^ 2 * y ^ 8 + 9 * x ^ 3 * y - 378 * x ^ 3 * y ^ 2 - 405 * x ^ 3 * y ^ 3 + 850 * x ^ 3 * y ^ 4 + 1806 * x ^ 3 * y ^ 5 + 23 * x ^ 3 * y ^ 6 + 2321 * x ^ 3 * y ^ 7 + 2915 * x ^ 3 * y ^ 8 + 32 * x ^ 5 - 524 * x ^ 5 * y - 1269 * x ^ 5 * y ^ 2 - 551 * x ^ 5 * y ^ 3 - 15 * x ^ 5 * y ^ 4 - 2195 * x ^ 5 * y ^ 5 - 218 * x ^ 5 * y ^ 6 - 1274 * x ^ 5 * y ^ 7 - 851 * x ^ 5 * y ^ 8 + 350 * x ^ 6 - 2192 * x ^ 6 * y - 3206 * x ^ 6 * y ^ 2 + 12 * x ^ 6 * y ^ 3 - 40 * x ^ 6 * y ^ 4 - 2 * x ^ 6 * y ^ 5 - 10 * x ^ 6 * y ^ 6 - 1022 * x ^ 6 * y ^ 7 - 244 * x ^ 6 * y ^ 8 + 654 * x ^ 7 - 2118 * x ^ 7 * y - 2820 * x ^ 7 * y ^ 2 - 2646 * x ^ 7 * y ^ 3 - 4245 * x ^ 7 * y ^ 4 - 1401 * x ^ 7 * y ^ 5 - 333 * x ^ 7 * y ^ 6 - 300 * x ^ 7 * y ^ 7 + 336 * x ^ 8 - 464 * x ^ 8 * y - 1148 * x ^ 8 * y ^ 2 - 2320 * x ^ 8 * y ^ 3 - 3480 * x ^ 8 * y ^ 4 - 1804 * x ^ 8 * y ^ 5 - 296 * x ^ 8 * y ^ 6
private def P6 (x y : R) : R := 315 * y ^ 5 + 227 * y ^ 6 - 272 * y ^ 7 - 184 * y ^ 8 + 87 * x * y ^ 3 - 1140 * x * y ^ 4 - 427 * x * y ^ 5 + 546 * x * y ^ 6 - 437 * x * y ^ 7 - 621 * x * y ^ 8 - 145 * x ^ 2 * y ^ 2 + 392 * x ^ 2 * y ^ 3 + 45 * x ^ 2 * y ^ 4 - 83 * x ^ 2 * y ^ 5 + 1286 * x ^ 2 * y ^ 6 - 79 * x ^ 2 * y ^ 7 - 824 * x ^ 2 * y ^ 8 + 29 * x ^ 3 * y - 454 * x ^ 3 * y ^ 2 + 170 * x ^ 3 * y ^ 3 + 1630 * x ^ 3 * y ^ 4 + 931 * x ^ 3 * y ^ 5 + 1432 * x ^ 3 * y ^ 6 - 91 * x ^ 3 * y ^ 7 - 555 * x ^ 3 * y ^ 8 + 29 * x ^ 4 - 271 * x ^ 4 * y - 1115 * x ^ 4 * y ^ 2 + 8 * x ^ 4 * y ^ 3 - 5 * x ^ 4 * y ^ 4 + 30 * x ^ 4 * y ^ 5 + 415 * x ^ 4 * y ^ 6 - 339 * x ^ 4 * y ^ 7 - 202 * x ^ 4 * y ^ 8 - 170 * x ^ 5 - 401 * x ^ 5 * y + 224 * x ^ 5 * y ^ 2 + 1506 * x ^ 5 * y ^ 3 - 85 * x ^ 5 * y ^ 4 - 10 * x ^ 5 * y ^ 5 + 56 * x ^ 5 * y ^ 6 - 168 * x ^ 5 * y ^ 7 - 34 * x ^ 5 * y ^ 8 - 611 * x ^ 6 - 341 * x ^ 6 * y + 1641 * x ^ 6 * y ^ 2 + 1881 * x ^ 6 * y ^ 3 + 380 * x ^ 6 * y ^ 4 + 162 * x ^ 6 * y ^ 5 + 100 * x ^ 6 * y ^ 6 - 6 * x ^ 6 * y ^ 7 - 596 * x ^ 7 - 562 * x ^ 7 * y + 324 * x ^ 7 * y ^ 2 + 233 * x ^ 7 * y ^ 3 - 155 * x ^ 7 * y ^ 4 - 104 * x ^ 7 * y ^ 5 - 6 * x ^ 7 * y ^ 6 - 184 * x ^ 8 - 322 * x ^ 8 * y - 287 * x ^ 8 * y ^ 2 - 285 * x ^ 8 * y ^ 3 - 170 * x ^ 8 * y ^ 4 - 34 * x ^ 8 * y ^ 5
private def Px6 (x y : R) : R := -1260 * y ^ 5 - 908 * y ^ 6 + 1088 * y ^ 7 + 736 * y ^ 8 - 261 * x * y ^ 3 + 3420 * x * y ^ 4 + 1281 * x * y ^ 5 - 1638 * x * y ^ 6 + 1311 * x * y ^ 7 + 1863 * x * y ^ 8 + 290 * x ^ 2 * y ^ 2 - 784 * x ^ 2 * y ^ 3 - 90 * x ^ 2 * y ^ 4 + 166 * x ^ 2 * y ^ 5 - 2572 * x ^ 2 * y ^ 6 + 158 * x ^ 2 * y ^ 7 + 1648 * x ^ 2 * y ^ 8 - 29 * x ^ 3 * y + 454 * x ^ 3 * y ^ 2 - 170 * x ^ 3 * y ^ 3 - 1630 * x ^ 3 * y ^ 4 - 931 * x ^ 3 * y ^ 5 - 1432 * x ^ 3 * y ^ 6 + 91 * x ^ 3 * y ^ 7 + 555 * x ^ 3 * y ^ 8 - 170 * x ^ 5 - 401 * x ^ 5 * y + 224 * x ^ 5 * y ^ 2 + 1506 * x ^ 5 * y ^ 3 - 85 * x ^ 5 * y ^ 4 - 10 * x ^ 5 * y ^ 5 + 56 * x ^ 5 * y ^ 6 - 168 * x ^ 5 * y ^ 7 - 34 * x ^ 5 * y ^ 8 - 1222 * x ^ 6 - 682 * x ^ 6 * y + 3282 * x ^ 6 * y ^ 2 + 3762 * x ^ 6 * y ^ 3 + 760 * x ^ 6 * y ^ 4 + 324 * x ^ 6 * y ^ 5 + 200 * x ^ 6 * y ^ 6 - 12 * x ^ 6 * y ^ 7 - 1788 * x ^ 7 - 1686 * x ^ 7 * y + 972 * x ^ 7 * y ^ 2 + 699 * x ^ 7 * y ^ 3 - 465 * x ^ 7 * y ^ 4 - 312 * x ^ 7 * y ^ 5 - 18 * x ^ 7 * y ^ 6 - 736 * x ^ 8 - 1288 * x ^ 8 * y - 1148 * x ^ 8 * y ^ 2 - 1140 * x ^ 8 * y ^ 3 - 680 * x ^ 8 * y ^ 4 - 136 * x ^ 8 * y ^ 5
private lemma gd_layer_0 (x y : R) : -144 * (D0 x y) ^ 2 * D1 x y - 96 * (D0 x y) ^ 3 = (8 * D0 x y * (Px0 x y + Px0 y x) - 20 * (P0 x y * Dx0 x y + P0 y x * Dx0 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_1 (x y : R) : 576 * D0 x y * (D1 x y) ^ 2 - 1440 * (D0 x y) ^ 2 * D2 x y + 528 * (D0 x y) ^ 2 * D1 x y + 576 * (D0 x y) ^ 3 = (8 * D0 x y * (Px1 x y + Px1 y x) - 20 * (P1 x y * Dx0 x y + P1 y x * Dx0 y x)) + (8 * D1 x y * (Px0 x y + Px0 y x) - 20 * (P0 x y * Dx1 x y + P0 y x * Dx1 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_2 (x y : R) : 2016 * D0 x y * D1 x y * D2 x y - 276 * D0 x y * (D1 x y) ^ 2 + 3504 * (D0 x y) ^ 2 * D2 x y - 144 * (D0 x y) ^ 2 * D1 x y - 1440 * (D0 x y) ^ 3 = (8 * D0 x y * (Px2 x y + Px2 y x) - 20 * (P2 x y * Dx0 x y + P2 y x * Dx0 y x)) + (8 * D1 x y * (Px1 x y + Px1 y x) - 20 * (P1 x y * Dx1 x y + P1 y x * Dx1 y x)) + (8 * D2 x y * (Px0 x y + Px0 y x) - 20 * (P0 x y * Dx2 x y + P0 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_3 (x y : R) : 4032 * D0 x y * (D2 x y) ^ 2 + 360 * D0 x y * (D1 x y) ^ 2 - 5184 * (D0 x y) ^ 2 * D2 x y - 1440 * (D0 x y) ^ 2 * D1 x y + 864 * (D0 x y) ^ 3 = (8 * D0 x y * (Px3 x y + Px3 y x) - 20 * (P3 x y * Dx0 x y + P3 y x * Dx0 y x)) + (8 * D1 x y * (Px2 x y + Px2 y x) - 20 * (P2 x y * Dx1 x y + P2 y x * Dx1 y x)) + (8 * D2 x y * (Px1 x y + Px1 y x) - 20 * (P1 x y * Dx2 x y + P1 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_4 (x y : R) : 432 * D1 x y * (D2 x y) ^ 2 + 276 * (D1 x y) ^ 2 * D2 x y + 90 * (D1 x y) ^ 3 - 3504 * D0 x y * (D2 x y) ^ 2 - 2232 * D0 x y * D1 x y * D2 x y - 1260 * D0 x y * (D1 x y) ^ 2 + 5040 * (D0 x y) ^ 2 * D2 x y + 1296 * (D0 x y) ^ 2 * D1 x y = (8 * D0 x y * (Px4 x y + Px4 y x) - 20 * (P4 x y * Dx0 x y + P4 y x * Dx0 y x)) + (8 * D1 x y * (Px3 x y + Px3 y x) - 20 * (P3 x y * Dx1 x y + P3 y x * Dx1 y x)) + (8 * D2 x y * (Px2 x y + Px2 y x) - 20 * (P2 x y * Dx2 x y + P2 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_5 (x y : R) : -288 * (D2 x y) ^ 3 - 528 * D1 x y * (D2 x y) ^ 2 - 612 * (D1 x y) ^ 2 * D2 x y - 360 * (D1 x y) ^ 3 + 2160 * D0 x y * (D2 x y) ^ 2 + 2880 * D0 x y * D1 x y * D2 x y + 972 * D0 x y * (D1 x y) ^ 2 - 1296 * (D0 x y) ^ 2 * D2 x y = (8 * D0 x y * (Px5 x y + Px5 y x) - 20 * (P5 x y * Dx0 x y + P5 y x * Dx0 y x)) + (8 * D1 x y * (Px4 x y + Px4 y x) - 20 * (P4 x y * Dx1 x y + P4 y x * Dx1 y x)) + (8 * D2 x y * (Px3 x y + Px3 y x) - 20 * (P3 x y * Dx2 x y + P3 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_6 (x y : R) : 96 * (D2 x y) ^ 3 + 288 * D1 x y * (D2 x y) ^ 2 + 540 * (D1 x y) ^ 2 * D2 x y + 270 * (D1 x y) ^ 3 - 720 * D0 x y * (D2 x y) ^ 2 - 648 * D0 x y * D1 x y * D2 x y = (8 * D0 x y * (Px6 x y + Px6 y x) - 20 * (P6 x y * Dx0 x y + P6 y x * Dx0 y x)) + (8 * D1 x y * (Px5 x y + Px5 y x) - 20 * (P5 x y * Dx1 x y + P5 y x * Dx1 y x)) + (8 * D2 x y * (Px4 x y + Px4 y x) - 20 * (P4 x y * Dx2 x y + P4 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_7 (x y : R) : 0 = (8 * D1 x y * (Px6 x y + Px6 y x) - 20 * (P6 x y * Dx1 x y + P6 y x * Dx1 y x)) + (8 * D2 x y * (Px5 x y + Px5 y x) - 20 * (P5 x y * Dx2 x y + P5 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring
private lemma gd_layer_8 (x y : R) : 0 = (8 * D2 x y * (Px6 x y + Px6 y x) - 20 * (P6 x y * Dx2 x y + P6 y x * Dx2 y x)) := by
  dsimp [D0, D1, D2, Dx0, Dx1, Dx2, P0, P1, P2, P3, P4, P5, P6, Px0, Px1, Px2, Px3, Px4, Px5, Px6]
  ring

private lemma DP_clear_poly (x y t : R) :
    ((1 + x) * (x + t) * ((1 + y) * (y + t)) + (1 + x) * t * ((1 + y) * t) - x * y) ^ 2 -
      4 * ((1 + x) * t * ((1 + y) * (y + t))) * ((1 + x) * (x + t) * ((1 + y) * t)) =
      D0 x y + t * D1 x y + t ^ 2 * D2 x y := by
  dsimp [D0, D1, D2]; ring

private lemma gd_combined (x y t : R) :
    let D_sh := D0 x y + t * D1 x y + t ^ 2 * D2 x y
    let D_sh1 := D1 x y + 2 * t * D2 x y
    let D_sh2 := 2 * D2 x y
    let P_sh := P0 x y + t * P1 x y + t ^ 2 * P2 x y + t ^ 3 * P3 x y +
      t ^ 4 * P4 x y + t ^ 5 * P5 x y + t ^ 6 * P6 x y
    let Q_sh := P0 y x + t * P1 y x + t ^ 2 * P2 y x + t ^ 3 * P3 y x +
      t ^ 4 * P4 y x + t ^ 5 * P5 y x + t ^ 6 * P6 y x
    let Px_sh := Px0 x y + t * Px1 x y + t ^ 2 * Px2 x y + t ^ 3 * Px3 x y +
      t ^ 4 * Px4 x y + t ^ 5 * Px5 x y + t ^ 6 * Px6 x y
    let Qy_sh := Px0 y x + t * Px1 y x + t ^ 2 * Px2 y x + t ^ 3 * Px3 y x +
      t ^ 4 * Px4 y x + t ^ 5 * Px5 y x + t ^ 6 * Px6 y x
    let Dx_sh := Dx0 x y + t * Dx1 x y + t ^ 2 * Dx2 x y
    let Dy_sh := Dx0 y x + t * Dx1 y x + t ^ 2 * Dx2 y x
    let A3t := t ^ 2 * (3 * t ^ 4 - 10 * t ^ 3 + 11 * t ^ 2 - 10 * t + 8)
    let A2t := t * (27 * t ^ 4 - 75 * t ^ 3 + 66 * t ^ 2 - 45 * t + 24)
    let A1t := 54 * t ^ 4 - 120 * t ^ 3 + 78 * t ^ 2 - 34 * t + 6
    let A0t := 18 * t ^ 3 - 30 * t ^ 2 + 12 * t - 2
    6 * (A3t * (-15 * D_sh1 ^ 3 + 18 * D_sh * D_sh1 * D_sh2) +
         A2t * (6 * D_sh * D_sh1 ^ 2 - 4 * D_sh ^ 2 * D_sh2) +
         A1t * (-4 * D_sh ^ 2 * D_sh1) +
         A0t * (8 * D_sh ^ 3)) =
    8 * D_sh * (Px_sh + Qy_sh) - 20 * (P_sh * Dx_sh + Q_sh * Dy_sh) := by
  have h0 := gd_layer_0 x y
  have h1 := gd_layer_1 x y
  have h2 := gd_layer_2 x y
  have h3 := gd_layer_3 x y
  have h4 := gd_layer_4 x y
  have h5 := gd_layer_5 x y
  have h6 := gd_layer_6 x y
  have h7 := gd_layer_7 x y
  have h8 := gd_layer_8 x y
  dsimp only
  linear_combination h0 + t * h1 + t ^ 2 * h2 + t ^ 3 * h3 + t ^ 4 * h4 +
    t ^ 5 * h5 + t ^ 6 * h6 + t ^ 7 * h7 + t ^ 8 * h8

end GDCert

private lemma eulerX_D0 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (D0 x y) - 2 * D0 x y = Dx0 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [D0, Dx0]
  simp only [map_add, hmy_pow, hofm, hx_pow]
  push_cast; ring

private lemma eulerX_D1 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (D1 x y) - 2 * D1 x y = Dx1 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [D1, Dx1]
  simp only [map_add, hmy_pow, hmy, hofm, hx_pow, hx]
  push_cast; ring

private lemma eulerX_D2 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (D2 x y) - 2 * D2 x y = Dx2 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [D2, Dx2]
  simp only [map_add, map_sub, hmy_pow, hmy, hofm, hx_pow, hy_pow, hx, hof]
  push_cast; ring

private lemma eulerX_P0 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P0 x y) - 4 * P0 x y = Px0 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P0, Px0]
  simp only [map_add, map_sub, hmy_pow, hofm, hx_pow]
  push_cast; ring

private lemma eulerX_P1 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P1 x y) - 4 * P1 x y = Px1 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P1, Px1]
  simp only [map_add, map_sub, map_neg, hmy_pow, hmy, hofm, hx_pow, hx]
  push_cast; ring

private lemma eulerX_P2 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P2 x y) - 4 * P2 x y = Px2 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P2, Px2]
  simp only [map_add, map_sub, map_neg, hmy_pow, hmy, hofm, hx_pow, hy_pow, hx, hof]
  push_cast; ring

private lemma eulerX_P3 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P3 x y) - 4 * P3 x y = Px3 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P3, Px3]
  simp only [map_add, map_sub, map_neg, hmy_pow, hmy, hofm, hx_pow, hx, hof]
  push_cast; ring

private lemma eulerX_P4 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P4 x y) - 4 * P4 x y = Px4 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P4, Px4]
  simp only [map_add, map_sub, hmy_pow, hmy, hofm, hx_pow, hx, hof]
  push_cast; ring

private lemma eulerX_P5 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P5 x y) - 4 * P5 x y = Px5 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P5, Px5]
  simp only [map_add, map_sub, map_neg, hmy_pow, hmy, hofm, hx_pow, hx, hof]
  push_cast; ring

private lemma eulerX_P6 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = x) (hy : d y = 0) :
    d (P6 x y) - 4 * P6 x y = Px6 x y := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = (a : R) * x ^ a := fun a => deriv_x_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hmy_pow : ∀ (f : R) (b : ℕ), d (f * y ^ b) = d f * y ^ b := fun f b => by
    rw [hmul, hy_pow, mul_zero, add_zero]
  have hmy : ∀ f : R, d (f * y) = d f * y := fun f => by rw [hmul, hy, mul_zero, add_zero]
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  have hofm : ∀ (n : ℕ) [n.AtLeastTwo] (f : R), d (OfNat.ofNat n * f) = OfNat.ofNat n * d f := by
    intro n _ f; rw [hmul, hof n, zero_mul, zero_add]
  dsimp [P6, Px6]
  simp only [map_add, map_sub, hmy_pow, hmy, hofm, hx_pow, hx, hof]
  push_cast; ring

private lemma deriv_const_D0 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (D0 x y) = 0 := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = 0 := fun a => deriv_const_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  dsimp [D0]
  simp only [map_add, hmul, hx_pow, hy_pow, hof]
  ring

private lemma deriv_const_D1 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (D1 x y) = 0 := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = 0 := fun a => deriv_const_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  dsimp [D1]
  simp only [map_add, hmul, hx_pow, hy_pow, hx, hy, hof]
  ring

private lemma deriv_const_D2 {R : Type} [CommRing R] (d : R →+ R)
    (hd1 : d 1 = 0) (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (D2 x y) = 0 := by
  have hx_pow : ∀ a : ℕ, d (x ^ a) = 0 := fun a => deriv_const_pow d hd1 hmul hx a
  have hy_pow : ∀ b : ℕ, d (y ^ b) = 0 := fun b => deriv_const_pow d hd1 hmul hy b
  have hof : ∀ (n : ℕ) [n.AtLeastTwo], d (OfNat.ofNat n) = 0 := by
    intro n _; exact deriv_ofNat_zero d hd1 n
  dsimp [D2]
  simp only [map_add, map_sub, hmul, hx_pow, hy_pow, hx, hy, hof]
  ring

private lemma ringHom_Dx0 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Dx0 x y) = Dx0 (φ x) (φ y) := by
  dsimp [Dx0]
  simp only [map_add, map_mul, map_pow, map_ofNat]

private lemma ringHom_Dx1 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Dx1 x y) = Dx1 (φ x) (φ y) := by
  dsimp [Dx1]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_Dx2 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Dx2 x y) = Dx2 (φ x) (φ y) := by
  dsimp [Dx2]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_P0 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P0 x y) = P0 (φ x) (φ y) := by
  dsimp [P0]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_P1 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P1 x y) = P1 (φ x) (φ y) := by
  dsimp [P1]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_P2 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P2 x y) = P2 (φ x) (φ y) := by
  dsimp [P2]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_P3 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P3 x y) = P3 (φ x) (φ y) := by
  dsimp [P3]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_P4 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P4 x y) = P4 (φ x) (φ y) := by
  dsimp [P4]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_P5 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P5 x y) = P5 (φ x) (φ y) := by
  dsimp [P5]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_P6 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (P6 x y) = P6 (φ x) (φ y) := by
  dsimp [P6]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px0 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px0 x y) = Px0 (φ x) (φ y) := by
  dsimp [Px0]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px1 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px1 x y) = Px1 (φ x) (φ y) := by
  dsimp [Px1]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px2 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px2 x y) = Px2 (φ x) (φ y) := by
  dsimp [Px2]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px3 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px3 x y) = Px3 (φ x) (φ y) := by
  dsimp [Px3]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px4 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px4 x y) = Px4 (φ x) (φ y) := by
  dsimp [Px4]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px5 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px5 x y) = Px5 (φ x) (φ y) := by
  dsimp [Px5]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma ringHom_Px6 {R : Type} [CommRing R] (φ : R ≃+* R) (x y : R) :
    φ (Px6 x y) = Px6 (φ x) (φ y) := by
  dsimp [Px6]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

/-! ### Picard-Fuchs ODE L3[Xpoly p] = 0 via Griffiths-Dwork -/

private noncomputable def A3_poly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 * (3 * Polynomial.X ^ 4 - 10 * Polynomial.X ^ 3 + 11 * Polynomial.X ^ 2 - 10 * Polynomial.X + 8)

private noncomputable def A2_poly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X * (27 * Polynomial.X ^ 4 - 75 * Polynomial.X ^ 3 + 66 * Polynomial.X ^ 2 - 45 * Polynomial.X + 24)

private noncomputable def A1_poly (p : ℕ) : Polynomial (ZMod p) :=
  54 * Polynomial.X ^ 4 - 120 * Polynomial.X ^ 3 + 78 * Polynomial.X ^ 2 - 34 * Polynomial.X + 6

private noncomputable def A0_poly (p : ℕ) : Polynomial (ZMod p) :=
  18 * Polynomial.X ^ 3 - 30 * Polynomial.X ^ 2 + 12 * Polynomial.X - 2

private abbrev PolyZ (p : ℕ) := Polynomial (ZMod p)
private abbrev LP1Z (p : ℕ) := LaurentPolynomial (PolyZ p)
private abbrev LP2Z (p : ℕ) := LaurentPolynomial (LP1Z p)

private noncomputable def dPZ (p : ℕ) : PolyZ p →+ PolyZ p :=
  (Polynomial.derivative : PolyZ p →ₗ[ZMod p] PolyZ p).toAddMonoidHom

private noncomputable def eulerXZ (p : ℕ) : LP2Z p →+ LP2Z p := derivLHom
private noncomputable def eulerYZ (p : ℕ) : LP2Z p →+ LP2Z p := liftDHom derivLHom
private noncomputable def derivTZ (p : ℕ) : LP2Z p →+ LP2Z p := liftDHom (liftDHom (dPZ p))

private lemma eulerXZ_mul (p : ℕ) (a b : LP2Z p) :
    eulerXZ p (a * b) = eulerXZ p a * b + a * eulerXZ p b := derivL_mul a b

private lemma eulerYZ_mul (p : ℕ) (a b : LP2Z p) :
    eulerYZ p (a * b) = eulerYZ p a * b + a * eulerYZ p b := liftD_mul derivLHom derivL_mul a b

private lemma derivTZ_mul (p : ℕ) (a b : LP2Z p) :
    derivTZ p (a * b) = derivTZ p a * b + a * derivTZ p b :=
  liftD_mul (liftDHom (dPZ p)) (liftD_mul (dPZ p) (fun _ _ => Polynomial.derivative_mul)) a b

private lemma eulerXZ_one (p : ℕ) : eulerXZ p 1 = 0 := derivL_one

private lemma derivTZ_one (p : ℕ) : derivTZ p 1 = 0 := by
  change liftD (liftDHom (dPZ p)) (1 : LP2Z p) = 0
  rw [← T_zero]
  refine liftD_T (liftDHom (dPZ p)) ?_ 0
  change liftD (dPZ p) (1 : LP1Z p) = 0
  rw [← T_zero]; exact liftD_T (dPZ p) Polynomial.derivative_one 0

private lemma ctL_eulerXZ (p : ℕ) (f : LP2Z p) : ctL (ctL (eulerXZ p f)) = 0 := by
  change ctL (ctL (derivL f)) = 0; rw [ctL_derivL, map_zero]

private lemma ctL_eulerYZ (p : ℕ) (f : LP2Z p) : ctL (ctL (eulerYZ p f)) = 0 := by
  change ctL (ctL (liftD derivLHom f)) = 0; rw [ctL_liftD]; exact ctL_derivL _

private lemma ctL_derivTZ (p : ℕ) (f : LP2Z p) :
    ctL (ctL (derivTZ p f)) = Polynomial.derivative (ctL (ctL f)) := by
  change ctL (ctL (liftD (liftDHom (dPZ p)) f)) = _
  rw [ctL_liftD]; exact ctL_liftD (dPZ p) (ctL f)

private lemma eulerYZ_swap (p : ℕ) (f : LP2Z p) :
    eulerYZ p (swapL2 f) = swapL2 (eulerXZ p f) := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
  change ((liftD derivLHom (swapL2 f)).coeff i).coeff j = ((swapL2 (derivL f)).coeff i).coeff j
  rw [liftD_coeff, coeff_swapL2]
  change (derivL ((swapL2 f).coeff i)).coeff j = ((derivL f).coeff j).coeff i
  rw [derivL_coeff, derivL_coeff, coeff_swapL2]
  have hcm : (C (j : PolyZ p) * (f.coeff j)).coeff i = (j : PolyZ p) * (f.coeff j).coeff i := by
    rw [← single_eq_C, mul_comm, AddMonoidAlgebra.coeff_mul_single_zero]; ring
  rw [show (j : LP1Z p) * f.coeff j = C (j : PolyZ p) * f.coeff j by rw [map_intCast], hcm]

private noncomputable def x0Z (p : ℕ) : LP2Z p := T 1
private noncomputable def xiZ (p : ℕ) : LP2Z p := T (-1)
private noncomputable def y0Z (p : ℕ) : LP2Z p := C (T 1)
private noncomputable def yiZ (p : ℕ) : LP2Z p := C (T (-1))
private noncomputable def t0Z (p : ℕ) : LP2Z p := C (C Polynomial.X)
private noncomputable def xyi2Z (p : ℕ) : LP2Z p := xiZ p ^ 2 * yiZ p ^ 2
private noncomputable def xyi4Z (p : ℕ) : LP2Z p := xiZ p ^ 4 * yiZ p ^ 4

private noncomputable def D_shZ (p : ℕ) : LP2Z p :=
  D0 (x0Z p) (y0Z p) + t0Z p * D1 (x0Z p) (y0Z p) + t0Z p ^ 2 * D2 (x0Z p) (y0Z p)
private noncomputable def D_sh1Z (p : ℕ) : LP2Z p :=
  D1 (x0Z p) (y0Z p) + 2 * t0Z p * D2 (x0Z p) (y0Z p)
private noncomputable def D_sh2Z (p : ℕ) : LP2Z p := 2 * D2 (x0Z p) (y0Z p)
private noncomputable def P_shZ (p : ℕ) : LP2Z p :=
  P0 (x0Z p) (y0Z p) + t0Z p * P1 (x0Z p) (y0Z p) + t0Z p ^ 2 * P2 (x0Z p) (y0Z p) +
  t0Z p ^ 3 * P3 (x0Z p) (y0Z p) + t0Z p ^ 4 * P4 (x0Z p) (y0Z p) +
  t0Z p ^ 5 * P5 (x0Z p) (y0Z p) + t0Z p ^ 6 * P6 (x0Z p) (y0Z p)
private noncomputable def Q_shZ (p : ℕ) : LP2Z p :=
  P0 (y0Z p) (x0Z p) + t0Z p * P1 (y0Z p) (x0Z p) + t0Z p ^ 2 * P2 (y0Z p) (x0Z p) +
  t0Z p ^ 3 * P3 (y0Z p) (x0Z p) + t0Z p ^ 4 * P4 (y0Z p) (x0Z p) +
  t0Z p ^ 5 * P5 (y0Z p) (x0Z p) + t0Z p ^ 6 * P6 (y0Z p) (x0Z p)
private noncomputable def Px_shZ (p : ℕ) : LP2Z p :=
  Px0 (x0Z p) (y0Z p) + t0Z p * Px1 (x0Z p) (y0Z p) + t0Z p ^ 2 * Px2 (x0Z p) (y0Z p) +
  t0Z p ^ 3 * Px3 (x0Z p) (y0Z p) + t0Z p ^ 4 * Px4 (x0Z p) (y0Z p) +
  t0Z p ^ 5 * Px5 (x0Z p) (y0Z p) + t0Z p ^ 6 * Px6 (x0Z p) (y0Z p)
private noncomputable def Qy_shZ (p : ℕ) : LP2Z p :=
  Px0 (y0Z p) (x0Z p) + t0Z p * Px1 (y0Z p) (x0Z p) + t0Z p ^ 2 * Px2 (y0Z p) (x0Z p) +
  t0Z p ^ 3 * Px3 (y0Z p) (x0Z p) + t0Z p ^ 4 * Px4 (y0Z p) (x0Z p) +
  t0Z p ^ 5 * Px5 (y0Z p) (x0Z p) + t0Z p ^ 6 * Px6 (y0Z p) (x0Z p)
private noncomputable def Dx_shZ (p : ℕ) : LP2Z p :=
  Dx0 (x0Z p) (y0Z p) + t0Z p * Dx1 (x0Z p) (y0Z p) + t0Z p ^ 2 * Dx2 (x0Z p) (y0Z p)
private noncomputable def Dy_shZ (p : ℕ) : LP2Z p :=
  Dx0 (y0Z p) (x0Z p) + t0Z p * Dx1 (y0Z p) (x0Z p) + t0Z p ^ 2 * Dx2 (y0Z p) (x0Z p)

private lemma DP_X_eq_xyi2_D_shZ (p : ℕ) :
    DP (Polynomial.X : PolyZ p) = xyi2Z p * D_shZ p := by
  have hxxi : x0Z p * xiZ p = 1 := by dsimp [x0Z, xiZ]; rw [← T_add]; norm_num [T_zero]
  have hyyi : y0Z p * yiZ p = 1 := by dsimp [y0Z, yiZ]; rw [← map_mul, ← T_add]; norm_num [T_zero]
  have hmul : (x0Z p ^ 2 * y0Z p ^ 2) * DP (Polynomial.X : PolyZ p) = D_shZ p := by
    have hxu_eq : xuP (Polynomial.X : PolyZ p) = (1 + x0Z p) * (1 + t0Z p * xiZ p) := rfl
    have hxv_eq : xvP (Polynomial.X : PolyZ p) = (1 + x0Z p) * t0Z p * xiZ p := rfl
    have hyu_eq : yuP (Polynomial.X : PolyZ p) = (1 + y0Z p) * (1 + t0Z p * yiZ p) := by
      dsimp [yuP, y0Z, yiZ, t0Z]; simp only [map_mul, map_add, map_one]
    have hyv_eq : yvP (Polynomial.X : PolyZ p) = (1 + y0Z p) * t0Z p * yiZ p := by
      dsimp [yvP, y0Z, yiZ, t0Z]; simp only [map_mul, map_add, map_one]
    have hx_xu : x0Z p * xuP (Polynomial.X : PolyZ p) = (1 + x0Z p) * (x0Z p + t0Z p) := by
      rw [hxu_eq]
      calc x0Z p * ((1 + x0Z p) * (1 + t0Z p * xiZ p)) = (1 + x0Z p) * (x0Z p + t0Z p * (x0Z p * xiZ p)) := by ring
        _ = (1 + x0Z p) * (x0Z p + t0Z p) := by rw [hxxi, mul_one]
    have hx_xv : x0Z p * xvP (Polynomial.X : PolyZ p) = (1 + x0Z p) * t0Z p := by
      rw [hxv_eq]
      calc x0Z p * ((1 + x0Z p) * t0Z p * xiZ p) = (1 + x0Z p) * t0Z p * (x0Z p * xiZ p) := by ring
        _ = (1 + x0Z p) * t0Z p := by rw [hxxi, mul_one]
    have hy_yu : y0Z p * yuP (Polynomial.X : PolyZ p) = (1 + y0Z p) * (y0Z p + t0Z p) := by
      rw [hyu_eq]
      calc y0Z p * ((1 + y0Z p) * (1 + t0Z p * yiZ p)) = (1 + y0Z p) * (y0Z p + t0Z p * (y0Z p * yiZ p)) := by ring
        _ = (1 + y0Z p) * (y0Z p + t0Z p) := by rw [hyyi, mul_one]
    have hy_yv : y0Z p * yvP (Polynomial.X : PolyZ p) = (1 + y0Z p) * t0Z p := by
      rw [hyv_eq]
      calc y0Z p * ((1 + y0Z p) * t0Z p * yiZ p) = (1 + y0Z p) * t0Z p * (y0Z p * yiZ p) := by ring
        _ = (1 + y0Z p) * t0Z p := by rw [hyyi, mul_one]
    have hxyA : (x0Z p * y0Z p) * AP (Polynomial.X : PolyZ p) =
        (1 + x0Z p) * (x0Z p + t0Z p) * ((1 + y0Z p) * (y0Z p + t0Z p)) +
        (1 + x0Z p) * t0Z p * ((1 + y0Z p) * t0Z p) - x0Z p * y0Z p := by
      dsimp [AP]
      calc (x0Z p * y0Z p) * (xuP Polynomial.X * yuP Polynomial.X + xvP Polynomial.X * yvP Polynomial.X - 1)
          = (x0Z p * xuP Polynomial.X) * (y0Z p * yuP Polynomial.X) +
            (x0Z p * xvP Polynomial.X) * (y0Z p * yvP Polynomial.X) - x0Z p * y0Z p := by ring
        _ = _ := by rw [hx_xu, hx_xv, hy_yu, hy_yv]
    have hxyB : (x0Z p * y0Z p) * BP (Polynomial.X : PolyZ p) =
        (1 + x0Z p) * t0Z p * ((1 + y0Z p) * (y0Z p + t0Z p)) := by
      dsimp [BP]
      calc (x0Z p * y0Z p) * (xvP Polynomial.X * yuP Polynomial.X)
          = (x0Z p * xvP Polynomial.X) * (y0Z p * yuP Polynomial.X) := by ring
        _ = _ := by rw [hx_xv, hy_yu]
    have hxyE : (x0Z p * y0Z p) * EP (Polynomial.X : PolyZ p) =
        (1 + x0Z p) * (x0Z p + t0Z p) * ((1 + y0Z p) * t0Z p) := by
      dsimp [EP]
      calc (x0Z p * y0Z p) * (xuP Polynomial.X * yvP Polynomial.X)
          = (x0Z p * xuP Polynomial.X) * (y0Z p * yvP Polynomial.X) := by ring
        _ = _ := by rw [hx_xu, hy_yv]
    have hstep : (x0Z p ^ 2 * y0Z p ^ 2) * DP (Polynomial.X : PolyZ p) =
        ((x0Z p * y0Z p) * AP (Polynomial.X : PolyZ p)) ^ 2 -
          4 * ((x0Z p * y0Z p) * BP (Polynomial.X : PolyZ p)) * ((x0Z p * y0Z p) * EP (Polynomial.X : PolyZ p)) := by
      dsimp [DP]; ring
    rw [hstep, hxyA, hxyB, hxyE]
    exact DP_clear_poly (x0Z p) (y0Z p) (t0Z p)
  have hinv : xyi2Z p * (x0Z p ^ 2 * y0Z p ^ 2) = 1 := by
    dsimp [xyi2Z]
    calc xiZ p ^ 2 * yiZ p ^ 2 * (x0Z p ^ 2 * y0Z p ^ 2) = (x0Z p * xiZ p) ^ 2 * (y0Z p * yiZ p) ^ 2 := by ring
      _ = 1 := by rw [hxxi, hyyi]; ring
  calc DP (Polynomial.X : PolyZ p) = 1 * DP (Polynomial.X : PolyZ p) := (one_mul _).symm
    _ = (xyi2Z p * (x0Z p ^ 2 * y0Z p ^ 2)) * DP (Polynomial.X : PolyZ p) := by rw [hinv]
    _ = xyi2Z p * ((x0Z p ^ 2 * y0Z p ^ 2) * DP (Polynomial.X : PolyZ p)) := by ring
    _ = xyi2Z p * D_shZ p := by rw [hmul]

private lemma gd_LP2_ident (p : ℕ) :
    let Dt := DP (Polynomial.X : PolyZ p)
    let P_laur := xyi4Z p * P_shZ p
    let Q_laur := xyi4Z p * Q_shZ p
    let A3t : LP2Z p := t0Z p ^ 2 * (3 * t0Z p ^ 4 - 10 * t0Z p ^ 3 + 11 * t0Z p ^ 2 - 10 * t0Z p + 8)
    let A2t : LP2Z p := t0Z p * (27 * t0Z p ^ 4 - 75 * t0Z p ^ 3 + 66 * t0Z p ^ 2 - 45 * t0Z p + 24)
    let A1t : LP2Z p := 54 * t0Z p ^ 4 - 120 * t0Z p ^ 3 + 78 * t0Z p ^ 2 - 34 * t0Z p + 6
    let A0t : LP2Z p := 18 * t0Z p ^ 3 - 30 * t0Z p ^ 2 + 12 * t0Z p - 2
    derivTZ p (derivTZ p (derivTZ p Dt)) = 0 ∧
    6 * (A3t * (-15 * (derivTZ p Dt) ^ 3 + 18 * Dt * derivTZ p Dt * derivTZ p (derivTZ p Dt)) +
         A2t * (6 * Dt * (derivTZ p Dt) ^ 2 - 4 * Dt ^ 2 * derivTZ p (derivTZ p Dt)) +
         A1t * (-4 * Dt ^ 2 * derivTZ p Dt) +
         A0t * (8 * Dt ^ 3)) =
    8 * Dt * (eulerXZ p P_laur + eulerYZ p Q_laur) -
      20 * (P_laur * eulerXZ p Dt + Q_laur * eulerYZ p Dt) := by
  intro Dt P_laur Q_laur A3t A2t A1t A0t
  have hDt_eq : Dt = xyi2Z p * D_shZ p := DP_X_eq_xyi2_D_shZ p
  have hswap_x0 : swapL2 (x0Z p) = y0Z p := swapL2_T 1
  have hswap_y0 : swapL2 (y0Z p) = x0Z p := swapL2_CT 1
  have hswap_xi : swapL2 (xiZ p) = yiZ p := swapL2_T (-1)
  have hswap_yi : swapL2 (yiZ p) = xiZ p := swapL2_CT (-1)
  have hswap_t0 : swapL2 (t0Z p) = t0Z p := swapL2_CC Polynomial.X
  have heX_x : eulerXZ p (x0Z p) = x0Z p := by change derivL (T 1) = T 1; rw [derivL_T]; simp
  have heX_xi : eulerXZ p (xiZ p) = -xiZ p := by change derivL (T (-1)) = -T (-1); rw [derivL_T]; simp
  have heX_y : eulerXZ p (y0Z p) = 0 := derivL_C (T 1)
  have heX_yi : eulerXZ p (yiZ p) = 0 := derivL_C (T (-1))
  have heX_t : eulerXZ p (t0Z p) = 0 := derivL_C (C Polynomial.X)
  have hdT_x : derivTZ p (x0Z p) = 0 := by
    change liftD (liftDHom (dPZ p)) (T 1 : LP2Z p) = 0
    refine liftD_T (liftDHom (dPZ p)) ?_ 1
    change liftD (dPZ p) (1 : LP1Z p) = 0
    rw [← T_zero]; exact liftD_T (dPZ p) Polynomial.derivative_one 0
  have hdT_xi : derivTZ p (xiZ p) = 0 := by
    change liftD (liftDHom (dPZ p)) (T (-1) : LP2Z p) = 0
    refine liftD_T (liftDHom (dPZ p)) ?_ (-1)
    change liftD (dPZ p) (1 : LP1Z p) = 0
    rw [← T_zero]; exact liftD_T (dPZ p) Polynomial.derivative_one 0
  have hdT_y : derivTZ p (y0Z p) = 0 := by
    change liftD (liftDHom (dPZ p)) (C (T 1 : LP1Z p)) = 0
    rw [liftD_C]
    change C (liftD (dPZ p) (T 1 : LP1Z p)) = 0
    rw [liftD_T (dPZ p) Polynomial.derivative_one 1, map_zero]
  have hdT_yi : derivTZ p (yiZ p) = 0 := by
    change liftD (liftDHom (dPZ p)) (C (T (-1) : LP1Z p)) = 0
    rw [liftD_C]
    change C (liftD (dPZ p) (T (-1) : LP1Z p)) = 0
    rw [liftD_T (dPZ p) Polynomial.derivative_one (-1), map_zero]
  have hdT_t : derivTZ p (t0Z p) = 1 := by
    change liftD (liftDHom (dPZ p)) (C (C Polynomial.X)) = 1
    rw [liftD_C]
    change C (liftD (dPZ p) (C Polynomial.X)) = 1
    rw [liftD_C]
    change C (C (Polynomial.derivative (Polynomial.X : PolyZ p))) = 1
    rw [Polynomial.derivative_X, map_one, map_one]
  have hxyi2_eX : eulerXZ p (xyi2Z p) = -2 * xyi2Z p := by
    dsimp [xyi2Z]
    rw [eulerXZ_mul, deriv_pow_gen (eulerXZ p) (eulerXZ_mul p) (xiZ p) 1,
      deriv_pow_gen (eulerXZ p) (eulerXZ_mul p) (yiZ p) 1, heX_xi, heX_yi]
    push_cast; ring
  have hxyi4_eX : eulerXZ p (xyi4Z p) = -4 * xyi4Z p := by
    dsimp [xyi4Z]
    rw [eulerXZ_mul, deriv_pow_gen (eulerXZ p) (eulerXZ_mul p) (xiZ p) 3,
      deriv_pow_gen (eulerXZ p) (eulerXZ_mul p) (yiZ p) 3, heX_xi, heX_yi]
    push_cast; ring
  have hxyi2_dT : derivTZ p (xyi2Z p) = 0 := by
    dsimp [xyi2Z]
    rw [derivTZ_mul, deriv_pow_gen (derivTZ p) (derivTZ_mul p) (xiZ p) 1,
      deriv_pow_gen (derivTZ p) (derivTZ_mul p) (yiZ p) 1, hdT_xi, hdT_yi]
    ring
  have hswap_xyi2 : swapL2 (xyi2Z p) = xyi2Z p := by
    dsimp [xyi2Z]; simp only [map_mul, map_pow, hswap_xi, hswap_yi]; ring
  have hswap_xyi4 : swapL2 (xyi4Z p) = xyi4Z p := by
    dsimp [xyi4Z]; simp only [map_mul, map_pow, hswap_xi, hswap_yi]; ring
  have heX_tpow : ∀ k : ℕ, eulerXZ p (t0Z p ^ k) = 0 := fun k => by
    cases k with
    | zero => simp [eulerXZ_one]
    | succ k => rw [deriv_pow_gen (eulerXZ p) (eulerXZ_mul p) (t0Z p) k, heX_t, mul_zero, zero_mul]
  have heX_Dt : eulerXZ p Dt = xyi2Z p * Dx_shZ p := by
    rw [hDt_eq, eulerXZ_mul, hxyi2_eX]
    have h1 : eulerXZ p (D_shZ p) - 2 * D_shZ p = Dx_shZ p := by
      dsimp [D_shZ, Dx_shZ]
      simp only [map_add, eulerXZ_mul, heX_t, heX_tpow, zero_mul, zero_add]
      linear_combination
        eulerX_D0 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p * eulerX_D1 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 2 * eulerX_D2 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y
    linear_combination xyi2Z p * h1
  have heX_P : eulerXZ p P_laur = xyi4Z p * Px_shZ p := by
    dsimp [P_laur]
    rw [eulerXZ_mul, hxyi4_eX]
    have h1 : eulerXZ p (P_shZ p) - 4 * P_shZ p = Px_shZ p := by
      dsimp [P_shZ, Px_shZ]
      simp only [map_add, eulerXZ_mul, heX_t, heX_tpow, zero_mul, zero_add]
      linear_combination
        eulerX_P0 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p * eulerX_P1 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 2 * eulerX_P2 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 3 * eulerX_P3 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 4 * eulerX_P4 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 5 * eulerX_P5 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y +
        t0Z p ^ 6 * eulerX_P6 (R := LP2Z p) (eulerXZ p) (eulerXZ_one p) (eulerXZ_mul p) heX_x heX_y
    linear_combination xyi4Z p * h1
  have hswap_P_sh : swapL2 (P_shZ p) = Q_shZ p := by
    dsimp [P_shZ, Q_shZ]
    simp only [map_add, map_mul, map_pow, hswap_t0]
    rw [ringHom_P0 (R := LP2Z p) swapL2, ringHom_P1 (R := LP2Z p) swapL2, ringHom_P2 (R := LP2Z p) swapL2,
      ringHom_P3 (R := LP2Z p) swapL2, ringHom_P4 (R := LP2Z p) swapL2, ringHom_P5 (R := LP2Z p) swapL2,
      ringHom_P6 (R := LP2Z p) swapL2, hswap_x0, hswap_y0]
  have hswap_Px_sh : swapL2 (Px_shZ p) = Qy_shZ p := by
    dsimp [Px_shZ, Qy_shZ]
    simp only [map_add, map_mul, map_pow, hswap_t0]
    rw [ringHom_Px0 (R := LP2Z p) swapL2, ringHom_Px1 (R := LP2Z p) swapL2, ringHom_Px2 (R := LP2Z p) swapL2,
      ringHom_Px3 (R := LP2Z p) swapL2, ringHom_Px4 (R := LP2Z p) swapL2, ringHom_Px5 (R := LP2Z p) swapL2,
      ringHom_Px6 (R := LP2Z p) swapL2, hswap_x0, hswap_y0]
  have hswap_Dx_sh : swapL2 (Dx_shZ p) = Dy_shZ p := by
    dsimp [Dx_shZ, Dy_shZ]
    simp only [map_add, map_mul, map_pow, hswap_t0]
    rw [ringHom_Dx0 (R := LP2Z p) swapL2, ringHom_Dx1 (R := LP2Z p) swapL2, ringHom_Dx2 (R := LP2Z p) swapL2,
      hswap_x0, hswap_y0]
  have heY_Dt : eulerYZ p Dt = xyi2Z p * Dy_shZ p := by
    have h1 : swapL2 Dt = Dt := swapL2_DP (Polynomial.X : PolyZ p)
    rw [← h1, eulerYZ_swap, heX_Dt, map_mul, hswap_xyi2, hswap_Dx_sh]
  have heY_Q : eulerYZ p Q_laur = xyi4Z p * Qy_shZ p := by
    have h1 : swapL2 P_laur = Q_laur := by
      dsimp [P_laur, Q_laur]; rw [map_mul, hswap_xyi4, hswap_P_sh]
    rw [← h1, eulerYZ_swap, heX_P, map_mul, hswap_xyi4, hswap_Px_sh]
  have hdT_D0 : derivTZ p (D0 (x0Z p) (y0Z p)) = 0 :=
    deriv_const_D0 (R := LP2Z p) (derivTZ p) (derivTZ_one p) (derivTZ_mul p) hdT_x hdT_y
  have hdT_D1 : derivTZ p (D1 (x0Z p) (y0Z p)) = 0 :=
    deriv_const_D1 (R := LP2Z p) (derivTZ p) (derivTZ_one p) (derivTZ_mul p) hdT_x hdT_y
  have hdT_D2 : derivTZ p (D2 (x0Z p) (y0Z p)) = 0 :=
    deriv_const_D2 (R := LP2Z p) (derivTZ p) (derivTZ_one p) (derivTZ_mul p) hdT_x hdT_y
  have hdT_2 : derivTZ p (2 : LP2Z p) = 0 := deriv_ofNat_zero (R := LP2Z p) (derivTZ p) (derivTZ_one p) 2
  have hdT_Dt : derivTZ p Dt = xyi2Z p * D_sh1Z p := by
    rw [hDt_eq, derivTZ_mul, hxyi2_dT, zero_mul, zero_add]
    apply congrArg (xyi2Z p * ·)
    dsimp [D_shZ, D_sh1Z]
    rw [map_add, map_add, hdT_D0, derivTZ_mul, hdT_t, hdT_D1, derivTZ_mul,
      deriv_pow_gen (derivTZ p) (derivTZ_mul p) (t0Z p) 1, hdT_t, hdT_D2]
    push_cast; ring
  have hdT_Dt1 : derivTZ p (derivTZ p Dt) = xyi2Z p * D_sh2Z p := by
    rw [hdT_Dt, derivTZ_mul, hxyi2_dT, zero_mul, zero_add]
    apply congrArg (xyi2Z p * ·)
    dsimp [D_sh1Z, D_sh2Z]
    rw [map_add, hdT_D1, derivTZ_mul, derivTZ_mul, hdT_2, hdT_t, hdT_D2]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdT_Dt1, derivTZ_mul, hxyi2_dT, zero_mul, zero_add]
    dsimp [D_sh2Z]
    rw [derivTZ_mul, hdT_2, hdT_D2]; ring
  · have hGD_sh := gd_combined (x0Z p) (y0Z p) (t0Z p)
    change 6 * (A3t * (-15 * (D_sh1Z p) ^ 3 + 18 * D_shZ p * D_sh1Z p * D_sh2Z p) +
        A2t * (6 * D_shZ p * (D_sh1Z p) ^ 2 - 4 * (D_shZ p) ^ 2 * D_sh2Z p) +
        A1t * (-4 * (D_shZ p) ^ 2 * D_sh1Z p) +
        A0t * (8 * (D_shZ p) ^ 3)) =
      8 * D_shZ p * (Px_shZ p + Qy_shZ p) - 20 * (P_shZ p * Dx_shZ p + Q_shZ p * Dy_shZ p) at hGD_sh
    have hxyi_cube : xyi2Z p ^ 3 = xyi2Z p * xyi4Z p := by dsimp [xyi2Z, xyi4Z]; ring
    rw [hdT_Dt1, hdT_Dt, heX_P, heY_Q, heX_Dt, heY_Dt, hDt_eq]
    dsimp only [P_laur, Q_laur]
    calc 6 * (A3t * (-15 * (xyi2Z p * D_sh1Z p) ^ 3 + 18 * (xyi2Z p * D_shZ p) * (xyi2Z p * D_sh1Z p) * (xyi2Z p * D_sh2Z p)) +
              A2t * (6 * (xyi2Z p * D_shZ p) * (xyi2Z p * D_sh1Z p) ^ 2 - 4 * (xyi2Z p * D_shZ p) ^ 2 * (xyi2Z p * D_sh2Z p)) +
              A1t * (-4 * (xyi2Z p * D_shZ p) ^ 2 * (xyi2Z p * D_sh1Z p)) +
              A0t * (8 * (xyi2Z p * D_shZ p) ^ 3))
        = xyi2Z p ^ 3 * (6 * (A3t * (-15 * (D_sh1Z p) ^ 3 + 18 * D_shZ p * D_sh1Z p * D_sh2Z p) +
            A2t * (6 * D_shZ p * (D_sh1Z p) ^ 2 - 4 * (D_shZ p) ^ 2 * D_sh2Z p) +
            A1t * (-4 * (D_shZ p) ^ 2 * D_sh1Z p) +
            A0t * (8 * (D_shZ p) ^ 3))) := by ring
      _ = (xyi2Z p * xyi4Z p) * (8 * D_shZ p * (Px_shZ p + Qy_shZ p) - 20 * (P_shZ p * Dx_shZ p + Q_shZ p * Dy_shZ p)) := by
            rw [hGD_sh, hxyi_cube]
      _ = 8 * (xyi2Z p * D_shZ p) * (xyi4Z p * Px_shZ p + xyi4Z p * Qy_shZ p) -
            20 * (xyi4Z p * P_shZ p * (xyi2Z p * Dx_shZ p) + xyi4Z p * Q_shZ p * (xyi2Z p * Dy_shZ p)) := by ring

private lemma gd_pow_reduction (p : ℕ)
    (eX eY dT : LP2Z p →+ LP2Z p)
    (heX_mul : ∀ a b, eX (a * b) = eX a * b + a * eX b)
    (heY_mul : ∀ a b, eY (a * b) = eY a * b + a * eY b)
    (hdT_mul : ∀ a b, dT (a * b) = dT a * b + a * dT b)
    (hdT_one : dT 1 = 0)
    (m : ℕ) (hm5 : 5 ≤ m) (h2m : (2 : LP2Z p) * (m : LP2Z p) = -1)
    {Dt P Q A3t A2t A1t A0t : LP2Z p}
    (hdT_Dt2 : dT (dT (dT Dt)) = 0)
    (hGD : 6 * (A3t * (-15 * (dT Dt) ^ 3 + 18 * Dt * dT Dt * dT (dT Dt)) +
                A2t * (6 * Dt * (dT Dt) ^ 2 - 4 * Dt ^ 2 * dT (dT Dt)) +
                A1t * (-4 * Dt ^ 2 * dT Dt) +
                A0t * (8 * Dt ^ 3)) =
           8 * Dt * (eX P + eY Q) - 20 * (P * eX Dt + Q * eY Dt)) :
    48 * (A3t * dT (dT (dT (Dt ^ m))) +
          A2t * dT (dT (Dt ^ m)) +
          A1t * dT (Dt ^ m) +
          A0t * Dt ^ m) =
    8 * (eX (P * Dt ^ (m - 2)) + eY (Q * Dt ^ (m - 2))) := by
  have hdT_m1 : dT (Dt ^ m) = (m : LP2Z p) * dT Dt * Dt ^ (m - 1) := by
    have := deriv_pow_gen dT hdT_mul Dt (m - 1)
    rwa [show m - 1 + 1 = m by omega] at this
  have hdT_m2 : dT (dT (Dt ^ m)) =
      ((m : LP2Z p) * ((m : LP2Z p) - 1) * (dT Dt) ^ 2 + (m : LP2Z p) * Dt * dT (dT Dt)) * Dt ^ (m - 2) := by
    rw [hdT_m1, hdT_mul, hdT_mul, deriv_nat_zero (R := LP2Z p) dT hdT_one m, zero_mul, zero_add]
    have hpow := deriv_pow_gen dT hdT_mul Dt (m - 2)
    rw [show m - 2 + 1 = m - 1 by omega] at hpow
    rw [hpow, show Dt ^ (m - 1) = Dt * Dt ^ (m - 2) by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]]
    have hmc : ((m - 1 : ℕ) : LP2Z p) = (m : LP2Z p) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hmc]; ring
  have hdT_m3 : dT (dT (dT (Dt ^ m))) =
      ((m : LP2Z p) * ((m : LP2Z p) - 1) * ((m : LP2Z p) - 2) * (dT Dt) ^ 3 +
       3 * (m : LP2Z p) * ((m : LP2Z p) - 1) * Dt * dT Dt * dT (dT Dt)) * Dt ^ (m - 3) := by
    rw [hdT_m2, hdT_mul]
    have hpow := deriv_pow_gen dT hdT_mul Dt (m - 3)
    rw [show m - 3 + 1 = m - 2 by omega] at hpow
    rw [hpow, show Dt ^ (m - 2) = Dt * Dt ^ (m - 3) by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]]
    have hbr : dT ((m : LP2Z p) * ((m : LP2Z p) - 1) * (dT Dt) ^ 2 + (m : LP2Z p) * Dt * dT (dT Dt)) =
        (2 * (m : LP2Z p) * ((m : LP2Z p) - 1) + (m : LP2Z p)) * dT Dt * dT (dT Dt) := by
      rw [map_add, hdT_mul, hdT_mul, hdT_mul, hdT_mul, hdT_Dt2,
        deriv_pow_gen dT hdT_mul (dT Dt) 1,
        deriv_nat_zero (R := LP2Z p) dT hdT_one m, map_sub,
        deriv_nat_zero (R := LP2Z p) dT hdT_one m, hdT_one]
      push_cast; ring
    rw [hbr]
    have hmc2 : ((m - 2 : ℕ) : LP2Z p) = (m : LP2Z p) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
    rw [hmc2]; ring
  have hLHS_eq :
      48 * (A3t * dT (dT (dT (Dt ^ m))) +
            A2t * dT (dT (Dt ^ m)) +
            A1t * dT (Dt ^ m) +
            A0t * Dt ^ m) =
      6 * (A3t * (-15 * (dT Dt) ^ 3 + 18 * Dt * dT Dt * dT (dT Dt)) +
           A2t * (6 * Dt * (dT Dt) ^ 2 - 4 * Dt ^ 2 * dT (dT Dt)) +
           A1t * (-4 * Dt ^ 2 * dT Dt) +
           A0t * (8 * Dt ^ 3)) * Dt ^ (m - 3) := by
    rw [hdT_m3, hdT_m2, hdT_m1]
    have hp1 : Dt ^ (m - 2) = Dt * Dt ^ (m - 3) := by
      rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
    have hp2 : Dt ^ (m - 1) = Dt ^ 2 * Dt ^ (m - 3) := by
      rw [← pow_add, show 2 + (m - 3) = m - 1 by omega]
    have hp3 : Dt ^ m = Dt ^ 3 * Dt ^ (m - 3) := by
      rw [← pow_add, show 3 + (m - 3) = m by omega]
    rw [hp1, hp2, hp3]
    have hc1 : (48 : LP2Z p) * (m : LP2Z p) = -24 := by linear_combination 24 * h2m
    have hc2 : (48 : LP2Z p) * (m : LP2Z p) * ((m : LP2Z p) - 1) = 36 := by
      linear_combination (24 * (m : LP2Z p) - 36) * h2m
    have hc3 : (48 : LP2Z p) * (m : LP2Z p) * ((m : LP2Z p) - 1) * ((m : LP2Z p) - 2) = -90 := by
      linear_combination (24 * (m : LP2Z p) ^ 2 - 84 * (m : LP2Z p) + 90) * h2m
    linear_combination
      A3t * (dT Dt) ^ 3 * Dt ^ (m - 3) * hc3 +
      3 * A3t * Dt * dT Dt * dT (dT Dt) * Dt ^ (m - 3) * hc2 +
      A2t * Dt * (dT Dt) ^ 2 * Dt ^ (m - 3) * hc2 +
      A2t * Dt ^ 2 * dT (dT Dt) * Dt ^ (m - 3) * hc1 +
      A1t * Dt ^ 2 * dT Dt * Dt ^ (m - 3) * hc1
  have hRHS_eq :
      8 * (eX (P * Dt ^ (m - 2)) + eY (Q * Dt ^ (m - 2))) =
      (8 * Dt * (eX P + eY Q) -
        20 * (P * eX Dt + Q * eY Dt)) * Dt ^ (m - 3) := by
    have hpowX := deriv_pow_gen eX heX_mul Dt (m - 3)
    have hpowY := deriv_pow_gen eY heY_mul Dt (m - 3)
    rw [show m - 3 + 1 = m - 2 by omega] at hpowX hpowY
    rw [heX_mul, heY_mul, hpowX, hpowY,
      show Dt ^ (m - 2) = Dt * Dt ^ (m - 3) by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]]
    have h8m2 : (8 : LP2Z p) * ((m - 2 : ℕ) : LP2Z p) = -20 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
      linear_combination 4 * h2m
    linear_combination (P * eX Dt + Q * eY Dt) * Dt ^ (m - 3) * h8m2
  rw [hLHS_eq, hGD, ← hRHS_eq]

private lemma L3_ct_DP_pow_eq_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    let X := ctL (ctL ((DP (Polynomial.X : Polynomial (ZMod p))) ^ (p / 2)))
    let X1 := Polynomial.derivative X
    let X2 := Polynomial.derivative X1
    let X3 := Polynomial.derivative X2
    A3_poly p * X3 + A2_poly p * X2 + A1_poly p * X1 + A0_poly p * X = 0 := by
  intro X X1 X2 X3
  have hm : 2 * (p / 2) + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  have h2m : (2 : LP2Z p) * ((p / 2 : ℕ) : LP2Z p) = -1 := by
    have hp0 : ((p : ℕ) : PolyZ p) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    have h1 : ((2 * (p / 2) + 1 : ℕ) : LP2Z p) = 0 := by
      rw [hm, ← map_natCast (C : LP1Z p →+* LP2Z p), ← map_natCast (C : PolyZ p →+* LP1Z p), hp0, map_zero, map_zero]
    push_cast at h1; linear_combination h1
  obtain ⟨hdT_Dt2, hGD_unsh⟩ := gd_LP2_ident p
  have hcomb := gd_pow_reduction p (eulerXZ p) (eulerYZ p) (derivTZ p)
    (eulerXZ_mul p) (eulerYZ_mul p) (derivTZ_mul p) (derivTZ_one p)
    (p / 2) (by omega) h2m hdT_Dt2 hGD_unsh
  have hct_CC : ∀ (q : PolyZ p) (f : LP2Z p), ctL (ctL (C (C q) * f)) = q * ctL (ctL f) := fun q f => by
    rw [ctL_C_left, ctL_C_left]
  have hA3t : t0Z p ^ 2 * (3 * t0Z p ^ 4 - 10 * t0Z p ^ 3 + 11 * t0Z p ^ 2 - 10 * t0Z p + 8) = C (C (A3_poly p)) := by
    dsimp [A3_poly, t0Z]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  have hA2t : t0Z p * (27 * t0Z p ^ 4 - 75 * t0Z p ^ 3 + 66 * t0Z p ^ 2 - 45 * t0Z p + 24) = C (C (A2_poly p)) := by
    dsimp [A2_poly, t0Z]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  have hA1t : 54 * t0Z p ^ 4 - 120 * t0Z p ^ 3 + 78 * t0Z p ^ 2 - 34 * t0Z p + 6 = C (C (A1_poly p)) := by
    dsimp [A1_poly, t0Z]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  have hA0t : 18 * t0Z p ^ 3 - 30 * t0Z p ^ 2 + 12 * t0Z p - 2 = C (C (A0_poly p)) := by
    dsimp [A0_poly, t0Z]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  have h48_eq : (48 : LP2Z p) = C (C (48 : PolyZ p)) := by simp only [map_ofNat]
  have h8_eq : (8 : LP2Z p) = C (C (8 : PolyZ p)) := by simp only [map_ofNat]
  rw [hA3t, hA2t, hA1t, hA0t, h48_eq, h8_eq] at hcomb
  have hct_eq := congrArg (fun f : LP2Z p => ctL (ctL f)) hcomb
  rw [hct_CC, hct_CC, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    hct_CC, hct_CC, hct_CC, hct_CC,
    ctL_derivTZ, ctL_derivTZ, ctL_derivTZ,
    ctL_eulerXZ, ctL_eulerYZ, add_zero, mul_zero] at hct_eq
  have h48_ne : (48 : PolyZ p) ≠ 0 := by
    rw [show (48 : PolyZ p) = Polynomial.C ((48 : ℕ) : ZMod p) by rw [Polynomial.C_eq_natCast]; rfl,
      ne_eq, Polynomial.C_eq_zero, ZMod.natCast_eq_zero_iff]
    intro hd
    have h48 : (48 : ℕ) = 2 ^ 4 * 3 := by decide
    rw [h48] at hd
    rcases (Fact.out : p.Prime).dvd_mul.mp hd with h2 | h3
    · have := (Fact.out : p.Prime).dvd_of_dvd_pow h2
      have := Nat.le_of_dvd (by decide) this; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  exact (mul_eq_zero.mp hct_eq).resolve_left h48_ne

end Sec6

namespace ThmR

/-!
# Theorem R at x = 2 for Sun's weighted congruence (mo-491655.R1.H2.R1.H1)

Proves `∀ N > 0, (N : ℤ) ∣ ∑ n < N, ∑ i, j ≤ n, (40n + 14 - 10(i + j)) C(n,i)^2 C(n,j)^2 C(i+j,i) 2^(i+j)`
using an explicit 3-variable integer Laurent polynomial certificate `(U, V, Z, R)` such that:
- `R = 14 - D_u U - D_v V - D_z Z`, and
- `(40 - R) Λ + R - 10 x Λ_x = U D_u Λ + V D_v Λ + Z D_z Λ`,
yielding exact telescoping `term n = F (n + 1) - F n` with `F (n + 1) = (n + 1) * period (R * Λ^n)`.
-/

section
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

private abbrev L1 := LaurentPolynomial ℤ
private abbrev L2 := LaurentPolynomial L1
private abbrev L3 := LaurentPolynomial L2

private noncomputable def ct {R : Type} [CommRing R] : LaurentPolynomial R →+ R :=
  (Finsupp.applyAddHom (0 : ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma ct_apply {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl

private lemma ct_intCast {R : Type} [CommRing R] (z : ℤ) : ct (z : LaurentPolynomial R) = (z : R) := by
  rw [show (z : LaurentPolynomial R) = C (z : R) by simp, ← single_eq_C, ct_apply,
    coeff_single, Finsupp.single_apply]
  simp

private lemma ct_C_right {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) :
    ct (f * C r) = ct f * r := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _

private lemma ct_C_left {R : Type} [CommRing R] (r : R) (f : LaurentPolynomial R) :
    ct (C r * f) = r * ct f := by
  rw [mul_comm, ct_C_right, mul_comm]

private lemma coeff_pos {R : Type} [CommRing R] (n i : ℕ) :
    (((1 + T 1 : LaurentPolynomial R) ^ n).coeff (i : ℤ)) = (n.choose i : R) := by
  let p : Polynomial R := (1 + Polynomial.X) ^ n
  have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1 + T 1) ^ n := by simp [p]
  rw [← h, coeff_toLaurent]
  change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  exact Polynomial.coeff_one_add_X_pow R n i

private lemma shift {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) (i : ℕ) :
    ct (f * (C r * T (-(i : ℤ)))) = f.coeff i * r := by
  rw [← single_eq_C_mul_T, ct_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

private noncomputable def binBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (1 + C u * T (-1))

private noncomputable def derivBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (C u * T (-1))

private lemma block_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ct (binBlock u ^ n) = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)),
    add_pow (C u * T (-1)) 1, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, T_pow, mul_neg_one, one_pow, mul_one]
  have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
  rw [hc]
  rw [show C u ^ i * T (-(i : ℤ)) * C (n.choose i : R) =
      C (u ^ i * (n.choose i : R)) * T (-(i : ℤ)) by rw [map_mul, map_pow]; ring,
    shift, coeff_pos]
  ring

private lemma derivBlock_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * ct (derivBlock u * binBlock u ^ n) =
      ∑ i ∈ range (n + 2), (i : R) * ((n + 1).choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [derivBlock, binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)), add_pow (C u * T (-1)) 1]
  have rearrange : (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
      ((1 + T 1) ^ n * ∑ i ∈ range (n + 1), (C u * T (-1)) ^ i * 1 ^ (n - i) * ((n.choose i : ℕ) : LaurentPolynomial R)) =
      ∑ i ∈ range (n + 1), (1 + T 1) ^ (n + 1) *
        (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [one_pow, mul_one, hc]
    have ht : (T (-1) : LaurentPolynomial R) * T (-1) ^ i = T (-((i + 1 : ℕ) : ℤ)) := by
      rw [T_pow, mul_neg_one, ← T_add]
      congr 1
      omega
    have hpow : (C u : LaurentPolynomial R) * C u ^ i = C (u ^ (i + 1)) := by
      rw [← pow_succ', map_pow]
    calc
      (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
          ((1 + T 1) ^ n * ((C u * T (-1)) ^ i * C (n.choose i : R)))
        = ((1 + T 1) * (1 + T 1) ^ n) * ((C u * C u ^ i) * (T (-1) * T (-1) ^ i) * C (n.choose i : R)) := by
          rw [mul_pow]; ring
      _ = (1 + T 1) ^ (n + 1) * (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
          rw [← pow_succ', hpow, ht, map_mul]; ring
  rw [rearrange, map_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  rw [shift, coeff_pos]
  have hch := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n i)
  push_cast at hch
  calc
    ((i + 1 : ℕ) : R) * ((n + 1).choose (i + 1) : R) ^ 2 * u ^ (i + 1)
      = (((n + 1).choose (i + 1) : R) * ((i : R) + 1)) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by push_cast; ring
    _ = ((n : R) + 1) * (n.choose i : R) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by rw [← hch]
    _ = ((n + 1 : ℕ) : R) * (((n + 1).choose (i + 1) : R) * (u ^ (i + 1) * (n.choose i : R))) := by push_cast; ring

private lemma mixed_ct {R : Type} [CommRing R] (i j : ℕ) :
    ct ((1 + T 1 : LaurentPolynomial R) ^ i * (1 + T (-1)) ^ j) = ((i + j).choose i : R) := by
  have hm : (1 + T (-1) : LaurentPolynomial R) = (1 + T 1) * T (-1) := by
    rw [add_mul, one_mul, ← T_add]
    norm_num [T_zero, add_comm]
  rw [hm, mul_pow, T_pow, mul_neg_one, ← mul_assoc, ← pow_add]
  have hh := shift (R := R) ((1 + T 1) ^ (i + j)) 1 j
  simp only [map_one, one_mul, mul_one] at hh
  rw [hh, coeff_pos, Nat.choose_symm_add (a := i) (b := j)]

private noncomputable def period : L3 →+ ℤ := ct.comp (ct.comp ct)

private lemma period_intCast (z : ℤ) : period (z : L3) = z := by
  change ct (ct (ct (z : L3))) = z
  simp only [ct_intCast, Int.cast_id]

private lemma period_z_mul (c : ℤ) (f : L3) : period ((c : L3) * f) = c * period f := by
  rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]

private lemma period_nat_mul (n : ℕ) (f : L3) : period ((n : L3) * f) = (n : ℤ) * period f := by
  rw [← Int.cast_natCast n, period_z_mul]

private noncomputable def zp : L1 := 2 * (1 + T 1)
private noncomputable def zm : L1 := 2 * (1 + T (-1))
private noncomputable def lam : L3 := binBlock (C zp) * C (binBlock zm)
private noncomputable def lamX : L3 :=
  derivBlock (C zp) * C (binBlock zm) + binBlock (C zp) * C (derivBlock zm)

private noncomputable def Xterm (n i j : ℕ) : ℤ :=
  ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

private lemma scalar_ct {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
    ct ((c : LaurentPolynomial R) * u) = (c : R) * ct u := by
  rw [show (c : LaurentPolynomial R) = C (c : R) by simp, ct_C_left]

private lemma period_lam_pow (n : ℕ) :
    period (lam ^ n) = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Xterm n i j := by
  change ct (ct (ct (lam ^ n))) = _
  dsimp only [lam]
  rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow, ct_C_right, block_ct]
  rw [Finset.sum_mul, map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  have h1 : ((n.choose i : L2) ^ 2 * C zp ^ i) * binBlock zm ^ n =
      C ((n.choose i : L1) ^ 2 * zp ^ i) * binBlock zm ^ n := by simp
  rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  let m := n.choose i ^ 2 * n.choose j ^ 2 * 2 ^ (i + j)
  have hm : ((n.choose i : L1) ^ 2 * zp ^ i) * ((n.choose j : L1) ^ 2 * zm ^ j) =
      (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
    simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hm, scalar_ct, mixed_ct]
  simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma period_lamX_lam_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * period (lamX * lam ^ n) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ((i : ℤ) + j) * Xterm (n + 1) i j := by
  have hsplit : lamX * lam ^ n =
      (derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1)) +
      (binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n) := by
    dsimp only [lamX, lam]
    rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow]
    simp only [pow_succ, map_mul]
    ring
  rw [hsplit, map_add, mul_add]
  have hpart1 : ((n + 1 : ℕ) : ℤ) * period ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (i : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))))) = _
    rw [ct_C_right]
    have hct1 : ((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n) =
        ∑ i ∈ range (n + 2), (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i := derivBlock_ct (C zp) n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (ct (ct (derivBlock (C zp) * binBlock (C zp) ^ n) * binBlock zm ^ (n + 1))) =
        ct (ct ((((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n)) * binBlock zm ^ (n + 1))) := by
      have hc : (((n + 1 : ℕ) : L2)) = C ((n + 1 : ℕ) : L1) := by simp
      rw [mul_assoc, hc, ct_C_left, show ((n + 1 : ℕ) : L1) = C ((n + 1 : ℕ) : ℤ) by simp, ct_C_left]
    rw [hmul, hct1, Finset.sum_mul, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    have h1 : (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i =
        C ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := i * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hpart2 : ((n + 1 : ℕ) : ℤ) * period ((binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n)) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (j : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct (binBlock (C zp) ^ (n + 1) * C (derivBlock zm * binBlock zm ^ n)))) = _
    rw [ct_C_right, block_ct, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have h1 : ((n + 1).choose i : L2) ^ 2 * C zp ^ i = C (((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left]
    have hct2 : ((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n) =
        ∑ j ∈ range (n + 2), (j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j := derivBlock_ct zm n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (((n + 1).choose i : L1) ^ 2 * zp ^ i * ct (derivBlock zm * binBlock zm ^ n)) =
        ct ((((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n))) := by
      have hc : (((n + 1 : ℕ) : L1)) = C ((n + 1 : ℕ) : ℤ) := by simp
      rw [← mul_left_comm, hc, ct_C_left]
    rw [hmul, hct2, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := j * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : (((n + 1).choose i : L1) ^ 2 * zp ^ i) * ((j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-! ### Euler derivations on L3 -/

private noncomputable def derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k ((k : R) * f.coeff k)

private lemma derivL_coeff {R : Type} [CommRing R] (f : LaurentPolynomial R) (m : ℤ) :
    (derivL f).coeff m = (m : R) * f.coeff m := by
  classical
  dsimp only [derivL]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma derivL_add {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f + g) = derivL f + derivL g := by
  ext m
  simp only [derivL_coeff, coeff_add, Finsupp.add_apply, mul_add]

private lemma derivL_zero {R : Type} [CommRing R] : derivL (0 : LaurentPolynomial R) = 0 := by
  ext m
  simp [derivL_coeff, coeff_zero]

private lemma derivL_single {R : Type} [CommRing R] (k : ℤ) (r : R) :
    derivL (single k r) = single k ((k : R) * r) := by
  ext m
  rw [derivL_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma T_eq_single {R : Type} [CommRing R] (k : ℤ) :
    (T k : LaurentPolynomial R) = single k 1 := by
  rw [single_eq_C_mul_T, map_one, one_mul]

private lemma derivL_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f * g) = derivL f * g + f * derivL g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivL_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, derivL_add, derivL_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [derivL_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, derivL_add, derivL_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      ext m
      rw [single_mul_single, derivL_coeff, coeff_add,
        derivL_single, derivL_single, single_mul_single, single_mul_single,
        Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; push_cast; ring
      · simp

private lemma derivL_T {R : Type} [CommRing R] (k : ℤ) :
    derivL (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := by
  conv_lhs => rw [T_eq_single]
  rw [derivL_single, mul_one, show (k : LaurentPolynomial R) = C (k : R) by simp,
    single_eq_C_mul_T]

private lemma derivL_C {R : Type} [CommRing R] (r : R) :
    derivL (C r) = 0 := by
  rw [← single_eq_C, derivL_single]
  simp

private lemma derivL_one {R : Type} [CommRing R] :
    derivL (1 : LaurentPolynomial R) = 0 := by
  rw [← map_one C]
  exact derivL_C 1

private lemma ct_derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct (derivL f) = 0 := by
  rw [ct_apply, derivL_coeff]
  simp

private noncomputable def derivLHom {R : Type} [CommRing R] :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := derivL
  map_zero' := derivL_zero
  map_add' := derivL_add

private lemma derivLHom_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivLHom (f * g) = derivLHom f * g + f * derivLHom g := derivL_mul f g

private lemma derivLHom_T {R : Type} [CommRing R] (k : ℤ) :
    derivLHom (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := derivL_T k

private lemma derivLHom_C {R : Type} [CommRing R] (r : R) :
    derivLHom (C r) = 0 := derivL_C r

private lemma derivLHom_one {R : Type} [CommRing R] :
    derivLHom (1 : LaurentPolynomial R) = 0 := derivL_one

private noncomputable def liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k (d (f.coeff k))

private lemma liftD_coeff {R : Type} [CommRing R] (d : R →+ R)
    (f : LaurentPolynomial R) (m : ℤ) :
    (liftD d f).coeff m = d (f.coeff m) := by
  classical
  dsimp only [liftD]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma liftD_add {R : Type} [CommRing R] (d : R →+ R) (f g : LaurentPolynomial R) :
    liftD d (f + g) = liftD d f + liftD d g := by
  ext m; simp [liftD_coeff, d.map_add, coeff_add]

private lemma liftD_zero {R : Type} [CommRing R] (d : R →+ R) :
    liftD d (0 : LaurentPolynomial R) = 0 := by
  ext m; simp [liftD_coeff, coeff_zero]

private noncomputable def liftDHom {R : Type} [CommRing R] (d : R →+ R) :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := liftD d
  map_zero' := liftD_zero d
  map_add' := liftD_add d

private lemma liftD_single {R : Type} [CommRing R] (d : R →+ R) (k : ℤ) (r : R) :
    liftD d (single k r) = single k (d r) := by
  ext m
  rw [liftD_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp [map_zero]

private lemma liftD_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftD d (f * g) = liftD d f * g + f * liftD d g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [liftD_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, liftD_add, liftD_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [liftD_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, liftD_add, liftD_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      rw [single_mul_single, liftD_single, liftD_single, liftD_single,
        single_mul_single, single_mul_single, hleib]
      ext m
      rw [coeff_add, Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp

private lemma liftD_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftD d (T k) = 0 := by
  rw [T_eq_single, liftD_single, hd1]; simp

private lemma liftD_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftD d (C r) = C (d r) := by
  rw [← single_eq_C, ← single_eq_C, liftD_single]

private lemma liftDHom_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftDHom d (f * g) = liftDHom d f * g + f * liftDHom d g := liftD_mul d hleib f g

private lemma liftDHom_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftDHom d (T k) = 0 := liftD_T d hd1 k

private lemma liftDHom_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftDHom d (C r) = C (d r) := liftD_C d r

private lemma liftDHom_one {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) :
    liftDHom d 1 = 0 := by
  rw [← T_zero]; exact liftDHom_T d hd1 0

private lemma ct_liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    ct (liftD d f) = d (ct f) :=
  liftD_coeff d f 0

private noncomputable def Du : L3 →+ L3 := derivLHom
private noncomputable def Dv : L3 →+ L3 := liftDHom derivLHom
private noncomputable def Dz : L3 →+ L3 := liftDHom (liftDHom derivLHom)

private lemma Du_mul (f g : L3) : Du (f * g) = Du f * g + f * Du g := derivLHom_mul f g
private lemma Dv_mul (f g : L3) : Dv (f * g) = Dv f * g + f * Dv g :=
  liftDHom_mul derivLHom derivLHom_mul f g
private lemma Dz_mul (f g : L3) : Dz (f * g) = Dz f * g + f * Dz g :=
  liftDHom_mul (liftDHom derivLHom) (liftDHom_mul derivLHom derivLHom_mul) f g

private lemma period_Du (f : L3) : period (Du f) = 0 := by
  change ct (ct (ct (derivL f))) = 0
  rw [ct_derivL, map_zero, map_zero]

private lemma period_Dv (f : L3) : period (Dv f) = 0 := by
  change ct (ct (ct (liftD derivLHom f))) = 0
  rw [ct_liftD]
  change ct (ct (derivL (ct f))) = 0
  rw [ct_derivL, map_zero]

private lemma period_Dz (f : L3) : period (Dz f) = 0 := by
  change ct (ct (ct (liftD (liftDHom derivLHom) f))) = 0
  rw [ct_liftD]
  change ct (ct (liftD derivLHom (ct f))) = 0
  rw [ct_liftD]
  change ct (derivL (ct (ct f))) = 0
  exact ct_derivL _

private lemma D_mul_pow_succ (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b)
    (P a : L3) (n : ℕ) :
    d (P * a ^ (n + 1)) = (d P * a + ((n + 1 : ℕ) : L3) * P * d a) * a ^ n := by
  have hpow : ∀ k : ℕ, d (a ^ (k + 1)) = ((k + 1 : ℕ) : L3) * d a * a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' a (k + 1), hleib, ih]
      push_cast; ring
  rw [hleib, hpow n, show a ^ (n + 1) = a * a ^ n by rw [pow_succ']]
  ring

private noncomputable def u₀ : L3 := T 1
private noncomputable def ui : L3 := T (-1)
private noncomputable def v₀ : L3 := C (T 1)
private noncomputable def vi : L3 := C (T (-1))
private noncomputable def z₀ : L3 := C (C (T 1))
private noncomputable def zi : L3 := C (C (T (-1)))

private lemma u_inv : u₀ * ui = 1 := by dsimp [u₀, ui]; rw [← T_add]; norm_num [T_zero]
private lemma v_inv : v₀ * vi = 1 := by dsimp [v₀, vi]; rw [← map_mul, ← T_add]; norm_num [T_zero]
private lemma z_inv : z₀ * zi = 1 := by dsimp [z₀, zi]; rw [← map_mul, ← map_mul, ← T_add]; norm_num [T_zero]

private lemma Du_u0 : Du u₀ = u₀ := by
  dsimp [Du, u₀]; rw [derivLHom_T]; simp
private lemma Du_ui : Du ui = -ui := by
  dsimp [Du, ui]; rw [derivLHom_T]; simp
private lemma Du_v0 : Du v₀ = 0 := derivLHom_C (T 1 : L2)
private lemma Du_vi : Du vi = 0 := derivLHom_C (T (-1) : L2)
private lemma Du_z0 : Du z₀ = 0 := derivLHom_C (C (T 1 : L1) : L2)
private lemma Du_zi : Du zi = 0 := derivLHom_C (C (T (-1) : L1) : L2)
private lemma Du_one : Du 1 = 0 := derivLHom_one

private lemma Dv_one : Dv 1 = 0 := liftDHom_one derivLHom derivLHom_one
private lemma Dv_u0 : Dv u₀ = 0 := liftDHom_T derivLHom derivLHom_one 1
private lemma Dv_ui : Dv ui = 0 := liftDHom_T derivLHom derivLHom_one (-1)
private lemma Dv_v0 : Dv v₀ = v₀ := by
  dsimp [Dv, v₀]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_vi : Dv vi = -vi := by
  dsimp [Dv, vi]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_z0 : Dv z₀ = 0 := by
  dsimp [Dv, z₀]; rw [liftDHom_C, derivLHom_C, map_zero]
private lemma Dv_zi : Dv zi = 0 := by
  dsimp [Dv, zi]; rw [liftDHom_C, derivLHom_C, map_zero]

private lemma Dz_one : Dz 1 = 0 :=
  liftDHom_one (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one)
private lemma Dz_u0 : Dz u₀ = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) 1
private lemma Dz_ui : Dz ui = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) (-1)
private lemma Dz_v0 : Dz v₀ = 0 := by
  dsimp [Dz, v₀]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_vi : Dz vi = 0 := by
  dsimp [Dz, vi]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_z0 : Dz z₀ = z₀ := by
  dsimp [Dz, z₀]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp
private lemma Dz_zi : Dz zi = -zi := by
  dsimp [Dz, zi]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp

private lemma D_nat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) : d (n : L3) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih, hd1]

private lemma D_ofNat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D_nat_zero d hd1 n

private lemma D_sq (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b) (x : L3) :
    d (x ^ 2) = 2 * x * d x := by
  rw [sq, hleib]; ring

/-! ### Abstract Commutative Ring Polynomial Algebra for Certificate -/

private def lam_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (u + 2 * (1 + z)) * (1 + v) * (z * v + 2 * (z + 1))

private def lamX_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (2 * (1 + z)) * ((1 + v) * (z * v + 2 * (z + 1))) +
  (1 + u) * (u + 2 * (1 + z)) * ((1 + v) * (2 * (z + 1)))

private def DuL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z + 3 * u ^ 2 * v * z + 2 * u ^ 2 * v + 2 * u ^ 2 * z + 2 * u ^ 2 -
  2 * v ^ 2 * z ^ 2 - 2 * v ^ 2 * z - 6 * v * z ^ 2 - 10 * v * z - 4 * v -
  4 * z ^ 2 - 8 * z - 4

private def DvL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z - 2 * u ^ 2 * z - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 +
  3 * u * v ^ 2 * z - 4 * u * z ^ 2 - 10 * u * z - 6 * u + 2 * v ^ 2 * z ^ 2 +
  2 * v ^ 2 * z - 4 * z ^ 2 - 8 * z - 4

private def DzL_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 + 6 * u * v * z ^ 2 -
  6 * u * v + 4 * u * z ^ 2 - 6 * u + 2 * v ^ 2 * z ^ 2 + 6 * v * z ^ 2 -
  4 * v + 4 * z ^ 2 - 4

private def U_p {R : Type} [CommRing R] (u v z : R) : R :=
  -u ^ 2 * v * z + 2 * u ^ 2 * v + 16 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u +
  12 * v ^ 2 * z ^ 2 + 20 * v * z ^ 2 + 34 * v * z + 4 * v + 32 * z + 32

private def V_p {R : Type} [CommRing R] (u v z : R) : R :=
  -13 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 - 16 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v +
  12 * z ^ 2 - 20 * z - 32

private def Z_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 12 * u ^ 2 * v -
  6 * u * v ^ 2 * z - 2 * u * v * z ^ 2 - 18 * u * v * z - 16 * u * v

private def R_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v * z - 14 * u ^ 2 * v - 16 * u ^ 2 + 13 * u * v ^ 2 * z +
  2 * u * v * z ^ 2 + 14 * u * v * z - 16 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 + 16 * v ^ 2 * z + 20 * v * z ^ 2 + 34 * v * z + 4 * v +
  12 * z ^ 2 + 12 * z

private def DuU_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v * z + 4 * u ^ 2 * v + 32 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u

private def DvV_p {R : Type} [CommRing R] (u v z : R) : R :=
  -26 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v + 12 * v ^ 2 * z ^ 2 -
  32 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v

private def DzZ_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 6 * u * v ^ 2 * z -
  4 * u * v * z ^ 2 - 18 * u * v * z

private lemma lam_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi)) =
      lam_p u v z := by
  dsimp [lam_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma lamX_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi))) = lamX_p u v z := by
  dsimp [lamX_p]
  calc
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi)))
      = (1 + u) * (2 * (1 + z) * (u * ui)) * ((1 + v) * (z * v + 2 * (z + z * zi) * (v * vi))) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * ((1 + v) * (2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DuL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * (((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))) = DuL_p u v z := by
  dsimp [DuL_p]
  calc
    (u * v * z) * ((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (u * (u + 2 * (1 + z) * (u * ui)) + (1 + u) * (-2 * (1 + z) * (u * ui))) *
        (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DvL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi)) = DvL_p u v z := by
  dsimp [DvL_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) *
        (v * (z * v + 2 * (z + z * zi) * (v * vi)) + (1 + v) * (-2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DzL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi)) = DzL_p u v z := by
  dsimp [DzL_p]
  calc
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi))
      = (1 + u) * (2 * z * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (-2 * (z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma poly_eq1 {R : Type} [CommRing R] (u v z : R) :
    -(DuU_p u v z - U_p u v z) - (DvV_p u v z - V_p u v z) - (DzZ_p u v z - Z_p u v z) +
      14 * (u * v * z) = R_p u v z := by
  dsimp [DuU_p, U_p, DvV_p, V_p, DzZ_p, Z_p, R_p]
  ring

private lemma poly_eq2 {R : Type} [CommRing R] (u v z : R) :
    40 * (u * v * z) * lam_p u v z - R_p u v z * lam_p u v z + (u * v * z) * R_p u v z -
      10 * (u * v * z) * lamX_p u v z =
    U_p u v z * DuL_p u v z + V_p u v z * DvL_p u v z + Z_p u v z * DzL_p u v z := by
  dsimp [lam_p, lamX_p, DuL_p, DvL_p, DzL_p, U_p, V_p, Z_p, R_p]
  ring

/-! ### Specialize to L3 -/

private noncomputable def uvz : L3 := u₀ * v₀ * z₀
private noncomputable def uvzi : L3 := ui * vi * zi

private lemma uvz_inv : uvz * uvzi = 1 := by
  dsimp [uvz, uvzi]
  calc
    u₀ * v₀ * z₀ * (ui * vi * zi) = (u₀ * ui) * (v₀ * vi) * (z₀ * zi) := by ring
    _ = 1 := by rw [u_inv, v_inv, z_inv]; ring

private lemma uvzi_mul_uvz : uvzi * uvz = 1 :=
  (mul_comm uvzi uvz).trans uvz_inv

private lemma eq_of_uvz_mul_eq {a b : L3} (h : uvz * a = uvz * b) : a = b := by
  have h1 := congrArg (uvzi * ·) h
  simpa only [← mul_assoc, uvzi_mul_uvz, one_mul] using h1

private lemma eq_of_uvz_sq_mul_eq {a b : L3} (h : uvz ^ 2 * a = uvz ^ 2 * b) : a = b := by
  apply eq_of_uvz_mul_eq
  apply eq_of_uvz_mul_eq
  simpa only [sq, mul_assoc] using h

private lemma lam_eq_expr :
    lam = (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * (1 + v₀) * (1 + 2 * (1 + zi) * vi) := by
  dsimp [lam, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

private lemma lamX_eq_expr :
    lamX = (1 + u₀) * (2 * (1 + z₀) * ui) * ((1 + v₀) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * ((1 + v₀) * (2 * (1 + zi) * vi)) := by
  dsimp [lamX, derivBlock, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]

private lemma lam_eq : lam = uvzi * lam_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lam_eq_expr]
  exact lam_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma lamX_eq : lamX = uvzi * lamX_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lamX_eq_expr]
  exact lamX_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Du_lam_eq : Du lam = uvzi * DuL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Du (1 + u₀) = u₀ := by rw [map_add, Du_one, Du_u0, zero_add]
  have hf2 : Du (1 + 2 * (1 + z₀) * ui) = -2 * (1 + z₀) * ui := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_z0, Du_ui]
    ring
  have hf3 : Du (1 + v₀) = 0 := by rw [map_add, Du_one, Du_v0, add_zero]
  have hf4 : Du (1 + 2 * (1 + zi) * vi) = 0 := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_zi, Du_vi]
    ring
  rw [Du_mul, Du_mul, Du_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DuL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dv_lam_eq : Dv lam = uvzi * DvL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dv (1 + u₀) = 0 := by rw [map_add, Dv_one, Dv_u0, add_zero]
  have hf2 : Dv (1 + 2 * (1 + z₀) * ui) = 0 := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_z0, Dv_ui]
    ring
  have hf3 : Dv (1 + v₀) = v₀ := by rw [map_add, Dv_one, Dv_v0, zero_add]
  have hf4 : Dv (1 + 2 * (1 + zi) * vi) = -2 * (1 + zi) * vi := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_zi, Dv_vi]
    ring
  rw [Dv_mul, Dv_mul, Dv_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DvL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dz_lam_eq : Dz lam = uvzi * DzL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dz (1 + u₀) = 0 := by rw [map_add, Dz_one, Dz_u0, add_zero]
  have hf2 : Dz (1 + 2 * (1 + z₀) * ui) = 2 * z₀ * ui := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_z0, Dz_ui]
    ring
  have hf3 : Dz (1 + v₀) = 0 := by rw [map_add, Dz_one, Dz_v0, add_zero]
  have hf4 : Dz (1 + 2 * (1 + zi) * vi) = -2 * zi * vi := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_zi, Dz_vi]
    ring
  rw [Dz_mul, Dz_mul, Dz_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DzL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private noncomputable def Ucert : L3 := uvzi * U_p u₀ v₀ z₀
private noncomputable def Vcert : L3 := uvzi * V_p u₀ v₀ z₀
private noncomputable def Zcert : L3 := uvzi * Z_p u₀ v₀ z₀
private noncomputable def Rcert : L3 := uvzi * R_p u₀ v₀ z₀

private lemma Du_uvzi : Du uvzi = -uvzi := by
  dsimp [uvzi]; rw [Du_mul, Du_mul, Du_ui, Du_vi, Du_zi]; ring

private lemma Dv_uvzi : Dv uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dv_mul, Dv_mul, Dv_ui, Dv_vi, Dv_zi]; ring

private lemma Dz_uvzi : Dz uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dz_mul, Dz_mul, Dz_ui, Dz_vi, Dz_zi]; ring

private lemma Du_U_num : Du (U_p u₀ v₀ z₀) = DuU_p u₀ v₀ z₀ := by
  dsimp [U_p, DuU_p]
  simp only [map_add, map_neg, Du_mul, D_sq Du Du_mul, Du_u0, Du_v0, Du_z0,
    D_ofNat_zero _ Du_one]
  ring

private lemma Dv_V_num : Dv (V_p u₀ v₀ z₀) = DvV_p u₀ v₀ z₀ := by
  dsimp [V_p, DvV_p]
  simp only [map_add, map_sub, map_neg, Dv_mul, D_sq Dv Dv_mul, Dv_u0, Dv_v0, Dv_z0,
    D_ofNat_zero _ Dv_one]
  ring

private lemma Dz_Z_num : Dz (Z_p u₀ v₀ z₀) = DzZ_p u₀ v₀ z₀ := by
  dsimp [Z_p, DzZ_p]
  simp only [map_sub, map_neg, Dz_mul, D_sq Dz Dz_mul, Dz_u0, Dz_v0, Dz_z0,
    D_ofNat_zero _ Dz_one]
  ring

private lemma eq1_cert : (14 : L3) - Du Ucert - Dv Vcert - Dz Zcert = Rcert := by
  have hU : Du Ucert = uvzi * (Du (U_p u₀ v₀ z₀) - U_p u₀ v₀ z₀) := by
    dsimp [Ucert]; rw [Du_mul, Du_uvzi]; ring
  have hV : Dv Vcert = uvzi * (Dv (V_p u₀ v₀ z₀) - V_p u₀ v₀ z₀) := by
    dsimp [Vcert]; rw [Dv_mul, Dv_uvzi]; ring
  have hZ : Dz Zcert = uvzi * (Dz (Z_p u₀ v₀ z₀) - Z_p u₀ v₀ z₀) := by
    dsimp [Zcert]; rw [Dz_mul, Dz_uvzi]; ring
  rw [hU, hV, hZ, Du_U_num, Dv_V_num, Dz_Z_num]
  dsimp [Rcert]
  apply eq_of_uvz_mul_eq
  calc
    uvz * (14 - uvzi * (DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - uvzi * (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
        uvzi * (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀))
      = (uvz * uvzi) * (-(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀)) + 14 * uvz := by ring
    _ = -(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀) + 14 * uvz := by rw [uvz_inv, one_mul]
    _ = R_p u₀ v₀ z₀ := poly_eq1 u₀ v₀ z₀
    _ = (uvz * uvzi) * R_p u₀ v₀ z₀ := by rw [uvz_inv, one_mul]
    _ = uvz * (uvzi * R_p u₀ v₀ z₀) := by ring

private lemma eq2_cert :
    (40 - Rcert) * lam + Rcert - 10 * lamX = Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam := by
  rw [Du_lam_eq, Dv_lam_eq, Dz_lam_eq, lam_eq, lamX_eq]
  dsimp [Ucert, Vcert, Zcert, Rcert]
  apply eq_of_uvz_sq_mul_eq
  calc
    uvz ^ 2 * ((40 - uvzi * R_p u₀ v₀ z₀) * (uvzi * lam_p u₀ v₀ z₀) + uvzi * R_p u₀ v₀ z₀ -
        10 * (uvzi * lamX_p u₀ v₀ z₀))
      = 40 * uvz * (uvz * uvzi) * lam_p u₀ v₀ z₀ - (uvz * uvzi) ^ 2 * R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ +
        uvz * (uvz * uvzi) * R_p u₀ v₀ z₀ - 10 * uvz * (uvz * uvzi) * lamX_p u₀ v₀ z₀ := by ring
    _ = 40 * uvz * lam_p u₀ v₀ z₀ - R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ + uvz * R_p u₀ v₀ z₀ -
        10 * uvz * lamX_p u₀ v₀ z₀ := by rw [uvz_inv]; ring
    _ = U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀ := poly_eq2 u₀ v₀ z₀
    _ = (uvz * uvzi) ^ 2 * (U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀) := by rw [uvz_inv]; ring
    _ = uvz ^ 2 * (uvzi * U_p u₀ v₀ z₀ * (uvzi * DuL_p u₀ v₀ z₀) +
        uvzi * V_p u₀ v₀ z₀ * (uvzi * DvL_p u₀ v₀ z₀) +
        uvzi * Z_p u₀ v₀ z₀ * (uvzi * DzL_p u₀ v₀ z₀)) := by ring

private noncomputable def H1_summand (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * Xterm n i j

private noncomputable def F_tel : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℤ) * period (Rcert * lam ^ n)

private lemma H1_summand_eq_tel (n : ℕ) : H1_summand n = F_tel (n + 1) - F_tel n := by
  cases n with
  | zero =>
    have h0 : H1_summand 0 = 14 := by simp [H1_summand, Xterm]
    have hpR : period Rcert = 14 := by
      rw [← eq1_cert, map_sub, map_sub, map_sub, period_Du, period_Dv, period_Dz]
      simp only [sub_zero]
      exact period_intCast 14
    simp [h0, F_tel, hpR]
  | succ m =>
    have hs : H1_summand (m + 1) =
        (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) -
        10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) := by
      rw [period_lam_pow (m + 1), period_lamX_lam_pow m]
      dsimp only [H1_summand]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    have htel : F_tel (m + 2) - F_tel (m + 1) =
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) := by
      dsimp only [F_tel]
      have hl : period (((m + 2 : ℕ) : L3) * Rcert * lam ^ (m + 1)) =
          ((m + 2 : ℕ) : ℤ) * period (Rcert * lam ^ (m + 1)) := by
        rw [mul_assoc, period_nat_mul]
      have hr : period (((m + 1 : ℕ) : L3) * Rcert * lam ^ m) =
          ((m + 1 : ℕ) : ℤ) * period (Rcert * lam ^ m) := by
        rw [mul_assoc, period_nat_mul]
      rw [← hl, ← hr, ← map_sub]
      congr 1
      rw [show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
      ring
    have hdiff :
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) -
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) = 0 := by
      rw [← map_sub]
      have hpoly :
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
          (((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) =
          Du (Ucert * lam ^ (m + 1)) + Dv (Vcert * lam ^ (m + 1)) + Dz (Zcert * lam ^ (m + 1)) := by
        rw [D_mul_pow_succ Du Du_mul Ucert lam m, D_mul_pow_succ Dv Dv_mul Vcert lam m,
          D_mul_pow_succ Dz Dz_mul Zcert lam m]
        have h1' : Du Ucert + Dv Vcert + Dz Zcert = 14 - Rcert := by
          have := eq1_cert
          grind
        have h2' := eq2_cert
        have hm2 : ((m + 2 : ℕ) : L3) = ((m + 1 : ℕ) : L3) + 1 := by push_cast; ring
        rw [hm2]
        calc
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
              ((((m + 1 : ℕ) : L3) + 1) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m)
            = ((14 - Rcert) * lam + ((m + 1 : ℕ) : L3) * ((40 - Rcert) * lam + Rcert - 10 * lamX)) * lam ^ m := by ring
          _ = ((Du Ucert + Dv Vcert + Dz Zcert) * lam +
                ((m + 1 : ℕ) : L3) * (Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam)) * lam ^ m := by
              rw [h1', h2']
          _ = (Du Ucert * lam + ((m + 1 : ℕ) : L3) * Ucert * Du lam) * lam ^ m +
              (Dv Vcert * lam + ((m + 1 : ℕ) : L3) * Vcert * Dv lam) * lam ^ m +
              (Dz Zcert * lam + ((m + 1 : ℕ) : L3) * Zcert * Dz lam) * lam ^ m := by ring
      rw [hpoly, map_add, map_add, period_Du, period_Dv, period_Dz]
      ring
    have hlhs : H1_summand (m + 1) =
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) := by
      rw [hs]
      have h40 : ((40 * ((m + 1 : ℕ) : ℤ) + 14 : ℤ) : L3) = 40 * ((m + 1 : ℕ) : L3) + 14 := by
        push_cast; rfl
      have h10 : ((10 * ((m + 1 : ℕ) : ℤ) : ℤ) : L3) = 10 * ((m + 1 : ℕ) : L3) := by
        push_cast; rfl
      have ha : (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) =
          period ((40 * ((m + 1 : ℕ) : L3) + 14) * lam * lam ^ m) := by
        rw [← period_z_mul (40 * ((m + 1 : ℕ) : ℤ) + 14), h40,
          show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
        exact congrArg period (by ring)
      have hb : 10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) =
          period (10 * ((m + 1 : ℕ) : L3) * lamX * lam ^ m) := by
        rw [← mul_assoc, ← period_z_mul (10 * ((m + 1 : ℕ) : ℤ)), h10]
        exact congrArg period (by ring)
      rw [ha, hb, ← map_sub]
      exact congrArg period (by ring)
    rw [hlhs, htel]
    linarith [hdiff]

end

private lemma div_sum (N : ℕ) (hN : 0 < N) :
    (N : ℤ) ∣ ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ) := by
  have hsum : ∑ n ∈ Finset.range N, H1_summand n = F_tel N := by
    simp_rw [H1_summand_eq_tel]
    rw [Finset.sum_range_sub F_tel N, F_tel]
    ring
  have hgoal : (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) =
      ∑ n ∈ Finset.range N, H1_summand n := rfl
  rw [hgoal, hsum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ⟨period (Rcert * lam ^ k), rfl⟩

end ThmR

section Sec7
open Finset
open scoped BigOperators

-- Bridge from integer divisibility (Theorem R) to mod-p relation on Xpoly and Y(2)
private lemma thmR_mod_p_bridge {p : ℕ} [Fact p.Prime]
    (hdiv : (p : ℤ) ∣ ∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) :
    40 * ((∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n : ℤ) : ZMod p) +
      14 * (Xpoly p).eval 2 - 20 * (Polynomial.derivative (Xpoly p)).eval 2 = 0 := by
  have hzero : ((∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  have hXeval : (Xpoly p).eval 2 =
      ∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ZMod p) := by
    dsimp only [Xpoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    push_cast; ring
  have h2dX : 2 * (Polynomial.derivative (Xpoly p)).eval 2 =
      ∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((i : ZMod p) + j) *
          ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ZMod p) := by
    dsimp only [Xpoly]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hpow2 : ∀ k : ℕ, (2 : ZMod p) * ((k : ZMod p) * (2 : ZMod p) ^ (k - 1)) = (k : ZMod p) * (2 : ZMod p) ^ k := by
      intro k
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ']; ring
    have hk := hpow2 (i + j)
    push_cast at hk ⊢
    linear_combination ((n.choose i : ZMod p) ^ 2 * (n.choose j : ZMod p) ^ 2 * ((i + j).choose i : ZMod p)) * hk
  have hY : ((∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n : ℤ) : ZMod p) =
      ∑ n ∈ range p, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (n : ZMod p) *
          ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ZMod p) := by
    simp only [OMA.S_mo_491655.a, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [← hzero, hY, hXeval, show (20 : ZMod p) * (Polynomial.derivative (Xpoly p)).eval 2 =
      10 * (2 * (Polynomial.derivative (Xpoly p)).eval 2) by ring, h2dX]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

-- Section 7b: Indicial equation contradiction at t = 2
private lemma deriv_L_pow_mul {p : ℕ} (L H : Polynomial (ZMod p)) (hL : Polynomial.derivative L = 1) (r : ℕ) :
    L * Polynomial.derivative (L ^ r * H) = L ^ r * ((r : Polynomial (ZMod p)) * H + L * Polynomial.derivative H) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, hL, mul_one,
      Polynomial.C_eq_natCast, pow_succ' L r]
    push_cast; ring

private lemma Y_ne_zero_of_X_eq_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (P : Polynomial (ZMod p))
    (hP_ne : P ≠ 0)
    (hP_deg : P.natDegree ≤ p - 1)
    (hP_dvd : Polynomial.X ^ (p / 2) ∣ P)
    (hODE : A3_poly p * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P)) +
            A2_poly p * Polynomial.derivative (Polynomial.derivative P) +
            A1_poly p * Polynomial.derivative P +
            A0_poly p * P = 0)
    (hX0 : P.eval 2 = 0)
    (hdX0 : (Polynomial.derivative P).eval 2 = 0) :
    False := by
  set m := p / 2 with hm_def
  have hm : 2 * m + 1 = p := by
    have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := this; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  set L : Polynomial (ZMod p) := Polynomial.X - Polynomial.C (2 : ZMod p)
  have hL_deriv : Polynomial.derivative L = 1 := by simp [L]
  have hL_eval : L.eval 2 = 0 := by simp [L]
  have hL_ne : L ≠ 0 := Polynomial.X_sub_C_ne_zero 2
  -- Multiplicity k of root 2 in P
  set k := P.rootMultiplicity 2 with hk_def
  have hLk_dvd : L ^ k ∣ P := Polynomial.pow_rootMultiplicity_dvd P 2
  have hLk1_ndvd : ¬ L ^ (k + 1) ∣ P := by
    intro hdvd
    have hle := (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd
    omega
  obtain ⟨Q, hPQ⟩ := hLk_dvd
  have hQ_eval_ne : Q.eval 2 ≠ 0 := by
    intro hQ0
    have hLQ : L ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ0
    obtain ⟨Q1, rfl⟩ := hLQ
    apply hLk1_ndvd
    refine ⟨Q1, ?_⟩
    rw [hPQ, pow_succ]; ring
  -- Show 2 ≤ k
  have hk_ge2 : 2 ≤ k := by
    have hL_dvd : L ∣ P := Polynomial.dvd_iff_isRoot.mpr hX0
    obtain ⟨P1, hP1⟩ := hL_dvd
    have hd1 : Polynomial.derivative P = P1 + L * Polynomial.derivative P1 := by
      rw [hP1, Polynomial.derivative_mul, hL_deriv, one_mul]
    have hP1_0 : P1.eval 2 = 0 := by
      have h := congrArg (Polynomial.eval (2 : ZMod p)) hd1
      simp only [hdX0, Polynomial.eval_add, Polynomial.eval_mul, hL_eval, zero_mul, add_zero] at h
      exact h.symm
    have hL_dvd1 : L ∣ P1 := Polynomial.dvd_iff_isRoot.mpr hP1_0
    obtain ⟨P2, rfl⟩ := hL_dvd1
    have hL2 : L ^ 2 ∣ P := ⟨P2, by rw [hP1]; ring⟩
    exact (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hL2
  -- Show k ≤ m using X^m ∣ P and IsCoprime L X
  have hk_le_m : k ≤ m := by
    obtain ⟨R, hPR⟩ := hP_dvd
    have hR_ne : R ≠ 0 := by intro h0; subst h0; simp at hPR; exact hP_ne hPR
    have hR_deg : R.natDegree ≤ m := by
      have hdeg := Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hR_ne
      rw [← hPR, Polynomial.natDegree_X_pow] at hdeg
      omega
    have hcop_LX : IsCoprime L Polynomial.X := by
      refine ⟨Polynomial.C (-(2 : ZMod p)⁻¹), Polynomial.C ((2 : ZMod p)⁻¹), ?_⟩
      dsimp only [L]
      have h1 : Polynomial.C (-(2 : ZMod p)⁻¹) * (Polynomial.X - Polynomial.C 2) +
          Polynomial.C ((2 : ZMod p)⁻¹) * Polynomial.X =
          Polynomial.C ((2 : ZMod p)⁻¹ * 2) := by
        simp only [map_neg, map_mul]; ring
      rw [h1, inv_mul_cancel₀ h2ne, map_one]
    have hcop_pow : IsCoprime (L ^ k) (Polynomial.X ^ m) := (hcop_LX.pow_left).pow_right
    have hLk_dvd_R : L ^ k ∣ R := by
      apply hcop_pow.dvd_of_dvd_mul_left
      rw [← hPR]
      exact ⟨Q, hPQ⟩
    have hLk_deg : (L ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow, show L.natDegree = 1 from Polynomial.natDegree_X_sub_C 2, mul_one]
    have hle := Polynomial.natDegree_le_of_dvd hLk_dvd_R hR_ne
    omega
  -- Write k = r + 2 and factor L^r out of L3[P] = 0!
  obtain ⟨r, hr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hP_form : P = L ^ (r + 2) * Q := by rw [← hr]; exact hPQ
  have hdP1 : Polynomial.derivative P =
      L ^ (r + 1) * (((r + 2 : ℕ) : Polynomial (ZMod p)) * Q + L * Polynomial.derivative Q) := by
    rw [hP_form, Polynomial.derivative_mul, Polynomial.derivative_pow, hL_deriv, mul_one,
      Polynomial.C_eq_natCast, show r + 2 - 1 = r + 1 by omega,
      show L ^ (r + 2) = L ^ (r + 1) * L by rw [pow_succ]]
    ring
  let H : Polynomial (ZMod p) :=
    ((r + 2 : ℕ) : Polynomial (ZMod p)) * ((r + 1 : ℕ) : Polynomial (ZMod p)) * Q +
    2 * ((r + 2 : ℕ) : Polynomial (ZMod p)) * L * Polynomial.derivative Q +
    L ^ 2 * Polynomial.derivative (Polynomial.derivative Q)
  have hdP2 : Polynomial.derivative (Polynomial.derivative P) = L ^ r * H := by
    rw [hdP1, Polynomial.derivative_mul, Polynomial.derivative_pow, hL_deriv, mul_one,
      Polynomial.C_eq_natCast, Nat.add_sub_cancel,
      map_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, hL_deriv, one_mul,
      show L ^ (r + 1) = L ^ r * L by rw [pow_succ]]
    dsimp only [H]; push_cast; ring
  let B3 : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 * (3 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X - 4)
  have hA3_fac : A3_poly p = B3 * L := by
    dsimp only [A3_poly, B3, L]
    rw [show Polynomial.C (2 : ZMod p) = 2 by exact map_ofNat Polynomial.C 2]
    ring
  have hL_dP3 : L * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P)) =
      L ^ r * ((r : Polynomial (ZMod p)) * H + L * Polynomial.derivative H) := by
    rw [hdP2]
    exact deriv_L_pow_mul L H hL_deriv r
  -- Factor L^r out of hODE!
  have hfac_zero : L ^ r * (B3 * ((r : Polynomial (ZMod p)) * H + L * Polynomial.derivative H) +
      A2_poly p * H +
      A1_poly p * L * (((r + 2 : ℕ) : Polynomial (ZMod p)) * Q + L * Polynomial.derivative Q) +
      A0_poly p * L ^ 2 * Q) = 0 := by
    have hrewrite :
        A3_poly p * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P)) +
        A2_poly p * Polynomial.derivative (Polynomial.derivative P) +
        A1_poly p * Polynomial.derivative P +
        A0_poly p * P =
        L ^ r * (B3 * ((r : Polynomial (ZMod p)) * H + L * Polynomial.derivative H) +
          A2_poly p * H +
          A1_poly p * L * (((r + 2 : ℕ) : Polynomial (ZMod p)) * Q + L * Polynomial.derivative Q) +
          A0_poly p * L ^ 2 * Q) := by
      rw [hA3_fac, mul_assoc B3 L, hL_dP3, hdP2, hdP1, hP_form,
        show L ^ (r + 1) = L ^ r * L by rw [pow_succ],
        show L ^ (r + 2) = L ^ r * L ^ 2 by rw [pow_add]]
      ring
    rw [← hrewrite, hODE]
  have hbr_zero : B3 * ((r : Polynomial (ZMod p)) * H + L * Polynomial.derivative H) +
      A2_poly p * H +
      A1_poly p * L * (((r + 2 : ℕ) : Polynomial (ZMod p)) * Q + L * Polynomial.derivative Q) +
      A0_poly p * L ^ 2 * Q = 0 :=
    (mul_eq_zero.mp hfac_zero).resolve_left (pow_ne_zero r hL_ne)
  -- Evaluate at t = 2!
  have hev := congrArg (Polynomial.eval (2 : ZMod p)) hbr_zero
  have hB3_2 : B3.eval 2 = 40 := by
    dsimp only [B3]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  have hA2_2 : (A2_poly p).eval 2 = 60 := by
    dsimp only [A2_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  have hH_2 : H.eval 2 = ((r + 2 : ℕ) : ZMod p) * ((r + 1 : ℕ) : ZMod p) * Q.eval 2 := by
    dsimp only [H]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast,
      Polynomial.eval_ofNat, hL_eval, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast,
    Polynomial.eval_zero, hL_eval, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    hB3_2, hA2_2, hH_2] at hev
  -- hev is: 40 * r * ((r+2)*(r+1)*Q(2)) + 60 * ((r+2)*(r+1)*Q(2)) = 0
  -- i.e. 20 * (2r + 3) * (r + 2) * (r + 1) * Q(2) = 0!
  have hprod0 : (20 : ZMod p) * ((2 * r + 3 : ℕ) : ZMod p) * ((r + 2 : ℕ) : ZMod p) *
      ((r + 1 : ℕ) : ZMod p) * Q.eval 2 = 0 := by
    push_cast at hev ⊢
    linear_combination hev
  have h20_ne : (20 : ZMod p) ≠ 0 := by
    rw [show (20 : ZMod p) = 2 ^ 2 * 5 by ring]
    exact mul_ne_zero (pow_ne_zero 2 h2ne) h5ne
  have h2r3_ne : ((2 * r + 3 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hr2_ne : ((r + 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hr1_ne : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hne : (20 : ZMod p) * ((2 * r + 3 : ℕ) : ZMod p) * ((r + 2 : ℕ) : ZMod p) *
      ((r + 1 : ℕ) : ZMod p) * Q.eval 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h20_ne h2r3_ne) hr2_ne) hr1_ne) hQ_eval_ne
  exact hne hprod0

end Sec7

theorem OMA.solution : OMA.R_mo_491655_R1_H1_R1.H1 := by
  intro p hp h20
  have : Fact p.Prime := ⟨hp⟩
  have hp11 : 11 ≤ p := inert_ge_11 h20
  have hp3 : 3 ≤ p := by omega
  have hp7 : 7 ≤ p := by omega
  -- Step A: (Xpoly p).eval 2 = 0 in ZMod p
  have hX2_eq_ct : (Xpoly p).eval 2 = ctL (ctL ((DP (2 : ZMod p)) ^ (p / 2))) := by
    have hparam := param_sum_eq_ct_DP_pow (p := p) (R := ZMod p) hp3 (2 : ZMod p)
    rw [← hparam]
    dsimp only [Xpoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hS_D_cast : (S_D_sum p : ZMod p) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (eval2 x y (DP (2 : ZMod p))) ^ (p / 2) := by
    dsimp only [S_D_sum]
    push_cast
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    rw [chi_cast_eq_pow hp3, eval2_DP_two x y (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1]
    rfl
  have hX2_eq_SD : (Xpoly p).eval 2 = (S_D_sum p : ZMod p) - 7 := by
    have hct := ct_DP_two_add_seven_eq_S_D (p := p) hp11
    rw [← hS_D_cast] at hct
    rw [hX2_eq_ct]
    linear_combination hct
  have hGsum_eq : (Gpoly p).eval (-(4 : ZMod p)⁻¹) =
      ∑ j ∈ Finset.range (p / 2 / 2 + 1),
        (((p / 2).choose j ^ 2 * (p / 2).choose (2 * j) : ℕ) : ZMod p) *
          (-(4 : ZMod p)⁻¹) ^ j := by
    dsimp only [Gpoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hX2_zero : (Xpoly p).eval 2 = 0 := by
    rw [hX2_eq_SD, S_D_mod_p_eq_Gsum hp11, ← hGsum_eq, Gpoly_eval_neg_inv_four_eq_zero h20, mul_zero]
  constructor
  · -- Part 1: (p : ℤ) ∣ ∑ n ∈ range p, OMA.S_mo_491655.a n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Xpoly_eval_two]
    exact hX2_zero
  · -- Part 2: ¬ (p : ℤ) ∣ ∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n
    intro hdvdY
    have hY0 : ((∑ n ∈ Finset.range p, (n : ℤ) * OMA.S_mo_491655.a n : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvdY
    have hR := thmR_mod_p_bridge (p := p) (ThmR.div_sum p hp.pos)
    rw [hY0, hX2_zero, mul_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] at hR
    have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
    have h5ne : (5 : ZMod p) ≠ 0 := by
      rw [ne_eq, show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    have h20ne : (20 : ZMod p) ≠ 0 := by
      rw [show (20 : ZMod p) = 2 ^ 2 * 5 by ring]
      exact mul_ne_zero (pow_ne_zero 2 h2ne) h5ne
    have hdX0 : (Polynomial.derivative (Xpoly p)).eval 2 = 0 :=
      (mul_eq_zero.mp hR).resolve_left h20ne
    have hODE : A3_poly p * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (Xpoly p))) +
        A2_poly p * Polynomial.derivative (Polynomial.derivative (Xpoly p)) +
        A1_poly p * Polynomial.derivative (Xpoly p) +
        A0_poly p * Xpoly p = 0 := by
      have h := L3_ct_DP_pow_eq_zero (p := p) hp11
      dsimp only at h
      rwa [← Xpoly_eq_ct_DP_pow hp3] at h
    exact Y_ne_zero_of_X_eq_zero hp11 (Xpoly p) (Xpoly_ne_zero hp7)
      (Xpoly_natDegree_le (by omega)) (X_pow_m_dvd_Xpoly hp7) hODE hX2_zero hdX0
