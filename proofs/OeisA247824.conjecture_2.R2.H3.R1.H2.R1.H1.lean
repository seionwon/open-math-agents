import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
Step `OeisA247824.conjecture_2.R2.H3.R1.H2.R1.H1`: backward rank traps for slopes
`k = 19` and `k = 20` of `OeisA247824.conjecture_2`.

Credit: `@seionwon` (step stub and reduction), `@dreadloop` (R2.H3.R1.H2.R1 split),
`@Wrosoly` (backward rank-trap architecture), `@tharunekam` (prime-count certificates),
`@tushargupta-hy` (segmented sieve, bitmask Mobius decomposition, `WordMid`, `Mid64`,
upstream PR #188865), `@VestigeClub` (endpoint reduction for the counterexample found by
Khai-Hoan Nguyen-Dang).

Proof overview (three certified phases, 352 steps for `k = 19`, 387 steps for `k = 20`,
both well within the 850-step budget):
1. Analytic Chebyshev upper bound (`L = 2520, Q = 13`, `psi(N) <= 1.0555*N + 40*(log(N+1))^2`,
   Abel summation on `[60000, x]`, rational Pade log bound): 140 certified steps drive
   `b` from `1748116320731` down to `83435458` (`k = 19`) and `221004768` (`k = 20`).
2. Batched decoupled-`(D = 100, y = 1145)` LMO + exact odd-indexed `P2` upper bound
   (`pi(x) <= pi(1145) + Phi(x, 1146) - 1 - P2(x, 1145)` unconditionally) using 64-bit
   SWAR popcount (`Swar64.swar64` / `Swar64.rank2`): 57 steps for `k = 19`, 81 steps for
   `k = 20`, plus both exact fixed-point anchors `590240554` (`pi = 30841468`) and
   `1501934087` (`pi = 74817962`).
3. Local segmented sieve above each exact anchor (`38` blocks of `S = 262144` odd numbers
   with `K = 24730` for `k = 19`, `40` blocks with `K = 39030` for `k = 20`): 155 and 166
   steps reach the exact targets `30841468` and `74817962`.
-/

namespace Phase1Cheb

open Finset Real ArithmeticFunction Chebyshev

-- Exact integer Chebyshev identity for L = 2520, Q = 13
def coeffs : List (ℕ × ℤ) :=
  [(1, 13), (2, -13), (3, -13), (5, -13), (6, 13), (7, -13), (10, 13), (12, -13),
   (14, 2), (15, 11), (18, -13), (20, -2), (21, 2), (28, 11), (30, -24), (36, 26),
   (40, -11), (42, -4), (45, -11), (60, 15), (63, -2), (70, -2), (72, -13), (84, -5),
   (90, 26), (105, -13), (120, 7), (126, -7), (140, 7), (168, -4), (180, -26), (210, 15),
   (252, -10), (280, -7), (315, 11), (360, 4), (420, -1), (504, 18), (630, -2), (840, -1),
   (1260, -22), (2520, -15)]

def Sval (k : ℕ) : ℤ := (coeffs.map (fun e => e.2 * ((k / e.1 : ℕ) : ℤ))).sum

private theorem coeffs_dvd : coeffs.all (fun e => decide (0 < e.1 ∧ e.1 ∣ 2520)) = true := by
  decide +kernel

private theorem coeffs_bal : (coeffs.map (fun e => e.2 * ((2520 / e.1 : ℕ) : ℤ))).sum = 0 := by
  decide +kernel

private theorem coeffs_abs_sum : (coeffs.map (fun e => |e.2|)).sum = 454 := by
  decide +kernel

private theorem Sval_period (k : ℕ) : Sval (k + 2520) = Sval k := by
  have hd : ∀ e ∈ coeffs, 0 < e.1 ∧ e.1 ∣ 2520 := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp coeffs_dvd e he)
  have hmap : coeffs.map (fun e => e.2 * (((k + 2520) / e.1 : ℕ) : ℤ)) =
      (coeffs.map (fun e => e.2 * ((k / e.1 : ℕ) : ℤ))).zipWith (· + ·)
      (coeffs.map (fun e => e.2 * ((2520 / e.1 : ℕ) : ℤ))) := by
    have haux : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, 0 < e.1 ∧ e.1 ∣ 2520) →
        L.map (fun e => e.2 * (((k + 2520) / e.1 : ℕ) : ℤ)) =
        (L.map (fun e => e.2 * ((k / e.1 : ℕ) : ℤ))).zipWith (· + ·)
        (L.map (fun e => e.2 * ((2520 / e.1 : ℕ) : ℤ))) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons e t ih =>
        obtain ⟨hpos, hdvd⟩ := hL e (by simp)
        simp only [List.map_cons, List.zipWith_cons_cons]
        congr 1
        · rw [Nat.add_div_of_dvd_left hdvd]; push_cast; ring
        · exact ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
    exact haux coeffs hd
  have hsum : ∀ (a b : List ℤ), a.length = b.length → (a.zipWith (· + ·) b).sum = a.sum + b.sum := by
    intro a
    induction a with
    | nil => intro b hb; cases b <;> simp at hb ⊢
    | cons x xs ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons] at hb ⊢
        rw [ih ys (by omega)]; ring
  unfold Sval
  rw [hmap, hsum _ _ (by simp), coeffs_bal, add_zero]

private theorem Sval_mod (k : ℕ) : Sval k = Sval (k % 2520) := by
  have h : ∀ q r, Sval (r + 2520 * q) = Sval r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, Sval_period, ih]
  conv_lhs => rw [← Nat.mod_add_div k 2520]
  exact h (k / 2520) (k % 2520)

private theorem Sval_check :
    (List.range 2520).all (fun k =>
      decide (0 ≤ Sval k) &&
      (if 1 ≤ k ∧ k < 96 then decide (13 ≤ Sval k) else true) &&
      (if 96 ≤ k ∧ k < 162 then decide (6 ≤ Sval k) else true)) = true := by
  decide +kernel

theorem Sval_lower (k : ℕ) :
    (if 1 ≤ k then (13 : ℤ) else 0) - (if 96 ≤ k then 7 else 0) - (if 162 ≤ k then 6 else 0) ≤ Sval k := by
  have h0 : 0 ≤ Sval k := by
    rw [Sval_mod]
    have hm : k % 2520 ∈ List.range 2520 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hc := List.all_eq_true.mp Sval_check (k % 2520) hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  by_cases h1 : k = 0
  · subst h1; simp [h0]
  · by_cases h96 : k < 96
    · have hm : k ∈ List.range 2520 := List.mem_range.mpr (by omega)
      have hc := List.all_eq_true.mp Sval_check k hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h13 : 13 ≤ Sval k := by
        have := hc.1.2; simp [show 1 ≤ k ∧ k < 96 by omega] at this; exact this
      simp [show 1 ≤ k by omega, show ¬ 96 ≤ k by omega, show ¬ 162 ≤ k by omega, h13]
    · by_cases h162 : k < 162
      · have hm : k ∈ List.range 2520 := List.mem_range.mpr (by omega)
        have hc := List.all_eq_true.mp Sval_check k hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have h6 : 6 ≤ Sval k := by
          have := hc.2; simp [show 96 ≤ k ∧ k < 162 by omega] at this; exact this
        simp [show 1 ≤ k by omega, show 96 ≤ k by omega, show ¬ 162 ≤ k by omega]; omega
      · simp [show 1 ≤ k by omega, show 96 ≤ k by omega, show 162 ≤ k by omega]; omega

noncomputable def Tnat (N : ℕ) : ℝ := ∑ m ∈ Icc 1 N, Real.log m

theorem Tnat_eq_sum_vonMangoldt (N : ℕ) :
    Tnat N = ∑ n ∈ Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) := by
  unfold Tnat
  have h1 : ∀ m ∈ Icc 1 N, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := fun m _ =>
    (ArithmeticFunction.vonMangoldt_sum).symm
  rw [sum_congr rfl h1]
  have h2 : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ d ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), Λ d := by
    rw [sum_sigma', sum_sigma']
    apply sum_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors, mem_filter] at hp ⊢
      obtain ⟨⟨h1, h2⟩, hd, _⟩ := hp
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, ⟨h1, h2⟩, hd⟩
    · intro a _ b _ h; cases a; cases b; simp at h; simp [h]
    · intro p hp
      simp only [mem_sigma, mem_Icc, mem_filter] at hp
      refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨hp.2.1, hp.2.2, by omega⟩
    · intro _ _; rfl
  rw [h2]
  apply sum_congr rfl
  intro d hd
  simp only [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    have hbij : ((Icc 1 N).filter (fun m => d ∣ m)).card = (Icc 1 (N / d)).card := by
      apply card_bij (fun m _ => m / d)
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        obtain ⟨⟨h1, h2⟩, hdvd⟩ := hm
        have hle := Nat.le_of_dvd (by omega) hdvd
        exact ⟨Nat.div_pos hle hdpos, Nat.div_le_div_right h2⟩
      · intro a ha b hb h
        simp only [mem_filter] at ha hb
        have := congrArg (d * ·) h
        rwa [Nat.mul_div_cancel' ha.2, Nat.mul_div_cancel' hb.2] at this
      · intro q hq
        simp only [mem_Icc] at hq
        refine ⟨d * q, ?_, Nat.mul_div_cancel_left q hdpos⟩
        simp only [mem_filter, mem_Icc]
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d q⟩
        exact (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le N d)
    rw [hbij, Nat.card_Icc]; simp only [Nat.add_sub_cancel]
  exact_mod_cast hcard

theorem cheb_identity (N : ℕ) :
    (13 : ℝ) * ψ N - 7 * ψ (N / 96 : ℕ) - 6 * ψ (N / 162 : ℕ) ≤
      (coeffs.map (fun e => (e.2 : ℝ) * Tnat (N / e.1))).sum := by
  have hT : ∀ e ∈ coeffs,
      Tnat (N / e.1) = ∑ n ∈ Icc 1 N, Λ n * (((N / n) / e.1 : ℕ) : ℝ) := by
    intro e _
    rw [Tnat_eq_sum_vonMangoldt]
    have hsub : Icc 1 (N / e.1) ⊆ Icc 1 N := Icc_subset_Icc_right (Nat.div_le_self N e.1)
    rw [sum_subset hsub]
    · apply sum_congr rfl
      intro n _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    · intro n hn hnot
      simp only [mem_Icc] at hn hnot
      have hgt : N / e.1 < n := by omega
      have hdiv : (N / e.1) / n = 0 := Nat.div_eq_of_lt hgt
      rw [hdiv, Nat.cast_zero, mul_zero]
  have hsum_eq : (coeffs.map (fun e => (e.2 : ℝ) * Tnat (N / e.1))).sum =
      ∑ n ∈ Icc 1 N, Λ n * (Sval (N / n) : ℝ) := by
    have haux : ∀ L : List (ℕ × ℤ),
        (L.map (fun e => (e.2 : ℝ) * ∑ n ∈ Icc 1 N, Λ n * (((N / n) / e.1 : ℕ) : ℝ))).sum =
        ∑ n ∈ Icc 1 N, Λ n * ((L.map (fun e => e.2 * (((N / n) / e.1 : ℕ) : ℤ))).sum : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons e t ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          mul_add, sum_add_distrib]
        rw [ih, mul_sum]
        congr 1
        apply sum_congr rfl
        intro n _; ring
    have hmap : coeffs.map (fun e => (e.2 : ℝ) * Tnat (N / e.1)) =
        coeffs.map (fun e => (e.2 : ℝ) * ∑ n ∈ Icc 1 N, Λ n * (((N / n) / e.1 : ℕ) : ℝ)) := by
      apply List.map_congr_left
      intro e he; rw [hT e he]
    rw [hmap, haux coeffs]
    rfl
  rw [hsum_eq]
  have hpsi (M : ℕ) (hM : M ≤ N) :
      ψ (M : ℕ) = ∑ n ∈ Icc 1 N, Λ n * (if n ≤ M then (1 : ℝ) else 0) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rw [show Ioc 0 M = Icc 1 M from rfl]
    have hfilt : (Icc 1 N).filter (fun n => n ≤ M) = Icc 1 M := by
      ext n; simp only [mem_filter, mem_Icc]; omega
    rw [← hfilt, sum_filter]
    apply sum_congr rfl
    intro n _; split_ifs <;> ring
  have hdiv_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : m ≤ N / n ↔ n ≤ N / m := by
    rw [Nat.le_div_iff_mul_le hn, Nat.le_div_iff_mul_le hm, mul_comm]
  rw [hpsi N le_rfl, hpsi (N / 96) (Nat.div_le_self _ _), hpsi (N / 162) (Nat.div_le_self _ _)]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hnN : n ≤ N := (mem_Icc.mp hn).2
  have h1 : 1 ≤ N / n := Nat.div_pos hnN (by omega)
  have h96 : (96 ≤ N / n) ↔ (n ≤ N / 96) := hdiv_iff 96 n (by decide) (by omega)
  have h162 : (162 ≤ N / n) ↔ (n ≤ N / 162) := hdiv_iff 162 n (by decide) (by omega)
  have hS : ((if 1 ≤ N / n then (13 : ℤ) else 0) - (if 96 ≤ N / n then 7 else 0) -
      (if 162 ≤ N / n then 6 else 0) : ℝ) ≤ (Sval (N / n) : ℝ) := by
    exact_mod_cast Sval_lower (N / n)
  have hlhs : (13 : ℝ) * (Λ n * if n ≤ N then 1 else 0) -
      7 * (Λ n * if n ≤ N / 96 then 1 else 0) -
      6 * (Λ n * if n ≤ N / 162 then 1 else 0) =
      Λ n * ((if 1 ≤ N / n then (13 : ℤ) else 0) - (if 96 ≤ N / n then 7 else 0) -
        (if 162 ≤ N / n then 6 else 0) : ℝ) := by
    simp only [hnN, h1, h96, h162, ↓reduceIte]
    split_ifs <;> push_cast <;> ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hS vonMangoldt_nonneg

private theorem log_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable Real.log MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact Real.continuousOn_log.mono (fun t ht => by
    change t ≠ 0; linarith [ht.1])

private theorem log_antideriv (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.log t = (b * Real.log b - b) - (a * Real.log a - a) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => x * Real.log x - x) (Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have h2 := h1.sub (hasDerivAt_id t)
    exact h2.congr_deriv (by dsimp; field_simp [ht0]; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (log_integrable ha hab)

private theorem Tnat_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Tnat n := by
  have hstep : ∀ k : ℕ, 1 ≤ k → ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤ Real.log (k + 1 : ℕ) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
    calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t
        ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log ((k + 1 : ℕ) : ℝ) := by
          apply intervalIntegral.integral_mono_on hle (log_integrable (by linarith) hle) intervalIntegrable_const
          intro t ht
          exact Real.log_le_log (by linarith [ht.1]) ht.2
      _ = Real.log (k + 1 : ℕ) := by simp
  have hind : ∀ m : ℕ, 1 ≤ m → ∫ t in (1 : ℝ)..(m : ℝ), Real.log t ≤ Tnat m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h | h
      · have hm0 : m = 0 := by omega
        subst hm0; simp [Tnat]
      · have hm1 : 1 ≤ m := by omega
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have h2 : (m : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith
        have hsplit : ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t =
            (∫ t in (1 : ℝ)..(m : ℝ), Real.log t) + ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (log_integrable zero_lt_one h1) (log_integrable (by linarith) h2)).symm
        have hTsucc : Tnat (m + 1) = Tnat m + Real.log (m + 1 : ℕ) := by
          unfold Tnat; rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hsplit, hTsucc]
        exact add_le_add (ih hm1) (hstep m hm1)
  have hI := hind n hn
  rw [log_antideriv 1 n zero_lt_one (by exact_mod_cast hn), Real.log_one] at hI
  linarith

private theorem Tnat_upper (n : ℕ) :
    Tnat n ≤ ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - n := by
  have hstep : ∀ k : ℕ, 1 ≤ k → Real.log (k : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
    calc Real.log (k : ℝ) = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log (k : ℝ) := by simp
      _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
          apply intervalIntegral.integral_mono_on hle intervalIntegrable_const (log_integrable (by linarith) hle)
          intro t ht
          exact Real.log_le_log (by linarith) ht.1
  have hind : ∀ m : ℕ, Tnat m ≤ ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t := by
    intro m
    induction m with
    | zero => simp [Tnat]
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by push_cast; linarith
      have hsplit : ∫ t in (1 : ℝ)..((m + 2 : ℕ) : ℝ), Real.log t =
          (∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t) +
          ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.log t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (log_integrable zero_lt_one h1) (log_integrable (by linarith) h2)).symm
      have hTsucc : Tnat (m + 1) = Tnat m + Real.log (m + 1 : ℕ) := by
        unfold Tnat; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hTsucc, hsplit]
      exact add_le_add ih (hstep (m + 1) (by omega))
  have hI := hind n
  rw [log_antideriv 1 (n + 1 : ℕ) zero_lt_one (by exact_mod_cast (show 1 ≤ n + 1 by omega)),
    Real.log_one] at hI
  push_cast at hI ⊢
  linarith

theorem Tnat_bounds {y : ℝ} (hy : 0 ≤ y) :
    y * Real.log y - y - Real.log (y + 1) ≤ Tnat ⌊y⌋₊ ∧
    Tnat ⌊y⌋₊ ≤ y * Real.log y - y + Real.log (y + 1) + 1 := by
  set n := ⌊y⌋₊
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  constructor
  · by_cases hy1 : y < 1
    · have hn0 : n = 0 := Nat.floor_eq_zero.mpr hy1
      rw [hn0, show Tnat 0 = 0 by simp [Tnat]]
      have hlog : y * Real.log y ≤ 0 := by
        rcases eq_or_lt_of_le hy with rfl | hpos
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hy hy1.le)
      have hlp : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
      linarith
    · push Not at hy1
      have hn1 : 1 ≤ n := (Nat.le_floor_iff hy).mpr (by exact_mod_cast hy1)
      have hlo := Tnat_lower n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hdiff : (y * Real.log y - y) - ((n : ℝ) * Real.log n - n) ≤ Real.log y := by
        rw [← log_antideriv n y hn_pos hn_le]
        calc ∫ t in (n : ℝ)..y, Real.log t
            ≤ ∫ _t in (n : ℝ)..y, Real.log y := by
              apply intervalIntegral.integral_mono_on hn_le (log_integrable hn_pos hn_le) intervalIntegrable_const
              intro t ht; exact Real.log_le_log (by linarith [ht.1]) ht.2
          _ = (y - n) * Real.log y := by simp
          _ ≤ 1 * Real.log y := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hy1)
          _ = Real.log y := one_mul _
      have hly : Real.log y ≤ Real.log (y + 1) := Real.log_le_log (by linarith) (by linarith)
      linarith
  · have hhi := Tnat_upper n
    by_cases hy0 : y = 0
    · subst hy0; simp [n, Tnat]
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hg : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n ≤ (y + 1) * Real.log (y + 1) - y := by
        have h1 : ((y + 1) * Real.log (y + 1) - (y + 1)) - (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1)) =
            ∫ t in ((n : ℝ) + 1)..(y + 1), Real.log t :=
          (log_antideriv ((n : ℝ) + 1) (y + 1) (by positivity) (by linarith)).symm
        have h2 : 0 ≤ ∫ t in ((n : ℝ) + 1)..(y + 1), Real.log t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact Real.log_nonneg (by linarith [ht.1])
        linarith
      have hlogdiff : y * Real.log (y + 1) - y * Real.log y ≤ 1 := by
        rw [← mul_sub, ← Real.log_div (by linarith) hypos.ne']
        have hle := Real.log_le_sub_one_of_pos (show 0 < (y + 1) / y by positivity)
        have hmul := mul_le_mul_of_nonneg_left hle hypos.le
        have heq : y * ((y + 1) / y - 1) = 1 := by field_simp; ring
        linarith
      push_cast at hhi
      linarith

theorem log_seven_lt : Real.log 7 < 1.94592 := by
  have h1 : Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) := by
    rw [← Real.log_rpow zero_lt_two, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; norm_num
  have h2 : Real.log (7 / 8) ≤ -0.133525 := by
    have hz := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 5
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hz
    have hupper := (abs_le.mp hz).2
    norm_num [Finset.sum_range_succ] at hupper
    linarith
  linarith [Real.log_two_lt_d9]

theorem coeffs_A_bound :
    (coeffs.map (fun e => -(e.2 : ℝ) * Real.log (e.1 : ℕ) / (e.1 : ℕ))).sum ≤ 13.600 := by
  have hlog_eq : (coeffs.map (fun e => -(e.2 : ℝ) * Real.log (e.1 : ℕ) / (e.1 : ℕ))).sum =
      (1738 / 315 : ℝ) * Real.log 2 + (809 / 210 : ℝ) * Real.log 3 +
      (793 / 504 : ℝ) * Real.log 5 + (557 / 360 : ℝ) * Real.log 7 := by
    simp only [coeffs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_neg, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, Real.log_one]
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h28 : Real.log 28 = 2 * Real.log 2 + Real.log 7 := by rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.log_mul (by norm_num) (by norm_num), h15]; ring
    have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (42 : ℝ) = 2 * 21 by norm_num, Real.log_mul (by norm_num) (by norm_num), h21]; ring
    have h45 : Real.log 45 = 2 * Real.log 3 + Real.log 5 := by rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h60 : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (60 : ℝ) = 2 * 30 by norm_num, Real.log_mul (by norm_num) (by norm_num), h30]; ring
    have h63 : Real.log 63 = 2 * Real.log 3 + Real.log 7 := by rw [show (63 : ℝ) = 3 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have h70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by rw [show (70 : ℝ) = 5 * 14 by norm_num, Real.log_mul (by norm_num) (by norm_num), h14]; ring
    have h72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have h84 : Real.log 84 = 2 * Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (84 : ℝ) = 2 * 42 by norm_num, Real.log_mul (by norm_num) (by norm_num), h42]; ring
    have h90 : Real.log 90 = Real.log 2 + 2 * Real.log 3 + Real.log 5 := by rw [show (90 : ℝ) = 2 * 45 by norm_num, Real.log_mul (by norm_num) (by norm_num), h45]; ring
    have h105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (105 : ℝ) = 5 * 21 by norm_num, Real.log_mul (by norm_num) (by norm_num), h21]; ring
    have h120 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (120 : ℝ) = 2 * 60 by norm_num, Real.log_mul (by norm_num) (by norm_num), h60]; ring
    have h126 : Real.log 126 = Real.log 2 + 2 * Real.log 3 + Real.log 7 := by rw [show (126 : ℝ) = 2 * 63 by norm_num, Real.log_mul (by norm_num) (by norm_num), h63]; ring
    have h140 : Real.log 140 = 2 * Real.log 2 + Real.log 5 + Real.log 7 := by rw [show (140 : ℝ) = 2 * 70 by norm_num, Real.log_mul (by norm_num) (by norm_num), h70]; ring
    have h168 : Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (168 : ℝ) = 2 * 84 by norm_num, Real.log_mul (by norm_num) (by norm_num), h84]; ring
    have h180 : Real.log 180 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by rw [show (180 : ℝ) = 2 * 90 by norm_num, Real.log_mul (by norm_num) (by norm_num), h90]; ring
    have h210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (210 : ℝ) = 2 * 105 by norm_num, Real.log_mul (by norm_num) (by norm_num), h105]; ring
    have h252 : Real.log 252 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by rw [show (252 : ℝ) = 2 * 126 by norm_num, Real.log_mul (by norm_num) (by norm_num), h126]; ring
    have h280 : Real.log 280 = 3 * Real.log 2 + Real.log 5 + Real.log 7 := by rw [show (280 : ℝ) = 2 * 140 by norm_num, Real.log_mul (by norm_num) (by norm_num), h140]; ring
    have h315 : Real.log 315 = 2 * Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (315 : ℝ) = 3 * 105 by norm_num, Real.log_mul (by norm_num) (by norm_num), h105]; ring
    have h360 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by rw [show (360 : ℝ) = 2 * 180 by norm_num, Real.log_mul (by norm_num) (by norm_num), h180]; ring
    have h420 : Real.log 420 = 2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (420 : ℝ) = 2 * 210 by norm_num, Real.log_mul (by norm_num) (by norm_num), h210]; ring
    have h504 : Real.log 504 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by rw [show (504 : ℝ) = 2 * 252 by norm_num, Real.log_mul (by norm_num) (by norm_num), h252]; ring
    have h630 : Real.log 630 = Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (630 : ℝ) = 2 * 315 by norm_num, Real.log_mul (by norm_num) (by norm_num), h315]; ring
    have h840 : Real.log 840 = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (840 : ℝ) = 2 * 420 by norm_num, Real.log_mul (by norm_num) (by norm_num), h420]; ring
    have h1260 : Real.log 1260 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (1260 : ℝ) = 2 * 630 by norm_num, Real.log_mul (by norm_num) (by norm_num), h630]; ring
    have h2520 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (2520 : ℝ) = 2 * 1260 by norm_num, Real.log_mul (by norm_num) (by norm_num), h1260]; ring
    rw [h6, h10, h12, h14, h15, h18, h20, h21, h28, h30, h36, h40, h42, h45, h60, h63, h70, h72,
      h84, h90, h105, h120, h126, h140, h168, h180, h210, h252, h280, h315, h360, h420, h504, h630,
      h840, h1260, h2520]
    ring
  rw [hlog_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9, log_seven_lt]

theorem cheb_step_bound (N : ℕ) (hN : 1 ≤ N) :
    (13 : ℝ) * ψ N - 7 * ψ (N / 96 : ℕ) - 6 * ψ (N / 162 : ℕ) ≤
      13.600 * (N : ℝ) + 454 * (Real.log ((N : ℝ) + 1) + 1) := by
  have h1 := cheb_identity N
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbalR : (coeffs.map (fun e => (e.2 : ℝ) / (e.1 : ℕ))).sum = 0 := by
    have hb : ((coeffs.map (fun e => e.2 * ((2520 / e.1 : ℕ) : ℤ))).sum : ℝ) = 0 := by
      exact_mod_cast coeffs_bal
    have hd : ∀ e ∈ coeffs, 0 < e.1 ∧ e.1 ∣ 2520 := fun e he =>
      of_decide_eq_true (List.all_eq_true.mp coeffs_dvd e he)
    have haux : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, 0 < e.1 ∧ e.1 ∣ 2520) →
        (L.map (fun e => (e.2 : ℝ) / (e.1 : ℕ))).sum * 2520 =
        ((L.map (fun e => e.2 * ((2520 / e.1 : ℕ) : ℤ))).sum : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons e t ih =>
        obtain ⟨hpe, hde⟩ := hL e (by simp)
        simp only [List.map_cons, List.sum_cons, add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))]
        congr 1
        have hmul : (e.1 : ℝ) * ((2520 / e.1 : ℕ) : ℝ) = 2520 := by
          exact_mod_cast Nat.mul_div_cancel' hde
        have hne : (e.1 : ℝ) ≠ 0 := by exact_mod_cast hpe.ne'
        rw [div_mul_eq_mul_div, ← hmul, mul_div_assoc, mul_div_cancel_left₀ _ hne]
    have := haux coeffs hd
    rw [hb] at this
    linarith
  have hterm : ∀ e ∈ coeffs,
      (e.2 : ℝ) * Tnat (N / e.1) ≤
      (e.2 : ℝ) * (((N : ℝ) / (e.1 : ℕ)) * Real.log ((N : ℝ) / (e.1 : ℕ)) - (N : ℝ) / (e.1 : ℕ)) +
      |(e.2 : ℝ)| * (Real.log ((N : ℝ) + 1) + 1) := by
    intro e he
    have hepos : 0 < e.1 := (of_decide_eq_true (List.all_eq_true.mp coeffs_dvd e he)).1
    have he1 : 1 ≤ e.1 := hepos
    have hy : (0 : ℝ) ≤ (N : ℝ) / (e.1 : ℕ) := by positivity
    have hfl : ⌊(N : ℝ) / (e.1 : ℕ)⌋₊ = N / e.1 := Nat.floor_div_eq_div N e.1
    obtain ⟨hlo, hhi⟩ := Tnat_bounds hy
    rw [hfl] at hlo hhi
    have hlog_le : Real.log ((N : ℝ) / (e.1 : ℕ) + 1) ≤ Real.log ((N : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      have : (N : ℝ) / (e.1 : ℕ) ≤ (N : ℝ) := div_le_self (by positivity) (by exact_mod_cast he1)
      linarith
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) + 1 := by
      have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    by_cases hc : (0 : ℝ) ≤ e.2
    · rw [abs_of_nonneg hc]
      have := mul_le_mul_of_nonneg_left hhi hc
      nlinarith
    · push Not at hc
      rw [abs_of_neg hc]
      have := mul_le_mul_of_nonpos_left hlo hc.le
      nlinarith
  have hsum_le : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, (e.2 : ℝ) * Tnat (N / e.1) ≤
      (e.2 : ℝ) * (((N : ℝ) / (e.1 : ℕ)) * Real.log ((N : ℝ) / (e.1 : ℕ)) - (N : ℝ) / (e.1 : ℕ)) +
      |(e.2 : ℝ)| * (Real.log ((N : ℝ) + 1) + 1)) →
      (L.map (fun e => (e.2 : ℝ) * Tnat (N / e.1))).sum ≤
      (L.map (fun e => (e.2 : ℝ) * (((N : ℝ) / (e.1 : ℕ)) * Real.log ((N : ℝ) / (e.1 : ℕ)) - (N : ℝ) / (e.1 : ℕ)))).sum +
      (L.map (fun e => |(e.2 : ℝ)|)).sum * (Real.log ((N : ℝ) + 1) + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons e t ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, add_mul]
      have hhd := hL e (by simp)
      have htl := ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
      linarith
  have hmain : (coeffs.map (fun e => (e.2 : ℝ) * (((N : ℝ) / (e.1 : ℕ)) * Real.log ((N : ℝ) / (e.1 : ℕ)) - (N : ℝ) / (e.1 : ℕ)))).sum =
      (N : ℝ) * (coeffs.map (fun e => -(e.2 : ℝ) * Real.log (e.1 : ℕ) / (e.1 : ℕ))).sum := by
    have hd : ∀ e ∈ coeffs, 0 < e.1 := fun e he => (of_decide_eq_true (List.all_eq_true.mp coeffs_dvd e he)).1
    have haux : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, 0 < e.1) →
        (L.map (fun e => (e.2 : ℝ) * (((N : ℝ) / (e.1 : ℕ)) * Real.log ((N : ℝ) / (e.1 : ℕ)) - (N : ℝ) / (e.1 : ℕ)))).sum =
        (N : ℝ) * (Real.log N - 1) * (L.map (fun e => (e.2 : ℝ) / (e.1 : ℕ))).sum +
        (N : ℝ) * (L.map (fun e => -(e.2 : ℝ) * Real.log (e.1 : ℕ) / (e.1 : ℕ))).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e t ih =>
        have hpe : (0 : ℝ) < (e.1 : ℕ) := by exact_mod_cast hL e (by simp)
        simp only [List.map_cons, List.sum_cons]
        rw [ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')), Real.log_div hpos.ne' hpe.ne']
        ring
    rw [haux coeffs hd, hbalR, mul_zero, zero_add]
  have habsR : (coeffs.map (fun e => |(e.2 : ℝ)|)).sum = 454 := by
    have haux : ∀ L : List (ℕ × ℤ),
        (L.map (fun e => |(e.2 : ℝ)|)).sum = (((L.map (fun e => (|e.2| : ℤ))).sum : ℤ) : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons e t ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
        rw [ih]
    rw [haux coeffs, coeffs_abs_sum]; norm_num
  have h2 := hsum_le coeffs hterm
  rw [hmain, habsR] at h2
  have hA := mul_le_mul_of_nonneg_left coeffs_A_bound hpos.le
  linarith

theorem psi_le_cheb (N : ℕ) : ψ N ≤ 1.0555 * (N : ℝ) + 40 * (Real.log ((N : ℝ) + 1)) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < 162
    · by_cases hN1 : N ≤ 1
      · have h0 : ψ N = 0 := Chebyshev.psi_eq_zero_of_le_one (by exact_mod_cast hN1)
        rw [h0]; positivity
      · have hN2 : 2 ≤ N := by omega
        have hpsi_triv : ψ N ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [Chebyshev.psi, Nat.floor_natCast]
          calc ∑ n ∈ Ioc 0 N, Λ n
              ≤ ∑ _n ∈ Ioc 0 N, Real.log ((N : ℝ) + 1) := by
                apply sum_le_sum
                intro n hn
                have hle := ArithmeticFunction.vonMangoldt_le_log (n := n)
                have h1 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
                have h2 : (n : ℝ) ≤ (N : ℝ) + 1 := by
                  have := (mem_Ioc.mp hn).2; exact_mod_cast (show n ≤ N + 1 by omega)
                exact hle.trans (Real.log_le_log h1 h2)
            _ = (N : ℝ) * Real.log ((N : ℝ) + 1) := by simp
        have hlin : (N : ℝ) ≤ 40 * Real.log ((N : ℝ) + 1) := by
          have hl2 := Real.log_two_gt_d9
          have hl3 := Real.log_three_gt_d9
          have hl5 := Real.log_five_gt_d9
          by_cases h27 : N ≤ 27
          · have h1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 2 ≤ N + 1 by omega)
            have h2 : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by norm_num) h1
            have h3 : (N : ℝ) ≤ 27 := by exact_mod_cast h27
            linarith
          · by_cases h120 : N ≤ 120
            · have h1 : (27 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 27 ≤ N + 1 by omega)
              have h2 : Real.log 27 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by norm_num) h1
              have h27e : Real.log 27 = 3 * Real.log 3 := by
                rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
              have h3 : (N : ℝ) ≤ 120 := by exact_mod_cast h120
              linarith
            · have h1 : (120 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 120 ≤ N + 1 by omega)
              have h2 : Real.log 120 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by norm_num) h1
              have h120e : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
                rw [show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                  Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
              have h3 : (N : ℝ) ≤ 161 := by exact_mod_cast (show N ≤ 161 by omega)
              linarith
        have hln_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
        have hsq : (N : ℝ) * Real.log ((N : ℝ) + 1) ≤ 40 * (Real.log ((N : ℝ) + 1)) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · push Not at hsmall
      have h1 := cheb_step_bound N (by omega)
      have ih96 := ih (N / 96) (Nat.div_lt_self (by omega) (by decide))
      have ih162 := ih (N / 162) (Nat.div_lt_self (by omega) (by decide))
      have hdiv96 : ((N / 96 : ℕ) : ℝ) ≤ (N : ℝ) / 96 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 96
      have hdiv162 : ((N / 162 : ℕ) : ℝ) ≤ (N : ℝ) / 162 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 162
      have hlog48 : (3.8 : ℝ) ≤ Real.log 48 := by
        have : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
          rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hsub96 : Real.log (((N / 96 : ℕ) : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - 3.8 := by
        have hle : ((N / 96 : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) / 48 := by
          have : (162 : ℝ) ≤ N := by exact_mod_cast hsmall
          linarith
        have hlg := Real.log_le_log (by positivity) hle
        rw [Real.log_div (by positivity) (by norm_num)] at hlg
        linarith
      have hsub162 : Real.log (((N / 162 : ℕ) : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - 3.8 := by
        have hle : ((N / 162 : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) / 48 := by
          have : (162 : ℝ) ≤ N := by exact_mod_cast hsmall
          linarith
        have hlg := Real.log_le_log (by positivity) hle
        rw [Real.log_div (by positivity) (by norm_num)] at hlg
        linarith
      have hln_ge : (5.0 : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
        have h1 : (150 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 150 ≤ N + 1 by omega)
        have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 150) h1
        have h150 : Real.log 150 = Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
          rw [show (150 : ℝ) = 2 * 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      have hsq96 : (Real.log (((N / 96 : ℕ) : ℝ) + 1)) ^ 2 ≤ (Real.log ((N : ℝ) + 1) - 3.8) ^ 2 := by
        have hnn : 0 ≤ Real.log (((N / 96 : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N / 96)])
        nlinarith
      have hsq162 : (Real.log (((N / 162 : ℕ) : ℝ) + 1)) ^ 2 ≤ (Real.log ((N : ℝ) + 1) - 3.8) ^ 2 := by
        have hnn : 0 ≤ Real.log (((N / 162 : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N / 162)])
        nlinarith
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith

theorem theta_le_cheb {x : ℝ} (hx : 0 ≤ x) :
    θ x ≤ 1.0555 * x + 40 * (Real.log (x + 1)) ^ 2 := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h1 := (Chebyshev.theta_le_psi (⌊x⌋₊ : ℝ)).trans (psi_le_cheb ⌊x⌋₊)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlog : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnn : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊])
  nlinarith

private theorem integral_inv_log_sq_upper {x : ℝ} (hx : 60000 ≤ x) :
    ∫ t in (60000 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤
      x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3 +
      6 * x / (Real.log x) ^ 4 + 44 * x / (Real.log x) ^ 5 := by
  let F : ℝ → ℝ := fun t =>
    t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3 +
    6 * t / (Real.log t) ^ 4 + 44 * t / (Real.log t) ^ 5
  have hlog60k : (11 : ℝ) ≤ Real.log 60000 := by
    have h3 : (60000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 4 := by norm_num
    have h4 : Real.log 60000 = 5 * Real.log 2 + Real.log 3 + 4 * Real.log 5 := by
      rw [h3, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hderiv : ∀ t ∈ Set.uIcc (60000 : ℝ) x,
      HasDerivAt F (1 / (Real.log t) ^ 2 + (20 * Real.log t - 220) / (Real.log t) ^ 6) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlt : 11 ≤ Real.log t := hlog60k.trans (Real.log_le_log (by norm_num) ht.1)
    have hl0 : Real.log t ≠ 0 := by linarith
    have hd_pow (n : ℕ) : HasDerivAt (fun u => u / (Real.log u) ^ n)
        (1 / (Real.log t) ^ n - (n : ℝ) / (Real.log t) ^ (n + 1)) t := by
      have h1 := (hasDerivAt_id t).div ((Real.hasDerivAt_log htpos.ne').pow n) (pow_ne_zero n hl0)
      exact h1.congr_deriv (by
        cases n with
        | zero => simp
        | succ m =>
          have htne : t ≠ 0 := htpos.ne'
          simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel]
          field_simp [htne, hl0]
          ring)
    have hd2 := hd_pow 2
    have hd3 : HasDerivAt (fun u => 2 * u / (Real.log u) ^ 3)
        (2 * (1 / Real.log t ^ 3 - 3 / Real.log t ^ 4)) t := by
      have := (hd_pow 3).const_mul 2
      simpa [mul_div_assoc] using this
    have hd4 : HasDerivAt (fun u => 6 * u / (Real.log u) ^ 4)
        (6 * (1 / Real.log t ^ 4 - 4 / Real.log t ^ 5)) t := by
      have := (hd_pow 4).const_mul 6
      simpa [mul_div_assoc] using this
    have hd5 : HasDerivAt (fun u => 44 * u / (Real.log u) ^ 5)
        (44 * (1 / Real.log t ^ 5 - 5 / Real.log t ^ 6)) t := by
      have := (hd_pow 5).const_mul 44
      simpa [mul_div_assoc] using this
    have hsum := ((hd2.add hd3).add hd4).add hd5
    have hval : (1 / Real.log t ^ 2 - (2 : ℕ) / Real.log t ^ (2 + 1)) +
        2 * (1 / Real.log t ^ 3 - 3 / Real.log t ^ 4) +
        6 * (1 / Real.log t ^ 4 - 4 / Real.log t ^ 5) +
        44 * (1 / Real.log t ^ 5 - 5 / Real.log t ^ 6) =
        1 / Real.log t ^ 2 + (20 * Real.log t - 220) / Real.log t ^ 6 := by
      push_cast; field_simp [hl0]; ring
    rw [hval] at hsum
    exact hsum
  have hintF : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2 + (20 * Real.log t - 220) / (Real.log t) ^ 6)
      MeasureTheory.volume 60000 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlt : 11 ≤ Real.log t := hlog60k.trans (Real.log_le_log (by norm_num) ht.1)
    have hl0 : Real.log t ≠ 0 := by linarith
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hint1 : IntervalIntegrable (fun t => 1 / (Real.log t) ^ 2) MeasureTheory.volume 60000 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hle_int : ∫ t in (60000 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤
      ∫ t in (60000 : ℝ)..x, (1 / (Real.log t) ^ 2 + (20 * Real.log t - 220) / (Real.log t) ^ 6) := by
    apply intervalIntegral.integral_mono_on hx hint1 hintF
    intro t ht
    have hlt : 11 ≤ Real.log t := hlog60k.trans (Real.log_le_log (by norm_num) ht.1)
    have hpos : 0 ≤ (20 * Real.log t - 220) / (Real.log t) ^ 6 := div_nonneg (by linarith) (by positivity)
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF] at hle_int
  have hF60 : 0 ≤ F 60000 := by
    have hlp : 0 < Real.log 60000 := by linarith
    dsimp [F]; positivity
  linarith

theorem primeCounting_le_cheb {x : ℕ} (hxlo : 65536 ≤ x) (hxhi : x < 2 ^ 49) :
    (Nat.primeCounting x : ℝ) ≤
      1.0555 * (x : ℝ) * (1 / Real.log x + 1 / (Real.log x) ^ 2 + 2 / (Real.log x) ^ 3 +
        6 / (Real.log x) ^ 4 + 44 / (Real.log x) ^ 5) + 8000 := by
  have hxR : (60000 : ℝ) ≤ x := by exact_mod_cast (show 60000 ≤ x by omega)
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  rw [Nat.floor_natCast] at hpi
  rw [hpi]
  have hlog60k : (11 : ℝ) ≤ Real.log 60000 := by
    have h3 : (60000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 4 := by norm_num
    have h4 : Real.log 60000 = 5 * Real.log 2 + Real.log 3 + 4 * Real.log 5 := by
      rw [h3, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hlogx_ge : (11 : ℝ) ≤ Real.log x := hlog60k.trans (Real.log_le_log (by norm_num) hxR)
  have hlogx_le : Real.log x ≤ 34 := by
    have h1 : (x : ℝ) ≤ (2 : ℝ) ^ 49 := by exact_mod_cast hxhi.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h2' : Real.log (x : ℝ) ≤ 49 * Real.log 2 := by simpa using h2
    linarith [Real.log_two_lt_d9]
  have hint_all : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx2]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_lo : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 60000 :=
    hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith)))
  have hint_hi : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 60000 x :=
    hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith)) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_lo hint_hi]
  have h_lo_bound : ∫ t in (2 : ℝ)..60000, θ t / (t * Real.log t ^ 2) ≤ 5000 := by
    have h1 : ∫ t in (2 : ℝ)..60000, θ t / (t * Real.log t ^ 2) ≤
        ∫ t in (2 : ℝ)..60000, 1.4 * (1 / Real.log t ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hint_lo
        ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num)).const_mul 1.4)
      intro t ht
      have hth := Chebyshev.theta_le_log4_mul_x (x := t) (by linarith [ht.1])
      have hl4 : Real.log 4 ≤ 1.4 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
      have htpos : 0 < t := by linarith [ht.1]
      have hth2 : θ t ≤ 1.4 * t := hth.trans (mul_le_mul_of_nonneg_right hl4 htpos.le)
      calc θ t / (t * Real.log t ^ 2)
          ≤ (1.4 * t) / (t * Real.log t ^ 2) := by gcongr
        _ = 1.4 * (1 / Real.log t ^ 2) := by field_simp [htpos.ne']
    rw [intervalIntegral.integral_const_mul] at h1
    have hsp : ∫ t in (2 : ℝ)..60000, 1 / Real.log t ^ 2 =
        (∫ t in (2 : ℝ)..1000, 1 / Real.log t ^ 2) + ∫ t in (1000 : ℝ)..60000, 1 / Real.log t ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num))
        (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num))).symm
    have hb1 : ∫ t in (2 : ℝ)..1000, 1 / Real.log t ^ 2 ≤ (1000 - 2) / Real.log 2 ^ 2 := by
      calc ∫ t in (2 : ℝ)..1000, 1 / Real.log t ^ 2
          ≤ ∫ _t in (2 : ℝ)..1000, 1 / Real.log 2 ^ 2 := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num)) intervalIntegrable_const
            intro t ht
            have : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
            gcongr
        _ = (1000 - 2) / Real.log 2 ^ 2 := by simp [div_eq_mul_inv]
    have hb2 : ∫ t in (1000 : ℝ)..60000, 1 / Real.log t ^ 2 ≤ (60000 - 1000) / Real.log 1000 ^ 2 := by
      calc ∫ t in (1000 : ℝ)..60000, 1 / Real.log t ^ 2
          ≤ ∫ _t in (1000 : ℝ)..60000, 1 / Real.log 1000 ^ 2 := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by norm_num)) intervalIntegrable_const
            intro t ht
            have : 0 < Real.log 1000 := Real.log_pos (by norm_num)
            have : Real.log 1000 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
            gcongr
        _ = (60000 - 1000) / Real.log 1000 ^ 2 := by simp [div_eq_mul_inv]
    have hl2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl1000 : (6.9 : ℝ) ≤ Real.log 1000 := by
      have : Real.log 1000 = 3 * Real.log 2 + 3 * Real.log 5 := by
        rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hq1 : (1000 - 2 : ℝ) / Real.log 2 ^ 2 ≤ 2100 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hq2 : (60000 - 1000 : ℝ) / Real.log 1000 ^ 2 ≤ 1300 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h_hi_bound : ∫ t in (60000 : ℝ)..x, θ t / (t * Real.log t ^ 2) ≤
      1.0555 * (∫ t in (60000 : ℝ)..x, 1 / Real.log t ^ 2) + 41 * Real.log x := by
    have hint_invt : IntervalIntegrable (fun t => 1 / t) MeasureTheory.volume 60000 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hxR]
      exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
    have hint_rhs : IntervalIntegrable (fun t => 1.0555 * (1 / Real.log t ^ 2) + 41 * (1 / t))
        MeasureTheory.volume 60000 x :=
      ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul 1.0555).add
        (hint_invt.const_mul 41)
    have hmono : ∫ t in (60000 : ℝ)..x, θ t / (t * Real.log t ^ 2) ≤
        ∫ t in (60000 : ℝ)..x, (1.0555 * (1 / Real.log t ^ 2) + 41 * (1 / t)) := by
      apply intervalIntegral.integral_mono_on hxR hint_hi hint_rhs
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      have hlt : 11 ≤ Real.log t := hlog60k.trans (Real.log_le_log (by norm_num) ht.1)
      have hth := theta_le_cheb htpos.le
      have hlp : Real.log (t + 1) ≤ 1.001 * Real.log t := by
        have h1 : Real.log (t + 1) - Real.log t = Real.log ((t + 1) / t) :=
          (Real.log_div (by linarith) htpos.ne').symm
        have h2 := Real.log_le_sub_one_of_pos (show 0 < (t + 1) / t by positivity)
        have h3 : (t + 1) / t - 1 = 1 / t := by field_simp [htpos.ne']; ring
        have h4 : 1 / t ≤ 0.001 * Real.log t := by rw [div_le_iff₀ htpos]; nlinarith [ht.1]
        linarith
      have hsq : 40 * (Real.log (t + 1)) ^ 2 ≤ 41 * (Real.log t) ^ 2 := by
        have hnn : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
        nlinarith
      calc θ t / (t * Real.log t ^ 2)
          ≤ (1.0555 * t + 41 * Real.log t ^ 2) / (t * Real.log t ^ 2) := by gcongr; linarith
        _ = 1.0555 * (1 / Real.log t ^ 2) + 41 * (1 / t) := by
            field_simp [htpos.ne', (show Real.log t ≠ 0 by linarith)]
    rw [intervalIntegral.integral_add
      ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul 1.0555)
      (hint_invt.const_mul 41),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hinvt : ∫ t in (60000 : ℝ)..x, 1 / t = Real.log x - Real.log 60000 := by
      simp_rw [one_div]
      rw [integral_inv_of_pos (by norm_num) (by linarith), Real.log_div (by linarith) (by norm_num)]
    rw [hinvt] at hmono
    linarith
  have h_inv_sq := integral_inv_log_sq_upper hxR
  have hth_x := theta_le_cheb (Nat.cast_nonneg x)
  have hlpx : Real.log ((x : ℝ) + 1) ≤ 1.001 * Real.log x := by
    have h1 : Real.log ((x : ℝ) + 1) - Real.log x = Real.log (((x : ℝ) + 1) / x) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((x : ℝ) + 1) / x by positivity)
    have h3 : ((x : ℝ) + 1) / x - 1 = 1 / (x : ℝ) := by field_simp [(show (x : ℝ) ≠ 0 by positivity)]; ring
    have h4 : 1 / (x : ℝ) ≤ 0.001 * Real.log x := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hth_div : θ x / Real.log x ≤ 1.0555 * (x : ℝ) / Real.log x + 41 * Real.log x := by
    have hsq : 40 * (Real.log ((x : ℝ) + 1)) ^ 2 ≤ 41 * (Real.log x) ^ 2 := by
      have hnn : 0 ≤ Real.log ((x : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
      nlinarith
    have hlp : 0 < Real.log x := by linarith
    rw [div_le_iff₀ hlp]
    have : (1.0555 * (x : ℝ) / Real.log x + 41 * Real.log x) * Real.log x =
        1.0555 * (x : ℝ) + 41 * (Real.log x) ^ 2 := by field_simp [hlp.ne']
    linarith
  have hcomb : 1.0555 * (x : ℝ) / Real.log x +
      1.0555 * ((x : ℝ) / Real.log x ^ 2 + 2 * (x : ℝ) / Real.log x ^ 3 +
        6 * (x : ℝ) / Real.log x ^ 4 + 44 * (x : ℝ) / Real.log x ^ 5) =
      1.0555 * (x : ℝ) * (1 / Real.log x + 1 / Real.log x ^ 2 + 2 / Real.log x ^ 3 +
        6 / Real.log x ^ 4 + 44 / Real.log x ^ 5) := by ring
  linarith

theorem log_one_add_ge_pade {t : ℝ} (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u) - 2 * u / (2 + u)
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · intro u hu
      have h1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.mp hu]
      have h2 : (2 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    · intro u hu
      rw [interior_Ici] at hu
      have h1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ioi.mp hu]
      have h2 : (2 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := positivity))
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have h1 : (0 : ℝ) < 1 + u := by linarith
      have h2 : (2 : ℝ) + u ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
        have := (hasDerivAt_id u).const_add 1
        simpa using this.log h1.ne'
      have hd2 : HasDerivAt (fun v => 2 * v / (2 + v)) (4 / (2 + u) ^ 2) u := by
        have hnum := (hasDerivAt_id u).const_mul 2
        have hden := (hasDerivAt_id u).const_add 2
        have hq := hnum.div hden h2
        exact hq.congr_deriv (by dsimp; ring)
      have hdf : HasDerivAt f (1 / (1 + u) - 4 / (2 + u) ^ 2) u := hd1.sub hd2
      rw [hdf.deriv]
      have heq : 1 / (1 + u) - 4 / (2 + u) ^ 2 = u ^ 2 / ((1 + u) * (2 + u) ^ 2) := by
        field_simp [h1.ne', h2]; ring
      rw [heq]; positivity
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
  linarith

def chebStepOK (x L4 u : ℕ) : Bool :=
  let m := Nat.log2 x
  let r := Nat.sub (Nat.shiftRight x (Nat.sub m 6)) 64
  decide (65536 ≤ x) && decide (x < 2 ^ 49) && decide (8000 ≤ u) &&
  decide (110000 ≤ L4) &&
  decide (r < 64) &&
  decide ((64 + r) * 2 ^ m ≤ 64 * x) &&
  decide (L4 * (128 + r) * 100 ≤ (m * 693147 * (128 + r) + 2000000 * r)) &&
  decide (10555 * x * (L4 ^ 4 * 10000 + L4 ^ 3 * 100000000 + 2 * L4 ^ 2 * 1000000000000 +
    6 * L4 * 10000000000000000 + 4400000000000000000000) ≤ (u - 8000) * 10000 * L4 ^ 5)

theorem chebStep_sound {x L4 u : ℕ} (hok : chebStepOK x L4 u = true) :
    Nat.primeCounting x ≤ u := by
  unfold chebStepOK at hok
  set m := Nat.log2 x
  set r := Nat.sub (Nat.shiftRight x (Nat.sub m 6)) 64
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hxlo, hxhi⟩, hu8⟩, hL4⟩, hr64⟩, hpow⟩, hLbound⟩, hmain⟩ := hok
  have hL_le_log : (L4 : ℝ) / 10000 ≤ Real.log x := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hmulR : ((2 : ℝ) ^ m) * (1 + (r : ℝ) / 64) ≤ (x : ℝ) := by
      have h1 : ((64 + r : ℕ) : ℝ) * (2 : ℝ) ^ m ≤ 64 * (x : ℝ) := by exact_mod_cast hpow
      push_cast at h1; linarith
    have hlog1 := Real.log_le_log (by positivity) hmulR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog1
    have hpade := log_one_add_ge_pade (t := (r : ℝ) / 64) (by positivity)
    have hpade' : 2 * (r : ℝ) / (128 + (r : ℝ)) = 2 * ((r : ℝ) / 64) / (2 + (r : ℝ) / 64) := by
      field_simp; ring
    have hl2 : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hLbR : (L4 : ℝ) * (128 + (r : ℝ)) * 100 ≤
        (m : ℝ) * 693147 * (128 + (r : ℝ)) + 2000000 * (r : ℝ) := by exact_mod_cast hLbound
    have hden : (0 : ℝ) < 128 + (r : ℝ) := by positivity
    have hdiv : (L4 : ℝ) / 10000 ≤ (m : ℝ) * 0.693147 + 2 * (r : ℝ) / (128 + (r : ℝ)) := by
      rw [← sub_nonneg]
      have heq : (m : ℝ) * 0.693147 + 2 * (r : ℝ) / (128 + (r : ℝ)) - (L4 : ℝ) / 10000 =
          ((m : ℝ) * 693147 * (128 + (r : ℝ)) + 2000000 * (r : ℝ) - (L4 : ℝ) * (128 + (r : ℝ)) * 100) /
          (1000000 * (128 + (r : ℝ))) := by field_simp [hden.ne']; ring
      rw [heq]; exact div_nonneg (by linarith) (by positivity)
    have hm_le : (m : ℝ) * 0.693147 ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg m)
    linarith
  set L := (L4 : ℝ) / 10000
  have hLpos : (0 : ℝ) < L := by
    have : (110000 : ℝ) ≤ L4 := by exact_mod_cast hL4
    dsimp [L]; linarith
  have hpi := primeCounting_le_cheb hxlo hxhi
  have hinv1 : 1 / Real.log x ≤ 1 / L := one_div_le_one_div_of_le hLpos hL_le_log
  have hinv2 : 1 / Real.log x ^ 2 ≤ 1 / L ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hLpos 2) (pow_le_pow_left₀ hLpos.le hL_le_log 2)
  have hinv3 : 2 / Real.log x ^ 3 ≤ 2 / L ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hLpos 3) (pow_le_pow_left₀ hLpos.le hL_le_log 3)
  have hinv4 : 6 / Real.log x ^ 4 ≤ 6 / L ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hLpos 4) (pow_le_pow_left₀ hLpos.le hL_le_log 4)
  have hinv5 : 44 / Real.log x ^ 5 ≤ 44 / L ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hLpos 5) (pow_le_pow_left₀ hLpos.le hL_le_log 5)
  have hsum_inv : 1 / Real.log x + 1 / Real.log x ^ 2 + 2 / Real.log x ^ 3 +
      6 / Real.log x ^ 4 + 44 / Real.log x ^ 5 ≤
      1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 44 / L ^ 5 := by
    linarith
  have hmainR : (10555 : ℝ) * (x : ℝ) *
      ((L4 : ℝ) ^ 4 * 10000 + (L4 : ℝ) ^ 3 * 100000000 + 2 * (L4 : ℝ) ^ 2 * 1000000000000 +
       6 * (L4 : ℝ) * 10000000000000000 + 4400000000000000000000) ≤
      ((u - 8000 : ℕ) : ℝ) * 10000 * (L4 : ℝ) ^ 5 := by exact_mod_cast hmain
  have huR : ((u - 8000 : ℕ) : ℝ) = (u : ℝ) - 8000 := by rw [Nat.cast_sub hu8]; norm_num
  rw [huR] at hmainR
  have hpoly : 1.0555 * (x : ℝ) * (1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 44 / L ^ 5) ≤ (u : ℝ) - 8000 := by
    have hL4ne : (L4 : ℝ) ≠ 0 := by
      have : (110000 : ℝ) ≤ L4 := by exact_mod_cast hL4
      positivity
    have heq : 1.0555 * (x : ℝ) * (1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 44 / L ^ 5) =
        (10555 * (x : ℝ) *
          ((L4 : ℝ) ^ 4 * 10000 + (L4 : ℝ) ^ 3 * 100000000 + 2 * (L4 : ℝ) ^ 2 * 1000000000000 +
           6 * (L4 : ℝ) * 10000000000000000 + 4400000000000000000000)) / (10000 * (L4 : ℝ) ^ 5) := by
      dsimp [L]; field_simp [hL4ne]; ring
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  have hmul_inv : 1.0555 * (x : ℝ) * (1 / Real.log x + 1 / Real.log x ^ 2 + 2 / Real.log x ^ 3 +
      6 / Real.log x ^ 4 + 44 / Real.log x ^ 5) ≤
      1.0555 * (x : ℝ) * (1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 44 / L ^ 5) :=
    mul_le_mul_of_nonneg_left hsum_inv (by positivity)
  have hfin : (Nat.primeCounting x : ℝ) ≤ (u : ℝ) := by linarith
  exact_mod_cast hfin

-- Chain checker for Phase 1
def stepFn (k b : ℕ) : ℕ := min b (Nat.primeCounting (k * (b + 1322164) - 20868473))

theorem stepFn_mono (k : ℕ) : Monotone (stepFn k) := by
  intro a b hab
  unfold stepFn
  exact min_le_min hab (Nat.monotone_primeCounting (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (by omega)) _))

theorem stepFn_le (k b : ℕ) : stepFn k b ≤ b := min_le_left _ _

theorem stepFn_iter_mono (k n : ℕ) : Monotone ((stepFn k)^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepFn_mono k (ih hab)

theorem stepFn_iter_anti (k b m n : ℕ) (hmn : m ≤ n) : (stepFn k)^[n] b ≤ (stepFn k)^[m] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (stepFn_le k _).trans ih

def chebChainOK (k cur : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (L4, nxt) :: rest =>
    chebStepOK (k * (cur + 1322164) - 20868473) L4 nxt && chebChainOK k nxt rest

def chainLast (cur : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cur
  | (_, nxt) :: rest => chainLast nxt rest

theorem chebChain_sound (k : ℕ) : ∀ (L : List (ℕ × ℕ)) (cur start : ℕ),
    start ≤ cur → chebChainOK k cur L = true →
    (stepFn k)^[L.length] start ≤ chainLast cur L := by
  intro L
  induction L with
  | nil => intro cur start h _; simpa [chainLast] using h
  | cons e rest ih =>
    intro cur start h hok
    simp only [chebChainOK, Bool.and_eq_true] at hok
    have hstep : stepFn k start ≤ e.2 := by
      have h1 : stepFn k start ≤ stepFn k cur := stepFn_mono k h
      have h2 : stepFn k cur ≤ Nat.primeCounting (k * (cur + 1322164) - 20868473) := min_le_right _ _
      exact h1.trans (h2.trans (chebStep_sound hok.1))
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih e.2 (stepFn k start) hstep hok.2

end Phase1Cheb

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

theorem prefixTotalOdd_step {T B w a b A W k : ℕ}
    (ht : Matches T A (64 * 2 ^ W) k) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hab : a ≤ b) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    let D := swar64 (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) T
    let tot := Nat.mod D 0xffffffffffffffff
    let u := cutOdd w a b (A + S)
    let v := cutOdd w a b A
    prefixTotalOdd B w a b k (A + S) = prefixTotalOdd B w a b k A +
      ((bits B a u).card * tot +
        sumSlice (sliceBits B u v) u (v - u)
          (fun j => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))) := by
  intro S P64 D tot u v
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
  have htot : tot = cntBits T S := swar64_tot hT hW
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
    rw [show min S ((w / (2 * j + 1) + 1) / 2 - A) = 0 by omega]
    simp [cntBits]
  have hloc : ∑ j ∈ bits B u v, cntBits T (min S ((w / (2 * j + 1) + 1) / 2 - A)) =
      sumSlice (sliceBits B u v) u (v - u)
        (fun j => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1) A)) := by
    rw [sumSlice_eq]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have he := (beforeOdd (w := w) (t := A + S) (hau.trans h1) (h2.trans_le hvb)).not.mp (not_lt.mpr h1)
    have hsh : Nat.shiftRight (Nat.add (Nat.div w (Nat.add (Nat.mul 2 j) 1)) 1) 1 = (w / (2 * j + 1) + 1) / 2 := by
      change (w / (2 * j + 1) + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
    have hmin : min S ((w / (2 * j + 1) + 1) / 2 - A) = (w / (2 * j + 1) + 1) / 2 - A := by omega
    rw [hmin, hsh]
    exact (rank2_eq hT hW (by omega)).symm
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

def PM : ℕ := H2Glue.oddTab 33264 260

theorem PM_testBit_iff {j : ℕ} (hlo : 130 ≤ j) (hhi : j < 33264) :
    PM.testBit j = true ↔ (2 * j + 1).Prime :=
  oddTab_testBit_iff (by decide) hhi (by omega) (by omega)

theorem PM_lt : PM < 2 ^ (64 * 2 ^ 10) :=
  lt_of_lt_of_le (oddTab_lt 33264 260) (Nat.pow_le_pow_right (by decide) (by decide))

theorem P2_eq_prefixTotalOdd {x A : ℕ}
    (hxlo : 2000 * 2000 ≤ x) (hxdiv : x / 1147 < 2000 * 2000) (hxsq : Nat.sqrt x < 66528)
    (hA : (x / 1147 + 1) / 2 ≤ A)
    (hpi1145 : Nat.primeCounting 1145 = 189) (hpi1999 : Nat.primeCounting 1999 = 303)
    (hcnt573 : cntBits PM 573 = 135) :
    let b := (Nat.sqrt x + 1) / 2
    let n := cntBits PM b - 135
    P2 x 1145 = prefixTotalOdd PM x 573 b 2000 A + 302 * n - n * (n + 377) / 2 := by
  intro b n
  have hsq2000 : 2000 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hxlo
  have hsq1145 : 1145 ≤ Nat.sqrt x := by omega
  have hb_lo : 573 ≤ b := by dsimp [b]; omega
  have hb_hi : b ≤ 33264 := by dsimp [b]; omega
  let P := (Icc 1146 (Nat.sqrt x)).filter Nat.Prime
  have hP_bij : P.card = n := by
    have hcard : (bits PM 573 b).card = n := by
      rw [card_bits_eq_sub hb_lo, hcnt573]
    rw [← hcard]
    apply card_bij (fun p _ => p / 2)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
      have hodd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with h | h
        · omega
        · exact h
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
  have hP2_split : P2 x 1145 + ∑ p ∈ P, (Nat.primeCounting p - 1) = ∑ p ∈ P, Nat.primeCounting (x / p) := by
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
  have hsum_sub := sum_pi_primes_Icc 1145 (Nat.sqrt x) hsq1145
  dsimp only at hsum_sub
  rw [hP_bij, hpi1145] at hsum_sub
  have hsum_fc : ∑ p ∈ P, Nat.primeCounting (x / p) = prefixTotalOdd PM x 573 b 2000 A + 302 * n := by
    have hfc_p : ∑ p ∈ P, Nat.primeCounting (x / p) =
        ∑ p ∈ P, (Fc 2000 ((x / p + 1) / 2) + 302) := by
      apply sum_congr rfl
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hodd := hp.2.eq_two_or_odd.resolve_left (by omega)
      have hlt : x / p < 2000 ^ 2 := by
        have h1 : x / p ≤ x / 1147 := Nat.div_le_div_left (by omega) (by decide)
        linarith
      have hge : 2000 ≤ x / p + 1 := by
        have h1 : Nat.sqrt x ≤ x / p :=
          (Nat.le_div_iff_mul_le hp.2.pos).mpr ((Nat.mul_le_mul_left _ hp.1.2).trans (Nat.sqrt_le x))
        omega
      have hpi := pi_eq_fc_add (z := x / p) (k := 2000) (by decide) hlt hge
      rw [hpi1999] at hpi; omega
    rw [hfc_p, sum_add_distrib, sum_const, smul_eq_mul, hP_bij, mul_comm n 302]
    refine congrArg (· + 302 * n) ?_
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
        have h1 : x / p ≤ x / 1147 := Nat.div_le_div_left (by omega) (by decide)
        omega
      rw [heq, min_eq_left hleA]
  have heq377 : n + 2 * 189 - 1 = n + 377 := by omega
  rw [heq377] at hsum_sub
  rw [hsum_sub, hsum_fc] at hP2_split
  omega

-- =========================================================================
-- 5. Sweep C: Local Segmented Sieve Invariant (Phase 3)
-- =========================================================================

def LocalUB (K A base : ℕ) : Prop :=
  Nat.primeCounting (K - 1) + Fc K A ≤ base + 1

theorem localUB_init {K x0 b0 : ℕ} (hK : 3 ≤ K) (h0 : K ≤ x0 + 1) (hx0 : x0 < K ^ 2)
    (hub : Nat.primeCounting x0 ≤ b0) : LocalUB K ((x0 + 1) / 2) b0 := by
  unfold LocalUB
  have h := pi_eq_fc_add hK hx0 h0
  omega

theorem localUB_step {K A S base T : ℕ} (ht : Matches T A S K) (h : LocalUB K A base) :
    LocalUB K (A + S) (base + cntBits T S) := by
  unfold LocalUB at h ⊢
  rw [Fc_step ht le_rfl]
  omega

theorem localUB_query {K A S base T z : ℕ} (hK : 3 ≤ K) (ht : Matches T A S K)
    (h : LocalUB K A base) (hzlo : K ≤ z + 1) (hzhi : z < K ^ 2)
    (hA1 : A ≤ (z + 1) / 2) (hA2 : (z + 1) / 2 ≤ A + S) :
    Nat.primeCounting z ≤ base + cntBits T ((z + 1) / 2 - A) := by
  have hpi := pi_eq_fc_add hK hzhi hzlo
  have hfc := Fc_step ht (u := (z + 1) / 2 - A) (by omega)
  rw [show A + ((z + 1) / 2 - A) = (z + 1) / 2 by omega] at hfc
  unfold LocalUB at h
  omega

end CoreTheory
end

section
open Finset ArithmeticFunction H2Phi H2Count H2Lmo H2Seg H2Masks Swar64 WordMid H2FastLog Mid64 CoreTheory
namespace CoreSweeps

-- =========================================================================
-- 6. Fast Prime Extraction, Patterns, DPM, and Small Prime-Count Facts
-- =========================================================================

def primes259 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
   211,223,227,229,233,239,241,251,257]

theorem primes259_ok : PrimeList 259 primes259 := by
  refine ⟨by decide +kernel, fun p => ?_⟩
  by_cases hp : p ≤ 259
  · have hcheck : ∀ n : Fin 260, (n.1 ∈ primes259) ↔ n.1.Prime := by decide +kernel
    simpa [hp] using hcheck ⟨p, by omega⟩
  · constructor
    · intro hm
      have hle : ∀ q ∈ primes259, q ≤ 259 := by decide +kernel
      exact absurd (hle p hm) hp
    · rintro ⟨_, hle⟩; exact absurd hle hp

theorem primes259_sorted : primes259.Pairwise (· < ·) := by decide +kernel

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
  primes259 ++ (enumAccF d (sliceBits PM 130 u) 130 []).map (fun j => Nat.add (Nat.mul 2 j) 1)

theorem primesUpTo_ok {u d : ℕ} (hlo : 130 ≤ u) (hhi : u ≤ 33264) (hd : u - 130 ≤ 2 ^ d) :
    PrimeList (2 * u - 1) (primesUpTo u d) := by
  have hlt : sliceBits PM 130 u < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (sliceBits_lt PM 130 u) (Nat.pow_le_pow_right (by decide) hd)
  have hspec := H2Enum.enumAcc_spec d (sliceBits PM 130 u) 130 [] hlt
  have hnd := (H2Enum.enumAcc_nodup d (sliceBits PM 130 u) 130 [] hlt List.nodup_nil (by simp)).1
  have hinj : Function.Injective (fun j => Nat.add (Nat.mul 2 j) 1) := by
    intro a b h; dsimp at h; omega
  have hnd2 : ((enumAccF d (sliceBits PM 130 u) 130 []).map (fun j => Nat.add (Nat.mul 2 j) 1)).Nodup := by
    rw [enumAccF_eq]; exact hnd.map hinj
  have hmem_hi : ∀ p, p ∈ (enumAccF d (sliceBits PM 130 u) 130 []).map (fun j => Nat.add (Nat.mul 2 j) 1) ↔
      p.Prime ∧ 260 ≤ p ∧ p ≤ 2 * u - 1 := by
    intro p
    rw [enumAccF_eq, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have h1 := (hspec j).mp hj
      simp only [List.not_mem_nil, or_false, testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hge, hltj, hbit⟩ := h1
      rw [show 130 + (j - 130) = j by omega] at hbit
      have hpr := (PM_testBit_iff hge (by omega)).mp hbit
      exact ⟨hpr, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨hpr, h1, h2⟩
      have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
      refine ⟨p / 2, (hspec (p / 2)).mpr (Or.inl ⟨by omega, ?_⟩), by dsimp; omega⟩
      rw [testBit_sliceBits, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [show 130 + (p / 2 - 130) = p / 2 by omega]
      exact (PM_testBit_iff (by omega) (by omega)).mpr (by rw [show 2 * (p / 2) + 1 = p by omega]; exact hpr)
  refine ⟨List.nodup_append.mpr ⟨primes259_ok.nodup, hnd2, ?_⟩, fun p => ?_⟩
  · intro a ha b hb hab
    have h1 := ((primes259_ok.mem a).mp ha).2
    have h2 := ((hmem_hi b).mp hb).2.1
    omega
  · unfold primesUpTo
    rw [List.mem_append, primes259_ok.mem, hmem_hi]
    constructor
    · rintro (⟨hp, h1⟩ | ⟨hp, _, h2⟩) <;> exact ⟨hp, by omega⟩
    · rintro ⟨hp, hle⟩
      by_cases h259 : p ≤ 259
      · exact Or.inl ⟨hp, h259⟩
      · exact Or.inr ⟨hp, by omega, hle⟩

theorem primesUpTo_sorted {u d : ℕ} (_hlo : 130 ≤ u) (hd : u - 130 ≤ 2 ^ d) :
    (primesUpTo u d).Pairwise (· < ·) := by
  have hlt : sliceBits PM 130 u < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (sliceBits_lt PM 130 u) (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨hs, hge⟩ := enumAcc_sorted d (sliceBits PM 130 u) 130 [] hlt List.Pairwise.nil (by simp)
  unfold primesUpTo
  rw [enumAccF_eq, List.pairwise_append]
  refine ⟨primes259_sorted, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hs.imp (fun h => by dsimp; omega)
  · intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have h1 := ((primes259_ok.mem a).mp ha).2
    have h2 := hge j hj
    dsimp; omega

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

def DPM : ℕ := swarD 10 PM
def totPM : ℕ := 6578

theorem totPM_eq : totPM = Nat.mod (swarD 10 PM) 0xffffffffffffffff := by decide +kernel

theorem rank2_PM {u : ℕ} (hu : u ≤ 64 * 2 ^ 10) : rank2 DPM totPM PM u = cntBits PM u := by
  have h1 : DPM = swarD 10 PM := rfl
  rw [h1]
  exact @rank2_swarD PM 10 totPM u PM_lt (by decide) hu totPM_eq

theorem cntBits_PM_573 : cntBits PM 573 = 135 := by
  rw [← rank2_PM (by decide)]; decide +kernel

theorem pi_1145 : Nat.primeCounting 1145 = 189 := by
  rw [primeCounting_eq_primeList_length (primesUpTo_ok (u := 573) (d := 10) (by decide) (by decide) (by decide))]
  decide +kernel

theorem pi_1999 : Nat.primeCounting 1999 = 303 := by
  rw [primeCounting_eq_primeList_length (primesUpTo_ok (u := 1000) (d := 10) (by decide) (by decide) (by decide))]
  decide +kernel

-- =========================================================================
-- 7. Batched Sweep A: Odd-Indexed P2 Runner
-- =========================================================================

def p2StateB (B : ℕ) (Q : List (ℕ × ℕ)) (A : ℕ) : List ℕ :=
  Q.map (fun e => prefixTotalOdd B e.1 573 e.2 2000 A)

def p2State (Q : List (ℕ × ℕ)) (A : ℕ) : List ℕ := p2StateB PM Q A

theorem p2StateB_zero (B : ℕ) (Q : List (ℕ × ℕ)) : p2StateB B Q 0 = List.replicate Q.length 0 := by
  induction Q with
  | nil => rfl
  | cons e t ih =>
    simp only [p2StateB, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢
    rw [ih, show prefixTotalOdd B e.1 573 e.2 2000 0 = 0 by simp [prefixTotalOdd, Fc]]

theorem p2State_zero (Q : List (ℕ × ℕ)) : p2State Q 0 = List.replicate Q.length 0 :=
  p2StateB_zero PM Q

def p2BlockAddB (B dpm tpm D tot T A S : ℕ) (Q : List (ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  List.zipWith (fun e cur =>
    let u := cutOdd e.1 573 e.2 (Nat.add A S)
    let v := cutOdd e.1 573 e.2 A
    let full := Nat.mul (Nat.sub (rank2 dpm tpm B u) 135) tot
    let loc := sumSlice (sliceBits B u v) u (Nat.sub v u)
      (fun j => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div e.1 (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))
    Nat.add cur (Nat.add full loc)) Q acc

theorem p2BlockAddB_eq {B dpm tpm T A W : ℕ} {Q : List (ℕ × ℕ)}
    (hrk : ∀ u ≤ 33264, rank2 dpm tpm B u = cntBits B u)
    (h573 : cntBits B 573 = 135)
    (ht : Matches T A (64 * 2 ^ W) 2000) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hQ : ∀ e ∈ Q, 573 ≤ e.2 ∧ e.2 ≤ 33264) :
    let S := 64 * 2 ^ W
    let D := swarD W T
    let tot := Nat.mod D 0xffffffffffffffff
    p2BlockAddB B dpm tpm D tot T A S Q (p2StateB B Q A) = p2StateB B Q (A + S) := by
  intro S D tot
  induction Q with
  | nil => rfl
  | cons e t ih =>
    have he := hQ e (by simp)
    have htQ : ∀ x ∈ t, 573 ≤ x.2 ∧ x.2 ≤ 33264 := fun x hx => hQ x (List.mem_cons_of_mem _ hx)
    simp only [p2BlockAddB, p2StateB, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih htQ]
    refine congrArg (fun v => v :: p2StateB B t (A + S)) ?_
    have hstep := prefixTotalOdd_step (B := B) (w := e.1) (a := 573) (b := e.2) ht hT hW he.1
    dsimp only at hstep
    change prefixTotalOdd B e.1 573 e.2 2000 A +
      ((rank2 dpm tpm B (cutOdd e.1 573 e.2 (A + S)) - 135) * tot +
        sumSlice (sliceBits B (cutOdd e.1 573 e.2 (A + S)) (cutOdd e.1 573 e.2 A))
          (cutOdd e.1 573 e.2 (A + S)) (cutOdd e.1 573 e.2 A - cutOdd e.1 573 e.2 (A + S))
          (fun j => rank2 D tot T (Nat.sub (Nat.shiftRight (Nat.add (Nat.div e.1 (Nat.add (Nat.mul 2 j) 1)) 1) 1) A))) = _
    rw [hstep]
    have hu_lo : 573 ≤ cutOdd e.1 573 e.2 (A + S) := le_max_left ..
    have hu_hi : cutOdd e.1 573 e.2 (A + S) ≤ 33264 := by
      have : cutOdd e.1 573 e.2 (A + S) ≤ e.2 := max_le he.1 (min_le_left ..)
      omega
    have hcard : (bits B 573 (cutOdd e.1 573 e.2 (A + S))).card =
        rank2 dpm tpm B (cutOdd e.1 573 e.2 (A + S)) - 135 := by
      rw [card_bits_eq_sub hu_lo, h573, hrk _ hu_hi]
    rw [hcard]; rfl

def p2RunLoop (B dpm tpm S M5 M3 M0F MFF full : ℕ) (pats : List (ℕ × ℕ)) (Q : List (ℕ × ℕ))
    (n A0 : ℕ) (acc : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ cur => cur)
    (fun _ ih A cur =>
      let T := sieveSeg A S pats full
      let D := swar64 M5 M3 M0F MFF T
      let tot := Nat.mod D 0xffffffffffffffff
      ih (Nat.add A S) (p2BlockAddB B dpm tpm D tot T A S Q cur))
    n A0 acc

def p2Run (W n A0 : ℕ) (Q : List (ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  let S := Nat.shiftLeft 64 W
  let pats := primePatsF S (primesUpTo 1000 10)
  let P64 := periodicF 64 W
  let M5 := Nat.mul 0x5555555555555555 P64
  let M3 := Nat.mul 0x3333333333333333 P64
  let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  let MFF := Nat.mul 0x00000000000000ff P64
  let full := Nat.sub (Nat.pow 2 S) 1
  p2RunLoop PM DPM totPM S M5 M3 M0F MFF full pats Q n A0 acc

theorem p2RunLoop_sound {B dpm tpm W n A0 : ℕ} {pats Q : List (ℕ × ℕ)} {acc : List ℕ}
    (hrk : ∀ u ≤ 33264, rank2 dpm tpm B u = cntBits B u)
    (h573 : cntBits B 573 = 135)
    (hv : ∀ e ∈ pats, ValidPat (64 * 2 ^ W) e)
    (hc : Complete 2000 pats)
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hQ : ∀ e ∈ Q, 573 ≤ e.2 ∧ e.2 ≤ 33264)
    (hacc : acc = p2StateB B Q A0) :
    let S := 64 * 2 ^ W
    let P64 := periodicF 64 W
    p2RunLoop B dpm tpm S (Nat.mul 0x5555555555555555 P64) (Nat.mul 0x3333333333333333 P64)
      (Nat.mul 0x0f0f0f0f0f0f0f0f P64) (Nat.mul 0x00000000000000ff P64) (Nat.sub (Nat.pow 2 S) 1)
      pats Q n A0 acc = p2StateB B Q (A0 + n * S) := by
  intro S P64
  induction n generalizing A0 acc with
  | zero => simp [p2RunLoop, hacc]
  | succ n ih =>
    unfold p2RunLoop
    dsimp only
    rw [hacc]
    have hT_match := sieveSeg_matches (A := A0) (S := S) (K := 2000) (by decide) hv hc
    have hT_lt := sieveSeg_lt (A := A0) (S := S) (L := pats)
    have hstep := p2BlockAddB_eq (B := B) (dpm := dpm) (tpm := tpm) hrk h573 hT_match hT_lt hW hQ
    dsimp only [swarD] at hstep
    rw [hstep]
    have hres := ih (A0 := A0 + S) (acc := p2StateB B Q (A0 + S)) rfl
    rw [show A0 + S + n * S = A0 + (n + 1) * S by ring] at hres
    exact hres

theorem p2Run_sound {W n A0 : ℕ} {Q : List (ℕ × ℕ)} {acc : List ℕ}
    (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hQ : ∀ e ∈ Q, 573 ≤ e.2 ∧ e.2 ≤ 33264)
    (hacc : acc = p2State Q A0) :
    p2Run W n A0 Q acc = p2State Q (A0 + n * (64 * 2 ^ W)) := by
  have hS : Nat.shiftLeft 64 W = 64 * 2 ^ W := by
    change 64 <<< W = 64 * 2 ^ W; exact Nat.shiftLeft_eq 64 W
  have hPL := primesUpTo_ok (u := 1000) (d := 10) (by decide) (by decide) (by decide)
  have hv := primePatsF_valid (S := 64 * 2 ^ W) hPL
  have hc := primePatsF_complete (K := 2000) (S := 64 * 2 ^ W) (by decide) hPL
  unfold p2Run
  rw [hS]
  exact p2RunLoop_sound (fun u hu => rank2_PM (by omega)) cntBits_PM_573 hv hc hW hQ hacc

-- =========================================================================
-- 8. Batched Sweep B: Decoupled (D = 100, y = 1145) Special-Leaf Runner
-- =========================================================================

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

def primes_3_1145 : List ℕ := (primesUpTo 573 10).filter (fun p => Nat.ble 3 p)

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

noncomputable def phiSpecOne (x A : ℕ) : ℤ := phiSpecFrom primes_3_1145 x A
noncomputable def phiPNOne (x A : ℕ) : ℕ × ℕ := phiPNFrom primes_3_1145 x A
noncomputable def phiPNState (xs : List ℕ) (A : ℕ) : List (ℕ × ℕ) := phiPNStateFrom primes_3_1145 xs A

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
  phiPNStateFrom_zero primes_3_1145 xs

theorem phi_1146_eq_s0_sub_phiSpecFrom {l : List ℕ} {x A : ℕ}
    (hnd : l.Nodup) (hmem : ∀ r, r ∈ l ↔ r.Prime ∧ 3 ≤ r ∧ r ≤ 1145)
    (hA : (x / 101 + 1) / 2 ≤ A) :
    ((Φ x 1146 : ℕ) : ℤ) = s0Eval100 x - phiSpecFrom l x A := by
  have hshift := phi_shift (x := x) (D := 100) (y := 1145) (by decide) (by decide)
  have hmob := phi_mob_decomp (x := x) (D := 100) (by decide)
  have hs0 := s0Eval100_eq x
  have hspec : phiSpecFrom l x A =
      (∑ r ∈ (Icc 3 100).filter Nat.Prime, H2Lmo.Inner r 101 100 x) +
      (∑ r ∈ (Icc 101 1145).filter Nat.Prime, ((Φ (x / r) r : ℕ) : ℤ)) := by
    unfold phiSpecFrom
    rw [← List.sum_toFinset _ hnd]
    have hset : l.toFinset = (Icc 3 100).filter Nat.Prime ∪ (Icc 101 1145).filter Nat.Prime := by
      ext r; simp only [List.mem_toFinset, hmem, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, h3, h1145⟩
        by_cases h100 : r ≤ 100
        · exact Or.inl ⟨⟨h3, h100⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h1145⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨hp, by omega, by omega⟩
    have hdisj : Disjoint ((Icc 3 100).filter Nat.Prime) ((Icc 101 1145).filter Nat.Prime) := by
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

theorem coversFrom_3_1145 : CoversFrom 1145 3 primes_3_1145 :=
  coversFrom_filter
    (primesUpTo_ok (u := 573) (d := 10) (by decide) (by decide) (by decide))
    (primesUpTo_sorted (u := 573) (d := 10) (by decide) (by decide))

theorem phi_1146_eq_s0_sub_phiSpec {x A : ℕ} (hA : (x / 101 + 1) / 2 ≤ A) :
    ((Φ x 1146 : ℕ) : ℤ) = s0Eval100 x - phiSpecOne x A :=
  phi_1146_eq_s0_sub_phiSpecFrom
    ((primesUpTo_ok (u := 573) (d := 10) (by decide) (by decide) (by decide)).nodup.filter _)
    coversFrom_3_1145.2 hA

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
      3 ≤ curP → CoversFrom 1145 curP l →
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
    obtain ⟨hrp, hcur_r, hr1145, hgap, hcov_rest⟩ := coversFrom_cons hcov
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
        clear ih hT'm hT'lt hT'eq hTr hcov_rest hgap hcur_r hrp hr1145 hcov hT hTlt hR hmax hdesc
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
  let pats := primes_3_1145.map (fun p => (p, cpatF p (depthF S p) (Nat.add S p)))
  let P64 := periodicF 64 W
  let M5 := Nat.mul 0x5555555555555555 P64
  let M3 := Nat.mul 0x3333333333333333 P64
  let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  let MFF := Nat.mul 0x00000000000000ff P64
  let full := Nat.sub (Nat.pow 2 S) 1
  phiRunLoopF S M5 M3 M0F MFF full pats maxX xs n A0 acc

theorem phiRunLoopF_sound {l : List ℕ} {W n A0 maxX : ℕ} {xs : List ℕ} {acc : List (ℕ × ℕ)}
    (hcov : CoversFrom 1145 3 l)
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
  exact phiRunLoopF_sound coversFrom_3_1145 hW hmax hdesc hacc

-- =========================================================================
-- 8b. Phase 2 Combined Meissel Certificate Checker
-- =========================================================================

def meisselCheckOne (AP2 APhi x b p2 : ℕ) (phiPN : ℕ × ℕ) (u : ℕ) : Bool :=
  Nat.ble 4000000 x &&
  Nat.blt (Nat.div x 1147) 4000000 &&
  Nat.ble 573 b &&
  Nat.ble b 33263 &&
  Nat.ble (Nat.mul (Nat.sub (Nat.mul 2 b) 1) (Nat.sub (Nat.mul 2 b) 1)) x &&
  Nat.blt x (Nat.mul (Nat.add (Nat.mul 2 b) 1) (Nat.add (Nat.mul 2 b) 1)) &&
  Nat.ble (Nat.shiftRight (Nat.add (Nat.div x 1147) 1) 1) AP2 &&
  Nat.ble (Nat.shiftRight (Nat.add (Nat.div x 101) 1) 1) APhi &&
  let n := Nat.sub (rank2 DPM totPM PM b) 135
  let p2tot := Nat.sub (Nat.add p2 (Nat.mul 302 n)) (Nat.div (Nat.mul n (Nat.add n 377)) 2)
  decide ((188 : ℤ) + (s0Eval100 x - ((phiPN.1 : ℤ) - (phiPN.2 : ℤ))) - (p2tot : ℤ) ≤ (u : ℤ))

theorem meisselCheckOne_sound {AP2 APhi x b p2 u : ℕ} {phiPN : ℕ × ℕ}
    (hp2 : p2 = prefixTotalOdd PM x 573 b 2000 AP2)
    (hphi : phiPN = phiPNOne x APhi)
    (hok : meisselCheckOne AP2 APhi x b p2 phiPN u = true) :
    Nat.primeCounting x ≤ u := by
  unfold meisselCheckOne at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hxlo, hxdiv⟩, hblo⟩, hbhi⟩, hsqlo⟩, hsqhi⟩, hAP2⟩, hAPhi⟩, hineq⟩ := hok
  have hsh1147 : Nat.shiftRight (Nat.add (Nat.div x 1147) 1) 1 = (x / 1147 + 1) / 2 := by
    change (x / 1147 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  have hsh101 : Nat.shiftRight (Nat.add (Nat.div x 101) 1) 1 = (x / 101 + 1) / 2 := by
    change (x / 101 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [hsh1147] at hAP2
  rw [hsh101] at hAPhi
  have hsq_ge : 2 * b - 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hsqlo
  have hsq_lt : Nat.sqrt x < 2 * b + 1 := Nat.sqrt_lt.mpr hsqhi
  have hb_eq : (Nat.sqrt x + 1) / 2 = b := by omega
  have hP2 := P2_eq_prefixTotalOdd (x := x) (A := AP2) (by omega) (by omega) (by omega) hAP2
    pi_1145 pi_1999 cntBits_PM_573
  dsimp only at hP2
  rw [hb_eq, ← hp2] at hP2
  have hrk : rank2 DPM totPM PM b = cntBits PM b := rank2_PM (by omega)
  rw [hrk] at hineq
  have hphi_sub : (phiPN.1 : ℤ) - (phiPN.2 : ℤ) = phiSpecOne x APhi := by
    rw [hphi]; exact phiPNFrom_sub_eq primes_3_1145 x APhi
  rw [hphi_sub] at hineq
  change (188 : ℤ) + (s0Eval100 x - phiSpecOne x APhi) -
    ((p2 + 302 * (cntBits PM b - 135) - (cntBits PM b - 135) * ((cntBits PM b - 135) + 377) / 2 : ℕ) : ℤ) ≤
    (u : ℤ) at hineq
  have hPhi := phi_1146_eq_s0_sub_phiSpec (x := x) (A := APhi) hAPhi
  have hM := meissel_upper_bound (x := x) (y := 1145) (by decide) (by omega)
  rw [pi_1145, hP2] at hM
  have hMZ : (Nat.primeCounting x : ℤ) + ((p2 + 302 * (cntBits PM b - 135) -
      (cntBits PM b - 135) * ((cntBits PM b - 135) + 377) / 2 : ℕ) : ℤ) + 1 ≤
      189 + ((Φ x 1146 : ℕ) : ℤ) := by exact_mod_cast hM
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
          change p2 :: p2t = prefixTotalOdd PM xb.1 573 xb.2 2000 AP2 :: p2State Q AP2 at hp2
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

-- =========================================================================
-- 9. Sweep C (Phase 3 Local Sieve) and Trajectory Chain Soundness
-- =========================================================================

def localCheckBlock (K A S base D tot T : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, u) :: t =>
      let hz := Nat.shiftRight (Nat.add z 1) 1
      Nat.ble K (Nat.add z 1) &&
      Nat.blt z (Nat.mul K K) &&
      Nat.ble A hz &&
      Nat.ble hz (Nat.add A S) &&
      Nat.ble (Nat.add base (rank2 D tot T (Nat.sub hz A))) u &&
      localCheckBlock K A S base D tot T t

theorem localCheckBlock_sound {K A W base T : ℕ}
    (hK : 3 ≤ K) (ht : Matches T A (64 * 2 ^ W) K) (hT : T < 2 ^ (64 * 2 ^ W))
    (hW : 64 * 2 ^ W < 0xffffffffffffffff) (hlub : LocalUB K A base) :
    let S := 64 * 2 ^ W
    let D := swarD W T
    let tot := Nat.mod D 0xffffffffffffffff
    ∀ (qs : List (ℕ × ℕ)), localCheckBlock K A S base D tot T qs = true →
      ∀ e ∈ qs, Nat.primeCounting e.1 ≤ e.2 := by
  intro S D tot qs
  induction qs with
  | nil => intro _ _ h; simp at h
  | cons zu t ih =>
    intro hok e he
    simp only [localCheckBlock, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨⟨hKz, hzK⟩, hA1⟩, hA2⟩, hle⟩, hrest⟩ := hok
    rcases List.mem_cons.mp he with rfl | hmem
    · have hsh : Nat.shiftRight (Nat.add e.1 1) 1 = (e.1 + 1) / 2 := by
        change (e.1 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
      rw [hsh] at hA1 hA2 hle
      change (e.1 + 1) / 2 ≤ A + S at hA2
      change base + rank2 D tot T ((e.1 + 1) / 2 - A) ≤ e.2 at hle
      have hq := localUB_query hK ht hlub hKz (by rw [sq]; exact hzK) hA1 hA2
      have hrk : rank2 D tot T ((e.1 + 1) / 2 - A) = cntBits T ((e.1 + 1) / 2 - A) :=
        rank2_swarD hT hW (by omega) rfl
      rw [hrk] at hle
      exact hq.trans hle
    · exact ih hrest e hmem

def localRunLoop (K S M5 M3 M0F MFF full : ℕ) (pats : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List (ℕ × ℕ)) → Bool
  | _, _, [] => true
  | A, base, qs :: rest =>
      let T := sieveSeg A S pats full
      let D := swar64 M5 M3 M0F MFF T
      let tot := Nat.mod D 0xffffffffffffffff
      localCheckBlock K A S base D tot T qs &&
        localRunLoop K S M5 M3 M0F MFF full pats (Nat.add A S) (Nat.add base tot) rest

def localRunBlocks (K W A0 base0 : ℕ) (PL : List ℕ) (blocks : List (List (ℕ × ℕ))) : Bool :=
  let S := Nat.shiftLeft 64 W
  let pats := primePatsF S PL
  let P64 := periodicF 64 W
  let M5 := Nat.mul 0x5555555555555555 P64
  let M3 := Nat.mul 0x3333333333333333 P64
  let M0F := Nat.mul 0x0f0f0f0f0f0f0f0f P64
  let MFF := Nat.mul 0x00000000000000ff P64
  let full := Nat.sub (Nat.pow 2 S) 1
  localRunLoop K S M5 M3 M0F MFF full pats A0 base0 blocks

theorem localRunBlocks_sound {K W A0 base0 : ℕ} {PL : List ℕ} {blocks : List (List (ℕ × ℕ))}
    (hK : 3 ≤ K) (hPL : PrimeList (K - 1) PL) (hW : 64 * 2 ^ W < 0xffffffffffffffff)
    (hlub : LocalUB K A0 base0)
    (hok : localRunBlocks K W A0 base0 PL blocks = true) :
    ∀ e ∈ blocks.flatten, Nat.primeCounting e.1 ≤ e.2 := by
  have hS : Nat.shiftLeft 64 W = 64 * 2 ^ W := by
    change 64 <<< W = 64 * 2 ^ W; exact Nat.shiftLeft_eq 64 W
  have hv := primePatsF_valid (S := 64 * 2 ^ W) hPL
  have hc := primePatsF_complete (K := K) (S := 64 * 2 ^ W) hK hPL
  unfold localRunBlocks at hok
  rw [hS] at hok
  induction blocks generalizing A0 base0 with
  | nil => intro e he; simp at he
  | cons qs rest ih =>
    simp only [localRunLoop, Bool.and_eq_true] at hok
    have hT_match := sieveSeg_matches (A := A0) (S := 64 * 2 ^ W) (K := K) hK hv hc
    have hT_lt := sieveSeg_lt (A := A0) (S := 64 * 2 ^ W) (L := primePatsF (64 * 2 ^ W) PL)
    have hblk := localCheckBlock_sound hK hT_match hT_lt hW hlub qs hok.1
    have htot := swar64_tot hT_lt hW
    dsimp only at htot
    have hlub' : LocalUB K (A0 + 64 * 2 ^ W) (base0 + Nat.mod
        (swar64 (Nat.mul 0x5555555555555555 (periodicF 64 W)) (Nat.mul 0x3333333333333333 (periodicF 64 W))
          (Nat.mul 0x0f0f0f0f0f0f0f0f (periodicF 64 W)) (Nat.mul 0x00000000000000ff (periodicF 64 W))
          (sieveSeg A0 (64 * 2 ^ W) (primePatsF (64 * 2 ^ W) PL) (Nat.sub (Nat.pow 2 (64 * 2 ^ W)) 1)))
        0xffffffffffffffff) := by
      rw [htot]; exact localUB_step hT_match hlub
    have hrest := ih hlub' hok.2
    intro e he
    rw [List.flatten_cons, List.mem_append] at he
    rcases he with h1 | h2
    · exact hblk e h1
    · exact hrest e h2

def ubChainOK (k : ℕ) (bounds : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, nxt :: rest =>
      let x := Nat.sub (Nat.mul k (Nat.add cur 1322164)) 20868473
      bounds.any (fun e => Nat.beq e.1 x && Nat.ble e.2 nxt) && ubChainOK k bounds nxt rest

private theorem stepFn_mono_local (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    min a (Nat.primeCounting (k * (a + 1322164) - 20868473)) ≤
    min b (Nat.primeCounting (k * (b + 1322164) - 20868473)) := by
  apply min_le_min hab
  exact Nat.monotone_primeCounting (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab _)) _)

private theorem stepFn_iter_mono_local (k n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((fun c : ℕ => min c (Nat.primeCounting (k * (c + 1322164) - 20868473)))^[n]) a ≤
    ((fun c : ℕ => min c (Nat.primeCounting (k * (c + 1322164) - 20868473)))^[n]) b := by
  induction n generalizing a b with
  | zero => exact hab
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (stepFn_mono_local k hab)

theorem ubChain_sound {k : ℕ} {bounds : List (ℕ × ℕ)}
    (hb : ∀ e ∈ bounds, Nat.primeCounting e.1 ≤ e.2) :
    ∀ (cur : ℕ) (steps : List ℕ), ubChainOK k bounds cur steps = true →
      ((fun b : ℕ => min b (Nat.primeCounting (k * (b + 1322164) - 20868473)))^[steps.length]) cur ≤
        steps.foldl (fun _ b => b) cur := by
  intro cur steps
  induction steps generalizing cur with
  | nil => intro _; exact le_rfl
  | cons nxt rest ih =>
    intro hok
    simp only [ubChainOK, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
    obtain ⟨⟨e, he, hex, heu⟩, hrest⟩ := hok
    have hpi : Nat.primeCounting (k * (cur + 1322164) - 20868473) ≤ nxt := by
      have := hb e he; rw [hex] at this; exact this.trans heu
    have h1 : min cur (Nat.primeCounting (k * (cur + 1322164) - 20868473)) ≤ nxt :=
      (min_le_right _ _).trans hpi
    simp only [List.length_cons, List.foldl_cons]
    rw [Function.iterate_succ_apply]
    exact (stepFn_iter_mono_local k rest.length h1).trans (ih nxt hrest)

end CoreSweeps
end

section
open Phase1Cheb CoreTheory CoreSweeps
namespace OeisCerts

def chebChain19 : List (ℕ × ℕ) :=[
  (311071, 1165833359223), (307206, 787641198090), (303169, 539480363258), (299502, 374200413672),
  (295792, 262936048085), (292298, 187048285426), (288860, 134708429182), (285639, 98151482202),
  (282375, 72375025763), (279481, 53942967730), (276338, 40681135211), (273595, 31000086161),
  (270933, 23864742275), (268247, 18563548983), (265861, 14575117818), (263395, 11555427743),
  (261042, 9247589404), (258809, 7467380516), (256772, 6079875195), (254562, 4995126128),
  (252690, 4135731872), (250846, 3450551246), (248838, 2903224236), (247179, 2459904254),
  (245647, 2097917981), (244050, 1801490738), (242266, 1558910566), (240957, 1356702524),
  (239669, 1187401300), (238372, 1045181878), (236983, 925677430), (235825, 824084512),
  (234516, 737962102), (233500, 663880558), (232535, 599859408), (231441, 544723437),
  (230582, 496610661), (229634, 454730252), (228738, 418113982), (227741, 386232774),
  (227009, 358008613), (226291, 332970057), (225604, 310689748), (224964, 290782491),
  (224272, 273048329), (223651, 257158284), (222983, 242969414), (222413, 230194905),
  (221962, 218570181), (221185, 208311399), (220809, 198900568), (220330, 190359809),
  (219904, 182567133), (219546, 175403385), (219170, 168834112), (218774, 162829223),
  (218465, 157279951), (218143, 152163789), (217808, 147460018), (217460, 143149675),
  (217220, 139133772), (216847, 135482109), (216589, 132097915), (216324, 128970280),
  (216189, 126004972), (215912, 123279616), (215627, 120786251), (215481, 118432480),
  (215333, 116213191), (215030, 114209258), (214875, 112329217), (214540, 110665883),
  (214399, 109106209), (214254, 107648545), (214180, 106252127), (214031, 104953826),
  (213955, 103713042), (213800, 102568038), (213721, 101477770), (213642, 100440704),
  (213562, 99455878), (213398, 98562832), (213315, 97719976), (213231, 96926572),
  (213231, 96141472), (213146, 95404729), (213060, 94715726), (212973, 94073902),
  (212885, 93478754), (212885, 92888825), (212796, 92344819), (212706, 91846350),
  (212706, 91351813), (212614, 90902681), (212614, 90456888), (212522, 90055545),
  (212522, 89657005), (212428, 89302944), (212428, 88951191), (212334, 88643140),
  (212334, 88336954), (212334, 88032621), (212238, 87772024), (212238, 87512881),
  (212238, 87255184), (212238, 86998925), (212141, 86785970), (212141, 86574101),
  (212141, 86363313), (212141, 86153599), (212043, 85986892), (212043, 85820954),
  (212043, 85655782), (212043, 85491372), (212043, 85327720), (211944, 85206824),
  (211944, 85086427), (211944, 84966526), (211944, 84847120), (211944, 84728206),
  (211944, 84609782), (211944, 84491846), (211843, 84416870), (211843, 84342166),
  (211843, 84267732), (211843, 84193568), (211843, 84119672), (211843, 84046044),
  (211843, 83972683), (211843, 83899587), (211843, 83826756), (211843, 83754189),
  (211843, 83681885), (211843, 83609842), (211741, 83580551), (211741, 83551351),
  (211741, 83522242), (211741, 83493224), (211741, 83464296), (211741, 83435458)
]
def chebChain20 : List (ℕ × ℕ) :=[
  (311581, 1225112513769), (308252, 868189602880), (304579, 622943857790), (301429, 451819377304),
  (298208, 331375873233), (295121, 245678424440), (292158, 184061601900), (289219, 139354294387),
  (286535, 106533265141), (283641, 82306362561), (281158, 64173116678), (278708, 50492603559),
  (276183, 40106673149), (274021, 32118838041), (271776, 25943289655), (269482, 21141073184),
  (267593, 17354594981), (265618, 14356806160), (263703, 11966866121), (261835, 10049077054),
  (260158, 8495452712), (258562, 7228354211), (256922, 6191287724), (255231, 5339758196),
  (253827, 4632003989), (252466, 4040737052), (251115, 3544808128), (249840, 3126376898),
  (248379, 2774338046), (247272, 2473503652), (246191, 2215454522), (245067, 1993882846),
  (244050, 1802328444), (243059, 1636160025), (241832, 1493232234), (241041, 1367499686),
  (240154, 1257224673), (239364, 1159862888), (238603, 1073640064), (237892, 996961799),
  (237119, 928944484), (236421, 868266826), (235669, 814287325), (234900, 766304150),
  (234356, 722921401), (233767, 683813869), (233223, 648420619), (232738, 616218749),
  (232222, 586996136), (231784, 560282041), (231323, 535915619), (230836, 513756898),
  (230452, 493387957), (230052, 474703142), (229634, 457610000), (229344, 441728495),
  (228893, 427290780), (228403, 414266084), (228117, 402176222), (227817, 390987833),
  (227584, 380527597), (227343, 370767454), (227094, 361681312), (226836, 353246669),
  (226659, 345298579), (226385, 337965257), (226197, 331082785), (226004, 324637505),
  (225807, 318615270), (225706, 312857157), (225501, 307501963), (225290, 302541033),
  (225183, 297813480), (224964, 293464451), (224853, 289333246), (224740, 285415079),
  (224625, 281705460), (224509, 278198888), (224272, 275044981), (224272, 271930041),
  (224151, 269006302), (224029, 266269544), (223904, 263718355), (223778, 261349096),
  (223651, 259158455), (223651, 256988557), (223521, 254995192), (223521, 253019494),
  (223389, 251217441), (223256, 249586643), (223256, 247968279), (223120, 246520312),
  (223120, 245082463), (223120, 243654661), (222983, 242393492), (222983, 241140325),
  (222844, 240052620), (222844, 238971108), (222844, 237895753), (222702, 236985478),
  (222702, 236079778), (222702, 235178630), (222702, 234282011), (222558, 233548864),
  (222558, 232818905), (222558, 232092120), (222558, 231368495), (222558, 230648016),
  (222413, 230088477), (222413, 229530988), (222413, 228975542), (222413, 228422132),
  (222413, 227870750), (222265, 227480745), (222265, 227091897), (222265, 226704202),
  (222265, 226317657), (222265, 225932259), (222265, 225548004), (222265, 225164889),
  (222265, 224782910), (222265, 224402064), (222114, 224182690), (222114, 223963810),
  (222114, 223745423), (222114, 223527528), (222114, 223310124), (222114, 223093210),
  (222114, 222876784), (222114, 222660846), (222114, 222445394), (222114, 222230428),
  (222114, 222015946), (222114, 221801947), (222114, 221588430), (222114, 221375394),
  (222114, 221162838), (221962, 221110067), (221962, 221057377), (221962, 221004768)
]

def Q140 : List (ℕ × ℕ) :=[
  (4425670167, 33263), (4194915727, 32384), (3985839247, 31567), (3796088547, 30806),
  (3623549107, 30098), (3466345747, 29438), (3322878827, 28822), (3191735707, 28248),
  (3071675227, 27711), (2961588447, 27210), (2860495107, 26742), (2767532287, 26304),
  (2681910427, 25894), (2602980807, 25510), (2530120907, 25150), (2462749687, 24813),
  (2400393407, 24497), (2342634407, 24200), (2289077727, 23922), (2239367727, 23661),
  (2193151527, 23416), (2150174407, 23185), (2110166067, 22968), (2072903267, 22765),
  (2038145927, 22573), (2005723407, 22393), (1975449527, 22223), (1947151427, 22063),
  (1920686227, 21913), (1895923707, 21771), (1872746327, 21638), (1851038067, 21512),
  (1830699787, 21393), (1811633847, 21282), (1793755267, 21176), (1776969987, 21077),
  (1761203127, 20983), (1746394267, 20895), (1732478047, 20812), (1719396767, 20733),
  (1707098787, 20659), (1695525827, 20588), (1684632507, 20522), (1674377707, 20460),
  (1664718707, 20400), (1655619967, 20345), (1647050307, 20292), (1638982987, 20242),
  (1631384427, 20195), (1624213467, 20151), (1617449307, 20109), (1611072027, 20069),
  (1605055007, 20032), (1599384527, 19996), (1594030067, 19963), (1589526345, 19934),
  (1588977667, 19931), (1584209567, 19901), (1579712347, 19873), (1575459847, 19846),
  (1571438987, 19821), (1567642247, 19797), (1564060347, 19774), (1560676907, 19753),
  (1557486947, 19733), (1554473227, 19713), (1551626527, 19695), (1548937027, 19678),
  (1546390427, 19662), (1543984367, 19647), (1541706227, 19632), (1539552907, 19619),
  (1537518167, 19606), (1535597267, 19593), (1533780127, 19582), (1532063807, 19571),
  (1530441647, 19560), (1528913187, 19551), (1527461247, 19541), (1526086167, 19533),
  (1524784887, 19524), (1523554827, 19516), (1504448544, 19394), (1501934087, 19377),
  (1428056422, 18895), (1359270836, 18434), (1297213872, 18008), (1241071551, 17614),
  (1190178778, 17249), (1143962893, 16911), (1101898489, 16597), (1063568440, 16306),
  (1028543650, 16035), (996510904, 15784), (967155676, 15550), (940216735, 15331),
  (915452914, 15128), (892675828, 14939), (871680638, 14762), (852325414, 14597),
  (834455078, 14443), (817935034, 14300), (802651415, 14166), (788488188, 14040),
  (775350809, 13923), (763163696, 13813), (751847980, 13710), (741329637, 13614),
  (731557785, 13524), (722462029, 13439), (713995363, 13360), (706108273, 13286),
  (698755425, 13217), (691898078, 13152), (685500018, 13091), (679519008, 13034),
  (673934965, 12980), (668720871, 12930), (663847086, 12883), (659291855, 12838),
  (655027514, 12797), (651035063, 12758), (647298751, 12721), (643798077, 12687),
  (640518696, 12654), (637448676, 12624), (634573178, 12595), (631873487, 12569),
  (629347893, 12543), (626979904, 12520), (624754358, 12498), (622667740, 12477),
  (620708194, 12457), (618871787, 12439), (617146644, 12421), (615531055, 12405),
  (614018674, 12390), (612597227, 12375), (611262838, 12362), (590240554, 12147)
]
def xs140 : List ℕ := Q140.map Prod.fst
def p2Vals140 : List ℕ :=[
  163319627, 154443726, 146438392, 139179818, 132613461, 126559607, 121085114, 116053081,
  111462749, 107282918, 103444997, 99913778, 96678050, 93666344, 90935508, 88370677,
  86002716, 83812697, 81818726, 79930382, 78215603, 76584620, 75081531, 73695353,
  72406485, 71192313, 70042991, 68999132, 68003786, 67070039, 66223566, 65430317,
  64661872, 63940298, 63258922, 62618281, 62032150, 61469579, 60953125, 60452053,
  60001445, 59555034, 59151046, 58772205, 58401237, 58064275, 57760663, 57453771,
  57178581, 56925154, 56676932, 56437702, 56213889, 56005810, 55803966, 55637898,
  55616112, 55433499, 55264024, 55106325, 54959986, 54820785, 54688855, 54562880,
  54451499, 54337936, 54233656, 54127322, 54036875, 53943459, 53865522, 53783927,
  53702267, 53628399, 53565300, 53498069, 53437565, 53372848, 53318216, 53269736,
  53227519, 53176000, 52471640, 52382466, 49658556, 47108986, 44819685, 42759854,
  40888365, 39201947, 37644798, 36243931, 34940196, 33787043, 32713476, 31732479,
  30843562, 30023469, 29269666, 28572537, 27932416, 27322023, 26768979, 26263273,
  25793065, 25342538, 24941899, 24571706, 24228102, 23898152, 23596033, 23307138,
  23050810, 22802234, 22571131, 22358011, 22159778, 21970983, 21800236, 21637202,
  21480740, 21337636, 21207717, 21087421, 20966654, 20859650, 20759064, 20658628,
  20566118, 20488658, 20410529, 20334248, 20261708, 20200593, 20137706, 20083187,
  20027035, 19978532, 19932926, 19202544
]
def phiStage1 : List (ℕ × ℕ) :=[
  (19454951, 54326606), (19454951, 54100586), (19454951, 53867000), (19454951, 53627832),
  (19454951, 53379623), (19454951, 53131524), (19454951, 52882316), (19454951, 52632784),
  (19454951, 52382750), (19454951, 52133994), (19454951, 51888440), (19454951, 51648094),
  (19454951, 51414807), (19454951, 51185688), (19454951, 50959017), (19454951, 50739130),
  (19454951, 50535133), (19454951, 50335464), (19454951, 50140493), (19454951, 49950869),
  (19454951, 49771826), (19454951, 49601128), (19454951, 49434914), (19454951, 49277819),
  (19454951, 49129770), (19454951, 48986702), (19454951, 48848759), (19454951, 48717814),
  (19454951, 48594083), (19454951, 48474264), (19454951, 48360457), (19454951, 48253574),
  (19454951, 48150320), (19454951, 48052316), (19454951, 47959813), (19454951, 47871315),
  (19454951, 47787004), (19454951, 47705937), (19454951, 47629710), (19454951, 47556648),
  (19454951, 47486075), (19454951, 47419009), (19454951, 47355883), (19454951, 47296473),
  (19454951, 47240164), (19454951, 47186552), (19454951, 47135312), (19454951, 47086896),
  (19454951, 47041258), (19454951, 46998165), (19454951, 46957551), (19454951, 46918674),
  (19454951, 46881143), (19454951, 46845913), (19454951, 46812634), (19454951, 46784451),
  (19454951, 46780965), (19454951, 46750514), (19454951, 46721529), (19454951, 46694069),
  (19454951, 46667843), (19454951, 46642920), (19454951, 46619349), (19454951, 46597085),
  (19454951, 46576189), (19454951, 46556359), (19454951, 46537671), (19454951, 46519998),
  (19454951, 46503258), (19454951, 46487473), (19454951, 46472464), (19454951, 46458343),
  (19454951, 46444927), (19454951, 46432316), (19454951, 46420369), (19454951, 46409100),
  (19454951, 46398458), (19454951, 46388415), (19454951, 46378853), (19454951, 46369665),
  (19454951, 46361013), (19454951, 46352746), (19454951, 46225141), (19454951, 46208372),
  (19454951, 45699035), (19454951, 45177649), (19454951, 44683368), (19454951, 44200426),
  (19454951, 43738918), (19445911, 43294573), (19418524, 42870149), (19377847, 42465024),
  (19326233, 42077016), (19268230, 41707550), (19205492, 41358409), (19140269, 41024685),
  (19074711, 40703095), (19006982, 40396693), (18938633, 40108622), (18869879, 39841986),
  (18801093, 39589876), (18734802, 39346997), (18671433, 39113649), (18609473, 38893717),
  (18548999, 38689724), (18490038, 38496653), (18433231, 38314460), (18378991, 38143565),
  (18327412, 37982503), (18278523, 37829241), (18232027, 37683858), (18187586, 37546059),
  (18144887, 37415115), (18104951, 37290559), (18066288, 37174329), (18029383, 37065364),
  (17994252, 36961965), (17960145, 36865431), (17928131, 36775175), (17897990, 36690761),
  (17869304, 36610488), (17842566, 36534381), (17817342, 36462512), (17792978, 36395093),
  (17769812, 36331951), (17748031, 36271763), (17727423, 36215483), (17707827, 36162544),
  (17689477, 36113093), (17671894, 36066689), (17655113, 36023109), (17639443, 35982230),
  (17624464, 35943828), (17610464, 35907862), (17597221, 35873961), (17584893, 35841801),
  (17573168, 35811702), (17562071, 35783422), (17551716, 35756858), (17383438, 35321658)
]
def phiStage2 : List (ℕ × ℕ) :=[
  (78228850, 171663110), (77954838, 169209040), (77578268, 166824223), (77132808, 164539106),
  (76648197, 162298954), (76119256, 160153084), (75551379, 158141238), (74985407, 156160858),
  (74407014, 154291079), (73824688, 152513701), (73257155, 150813489), (72698865, 149162091),
  (72142974, 147593155), (71596510, 146117016), (71063617, 144703806), (70537392, 143382006),
  (70029266, 142107326), (69535263, 140908549), (69060931, 139755904), (68608001, 138666049),
  (68183923, 137629990), (67776738, 136647300), (67392315, 135705007), (67021651, 134817838),
  (66668422, 133965902), (66331128, 133144700), (66011223, 132362966), (65709993, 131611112),
  (65418787, 130903399), (65129694, 130241328), (64847869, 129611988), (64579918, 129008995),
  (64324112, 128438687), (64081518, 127897052), (63848219, 127389203), (63628617, 126903555),
  (63421130, 126445857), (63221658, 126015906), (63033462, 125605343), (62856750, 125206798),
  (62688641, 124831883), (62529581, 124472651), (62379892, 124131563), (62237312, 123807951),
  (62102292, 123503123), (61973105, 123215006), (61851232, 122937334), (61736655, 122675493),
  (61628891, 122425552), (61525367, 122189645), (61427757, 121967159), (61332456, 121757404),
  (61240110, 121559417), (61152013, 121372913), (61068833, 121196835), (60998634, 121048678),
  (60989998, 121030615), (60914656, 120873754), (60843728, 120725002), (60776668, 120582753),
  (60713244, 120448293), (60653264, 120321329), (60596525, 120201513), (60542342, 120088304),
  (60491153, 119981689), (60442804, 119879705), (60397314, 119782481), (60354023, 119690601),
  (60313200, 119603589), (60274652, 119521424), (60238102, 119443540), (60203677, 119370013),
  (60170655, 119300464), (60139376, 119234849), (60109802, 119172759), (60081827, 119114130),
  (60055340, 119058304), (60030454, 119004676), (60006781, 118953759), (59984403, 118905553),
  (59963092, 118859905), (59943115, 118816715), (59631825, 118146564), (59590285, 118058397),
  (58337449, 115408272), (57121178, 112822461), (55994209, 110370380), (54923551, 108066020),
  (53928405, 105786253), (52913922, 103648563), (51878415, 101657202), (50896299, 99740825),
  (49922794, 97907574), (49020293, 96172441), (48168204, 94499393), (47309278, 92945057),
  (46501532, 91498504), (45756712, 90073648), (45063540, 88681607), (44421132, 87369850),
  (43828195, 86097317), (43266811, 84898514), (42700967, 83789430), (42165206, 82761640),
  (41667247, 81796231), (41205541, 80863011), (40772542, 79976710), (40361881, 79149836),
  (39980285, 78356914), (39622817, 77618811), (39286746, 76931767), (38973634, 76291694),
  (38680789, 75695059), (38403755, 75138585), (38126494, 74619378), (37864339, 74134045),
  (37618481, 73678663), (37388773, 73246930), (37174211, 72833755), (36973683, 72442230),
  (36783407, 72075706), (36604798, 71732538), (36437821, 71405394), (36281290, 71096947),
  (36134529, 70808066), (35997304, 70537547), (35868734, 70284269), (35746785, 70046371),
  (35632115, 69823871), (35524536, 69615240), (35423131, 69419191), (35326776, 69235347),
  (35236268, 69062693), (35151425, 68900916), (35071719, 68748960), (34996959, 68606609),
  (34927155, 68473357), (34861492, 68348128), (34799932, 68230569), (33829078, 66317919)
]
def phiStage3 : List (ℕ × ℕ) :=[
  (178534521, 351320100), (174459609, 342925321), (170644749, 334856100), (167016959, 327258431),
  (163629462, 319795905), (160236108, 312536518), (156726943, 305817564), (153326908, 299272301),
  (149938622, 292964893), (146771068, 286958766), (143682237, 281133003), (140629777, 275757196),
  (137793999, 270472619), (135154831, 265234662), (132707754, 260231049), (130414750, 255344728),
  (128101289, 250819927), (125889360, 246616060), (123838673, 242557341), (121905639, 238664024),
  (120081594, 234948249), (118369202, 231460881), (116765708, 228214384), (115244026, 225190738),
  (113714540, 222370324), (112274787, 219706069), (110930352, 217119983), (109654170, 214681056),
  (108460721, 212349477), (107341222, 210168024), (106277638, 208126142), (105266591, 206213731),
  (104319663, 204421959), (103431957, 202712667), (102599906, 201087613), (101818701, 199543391),
  (101084742, 198046919), (100393559, 196632059), (99734674, 195302513), (99111828, 194052761),
  (98519696, 192877749), (97962273, 191772084), (97437735, 190731325), (96943975, 189751595),
  (96478783, 188811105), (96040798, 187923549), (95626731, 187087620), (95231281, 186300737),
  (94859005, 185559526), (94507499, 184860009), (94176050, 184177925), (93863533, 183531145),
  (93568608, 182920819), (93290793, 182345728), (93024870, 181802714), (92799849, 181345925),
  (92772541, 181290262), (92534493, 180806652), (92310150, 180350563), (92098045, 179919244),
  (91897343, 179511451), (91707838, 179126403), (91528993, 178763092), (91360235, 178419887),
  (91201002, 178096429), (91050611, 177790738), (90908703, 177502053), (90774385, 177229278),
  (90647262, 176965672), (90527214, 176711898), (90413484, 176471526), (90306158, 176244421),
  (90204641, 176029748), (90108802, 175827122), (90018225, 175635433), (89932527, 175454387),
  (89851510, 175283304), (89775335, 175122054), (89702844, 174968905), (89634249, 174823880),
  (89569212, 174686609), (89507971, 174556810), (88554885, 172541380), (88429501, 172276168),
  (84745121, 164272647), (81238631, 156494523), (77848022, 149349817), (74505372, 142886082),
  (71445870, 137026743), (68668859, 131705801), (66141308, 126862870), (63839179, 122449820),
  (61735775, 118417379), (59812645, 114729364), (58050406, 111349664), (56433466, 108248039),
  (54947140, 105397006), (53580429, 102774590), (52320506, 100357349), (51159178, 98128880),
  (50087215, 96071460), (49096160, 94169464), (48179632, 92409817), (47330364, 90779154),
  (46542448, 89266592), (45811680, 87863474), (45133198, 86560646), (44502251, 85349594),
  (43916639, 84224578), (43371151, 83177357), (42863608, 82202574), (42390794, 81294461),
  (41950088, 80447941), (41539126, 79658422), (41155799, 78921776), (40797308, 78233180),
  (40462669, 77590257), (40150061, 76989961), (39857959, 76428806), (39584981, 75904342),
  (39329402, 75413368), (39090153, 74953684), (38866303, 74523561), (38656612, 74120478),
  (38459981, 73742948), (38276080, 73389434), (38103870, 73058423), (37941927, 72747542),
  (37790712, 72456767), (37648877, 72184122), (37515453, 71927910), (37390469, 71687658),
  (37273069, 71462028), (37163021, 71250609), (37059688, 71052014), (36962742, 70865991),
  (36872218, 70691852), (36787095, 70528198), (36707154, 70374567), (35448030, 67954196)
]
def phiStage4 : List (ℕ × ℕ) :=[
  (266763274, 509527373), (252803685, 482960909), (240157097, 458890234), (228681824, 437044403),
  (218249832, 417180167), (208746047, 399081555), (200074069, 382564318), (192148429, 367465964),
  (184893711, 353643484), (178242713, 340969290), (172136054, 329330506), (166521194, 318627703),
  (161350425, 308770146), (156584418, 299683035), (152186325, 291294727), (148119521, 283538304),
  (144356000, 276359243), (140870396, 269709478), (137638759, 263543513), (134639892, 257820387),
  (131851682, 252499520), (129259304, 247551581), (126846115, 242945406), (124598811, 238655392),
  (122502477, 234653754), (120547560, 230920960), (118722212, 227435515), (117016213, 224177623),
  (115420885, 221130601), (113928244, 218279736), (112531155, 215611291), (111222640, 213112033),
  (109996919, 210770450), (108847816, 208575372), (107770646, 206517053), (106759377, 204584484),
  (105809274, 202769283), (104917186, 201064321), (104078766, 199462154), (103290838, 197956141),
  (102550173, 196540211), (101853007, 195207832), (101196853, 193953675), (100579289, 192773051),
  (99997433, 191661003), (99449550, 190613448), (98933182, 189626821), (98447337, 188698073),
  (97989828, 187823243), (97557962, 186997625), (97150695, 186218866), (96766725, 185484660),
  (96404329, 184791847), (96062945, 184139019), (95740630, 183522601), (95469239, 183004071),
  (95436257, 182940887), (95149059, 182391909), (94878376, 181874169), (94622446, 181384551),
  (94380303, 180921636), (94151682, 180484540), (93935904, 180072124), (93732273, 179682535),
  (93540164, 179315347), (93358749, 178968341), (93187506, 178640630), (93025468, 178330985),
  (92872045, 178037784), (92727249, 177760806), (92590053, 177498464), (92460499, 177250591),
  (92338027, 177016296), (92222386, 176795145), (92113102, 176585930), (92009724, 176388333),
  (91911972, 176201606), (91820049, 176025616), (91732570, 175858464), (91649841, 175700178),
  (91571399, 175550358), (91497489, 175408697), (90347514, 173209006), (90196241, 172919545),
  (85750527, 164413878), (81612420, 156494523), (77880719, 149349817), (74505372, 142886082),
  (71445870, 137026743), (68668859, 131705801), (66141308, 126862870), (63839179, 122449820),
  (61735775, 118417379), (59812645, 114729364), (58050406, 111349664), (56433466, 108248039),
  (54947140, 105397006), (53580429, 102774590), (52320506, 100357349), (51159178, 98128880),
  (50087215, 96071460), (49096160, 94169464), (48179632, 92409817), (47330364, 90779154),
  (46542448, 89266592), (45811680, 87863474), (45133198, 86560646), (44502251, 85349594),
  (43916639, 84224578), (43371151, 83177357), (42863608, 82202574), (42390794, 81294461),
  (41950088, 80447941), (41539126, 79658422), (41155799, 78921776), (40797308, 78233180),
  (40462669, 77590257), (40150061, 76989961), (39857959, 76428806), (39584981, 75904342),
  (39329402, 75413368), (39090153, 74953684), (38866303, 74523561), (38656612, 74120478),
  (38459981, 73742948), (38276080, 73389434), (38103870, 73058423), (37941927, 72747542),
  (37790712, 72456767), (37648877, 72184122), (37515453, 71927910), (37390469, 71687658),
  (37273069, 71462028), (37163021, 71250609), (37059688, 71052014), (36962742, 70865991),
  (36872218, 70691852), (36787095, 70528198), (36707154, 70374567), (35448030, 67954196)
]
def us140 : List ℕ :=[
  209467046, 199013222, 189525687, 180898715, 173038547, 165865201, 159308045, 153305021,
  147800682, 142746015, 138097874, 133816781, 129870300, 126227305, 122858744, 119740930,
  116852980, 114175146, 111689646, 109378836, 107229980, 105229563, 103366423, 101628556,
  100007430, 98493736, 97078831, 95755571, 94517445, 93358576, 92273163, 91256249,
  90302952, 89409023, 88569759, 87781416, 87040973, 86345162, 85691098, 85076199,
  84497551, 83952885, 83440145, 82957195, 82502258, 82073775, 81670409, 81290481,
  80931933, 80593725, 80274861, 79974010, 79690486, 79422763, 79170143, 78957679,
  78931738, 78706877, 78494252, 78293209, 78103372, 77924277, 77755105, 77595607,
  77444921, 77302586, 77168111, 77040781, 76920478, 76806571, 76698905, 76597168,
  76501123, 76410266, 76324450, 76243342, 76166919, 76094322, 76025568, 75960504,
  75899001, 75840772, 74937041, 74817962, 71316747, 68050591, 65095732, 62417165,
  59984750, 57770834, 55753463, 53910053, 52224119, 50679107, 49261268, 47957909,
  46759115, 45654105, 44635409, 43694865, 42825389, 42020988, 41275555, 40584114,
  39942687, 39347123, 38793526, 38279218, 37800494, 37354880, 36939770, 36552778,
  36191865, 35855125, 35540335, 35246438, 34972012, 34715497, 34475748, 34251309,
  34041180, 33844532, 33660286, 33487687, 33326107, 33174765, 33032676, 32899750,
  32775119, 32657985, 32548163, 32445029, 32348376, 32257579, 32172548, 32092949,
  32018136, 31947905, 31881789, 30841468
]

def p2Chain19 : List ℕ :=[
  78957679, 74937041, 71316747, 68050591, 65095732, 62417165, 59984750, 57770834,
  55753463, 53910053, 52224119, 50679107, 49261268, 47957909, 46759115, 45654105,
  44635409, 43694865, 42825389, 42020988, 41275555, 40584114, 39942687, 39347123,
  38793526, 38279218, 37800494, 37354880, 36939770, 36552778, 36191865, 35855125,
  35540335, 35246438, 34972012, 34715497, 34475748, 34251309, 34041180, 33844532,
  33660286, 33487687, 33326107, 33174765, 33032676, 32899750, 32775119, 32657985,
  32548163, 32445029, 32348376, 32257579, 32172548, 32092949, 32018136, 31947905,
  31881789
]
def p2Chain20 : List ℕ :=[
  209467046, 199013222, 189525687, 180898715, 173038547, 165865201, 159308045, 153305021,
  147800682, 142746015, 138097874, 133816781, 129870300, 126227305, 122858744, 119740930,
  116852980, 114175146, 111689646, 109378836, 107229980, 105229563, 103366423, 101628556,
  100007430, 98493736, 97078831, 95755571, 94517445, 93358576, 92273163, 91256249,
  90302952, 89409023, 88569759, 87781416, 87040973, 86345162, 85691098, 85076199,
  84497551, 83952885, 83440145, 82957195, 82502258, 82073775, 81670409, 81290481,
  80931933, 80593725, 80274861, 79974010, 79690486, 79422763, 79170143, 78931738,
  78706877, 78494252, 78293209, 78103372, 77924277, 77755105, 77595607, 77444921,
  77302586, 77168111, 77040781, 76920478, 76806571, 76698905, 76597168, 76501123,
  76410266, 76324450, 76243342, 76166919, 76094322, 76025568, 75960504, 75899001,
  75840772
]
def p3Chain19 : List ℕ :=[
  31819772, 31761616, 31706969, 31655645, 31607488, 31562429, 31519929, 31479865,
  31442089, 31406613, 31373227, 31341838, 31312222, 31284485, 31258443, 31233927,
  31210987, 31189573, 31169337, 31150351, 31132441, 31115474, 31099406, 31084237,
  31070012, 31056611, 31043982, 31032161, 31020855, 31010217, 31000251, 30990803,
  30982100, 30973894, 30966232, 30959044, 30952341, 30946017, 30940117, 30934485,
  30929243, 30924322, 30919692, 30915261, 30911036, 30907089, 30903358, 30899880,
  30896567, 30893481, 30890557, 30887814, 30885235, 30882779, 30880472, 30878298,
  30876242, 30874260, 30872364, 30870540, 30868825, 30867260, 30865794, 30864385,
  30863054, 30861807, 30860664, 30859581, 30858558, 30857599, 30856680, 30855786,
  30854937, 30854137, 30853360, 30852620, 30851894, 30851223, 30850600, 30850044,
  30849540, 30849059, 30848594, 30848178, 30847767, 30847381, 30847040, 30846719,
  30846441, 30846179, 30845941, 30845735, 30845549, 30845369, 30845196, 30845028,
  30844865, 30844715, 30844578, 30844437, 30844302, 30844180, 30844058, 30843937,
  30843823, 30843703, 30843578, 30843457, 30843337, 30843208, 30843098, 30842991,
  30842885, 30842791, 30842690, 30842604, 30842517, 30842438, 30842358, 30842284,
  30842210, 30842139, 30842071, 30842011, 30841960, 30841920, 30841879, 30841844,
  30841811, 30841785, 30841760, 30841731, 30841707, 30841684, 30841658, 30841636,
  30841617, 30841604, 30841587, 30841570, 30841552, 30841534, 30841525, 30841514,
  30841506, 30841498, 30841491, 30841484, 30841480, 30841475, 30841473, 30841472,
  30841471, 30841469, 30841468
]
def p3Chain20 : List ℕ :=[
  75785737, 75733612, 75684367, 75637825, 75593553, 75551762, 75512326, 75474869,
  75439397, 75405729, 75373904, 75343909, 75315471, 75288544, 75263149, 75239099,
  75216538, 75195221, 75175076, 75156221, 75138477, 75121549, 75105432, 75090170,
  75075735, 75062072, 75049177, 75036988, 75025505, 75014622, 75004314, 74994505,
  74985185, 74976341, 74967905, 74959862, 74952310, 74945153, 74938433, 74931980,
  74925829, 74919936, 74914265, 74908981, 74903978, 74899209, 74894713, 74890488,
  74886513, 74882770, 74879221, 74875842, 74872646, 74869590, 74866721, 74864017,
  74861508, 74859105, 74856822, 74854646, 74852608, 74850686, 74848875, 74847170,
  74845524, 74843991, 74842562, 74841175, 74839880, 74838599, 74837401, 74836301,
  74835258, 74834267, 74833326, 74832417, 74831555, 74830778, 74830069, 74829423,
  74828817, 74828253, 74827732, 74827247, 74826781, 74826327, 74825902, 74825488,
  74825092, 74824720, 74824377, 74824043, 74823725, 74823426, 74823147, 74822878,
  74822611, 74822354, 74822113, 74821908, 74821708, 74821528, 74821361, 74821214,
  74821057, 74820916, 74820772, 74820621, 74820479, 74820343, 74820210, 74820097,
  74819988, 74819891, 74819793, 74819702, 74819614, 74819536, 74819468, 74819398,
  74819330, 74819272, 74819213, 74819173, 74819130, 74819086, 74819053, 74819019,
  74818975, 74818932, 74818888, 74818847, 74818815, 74818784, 74818748, 74818712,
  74818676, 74818646, 74818622, 74818587, 74818554, 74818517, 74818477, 74818430,
  74818379, 74818328, 74818279, 74818237, 74818201, 74818166, 74818141, 74818118,
  74818093, 74818069, 74818047, 74818030, 74818018, 74818009, 74817997, 74817984,
  74817978, 74817973, 74817971, 74817968, 74817964, 74817962
]

def blocks19 : List (List (ℕ × ℕ)) := [
  [(590760318, 30867260), (590730583, 30865794), (590702729, 30864385), (590675958, 30863054), (590650669, 30861807), (590626976, 30860664), (590605259, 30859581), (590584682, 30858558), (590565245, 30857599), (590547024, 30856680), (590529563, 30855786), (590512577, 30854937), (590496446, 30854137), (590481246, 30853360), (590466483, 30852620), (590452423, 30851894), (590438629, 30851223), (590425880, 30850600), (590414043, 30850044), (590403479, 30849540), (590393903, 30849059), (590384764, 30848594), (590375929, 30848178), (590368025, 30847767), (590360216, 30847381), (590352882, 30847040), (590346403, 30846719), (590340304, 30846441), (590335022, 30846179), (590330044, 30845941), (590325522, 30845735), (590321608, 30845549), (590318074, 30845369), (590314654, 30845196), (590311367, 30845028), (590308175, 30844865), (590305078, 30844715), (590302228, 30844578), (590299625, 30844437), (590296946, 30844302), (590294381, 30844180), (590292063, 30844058), (590289745, 30843937), (590287446, 30843823), (590285280, 30843703), (590283000, 30843578), (590280625, 30843457), (590278326, 30843337), (590276046, 30843208), (590273595, 30843098), (590271505, 30842991), (590269472, 30842885), (590267458, 30842791), (590265672, 30842690), (590263753, 30842604), (590262119, 30842517), (590260466, 30842438), (590258965, 30842358), (590257445, 30842284), (590256039, 30842210), (590254633, 30842139), (590253284, 30842071), (590251992, 30842011), (590250852, 30841960), (590249883, 30841920), (590249123, 30841879), (590248344, 30841844), (590247679, 30841811), (590247052, 30841785), (590246558, 30841760), (590246083, 30841731), (590245532, 30841707), (590245076, 30841684), (590244639, 30841658), (590244145, 30841636), (590243727, 30841617), (590243366, 30841604), (590243119, 30841587), (590242796, 30841570), (590242473, 30841552), (590242131, 30841534), (590241789, 30841525), (590241618, 30841514), (590241409, 30841506), (590241257, 30841498), (590241105, 30841491), (590240972, 30841484), (590240839, 30841480), (590240763, 30841475), (590240668, 30841473), (590240630, 30841472), (590240611, 30841471), (590240592, 30841469), (590240554, 30841468)],
  [(591287416, 30893481), (591228782, 30890557), (591173226, 30887814), (591121109, 30885235), (591072108, 30882779), (591025444, 30880472), (590981611, 30878298), (590940305, 30876242), (590901241, 30874260), (590863583, 30872364), (590827559, 30870540), (590792903, 30868825)],
  [(591726791, 30915261), (591642602, 30911036), (591562327, 30907089), (591487334, 30903358), (591416445, 30899880), (591350363, 30896567)],
  [(592226966, 30940117), (592114866, 30934485), (592007858, 30929243), (591908260, 30924322), (591814761, 30919692)],
  [(592756629, 30966232), (592611051, 30959044), (592474479, 30952341), (592347122, 30946017)],
  [(593257412, 30990803), (593077900, 30982100), (592912543, 30973894)],
  [(593863702, 31020855), (593648888, 31010217), (593446766, 31000251)],
  [(594328252, 31043982), (594088301, 31032161)],
  [(594853146, 31070012), (594582871, 31056611)],
  [(595446649, 31099406), (595141357, 31084237)],
  [(595769022, 31115474)],
  [(596470046, 31150351), (596109312, 31132441)],
  [(596854530, 31169337)],
  [(597261396, 31189573)],
  [(597697256, 31210987)],
  [(598163060, 31233927)],
  [(598657858, 31258443)],
  [(599184861, 31284485)],
  [(599747565, 31312222)],
  [(600343956, 31341838)],
  [(600978290, 31373227)],
  [(601652334, 31406613)],
  [],
  [(602370078, 31442089)],
  [(603131294, 31479865)],
  [],
  [(603938794, 31519929)],
  [(604794915, 31562429)],
  [],
  [(605709898, 31607488)],
  [],
  [(606685054, 31655645)],
  [],
  [(607723347, 31706969)],
  [],
  [(608828311, 31761616)],
  [],
  [(610006634, 31819772)]
]
def blocks20 : List (List (ℕ × ℕ)) := [
  [(1502454627, 74842562), (1502426047, 74841175), (1502398307, 74839880), (1502372407, 74838599), (1502346787, 74837401), (1502322827, 74836301), (1502300827, 74835258), (1502279967, 74834267), (1502260147, 74833326), (1502241327, 74832417), (1502223147, 74831555), (1502205907, 74830778), (1502190367, 74830069), (1502176187, 74829423), (1502163267, 74828817), (1502151147, 74828253), (1502139867, 74827732), (1502129447, 74827247), (1502119747, 74826781), (1502110427, 74826327), (1502101347, 74825902), (1502092847, 74825488), (1502084567, 74825092), (1502076647, 74824720), (1502069207, 74824377), (1502062347, 74824043), (1502055667, 74823725), (1502049307, 74823426), (1502043327, 74823147), (1502037747, 74822878), (1502032367, 74822611), (1502027027, 74822354), (1502021887, 74822113), (1502017067, 74821908), (1502012967, 74821708), (1502008967, 74821528), (1502005367, 74821361), (1502002027, 74821214), (1501999087, 74821057), (1501995947, 74820916), (1501993127, 74820772), (1501990247, 74820621), (1501987227, 74820479), (1501984387, 74820343), (1501981667, 74820210), (1501979007, 74820097), (1501976747, 74819988), (1501974567, 74819891), (1501972627, 74819793), (1501970667, 74819702), (1501968847, 74819614), (1501967087, 74819536), (1501965527, 74819468), (1501964167, 74819398), (1501962767, 74819330), (1501961407, 74819272), (1501960247, 74819213), (1501959067, 74819173), (1501958267, 74819130), (1501957407, 74819086), (1501956527, 74819053), (1501955867, 74819019), (1501955187, 74818975), (1501954307, 74818932), (1501953447, 74818888), (1501952567, 74818847), (1501951747, 74818815), (1501951107, 74818784), (1501950487, 74818748), (1501949767, 74818712), (1501949047, 74818676), (1501948327, 74818646), (1501947727, 74818622), (1501947247, 74818587), (1501946547, 74818554), (1501945887, 74818517), (1501945147, 74818477), (1501944347, 74818430), (1501943407, 74818379), (1501942387, 74818328), (1501941367, 74818279), (1501940387, 74818237), (1501939547, 74818201), (1501938827, 74818166), (1501938127, 74818141), (1501937627, 74818118), (1501937167, 74818093), (1501936667, 74818069), (1501936187, 74818047), (1501935747, 74818030), (1501935407, 74818018), (1501935167, 74818009), (1501934987, 74817997), (1501934747, 74817984), (1501934487, 74817978), (1501934367, 74817973), (1501934267, 74817971), (1501934227, 74817968), (1501934167, 74817964), (1501934087, 74817962)],
  [(1502966607, 74866721), (1502909227, 74864017), (1502855147, 74861508), (1502804967, 74859105), (1502756907, 74856822), (1502711247, 74854646), (1502667727, 74852608), (1502626967, 74850686), (1502588527, 74848875), (1502552307, 74847170), (1502518207, 74845524), (1502485287, 74843991)],
  [(1503469067, 74890488), (1503384567, 74886513), (1503305067, 74882770), (1503230207, 74879221), (1503159227, 74875842), (1503091647, 74872646), (1503027727, 74869590)],
  [(1503973527, 74914265), (1503860107, 74908981), (1503754427, 74903978), (1503654367, 74899209), (1503558987, 74894713)],
  [(1504477867, 74938433), (1504343467, 74931980), (1504214407, 74925829), (1504091387, 74919936)],
  [(1504932907, 74959862), (1504772047, 74952310), (1504621007, 74945153)],
  [(1505464907, 74985185), (1505278507, 74976341), (1505101627, 74967905)],
  [(1506084907, 75014622), (1505867247, 75004314), (1505661087, 74994505)],
  [(1506558347, 75036988), (1506314567, 75025505)],
  [(1507089507, 75062072), (1506816247, 75049177)],
  [(1507683447, 75090170), (1507378207, 75075735)],
  [(1508005787, 75105432)],
  [(1508699227, 75138477), (1508344347, 75121549)],
  [(1509076327, 75156221)],
  [(1509479227, 75175076)],
  [(1509905567, 75195221)],
  [(1510837787, 75239099), (1510356787, 75216538)],
  [(1511345687, 75263149)],
  [(1511884227, 75288544)],
  [],
  [(1512452987, 75315471)],
  [(1513052887, 75343909)],
  [(1513689387, 75373904)],
  [(1514362747, 75405729)],
  [],
  [(1515072187, 75439397)],
  [(1515821327, 75474869)],
  [(1516610047, 75512326)],
  [],
  [(1517445867, 75551762)],
  [],
  [(1518331307, 75593553)],
  [],
  [(1519262147, 75637825)],
  [(1520247047, 75684367)],
  [],
  [(1521289547, 75733612)],
  [],
  [],
  [(1522390247, 75785737)]
]

theorem xs140_max : ∀ x ∈ xs140, x ≤ 4425670167 := by decide +kernel
theorem xs140_desc : xs140.Pairwise (· ≥ ·) := by decide +kernel

theorem p2RunAll_eq : p2Run 8 120 0 Q140 (List.replicate Q140.length 0) = p2State Q140 1966080 := by
  have hQ : ∀ e ∈ Q140, 573 ≤ e.2 ∧ e.2 ≤ 33264 := by decide +kernel
  exact p2Run_sound (by decide) hQ (p2State_zero Q140).symm

-- Kernel-verified computational certificates
theorem cheb19_ok : chebChainOK 19 1748116320731 chebChain19 = true := by decide +kernel
theorem cheb20_ok : chebChainOK 20 1748116320731 chebChain20 = true := by decide +kernel

theorem p2_sweep_ok : p2Run 8 120 0 Q140 (List.replicate Q140.length 0) = p2Vals140 := by decide +kernel

set_option maxRecDepth 200000 in
theorem phi_s1_ok : phiRunF 10 8 0 4425670167 xs140 (List.replicate xs140.length (0, 0)) = phiStage1 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s2_ok : phiRunF 12 6 524288 4425670167 xs140 phiStage1 = phiStage2 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s3_ok : phiRunF 13 8 2097152 4425670167 xs140 phiStage2 = phiStage3 := by decide +kernel
set_option maxRecDepth 200000 in
theorem phi_s4_ok : phiRunF 14 15 6291456 4425670167 xs140 phiStage3 = phiStage4 := by decide +kernel

theorem phiStage4_eq : phiStage4 = phiPNState xs140 22020096 := by
  have h1 : phiStage1 = phiPNState xs140 524288 :=
    phi_s1_ok.symm.trans (phiRunF_sound (by decide) xs140_max xs140_desc (phiPNState_zero xs140).symm)
  have h2 : phiStage2 = phiPNState xs140 2097152 :=
    phi_s2_ok.symm.trans (phiRunF_sound (by decide) xs140_max xs140_desc h1)
  have h3 : phiStage3 = phiPNState xs140 6291456 :=
    phi_s3_ok.symm.trans (phiRunF_sound (by decide) xs140_max xs140_desc h2)
  exact phi_s4_ok.symm.trans (phiRunF_sound (by decide) xs140_max xs140_desc h3)

theorem meissel_ok : meisselCheckList 1966080 22020096 Q140 p2Vals140 phiStage4 us140 = true := by decide +kernel

theorem meissel_bounds : ∀ e ∈ xs140.zip us140, Nat.primeCounting e.1 ≤ e.2 :=
  meisselCheckList_sound Q140 p2Vals140 phiStage4 us140
    (p2_sweep_ok.symm.trans p2RunAll_eq)
    phiStage4_eq
    meissel_ok

theorem anchor19_ub : Nat.primeCounting 590240554 ≤ 30841468 :=
  meissel_bounds (590240554, 30841468) (by decide +kernel)

theorem anchor20_ub : Nat.primeCounting 1501934087 ≤ 74817962 :=
  meissel_bounds (1501934087, 74817962) (by decide +kernel)

theorem local19_ok : localRunBlocks 24730 12 295120277 30841468 (primesUpTo 12365 14) blocks19 = true := by decide +kernel
theorem local20_ok : localRunBlocks 39030 12 750967044 74817962 (primesUpTo 19515 15) blocks20 = true := by decide +kernel

theorem local19_bounds : ∀ e ∈ blocks19.flatten, Nat.primeCounting e.1 ≤ e.2 :=
  localRunBlocks_sound (by decide)
    (primesUpTo_ok (u := 12365) (d := 14) (by decide) (by decide) (by decide))
    (by decide)
    (localUB_init (by decide) (by decide) (by decide) anchor19_ub)
    local19_ok

theorem local20_bounds : ∀ e ∈ blocks20.flatten, Nat.primeCounting e.1 ≤ e.2 :=
  localRunBlocks_sound (by decide)
    (primesUpTo_ok (u := 19515) (d := 15) (by decide) (by decide) (by decide))
    (by decide)
    (localUB_init (by decide) (by decide) (by decide) anchor20_ub)
    local20_ok

theorem chain19_p2_ok : ubChainOK 19 (xs140.zip us140) 83435458 p2Chain19 = true := by decide +kernel
theorem chain19_p3_ok : ubChainOK 19 blocks19.flatten 31881789 p3Chain19 = true := by decide +kernel
theorem chain20_p2_ok : ubChainOK 20 (xs140.zip us140) 221004768 p2Chain20 = true := by decide +kernel
theorem chain20_p3_ok : ubChainOK 20 blocks20.flatten 75840772 p3Chain20 = true := by decide +kernel

theorem trap_19 : (stepFn 19)^[850] 1748116320731 ≤ 30841468 := by
  have h1 : (stepFn 19)^[chebChain19.length] 1748116320731 ≤ 83435458 :=
    chebChain_sound 19 chebChain19 1748116320731 1748116320731 le_rfl cheb19_ok
  have h2 : (stepFn 19)^[p2Chain19.length] 83435458 ≤ 31881789 :=
    ubChain_sound meissel_bounds 83435458 p2Chain19 chain19_p2_ok
  have h3 : (stepFn 19)^[p3Chain19.length] 31881789 ≤ 30841468 :=
    ubChain_sound local19_bounds 31881789 p3Chain19 chain19_p3_ok
  have h12 : (stepFn 19)^[p2Chain19.length + chebChain19.length] 1748116320731 ≤ 31881789 := by
    rw [Function.iterate_add_apply]
    exact (stepFn_iter_mono 19 p2Chain19.length h1).trans h2
  have h123 : (stepFn 19)^[p3Chain19.length + (p2Chain19.length + chebChain19.length)] 1748116320731 ≤ 30841468 := by
    rw [Function.iterate_add_apply]
    exact (stepFn_iter_mono 19 p3Chain19.length h12).trans h3
  exact (stepFn_iter_anti 19 1748116320731 _ 850 (by decide +kernel)).trans h123

theorem trap_20 : (stepFn 20)^[850] 1748116320731 ≤ 74817962 := by
  have h1 : (stepFn 20)^[chebChain20.length] 1748116320731 ≤ 221004768 :=
    chebChain_sound 20 chebChain20 1748116320731 1748116320731 le_rfl cheb20_ok
  have h2 : (stepFn 20)^[p2Chain20.length] 221004768 ≤ 75840772 :=
    ubChain_sound meissel_bounds 221004768 p2Chain20 chain20_p2_ok
  have h3 : (stepFn 20)^[p3Chain20.length] 75840772 ≤ 74817962 :=
    ubChain_sound local20_bounds 75840772 p3Chain20 chain20_p3_ok
  have h12 : (stepFn 20)^[p2Chain20.length + chebChain20.length] 1748116320731 ≤ 75840772 := by
    rw [Function.iterate_add_apply]
    exact (stepFn_iter_mono 20 p2Chain20.length h1).trans h2
  have h123 : (stepFn 20)^[p3Chain20.length + (p2Chain20.length + chebChain20.length)] 1748116320731 ≤ 74817962 := by
    rw [Function.iterate_add_apply]
    exact (stepFn_iter_mono 20 p3Chain20.length h12).trans h3
  exact (stepFn_iter_anti 20 1748116320731 _ 850 (by decide +kernel)).trans h123

end OeisCerts
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1.H1 := by
  intro k hk1 hk2
  interval_cases k
  · exact OeisCerts.trap_19
  · exact OeisCerts.trap_20
