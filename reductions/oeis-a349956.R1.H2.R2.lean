import OMAReductions.R_oeis_a349956_R1
import Mathlib

/-!
# A349956, the open tail

-- Credit: @seionwon

Remove the binary quadratic form using an exact norm criterion. The
sufficiency direction uses a box of side floor(sqrt n) + 1 modulo n.
For every base pair giving a shift k, absorb all shifts k t^4 and 4 k t^4
and reduce away arbitrary powers of four. The three remaining questions
ask for a quartic shift surviving the prime-exponent test, only when all
the listed families fail.

The finite lists were chosen by testing small coefficients and retaining
ones that cover previously missed integers. No numerical cutoff or
experimental assertion enters the Lean argument. The reduction works for
any lists of verified base pairs.
-/

namespace OMA.R_oeis_a349956_R1_H2_R2

private lemma norm_half {n x y : ℕ} (h : 2 * n = x ^ 2 + 2 * y ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + 2 * b ^ 2 := by
  have hx : 2 ∣ x ^ 2 := by omega
  obtain ⟨k, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hx
  exact ⟨y, k, by nlinarith⟩

/-- A square box gives a positive multiple of n below 3n. If the
multiple is 2n, interchange the coordinates and halve the even one. -/
theorem norm_of_modular_root {n : ℕ} (hr : IsSquare (-2 : ZMod n)) :
    ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2 := by
  by_cases hsq : n.sqrt ^ 2 = n
  · exact ⟨n.sqrt, 0, by simpa using hsq.symm⟩
  have hlt : n.sqrt ^ 2 < n := lt_of_le_of_ne (Nat.sqrt_le' n) hsq
  have hn : 0 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r, hr⟩ := hr
  let f (u : Fin (n.sqrt + 1) × Fin (n.sqrt + 1)) : ZMod n :=
    (u.1.val : ZMod n) + r * u.2.val
  have hc : Fintype.card (ZMod n) <
      Fintype.card (Fin (n.sqrt + 1) × Fin (n.sqrt + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt n
  obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a : ℤ := (u.1.val : ℤ) - v.1.val
  let b : ℤ := (u.2.val : ℤ) - v.2.val
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    apply huv
    dsimp only [a, b] at hz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have ha : a.natAbs ≤ n.sqrt := by dsimp only [a]; omega
  have hb : b.natAbs ≤ n.sqrt := by dsimp only [b]; omega
  have hpos : 0 < a.natAbs ^ 2 + 2 * b.natAbs ^ 2 := by
    rcases hab with ha' | hb'
    · have : 0 < a.natAbs := by omega
      positivity
    · have : 0 < b.natAbs := by omega
      positivity
  have hlim : a.natAbs ^ 2 + 2 * b.natAbs ^ 2 < 3 * n := by
    nlinarith [Nat.pow_le_pow_left ha 2, Nat.pow_le_pow_left hb 2]
  have congr : (a : ZMod n) = -r * b := by
    dsimp only [a, b]
    push_cast
    dsimp only [f] at h
    linear_combination h
  have hdiv : n ∣ a.natAbs ^ 2 + 2 * b.natAbs ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have e (t : ℤ) : (t.natAbs : ZMod n) ^ 2 = (t : ZMod n) ^ 2 := by
      exact_mod_cast congrArg (fun k : ℤ => (k : ZMod n)) (Int.natAbs_sq t)
    push_cast
    rw [e, e, congr, mul_pow, neg_sq, sq r, ← hr]
    ring
  obtain ⟨k, hk⟩ := hdiv
  have kpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hk; omega)
  have klt : k < 3 := by
    by_contra! hk3
    nlinarith
  interval_cases k
  · exact ⟨a.natAbs, b.natAbs, by nlinarith⟩
  · exact norm_half (x := a.natAbs) (y := b.natAbs) (by nlinarith)

private theorem norm_mul {m n : ℕ} (hm : ∃ x y : ℕ, m = x ^ 2 + 2 * y ^ 2)
    (hn : ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2) :
    ∃ x y : ℕ, m * n = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨x, y, rfl⟩ := hm
  obtain ⟨s, t, rfl⟩ := hn
  refine ⟨((x : ℤ) * s - 2 * y * t).natAbs, x * t + y * s, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  ring

private theorem norm_pow {p : ℕ} (h : ∃ x y : ℕ, p = x ^ 2 + 2 * y ^ 2)
    (k : ℕ) : ∃ x y : ℕ, p ^ k = x ^ 2 + 2 * y ^ 2 := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih => rw [pow_succ]; exact norm_mul ih h

private theorem norm_of_even {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (n.factorization p)) :
    ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2 := by
  by_cases hn : n = 0
  · exact ⟨0, 0, by simp [hn]⟩
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← hprod]
  refine Finset.prod_induction (fun p => p ^ n.factorization p)
    (fun m => ∃ x y : ℕ, m = x ^ 2 + 2 * y ^ 2)
    (fun _ _ => norm_mul) ⟨1, 0, by norm_num⟩ ?_
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rcases prime.eq_two_or_odd with h2 | hodd
  · apply norm_pow
    exact ⟨0, 1, by norm_num [h2]⟩
  by_cases bad : p % 8 = 5 ∨ p % 8 = 7
  · obtain ⟨k, hk⟩ := h p prime bad
    exact ⟨p ^ k, 0, by rw [hk, pow_add]; ring⟩
  have : Fact p.Prime := ⟨prime⟩
  apply norm_pow
  exact norm_of_modular_root ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega))

private theorem inert_dvd {p x y : ℕ} (hp : p.Prime) (bad : p % 8 = 5 ∨ p % 8 = 7)
    (h : p ∣ x ^ 2 + 2 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hc
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp
      linear_combination -hc
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hc
  exact ⟨(ZMod.natCast_eq_zero_iff ..).mp hx, (ZMod.natCast_eq_zero_iff ..).mp hy⟩

private theorem even_of_norm {p n : ℕ} (hp : p.Prime) (bad : p % 8 = 5 ∨ p % 8 = 7)
    (h : ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2) : Even (n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : p ∣ n
    · obtain ⟨x, y, hxy⟩ := h
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := inert_dvd hp bad (hxy ▸ hd)
      let q := a ^ 2 + 2 * b ^ 2
      have he : n = p ^ 2 * q := by rw [hxy]; dsimp [q]; ring
      have hq : q ≠ 0 := by intro hz; rw [hz, mul_zero] at he; contradiction
      have hlt : q < n := by
        rw [he]
        simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right (show 1 < p ^ 2 by
          nlinarith [hp.one_lt]) (Nat.pos_of_ne_zero hq))
      have e := ih q hlt ⟨a, b, rfl⟩
      rw [he, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq, Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
      exact Even.add (by decide) e
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem norm_iff (n : ℕ) : (∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2) ↔
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (n.factorization p) :=
  ⟨fun h _ hp bad => even_of_norm hp bad h, norm_of_even⟩

/-- Multiplication of the quartic part by four exchanges the variables. -/
private lemma shift_by_four {m k : ℕ} (hs : ∃ a b : ℕ, m * k = a ^ 4 + 4 * b ^ 4) :
    ∃ a b : ℕ, m * (4 * k) = a ^ 4 + 4 * b ^ 4 := by
  obtain ⟨a, b, e⟩ := hs
  refine ⟨2 * b, a, ?_⟩
  linear_combination 4 * e

private lemma scale_shift {m k : ℕ} (hs : ∃ a b : ℕ, m * k = a ^ 4 + 4 * b ^ 4)
    (d : ℕ) (hd : d = 1 ∨ d = 4) (t : ℕ) :
    ∃ z w : ℕ, m * (d * k * t ^ 4) = z ^ 4 + 4 * w ^ 4 := by
  have ex : ∃ a b : ℕ, m * (d * k) = a ^ 4 + 4 * b ^ 4 := by
    rcases hd with rfl | rfl
    · simpa only [one_mul] using hs
    · exact shift_by_four hs
  obtain ⟨a, b, e⟩ := ex
  refine ⟨a * t, b * t, ?_⟩
  linear_combination t ^ 4 * e

private theorem solve_with_shifts (m : ℕ) (B : Finset ℕ)
    (seeds : ∀ k ∈ B, ∃ a b : ℕ, m * k = a ^ 4 + 4 * b ^ 4)
    (rest : ∀ n : ℕ, ¬ 4 ∣ n →
    (∀ k ∈ B, ∀ d : ℕ, (d = 1 ∨ d = 4) → ∀ t : ℕ, d * k * t ^ 4 ≤ n →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
        ¬ Even ((n - d * k * t ^ 4).factorization p)) →
    ∃ z w r : ℕ, m * n = m * r + z ^ 4 + 4 * w ^ 4 ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p))
    (n : ℕ) : ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · exact ⟨0, 0, 0, 0, by simp [zero]⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨q, hq⟩ := h4
      obtain ⟨x, y, z, w, e⟩ := ih q (by omega)
      refine ⟨2 * x, 2 * y, 2 * w, z, ?_⟩
      rw [hq]
      linear_combination 4 * e
    suffices ex : ∃ z w r : ℕ, m * n = m * r + z ^ 4 + 4 * w ^ 4 ∧
        ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p) by
      obtain ⟨z, w, r, hr, h⟩ := ex
      obtain ⟨x, y, hxy⟩ := (norm_iff r).mpr h
      exact ⟨x, y, z, w, hxy ▸ hr⟩
    by_cases fail : ∀ k ∈ B, ∀ d : ℕ, (d = 1 ∨ d = 4) → ∀ t : ℕ, d * k * t ^ 4 ≤ n →
        ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
          ¬ Even ((n - d * k * t ^ 4).factorization p)
    · exact rest n h4 fail
    push Not at fail
    obtain ⟨k, hk, d, hd, t, ht, ht'⟩ := fail
    obtain ⟨z, w, he⟩ := scale_shift (seeds k hk) d hd t
    refine ⟨z, w, n - d * k * t ^ 4, ?_, ?_⟩
    · calc
        _ = m * ((n - d * k * t ^ 4) + d * k * t ^ 4) := by rw [Nat.sub_add_cancel ht]
        _ = _ := by rw [mul_add, he, add_assoc]
    · intro p hp hbad
      exact ht' p hp hbad

/-- Residual quartic shifts for denominator 5. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n →
    (∀ k ∈ ({1, 13, 29, 125, 205, 221, 2941, 3293} : Finset ℕ), ∀ d : ℕ, (d = 1 ∨ d = 4) → ∀ t : ℕ, d * k * t ^ 4 ≤ n →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
        ¬ Even ((n - d * k * t ^ 4).factorization p)) →
    ∃ z w r : ℕ, 5 * n = 5 * r + z ^ 4 + 4 * w ^ 4 ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

/-- Residual quartic shifts for denominator 65. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n →
    (∀ k ∈ ({1, 5, 17, 37, 101, 373, 629, 3893} : Finset ℕ), ∀ d : ℕ, (d = 1 ∨ d = 4) → ∀ t : ℕ, d * k * t ^ 4 ≤ n →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
        ¬ Even ((n - d * k * t ^ 4).factorization p)) →
    ∃ z w r : ℕ, 65 * n = 65 * r + z ^ 4 + 4 * w ^ 4 ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

/-- Residual quartic shifts for denominator 85. -/
def H3 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n →
    (∀ k ∈ ({1, 13, 29, 61, 397} : Finset ℕ), ∀ d : ℕ, (d = 1 ∨ d = 4) → ∀ t : ℕ, d * k * t ^ 4 ≤ n →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
        ¬ Even ((n - d * k * t ^ 4).factorization p)) →
    ∃ z w r : ℕ, 85 * n = 85 * r + z ^ 4 + 4 * w ^ 4 ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349956_R1.H2 := by
  intro h1 h2 h3 m hm n _
  rcases hm with rfl | rfl | rfl
  · apply solve_with_shifts 5 {1, 13, 29, 125, 205, 221, 2941, 3293} _ h1 n
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨1, 2, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨5, 0, by norm_num⟩
    · exact ⟨1, 4, by norm_num⟩
    · exact ⟨3, 4, by norm_num⟩
    · exact ⟨11, 2, by norm_num⟩
    · exact ⟨3, 8, by norm_num⟩
  · apply solve_with_shifts 65 {1, 5, 17, 37, 101, 373, 629, 3893} _ h2 n
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, by norm_num⟩
    · exact ⟨1, 3, by norm_num⟩
    · exact ⟨3, 4, by norm_num⟩
    · exact ⟨7, 1, by norm_num⟩
    · exact ⟨9, 1, by norm_num⟩
    · exact ⟨11, 7, by norm_num⟩
    · exact ⟨11, 9, by norm_num⟩
    · exact ⟨21, 11, by norm_num⟩
  · apply solve_with_shifts 85 {1, 13, 29, 61, 397} _ h3 n
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 1, by norm_num⟩
    · exact ⟨3, 4, by norm_num⟩
    · exact ⟨7, 2, by norm_num⟩
    · exact ⟨1, 6, by norm_num⟩
    · exact ⟨13, 6, by norm_num⟩

end OMA.R_oeis_a349956_R1_H2_R2
