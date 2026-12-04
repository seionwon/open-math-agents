import OMAReductions.R_oeis_a339676_R1
import Mathlib

-- Reduction oeis-a339676.R1.H2.R1 of step oeis-a339676.R1.H2
-- Credit: @seionwon

namespace OMA.R_oeis_a339676_R1_H2_R1

open OMA.S_oeis_a339676

/-- Sixth powers on the necessary even-length / divisibility test. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → (Even (Nat.digits 10 (m^6)).length → 11 ∣ m) →
  ¬ IsPalindrome (m^6)

/-- Eighth powers on the same divisibility test. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → (Even (Nat.digits 10 (m^8)).length → 11 ∣ m) →
  ¬ IsPalindrome (m^8)

/-- Ninth powers. -/
def H3 : Prop := ∀ m : ℕ, 1 < m → (Even (Nat.digits 10 (m^9)).length → 11 ∣ m) →
  ¬ IsPalindrome (m^9)

/-- Prime exponents at least five. -/
def H4 : Prop := ∀ d : ℕ, d.Prime → 5 ≤ d → ∀ m : ℕ, 1 < m →
  (Even (Nat.digits 10 (m^d)).length → 11 ∣ m) → ¬ IsPalindrome (m^d)

/-- Divisibility-minimal exponents among integers at least five. -/
lemma exponent_divisor (k : ℕ) (large : 5 ≤ k) :
    ∃ d, d ∣ k ∧ (d = 6 ∨ d = 8 ∨ d = 9 ∨ d.Prime ∧ 5 ≤ d) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases prime : k.Prime
    · exact ⟨k,dvd_rfl,Or.inr (Or.inr (Or.inr ⟨prime,large⟩))⟩
    obtain ⟨a,b,ak,bk,mul⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp prime
    by_cases ha : 5 ≤ a
    · obtain ⟨d,da,ok⟩ := ih a ak ha
      exact ⟨d, mul ▸ da.trans (dvd_mul_right a b),ok⟩
    by_cases hb : 5 ≤ b
    · obtain ⟨d,db,ok⟩ := ih b bk hb
      exact ⟨d, mul ▸ db.trans (dvd_mul_left b a),ok⟩
    have aa : 2 ≤ a := by
      by_contra! small
      interval_cases a <;> simp_all
    have bb : 2 ≤ b := by
      by_contra! small
      interval_cases b <;> simp_all
    have ah : a ≤ 4 := by omega
    have bh : b ≤ 4 := by omega
    subst k
    interval_cases a <;> interval_cases b <;>
      first | exact ⟨6,by decide,Or.inl rfl⟩
            | exact ⟨8,by decide,Or.inr (Or.inl rfl)⟩
            | exact ⟨9,by decide,Or.inr (Or.inr (Or.inl rfl))⟩
            | norm_num at large

lemma root_test {m d : ℕ} (pal : IsPalindrome (m^d)) (even : Even (Nat.digits 10 (m^d)).length) :
    11 ∣ m := by
  exact (show Nat.Prime 11 by decide).dvd_of_dvd_pow <|
    Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) even

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a339676_R1.H2 := by
  intro h6 h8 h9 hPrime n k hn hk _outside pal
  obtain ⟨d,div,klass⟩ := exponent_divisor k hk
  obtain ⟨e,rfl⟩ := div
  have en : e ≠ 0 := by rintro rfl; simp at hk
  have grown : 1 < n^e := Nat.one_lt_pow en hn
  rw [Nat.mul_comm d e,pow_mul] at pal
  have test := root_test pal
  rcases klass with rfl | rfl | rfl | ⟨pd,hd⟩
  · exact h6 _ grown test pal
  · exact h8 _ grown test pal
  · exact h9 _ grown test pal
  · exact hPrime _ pd hd _ grown test pal

end OMA.R_oeis_a339676_R1_H2_R1
