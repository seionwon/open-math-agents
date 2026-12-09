import Mathlib

namespace UnitaryPrimeValuation

/-- Every other source of `p` uses at least one unit of the available
multiplicity. The statement is uniform in the edge and counts each other
prime source only once. -/
theorem edge_plus_other_sources_le {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q ∈ n.primeFactors)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    (1 + q ^ n.factorization q).factorization p +
      ((n.primeFactors.erase q).filter (fun r => p ∣ 1 + r ^ n.factorization r)).card ≤
      n.factorization p := by
  classical
  let v := fun r => (1 + r ^ n.factorization r).factorization p
  have sum_all : ∑ r ∈ n.primeFactors, v r = n.factorization p := by
    rw [← Nat.factorization_prod_apply (g := fun r => 1 + r ^ n.factorization r) (by intros; positivity),
        hprod, Nat.factorization_mul (by decide) hn, Finsupp.add_apply]
    have hp_two : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simp [Nat.factorization_eq_zero_of_not_dvd hp_two]
  let others := n.primeFactors.erase q
  have count : (others.filter (fun r => p ∣ 1 + r ^ n.factorization r)).card ≤ ∑ r ∈ others, v r := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro r _
    split_ifs with hr
    · exact hp.factorization_pos_of_dvd (by positivity) hr
    · exact Nat.zero_le _
  have split_sum := Finset.add_sum_erase n.primeFactors v hq
  change v q + _ ≤ _
  rw [← sum_all, ← split_sum]
  exact Nat.add_le_add_left count _

/-- If `a` sources are divisible by `p` and `b` are divisible by `p^(t+1)`,
then they use at least `a+t*b` units of the exponent of `p` in `n`. -/
theorem threshold_budget {n p : ℕ} (t : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    (n.primeFactors.filter (fun r => p ∣ 1 + r ^ n.factorization r)).card +
      t * (n.primeFactors.filter (fun r => p ^ (t + 1) ∣ 1 + r ^ n.factorization r)).card ≤
      n.factorization p := by
  classical
  let a := fun r => 1 + r ^ n.factorization r
  have sum_all : ∑ r ∈ n.primeFactors, (a r).factorization p = n.factorization p := by
    rw [← Nat.factorization_prod_apply (g := a) (by intro r _; dsimp [a]; positivity), hprod,
       Nat.factorization_mul (by decide) hn, Finsupp.add_apply]
    have hp_two : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simp [Nat.factorization_eq_zero_of_not_dvd hp_two]
  rw [← sum_all, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have ha : a r ≠ 0 := by dsimp [a]; positivity
  split_ifs with h1 h2 h3
  · have h := (hp.pow_dvd_iff_le_factorization ha).mp h2
    simp only [mul_one]
    omega
  · have h := hp.factorization_pos_of_dvd ha h1
    simp only [add_zero]
    omega
  · exact (h1 ((dvd_pow_self p (by omega : t + 1 ≠ 0)).trans h3)).elim
  · simp

/-- Even with exponent one and prime base, every positive depth occurs at
arbitrarily large bases without the unitary-perfect constraint. -/
theorem primes_exact_depth {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (B : ℕ) :
    ∃ q > B, q.Prime ∧ (q + 1).factorization p = k := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hnd : ¬p ∣ p ^ k - 1 := by
    intro h
    have h' := Nat.dvd_sub (dvd_pow_self p hk) h
    have hi : p ^ k - (p ^ k - 1) = 1 := by omega
    exact hp.not_dvd_one (hi ▸ h')
  have hc := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (k + 1)
  obtain ⟨q,hq,hprime,hcong⟩ := Nat.forall_exists_prime_gt_and_modEq B (pow_ne_zero _ hp.ne_zero) hc
  have hplus : q + 1 ≡ p ^ k [MOD p ^ (k + 1)] := by
    simpa only [Nat.sub_add_cancel hpos] using hcong.add_right 1
  have hlo : p ^ k ∣ q + 1 := (hplus.dvd_iff (pow_dvd_pow p (by omega : k ≤ k + 1))).mpr dvd_rfl
  have hhi : ¬p ^ (k+1) ∣ q+1 := by
    intro h
    have ht := Nat.le_of_dvd hpos ((hplus.dvd_iff dvd_rfl).mp h)
    have hlt := Nat.pow_lt_pow_right hp.one_lt (show k < k+1 by omega)
    omega
  have hA := (hp.pow_dvd_iff_le_factorization (by positivity : q+1 ≠ 0)).mp hlo
  have hB := mt (hp.pow_dvd_iff_le_factorization (by positivity : q+1 ≠ 0)).mpr hhi
  exact ⟨q, hq, hprime, by omega⟩

end UnitaryPrimeValuation
