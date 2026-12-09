import Mathlib

/-! Many explicit divisors near a target on the quadratic logarithmic scale.
    This supplies an elementary restricted-range counterpart to the
    Matomäki–Radziwiłł input in the constant-string attack on MO 362458. -/
namespace QuadraticPeriodDivisors
open Finset Real

def block (m : ℕ) := Nat.primesLE (16*m) \ Nat.primesLE (4*m)
def nextMultiple (z p : ℕ) := p * (z/p+1)

private theorem blockSpec {m p : ℕ} (hp : p ∈ block m) :
    p.Prime ∧ 4*m < p ∧ p ≤ 16*m := by
  have h := mem_sdiff.mp hp
  have ha := Nat.mem_primesLE.mp h.1
  have hb : ¬p ≤ 4*m := fun h' => h.2 (Nat.mem_primesLE.mpr ⟨h', ha.2⟩)
  exact ⟨ha.2, by omega, ha.1⟩

theorem prime_count_log_bound (m : ℕ) :
    (16*m:ℝ)*log 2 - log (16*m+1) - 2*√(16*m)*log (16*m) - (4*m)*log 4 ≤
      ((block m).card:ℝ) * log (16*m) := by
  have hsub : Nat.primesLE (4*m) ⊆ Nat.primesLE (16*m) := by
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,h2⟩
  have hs : (∑ p ∈ block m, log p) + (∑ p ∈ Nat.primesLE (4*m), log p) =
      ∑ p ∈ Nat.primesLE (16*m), log p := Finset.sum_sdiff hsub
  have hg := Chebyshev.theta_ge (16*m)
  have hl := Chebyshev.theta_le_log4_mul_x (x := ((4*m:ℕ):ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hg hl
  push_cast at hg hl
  have upper : (∑ p ∈ block m, log p) ≤ ∑ _p ∈ block m, log (16*(m:ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := blockSpec hp
    apply Real.log_le_log (by exact_mod_cast h.1.pos)
    exact_mod_cast h.2.2
  simp only [Finset.sum_const, nsmul_eq_mul] at upper
  linarith

private theorem small_quot {m z p : ℕ} (hm : 0 < m) (hz : z ≤ 2*m*m)
    (hp : p ∈ block m) : z/p+1 ≤ m := by
  have hs := blockSpec hp
  have hh : z < m*p := by nlinarith [Nat.mul_le_mul_left m (show 4*m+1 ≤ p by omega)]
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hs.1.pos).mpr hh)

private theorem injective_on_block {m z : ℕ} (hm : 0 < m) (hz : z ≤ 2*m*m) :
    Set.InjOn (nextMultiple z) (block m : Set ℕ) := by
  intro p hp q hq he
  have ps := blockSpec hp
  have qs := blockSpec hq
  have hd : p ∣ q*(z/q+1) := by rw [← show p*(z/p+1)=q*(z/q+1) from he]; exact dvd_mul_right _ _
  rcases ps.1.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq ps.1 qs.1).mp h
  · have hu := Nat.le_of_dvd (Nat.succ_pos (z/q)) h
    have hs := small_quot hm hz hq
    omega

private theorem dvd_lcm {p y : ℕ} (hp : 0 < p) (hy : p ≤ y) : p ∣ Nat.lcmUpto y :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hp,hy⟩)

theorem divisor_window {m z y L : ℕ} (hm : 0 < m) (hz : z ≤ 2*m*m) (hy : 16*m ≤ y)
    (hL : 0 < L) :
    (block m).card ≤ ((Finset.Ioc (L*z) (L*(z+16*m))).filter
      (fun j => j ∣ L * (Nat.lcmUpto y)^2)).card := by
  let f := fun p => L * nextMultiple z p
  have hi : Set.InjOn f (block m : Set ℕ) := by
    intro p hp q hq he
    exact injective_on_block hm hz hp hq (Nat.eq_of_mul_eq_mul_left hL he)
  rw [← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
  have ps := blockSpec hp
  have qs := small_quot hm hz hp
  have hmul : p*(z/p) ≤ z := Nat.mul_div_le _ _
  have hrest := Nat.mod_add_div z p
  have hrem := Nat.mod_lt z ps.1.pos
  have hb : z < nextMultiple z p ∧ nextMultiple z p ≤ z+16*m := by
    unfold nextMultiple
    rw [Nat.mul_succ]
    omega
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_left hb.1 hL, Nat.mul_le_mul_left L hb.2⟩
  · apply Nat.mul_dvd_mul_left
    rw [pow_two]
    change p * (z/p+1) ∣ Nat.lcmUpto y * Nat.lcmUpto y
    exact Nat.mul_dvd_mul (dvd_lcm ps.1.pos (ps.2.2.trans hy))
      (dvd_lcm (Nat.succ_pos _) (by omega : z/p+1 ≤ y))

open Filter

/-- Chebyshev's elementary estimates already give the requisite supply
    of different large prime factors, uniformly over the target window. -/
theorem eventually_many : ∀ᶠ m : ℕ in atTop,
    (m:ℝ) ≤ ((block m).card:ℝ) * log (16*m) := by
  have ht : Tendsto (fun m : ℕ => 16*(m:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1/64)
  filter_upwards [ht.eventually hl, eventually_ge_atTop (1:ℕ)] with m hm hpos
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hpos
  have x1 : 1 ≤ 16*(m:ℝ) := by linarith
  have lx : log (16*(m:ℝ)) ≤ (1/64)*√(16*(m:ℝ)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg x1), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hm
  have sl := (Real.sq_sqrt (by positivity : 0 ≤ 16*(m:ℝ)))
  have sl1 : 1 ≤ √(16*(m:ℝ)) := (Real.one_le_sqrt).mpr x1
  have cost := mul_le_mul_of_nonneg_left lx (Real.sqrt_nonneg (16*(m:ℝ)))
  have lx' : log (16*(m:ℝ)+1) ≤ log 2 + log (16*m) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have ln4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  have main := prime_count_log_bound m
  rw [ln4] at main
  have logmul := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (show 0 ≤ (m:ℝ) by positivity)
  have hlinear : √(16*(m:ℝ)) ≤ 16*(m:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr sl1) (Real.sqrt_nonneg (16*(m:ℝ)))]
  nlinarith [Real.log_two_lt_d9]

theorem log_length_bound (y L : ℕ) (hL : 0 < L) :
    log ((L * (Nat.lcmUpto y)^2 : ℕ) : ℝ) ≤ log L + 2*(log 4+4)*y := by
  have h := Chebyshev.psi_le_const_mul_self (x := (y:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  push_cast
  rw [Real.log_mul (by exact_mod_cast hL.ne') (by positivity [Nat.lcmUpto_pos y]), Real.log_pow]
  norm_num
  nlinarith

end QuadraticPeriodDivisors
