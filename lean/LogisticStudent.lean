import Mathlib

open Real MeasureTheory intervalIntegral

namespace LogisticStudent

/-- Doubling a log-odds parameter doubles its hyperbolic tangent argument. -/
theorem doubled_odds (w : ℝ) (hw : 0 < w) :
    (w^2-1)/(w^2+1) = 2*((w-1)/(w+1))/(1+((w-1)/(w+1))^2) := by
  have h1 : w+1 ≠ 0 := by linarith
  have h2 : w^2+1 ≠ 0 := by positivity
  have h3 : 1+((w-1)/(w+1))^2 ≠ 0 := by positivity
  field_simp
  <;> nlinarith [sq_pos_of_pos hw]

theorem logistic_tail :
    (∫ u : ℝ in 0..1, 2*u/(1+u^2)-u) = log 2-1/2 := by
  have hder (u : ℝ) : HasDerivAt (fun x : ℝ => log (1+x^2)-x^2/2) (2*u/(1+u^2)-u) u := by
    have hn : 1+u^2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
      simpa using hasDerivAt_pow 2 u
    exact (((hsq.const_add 1).log hn).fun_sub (hsq.div_const 2)).congr_deriv (by ring)
  have hd := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun u _ => hder u)
        ((show Continuous (fun u : ℝ => 2*u/(1+u^2)-u) by fun_prop (disch := (intro x; positivity))).intervalIntegrable 0 1)
  norm_num at hd ⊢
  linarith

theorem cauchy_tail_larger :
    log 2 - 1/2 < 2*arctan (1/3)/π := by
  have hlow : (∫ x : ℝ in 0..(1/3), 1-x^2) = 26/81 := by
    rw [integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x : ℝ => x^2) (continuous_const.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_pow]
    norm_num
  have hmono : (∫ x : ℝ in 0..(1/3), 1-x^2) ≤ ∫ x : ℝ in 0..(1/3), (1+x^2)⁻¹ := by
    apply integral_mono_on (by norm_num)
      ((continuous_const.sub (continuous_id.pow 2)).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => (1+x^2)⁻¹) by fun_prop (disch := (intro x; positivity))).intervalIntegrable _ _)
    intro x _
    change 1-x^2 ≤ (1+x^2)⁻¹
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x^2)]
  rw [hlow,integral_inv_one_add_sq,arctan_zero,sub_zero] at hmono
  apply (lt_div_iff₀ pi_pos).mpr
  calc
    (log 2 - 1/2)*π < (1/5)*π := mul_lt_mul_of_pos_right (by linarith [log_two_lt_d9]) pi_pos
    _ < 2*arctan (1/3) := by linarith [pi_lt_d2]

end LogisticStudent
