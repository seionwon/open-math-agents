import Mathlib

/-! Analytic and measurable ingredients for MathOverflow 408158. Credit: @seionwon. -/
namespace DiffusionLimits
open MeasureTheory ProbabilityTheory Set Filter Real Topology
open scoped NNReal ENNReal

/-- A sequence of Borel functions of a common observable admits a state-dependent
version in the limit. Both the observable and the limiting random variable may be unbounded. -/
theorem observable_limit {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (Z : Ω → Y) (v : Ω → ℝ) (f : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n))
    (h : TendstoInMeasure μ (fun n w => f n (Z w)) atTop v) :
    ∃ g : Y → ℝ, Measurable g ∧ (∀ᵐ w ∂μ, g (Z w) = v w) := by
  obtain ⟨k, _, hk⟩ := h.exists_seq_tendsto_ae
  refine ⟨fun y => limsup (fun n => f (k n) y) atTop, Measurable.limsup (fun n => hf (k n)), ?_⟩
  filter_upwards [hk] with w hw
  exact hw.limsup_eq

/-- A criterion formulated in terms of events on which the state-function test fails. -/
theorem observable_limit_from_mismatches {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (Z : Ω → Y) (v : Ω → ℝ) (f : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n))
    (h : Tendsto (fun n => μ {w | f n (Z w) ≠ v w}) atTop (𝓝 0)) :
    ∃ g : Y → ℝ, Measurable g ∧ (∀ᵐ w ∂μ, g (Z w) = v w) := by
  apply observable_limit μ Z v f hf
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro w hw he
  change ε ≤ edist (f n (Z w)) (v w) at hw
  simp [he, hε.not_ge] at hw

noncomputable def heat (s z : ℝ) : ℝ := z*exp (z^2/(2*s))/(s*sqrt s)
noncomputable def dx (s z : ℝ) : ℝ := exp (z^2/(2*s))*(s+z^2)/(s^2*sqrt s)
noncomputable def dxx (s z : ℝ) : ℝ := exp (z^2/(2*s))*z*(z^2+3*s)/(s^3*sqrt s)

private theorem dx_exp (s z : ℝ) :
    HasDerivAt (fun x : ℝ => exp (x^2/(2*s))) (exp (z^2/(2*s))*z/s) z := by
  apply ((((hasDerivAt_id z).pow 2).div_const (2*s)).exp).congr_deriv
  simp [id]
  ring

theorem heat_space (s z : ℝ) (hs : 0<s) : HasDerivAt (heat s) (dx s z) z := by
  apply (((hasDerivAt_id z).mul (dx_exp s z)).div_const (s*sqrt s)).congr_deriv
  unfold dx
  simp only [id_eq,one_mul]
  field_simp [hs.ne', (sqrt_pos.mpr hs).ne']

theorem heat_space_twice (s z : ℝ) (hs : 0<s) : HasDerivAt (dx s) (dxx s z) z := by
  apply (((dx_exp s z).mul ((hasDerivAt_const z s).add ((hasDerivAt_id z).pow 2))).div_const
    (s^2*sqrt s)).congr_deriv
  unfold dxx
  simp only [Pi.add_apply, Pi.pow_apply, id_eq, zero_add, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
  field_simp [hs.ne', (sqrt_pos.mpr hs).ne']
  ring

theorem heat_time (s z : ℝ) (hs : 0<s) :
    HasDerivAt (fun v : ℝ => heat v z) (-dxx s z / 2) s := by
  have hx : HasDerivAt (fun v : ℝ => z^2/(2*v)) (-(z^2)/(2*s^2)) s := by
    apply ((hasDerivAt_const s (z^2)).div ((hasDerivAt_id s).const_mul 2) (by positivity)).congr_deriv
    simp [id]
    field_simp [hs.ne']
  have den := (hasDerivAt_id s).mul (Real.hasDerivAt_sqrt hs.ne')
  have ds : sqrt s ≠ 0 := (sqrt_pos.mpr hs).ne'
  apply ((hx.exp.const_mul z).div den (mul_ne_zero hs.ne' ds)).congr_deriv
  unfold dxx
  simp only [Pi.mul_apply, id_eq, one_mul]
  field_simp [hs.ne',ds]
  rw [Real.sq_sqrt hs.le]
  ring

theorem positive_volatility (s z : ℝ) (hs : 0<s) : 0<dx s z := by
  unfold dx
  positivity

noncomputable def terminal (z : ℝ) := z*exp (z^2/4)

private theorem standard_iff (g : ℝ → ℝ) : Integrable g (gaussianReal 0 1) ↔
    Integrable (fun z => g z * gaussianPDFReal 0 1 z) := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1:ℝ≥0) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
  simp only [toReal_gaussianPDF]

private theorem normal_density (x : ℝ) : gaussianPDFReal 0 1 x =
    (sqrt (2*π))⁻¹ * exp (-(x^2)/2) := by simp [gaussianPDFReal]

private theorem density_terminal (x : ℝ) : terminal x * gaussianPDFReal 0 1 x =
    (sqrt (2*π))⁻¹ * (x * exp (-(1/4 : ℝ)*x^2)) := by
  rw [normal_density,terminal]
  calc
    _ = (sqrt (2*π))⁻¹ * (x * (exp (x^2/4) * exp (-(x^2)/2))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

private theorem density_terminal_sq (x : ℝ) : (terminal x)^2 * gaussianPDFReal 0 1 x =
    (sqrt (2*π))⁻¹ * x^2 := by
  rw [normal_density,terminal]
  calc
    _ = (sqrt (2*π))⁻¹ * x^2 * (exp (x^2/4)*exp (x^2/4)*exp (-(x^2)/2)) := by ring
    _ = _ := by rw [←Real.exp_add,←Real.exp_add,show x^2/4+x^2/4+ -(x^2)/2 = 0 by ring,Real.exp_zero,mul_one]

theorem gaussian_terminal_L1 : Integrable terminal (gaussianReal 0 1) := by
  rw [standard_iff]
  simp_rw [density_terminal]
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4) (by norm_num : (-1:ℝ)<1)
  simpa only [Real.rpow_one] using h.const_mul ((sqrt (2*π))⁻¹)

theorem gaussian_terminal_not_L2 : ¬ Integrable (fun z => (terminal z)^2) (gaussianReal 0 1) := by
  rw [standard_iff]
  simp_rw [density_terminal_sq]
  intro h
  have c : (sqrt (2*π))⁻¹ ≠ 0 := by positivity
  have base : Integrable (fun z : ℝ => z^2) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ c, one_mul] using h.const_mul (((sqrt (2*π))⁻¹)⁻¹)
  apply not_integrableOn_Ioi_rpow (2:ℝ)
  simpa only [Real.rpow_two] using base.integrableOn

end DiffusionLimits
#print axioms DiffusionLimits.heat_time
#print axioms DiffusionLimits.gaussian_terminal_not_L2
#print axioms DiffusionLimits.observable_limit_from_mismatches
