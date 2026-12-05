import Mathlib

/-! # A stationary reference measure for static Gaussian steps
MathOverflow 476168. Credit: @seionwon.

These lemmas verify the Gaussian comparison, the nonzero Fourier-mode
cancellation, the comparison of the stationary density from above and
below via heat convolutions, and the scalar iteration in the Nash argument.
-/
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace StaticGaussianWalk

def gaussianFactor (alpha s r : ℝ) := s^(-alpha)*Real.exp (-r/(2*s))

theorem gaussian_compare {alpha s t r : ℝ} (hs : 0<s) (hst : s≤t) (hr : 0≤r) :
    (s/t)^alpha*gaussianFactor alpha s r ≤ gaussianFactor alpha t r := by
  have ht := hs.trans_le hst
  have harg : -r/(2*s) ≤ -r/(2*t) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hst)]
  unfold gaussianFactor
  rw [Real.div_rpow hs.le ht.le,Real.rpow_neg hs.le,Real.rpow_neg ht.le]
  have hsp := (Real.rpow_pos_of_pos hs alpha).ne'
  have inv : s^alpha/t^alpha*(s^alpha)⁻¹ = (t^alpha)⁻¹ := by field_simp
  rw [←mul_assoc,inv]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)

theorem heat_time_multiplier {k : ℝ} (hk : 0<k) (a : ℝ) :
    ∫ s in (0:ℝ)..a, Real.exp (-k*s) = (1-Real.exp (-k*a))/k := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-k*u)/(-k)) (Real.exp (-k*s)) s := by
    have h := (((hasDerivAt_id s).const_mul (-k)).exp.div_const (-k))
    apply h.congr_deriv
    field_simp [hk.ne']
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero,Real.exp_zero]
  field_simp
  ring

/-- The occupation measure of a stationary Gaussian step has zero at every nonzero Fourier mode.
Here F can be either the real or imaginary part of the character. -/
theorem occupation_mode {X : Type*} [MeasurableSpace X] (m : Measure X) (F a : X→ℝ)
    {k : ℝ} (hk : 0<k) (hF : Integrable F m)
    (hstep : Integrable (fun x => F x * Real.exp (-k*a x)) m)
    (hstat : (∫ x, F x * Real.exp (-k*a x) ∂m) = ∫ x, F x ∂m) :
    (∫ x, F x*(∫ s in (0:ℝ)..a x, Real.exp (-k*s)) ∂m)=0 := by
  simp_rw [heat_time_multiplier hk]
  have eqi (x : X) : F x*((1-Real.exp (-k*a x))/k) = (F x-F x*Real.exp (-k*a x))/k := by ring
  simp_rw [eqi]
  rw [integral_div,integral_sub hF hstep,hstat,sub_self,zero_div]

/-- A stationary density dominates all iterates of a heat kernel which is minorized in one step. -/
theorem stationary_iterate {X : Type*} (H : (X→ℝ) →ₗ[ℝ] (X→ℝ)) (hm : Monotone H)
    {w : X→ℝ} {c : ℝ} (hc : 0≤c) (hw : c • H w ≤ w) (n : ℕ) :
    c^n • (H^[n]) w ≤ w := by
  induction n with
  | zero => simp
  | succ n hi =>
    have h := hm hi
    rw [map_smul] at h
    intro x
    have h' := mul_le_mul_of_nonneg_left (h x) hc
    simpa only [Function.iterate_succ_apply',pow_succ',Pi.smul_apply,smul_eq_mul,mul_assoc] using h'.trans (hw x)

theorem density_comparison {X : Type*} (H : (X→ℝ) →ₗ[ℝ] (X→ℝ)) (hm : Monotone H)
    {w h4 : X→ℝ} {c A B K mass : ℝ} (hc : 0<c) (hA : 0<A) (hB : 0<B) (hK : 0≤K)
    (hminor : c • H w ≤ w) (hupper : ∀ x, w x≤K*h4 x)
    (hshort : ∀ x, A*h4 x ≤ mass) (hlong : ∀ x, mass ≤ B*(H^[5] w) x) (x : X) :
    c^5*mass/B ≤ w x ∧ w x ≤ K*(mass/A) := by
  constructor
  · have hi := stationary_iterate H hm hc.le hminor 5 x
    change c^5*(H^[5] w) x ≤ w x at hi
    apply (div_le_iff₀ hB).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hlong x) (pow_nonneg hc.le 5),mul_le_mul_of_nonneg_right hi hB.le]
  · exact (hupper x).trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hA).mpr (by simpa [mul_comm] using hshort x)) hK)

/-- Uniform lower multiplier above the Fourier cutoff. -/
theorem high_frequency {r x : ℝ} (hr : 0≤r) (hr1 : r≤1) (hx : r^2≤x) :
    r^2/2 ≤ 1-Real.exp (-x) := by
  have ht : 0 < 1+r^2 := by positivity
  have he : 1/(1+r^2) ≥ 1/Real.exp (r^2) := one_div_le_one_div_of_le ht
    (by linarith [Real.add_one_le_exp (r^2)])
  have hsmall : r^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (by linarith : 0≤1+r)]
  have hfrac : r^2/2 ≤ 1-1/(1+r^2) := by field_simp; nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hsmall)]
  rw [Real.exp_neg,←one_div]
  apply hfrac.trans
  linarith [one_div_le_one_div_of_le (Real.exp_pos (r^2)) (Real.exp_le_exp.mpr hx)]

private theorem inverse_tangent {p z : ℝ} (hp : 0<p) (hz : 0<z) : 1+p*(1-z) ≤ z^(-p) := by
  rw [Real.rpow_def_of_pos hz]
  nlinarith [Real.add_one_le_exp (Real.log z*(-p)),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hp.le]

/-- The reciprocal power grows at least linearly along any positive Nash energy sequence. -/
theorem nash_step {u v c p : ℝ} (hu : 0<u) (hv : 0<v) (hp : 0<p)
    (h : v ≤ u-c*u^(1+p)) : u^(-p)+p*c ≤ v^(-p) := by
  have hr : c*u^p ≤ 1-v/u := by
    rw [Real.rpow_add hu,Real.rpow_one] at h
    apply (le_sub_iff_add_le).mpr
    apply (mul_le_mul_iff_of_pos_right hu).mp
    field_simp
    linarith
  have hh := (add_le_add_right (mul_le_mul_of_nonneg_left hr hp.le) 1).trans (inverse_tangent hp (div_pos hv hu))
  rw [Real.div_rpow hv.le hu.le,Real.rpow_neg hu.le,div_inv_eq_mul] at hh
  rw [Real.rpow_neg hu.le]
  have hpr := Real.rpow_pos_of_pos hu p
  apply (mul_le_mul_iff_of_pos_right hpr).mp
  simpa [add_mul,inv_mul_cancel₀ hpr.ne',mul_assoc] using hh

theorem nash_growth (a : ℕ→ℝ) {p c : ℝ} (hp : 0<p) (ha : ∀ n, 0<a n)
    (drop : ∀ n, a (n+1) ≤ a n-c*(a n)^(1+p)) (n : ℕ) :
    (a 0)^(-p)+(n:ℝ)*p*c ≤ (a n)^(-p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := nash_step (ha n) (ha (n+1)) hp (drop n)
    push_cast
    linarith

/-- Squaring the fluctuation of two independent samples gives twice the one-sample variance. -/
theorem two_sample_energy {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X→ℝ) (hf : Integrable f μ) (h2 : Integrable (fun x => (f x)^2) μ) :
    (∫ u, (∫ v, (f u-f v)^2 ∂μ) ∂μ) =
      2*((∫ u, (f u)^2 ∂μ)-(∫ u, f u ∂μ)^2) := by
  let m := ∫ u, f u ∂μ
  let q := ∫ u, (f u)^2 ∂μ
  have inner (u : X) : (∫ v, (f u-f v)^2 ∂μ) = (f u)^2 - (2*f u)*m + q := by
    simp only [sub_sq]
    rw [integral_add (f:=fun v => f u^2-(2*f u)*f v) (g:=fun v => f v^2) ((integrable_const _).sub (hf.const_mul (2*f u))) h2,
      integral_sub (f:=fun _ : X => f u^2) (g:=fun v => (2*f u)*f v) (integrable_const _) (hf.const_mul (2*f u)),integral_const,probReal_univ,one_smul,integral_const_mul]
  simp_rw [inner]
  have hm : Integrable (fun u => 2*f u*m) μ := (hf.const_mul 2).mul_const m
  rw [integral_add (f:=fun u => f u^2-2*f u*m) (g:=fun _ => q) (h2.sub hm) (integrable_const _),integral_sub (f:=fun u => f u^2) (g:=fun u => 2*f u*m) h2 hm,
    integral_mul_const, integral_const_mul, integral_const,probReal_univ,one_smul]
  dsimp [m,q]
  ring

/-- Optimize the low/high Fourier splitting inequality at an energy no greater than M. -/
theorem nash_cutoff {u A B M d D : ℝ} (hu : 0<u) (hM : u≤M) (hd : 0<d) (hA : 2*A≤M)
    (split : ∀ R : ℝ, 0<R → R≤1 → u ≤ A*R^d+B*D/R^2) :
    u*(u/M)^(2/d) ≤ 2*B*D := by
  have hm := hu.trans_le hM
  have hz : 0 < u/M := div_pos hu hm
  let R := (u/M)^(1/d)
  have hr : 0<R := Real.rpow_pos_of_pos hz _
  have hr1 : R≤1 := Real.rpow_le_one hz.le ((div_le_one hm).mpr hM) (one_div_nonneg.mpr hd.le)
  have hpow : R^d = u/M := by unfold R; rw [←Real.rpow_mul hz.le]; simp [hd.ne']
  have hsq : R^2 = (u/M)^(2/d) := by
    rw [←Real.rpow_natCast]
    unfold R
    rw [←Real.rpow_mul hz.le]
    congr 1
    push_cast
    ring
  have hupp := split R hr hr1
  rw [hpow] at hupp
  have hb : A*(u/M)≤u/2 := by
    apply (mul_le_mul_iff_of_pos_right hm).mp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hA hu.le]
  have hl : u/2 ≤ B*D/R^2 := by linarith
  have hcl := (le_div_iff₀ (sq_pos_of_pos hr)).mp hl
  rw [hsq] at hcl
  linarith

/-- Combine the two heat Taylor remainders in the slow-period effective diffusivity expansion. -/
theorem slow_period_error {t A J m B R S : ℝ} (ht : 0≤t)
    (hn : |1-A*m+t*B/4|≤R*t^2) (hb : |B-m*J|≤S*t) :
    |1-(A-t*J/4)*m| ≤ (R+S/4)*t^2 := by
  have heq : 1-(A-t*J/4)*m = (1-A*m+t*B/4) + (t/4)*(m*J-B) := by ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg ht (by norm_num)),abs_sub_comm (m*J)]
  nlinarith [mul_le_mul_of_nonneg_left hb (div_nonneg ht (by norm_num : (0:ℝ)≤4))]

end StaticGaussianWalk
