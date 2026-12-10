import OMAStatements.S_mo_203935

/-! End-to-end proof for the regulated complex product integral in MO 203935.
The direct Fourier transform, dominated local limit, first central correction
and exponential contour shift are established below.
Source: https://mathoverflow.net/questions/203935
Credit: @seionwon
-/

/-!
# From the complex product integral to a four-dimensional Fourier profile

Source: https://mathoverflow.net/questions/203935
Credit: @seionwon

At a single site the Laplace multiplier is the ordinary power series of
the characteristic function of a uniform direction in four dimensions.
Gaussian Fourier inversion identifies the observable with the density
of the corresponding random flight. The two frequency estimates below
are independent of the regulator c and the time horizon T.
-/

namespace OMA.R_mo_203935_R1
open MeasureTheory Filter Complex
open OMA.S_mo_203935
open scoped Topology BigOperators Real

/-- Exact normalized Fourier formula in dimension four, together with
absolute convergence and the single-site normalization. -/
def H1 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  ∀ T c : ℝ, 0<T → 0<c →
    (∀ N : ℕ, 0<N →
      mass (T/(N : ℝ)) c = -2*(Real.pi : ℂ)*((T/(N : ℝ) : ℝ) : ℂ) ∧
      meanTime N T c = (T : ℂ)^2/(2*(N : ℂ))) ∧
    (∀ N : ℕ, 5≤N → ∀ R : ℝ, Integrable (integrand N T c R)) ∧
    ∀ N : ℕ, 5≤N → ∀ R : ℝ,
      normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4)*p N (Real.sqrt N*R/T)

/-- The central Fourier local limit, with its first correction at the origin. -/
def H2 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  (∀ a : ℝ, Tendsto (fun N : ℕ => p N a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ) : ℂ))) ∧
  Tendsto (fun N : ℕ => (N : ℂ)*(p N 0-1)) atTop (𝓝 (-1))

/-- Strict improvement over the Gaussian exponential rate away from the
origin. Exponential tilting of the positive spherical convolution
gives this bound, including displacements outside its compact support. -/
def H3 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  ∀ ρ : ℝ, ρ≠0 → ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ᶠ N : ℕ in atTop,
    ‖p N (Real.sqrt N*ρ)‖ ≤ C*(N : ℝ)^2*Real.exp (-(2*ρ^2+δ)*(N : ℝ))

private theorem phi_exact {T : ℝ} (hT : 0<T) {N : ℕ} (hN : 0<N) (R : ℝ) :
    phi R ((T : ℂ)^2/(2*(N : ℂ))) =
      (4*(N : ℂ)^2/(T : ℂ)^4)*((Real.exp (-2*(Real.sqrt N*R/T)^2) : ℝ) : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs : ((Real.sqrt (N : ℝ) : ℝ) : ℂ)^2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have he : -((R : ℂ)^2) / ((T : ℂ)^2/(2*(N : ℂ))) =
      ((-2*(Real.sqrt N*R/T)^2 : ℝ) : ℂ) := by
    push_cast; rw [div_pow,mul_pow,hs]; field_simp [hn,ht] <;> ring
  rw [phi, he, ← Complex.ofReal_exp]
  field_simp [hn,ht] <;> ring

private theorem ratio_exact {p : ℕ → ℝ → ℂ} {T c : ℝ} (hT : 0<T) {N : ℕ} (hN : 0<N)
    (hm : meanTime N T c = (T : ℂ)^2/(2*(N : ℂ))) (R : ℝ)
    (hn : normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4) * p N (Real.sqrt N*R/T)) :
    ratio N T c R = p N (Real.sqrt N*R/T) /
      ((Real.exp (-2*(Real.sqrt N*R/T)^2) : ℝ) : ℂ) := by
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [ratio, hm, hn, phi_exact hT hN]
  exact mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn')) (pow_ne_zero _ ht))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_203935.main := by
  intro exactFormula center tail T c hT hc
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  change (∀ a : ℝ, Tendsto (fun N : ℕ => p N a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ) : ℂ))) ∧
    Tendsto (fun N : ℕ => (N : ℂ)*(p N 0-1)) atTop (𝓝 (-1)) at center
  obtain ⟨finite,hi,hp⟩ := exactFormula T c hT hc
  change ∀ N : ℕ, 5≤N → ∀ R : ℝ,
    normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4)*p N (Real.sqrt N*R/T) at hp
  have hr {N : ℕ} (hN : 5≤N) (R : ℝ) := ratio_exact hT (by omega : 0<N)
    (finite N (by omega)).2 R (hp N hN R)
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨finite,hi,?_,?_,?_⟩
  · intro R hR
    let ρ := R/T
    have hnz : ρ≠0 := div_ne_zero hR hT.ne'
    obtain ⟨δ,C,hδ,hC,hb⟩ := tail ρ hnz
    change ∀ᶠ N : ℕ in atTop, ‖p N (Real.sqrt N*ρ)‖ ≤ C*(N : ℝ)^2*Real.exp (-(2*ρ^2+δ)*(N : ℝ)) at hb
    have cv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 δ hδ).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have bound : Tendsto (fun N : ℕ => C*(N : ℝ)^2*Real.exp (-δ*N)) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_assoc] using cv.const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ bound
    filter_upwards [hb,eventually_ge_atTop 5] with N hn hN
    rw [hr hN,norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have a : Real.sqrt N*R/T = Real.sqrt N*ρ := by dsimp [ρ]; ring
    have e : -2*(Real.sqrt N*ρ)^2 = -2*ρ^2*(N : ℝ) := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    rw [a,e,div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ _ := hn
      _ = _ := by
        rw [show -(2*ρ^2+δ)*(N : ℝ) = (-δ*N)+(-2*ρ^2*N) by ring,Real.exp_add]; ring
  · intro r
    have hne : ((Real.exp (-2*r^2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h := (center.1 r).div_const (((Real.exp (-2*r^2)) : ℝ) : ℂ)
    rw [div_self hne] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega))).ne'
    have e : Real.sqrt N*(T*r/Real.sqrt N)/T=r := by field_simp [hs,hT.ne']
    rw [hr hN,e]
  · have h := center.2.const_mul (4/(T : ℂ)^4)
    have el : 4/(T : ℂ)^4*(-1) = -4/(T : ℂ)^4 := by ring
    rw [el] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
    rw [hp N hN, (finite N (by omega)).2, phi_exact hT (by omega)]
    simp only [mul_zero,zero_div,zero_pow (by decide : 2≠0),Real.exp_zero,Complex.ofReal_one,mul_one]
    field_simp [hn,ht] <;> ring

end OMA.R_mo_203935_R1

/-!
# The one-sided polynomial Laplace integral

Integration by parts on a half-line, including complex parameters.
-/

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform Real

noncomputable def lapFun (a : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^k * Complex.exp (-a * (x : ℂ))

theorem lap_integrable (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (lapFun a k) (Ioi 0) := by
  have hpos : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hpos zero_lt_one ha
  refine (integrable_norm_iff (by unfold lapFun; fun_prop)).mp ?_
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change 0 < x at hx
  simp [lapFun, Real.rpow_natCast, Complex.norm_exp, Complex.mul_re, abs_of_pos hx]

theorem lap_tendsto (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    Tendsto (lapFun a k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) a.re ha).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [lapFun, Real.rpow_natCast, Complex.norm_exp, Complex.mul_re, abs_of_pos hx]

theorem lap_integral (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    ∫ x : ℝ in Ioi 0, lapFun a k x = (k.factorial : ℂ) / a^(k+1) := by
  have hne : a ≠ 0 := by intro e; simp [e] at ha
  induction k with
  | zero =>
    simpa [lapFun] using (integral_exp_mul_complex_Ioi (a := -a) (by simpa) 0)
  | succ k ih =>
    have der : ∀ x : ℝ, HasDerivAt (lapFun a (k+1))
        (((k+1 : ℕ) : ℂ) * lapFun a k x - a * lapFun a (k+1) x) x := by
      intro x
      have h₁ := ((hasDerivAt_id (x : ℂ)).pow (k+1))
      have h₂ := ((hasDerivAt_id (x : ℂ)).const_mul (-a)).cexp
      convert ((h₁.mul h₂).comp_ofReal) using 1
      · funext y; simp [lapFun]
      · simp [lapFun, Nat.cast_add]; ring
    have v := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := lapFun a (k+1)) (fun x _ => der x)
      (((lap_integrable a ha k).const_mul ((k+1 : ℕ) : ℂ)).sub
        ((lap_integrable a ha (k+1)).const_mul a)) (lap_tendsto a ha (k+1))
    rw [integral_sub ((lap_integrable a ha k).const_mul _) ((lap_integrable a ha (k+1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at v
    have hz : lapFun a (k+1) 0 = 0 := by simp [lapFun]
    rw [hz, sub_self] at v
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ a (k+1)]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hne) hne)).mpr
    have hv := sub_eq_zero.mp v
    field_simp [hne] at hv
    linear_combination -hv

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform Real

noncomputable def vertical (c x : ℝ) : ℂ := (c : ℂ) + (x : ℂ)*I

@[simp] theorem vertical_re (c x : ℝ) : (vertical c x).re = c := by simp [vertical]
@[simp] theorem vertical_im (c x : ℝ) : (vertical c x).im = x := by simp [vertical]

theorem vertical_ne {c : ℝ} (hc : 0<c) (x : ℝ) : vertical c x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hc.ne' this

theorem vertical_sq (c x : ℝ) : ‖vertical c x‖^2 = x^2+c^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, vertical_re, vertical_im]; ring

theorem integrable_inverse_line {c : ℝ} (hc : 0<c) (k : ℕ) :
    Integrable (fun x : ℝ => (vertical c x)⁻¹ ^ (k+2)) := by
  have hcauchy := (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := ⟨c,hc.le⟩)).const_mul
    (Real.pi / c)
  have hbase : Integrable (fun x : ℝ => (x^2+c^2)⁻¹) := by
    refine hcauchy.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.pi / c * (Real.pi⁻¹ * c * ((x-0)^2+c^2)⁻¹) = (x^2+c^2)⁻¹
    rw [sub_zero, ← mul_assoc, show Real.pi/c*(Real.pi⁻¹*c)=1 by field_simp [Real.pi_ne_zero,hc.ne'], one_mul]
  refine (hbase.const_mul (c⁻¹^k)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Continuous.aestronglyMeasurable
    exact ((show Continuous (vertical c) by unfold vertical; fun_prop).inv₀ (vertical_ne hc)).pow _
  · have hl : c ≤ ‖vertical c x‖ := by simpa using Complex.re_le_norm (vertical c x)
    have hi := (inv_le_inv₀ (hc.trans_le hl) hc).mpr hl
    change ‖(vertical c x)⁻¹ ^ (k+2)‖ ≤ c⁻¹^k*(x^2+c^2)⁻¹
    rw [norm_pow,norm_inv,pow_add,← vertical_sq, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi k) (by positivity)

noncomputable def halfWave (c : ℝ) (k : ℕ) : ℝ → ℂ :=
  (Ioi 0).indicator (lapFun ((2*Real.pi*c : ℝ) : ℂ) k)

theorem halfWave_integrable {c : ℝ} (hc : 0<c) (k : ℕ) : Integrable (halfWave c k) := by
  apply (integrable_indicator_iff measurableSet_Ioi).2
  exact lap_integrable _ (by simpa using (show 0<2*Real.pi*c by positivity)) _

theorem halfWave_continuousAt {c t : ℝ} (ht : 0<t) (k : ℕ) : ContinuousAt (halfWave c k) t := by
  apply (show ContinuousAt (lapFun ((2*Real.pi*c : ℝ) : ℂ) k) t by unfold lapFun; fun_prop).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  simp [halfWave, hx]

theorem halfWave_transform {c : ℝ} (hc : 0<c) (k : ℕ) (x : ℝ) :
    𝓕 (halfWave c k) x =
      (k.factorial : ℂ) / (((2*Real.pi : ℝ) : ℂ) * vertical c x)^(k+1) := by
  have ha : 0 < (((2*Real.pi : ℝ) : ℂ) * vertical c x).re := by
    simp [Complex.mul_re]; positivity
  rw [Real.fourier_real_eq_integral_exp_smul, ← lap_integral _ ha k, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioi (0 : ℝ)
  · simp only [halfWave, Set.indicator_of_mem h, smul_eq_mul, lapFun]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    unfold vertical
    ring
  · simp [halfWave, h]

theorem halfWave_transform_integrable {c : ℝ} (hc : 0<c) (k : ℕ) :
    Integrable (𝓕 (halfWave c (k+1))) := by
  refine ((integrable_inverse_line hc k).const_mul
    ((((k+1).factorial : ℕ) : ℂ) / ((2*Real.pi : ℝ) : ℂ)^(k+2))).congr ?_
  filter_upwards with x
  rw [halfWave_transform hc, mul_pow, inv_pow]
  ring

/-- Fourier inversion computes the complex contour moment at every positive frequency. -/
theorem vertical_moment {c ε : ℝ} (hc : 0<c) (hε : 0<ε) (k : ℕ) :
    (∫ x : ℝ, Complex.exp (I * (ε : ℂ) * (x : ℂ)) * (vertical c x)⁻¹ ^ (k+2)) =
    ((2*Real.pi : ℝ) : ℂ) * (ε : ℂ)^(k+1) * Complex.exp (-(c : ℂ)*(ε : ℂ)) /
      ((k+1).factorial : ℂ) := by
  let q : ℝ := 2*Real.pi
  have hq : 0<q := by dsimp [q]; positivity
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : ((k+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
  have ht : 0<ε/q := div_pos hε hq
  have h := (halfWave_integrable hc (k+1)).fourierInv_fourier_eq
    (halfWave_transform_integrable hc k) (halfWave_continuousAt ht _)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  let A : ℂ := ((k+1).factorial : ℂ)/(q : ℂ)^(k+2)
  have eqint : (fun x : ℝ =>
      Complex.exp (((-2 * Real.pi * x * -(ε/q) : ℝ) : ℂ) * I) • 𝓕 (halfWave c (k+1)) x) =
      fun x : ℝ => A * (Complex.exp (I * (ε : ℂ) * (x : ℂ)) * (vertical c x)⁻¹ ^ (k+2)) := by
    funext x
    have he : -2 * Real.pi * x * -(ε/q) = ε*x := by
      dsimp [q]; field_simp [Real.pi_ne_zero]
    simp only [he, Complex.ofReal_mul, smul_eq_mul, halfWave_transform hc, mul_pow, inv_pow]
    dsimp only [A,q]
    push_cast
    ring
  rw [eqint, integral_const_mul] at h
  have ht' : ε/q ∈ Ioi (0 : ℝ) := ht
  simp only [halfWave, Set.indicator_of_mem ht',lapFun] at h
  have ee : -((2*Real.pi*c : ℝ) : ℂ) * ((ε/q : ℝ) : ℂ) = -(c : ℂ)*(ε : ℂ) := by
    change -((q*c : ℝ) : ℂ) * _ = _
    push_cast
    field_simp [hq']
  rw [ee, Complex.ofReal_div] at h
  change _ = (q : ℂ) * _ * _ / _
  have hA : A ≠ 0 := div_ne_zero hk (pow_ne_zero _ hq')
  rw [mul_comm A] at h
  rw [(eq_div_iff hA).mpr h]
  dsimp only [A]
  rw [div_pow, div_div_eq_mul_div, pow_succ (q : ℂ) (k+1)]
  field_simp [hq',hk]

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped Topology Real

theorem point_vertical (c x : ℝ) : point c x = -I * vertical c x := by
  unfold point vertical
  linear_combination (x : ℂ) * Complex.I_mul_I

theorem point_inv (c x : ℝ) : (point c x)⁻¹ = I * (vertical c x)⁻¹ := by
  rw [point_vertical,mul_inv_rev]; simp [mul_comm]

theorem weight_vertical (c ε x : ℝ) :
    weight ε c x = -Complex.exp ((ε : ℂ)*(c : ℂ)) *
      (Complex.exp (I*(ε : ℂ)*(x : ℂ)) * (vertical c x)⁻¹^2) := by
  have he : I*(ε : ℂ)*point c x = (ε : ℂ)*(c : ℂ)+I*(ε : ℂ)*(x : ℂ) := by
    unfold point
    linear_combination -((ε : ℂ)*(c : ℂ))*Complex.I_mul_I
  rw [weight,point_inv,he,Complex.exp_add,mul_pow,Complex.I_sq]; ring

/-- Every unnormalized moment of a single summand, including its mass. -/
theorem one_site_moment {c ε : ℝ} (hc : 0<c) (he : 0<ε) (k : ℕ) :
    (∫ x : ℝ, weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) =
      -((2*Real.pi : ℝ) : ℂ) * (ε : ℂ)^(2*k+1) / ((k+1).factorial : ℂ) := by
  have e : (fun x : ℝ => weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) =
      fun x : ℝ => (-Complex.exp ((ε : ℂ)*(c : ℂ))*(ε : ℂ)^k) *
          (Complex.exp (I*(ε : ℂ)*(x : ℂ))*(vertical c x)⁻¹^(k+2)) := by
    funext x
    rw [weight_vertical,point_inv]
    have ei : -I*(ε : ℂ)*(I*(vertical c x)⁻¹) = (ε : ℂ)*(vertical c x)⁻¹ := by
      linear_combination -((ε : ℂ)*(vertical c x)⁻¹)*Complex.I_mul_I
    rw [ei, mul_pow, pow_add]
    ring
  rw [e,integral_const_mul,vertical_moment hc he]
  have ec : Complex.exp (-(c : ℂ)*(ε : ℂ)) = (Complex.exp ((ε : ℂ)*(c : ℂ)))⁻¹ := by
    rw [neg_mul,mul_comm (c : ℂ),Complex.exp_neg]
  rw [ec,show 2*k+1=k+(k+1) by omega,pow_add]
  field_simp [Complex.exp_ne_zero] <;> ring

theorem mass_eq {c ε : ℝ} (hc : 0<c) (he : 0<ε) :
    mass ε c = -2 * (Real.pi : ℂ) * (ε : ℂ) := by
  simpa [mass] using one_site_moment hc he 0

theorem mean_eq {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 0<N) :
    meanTime N T c = (T : ℂ)^2/(2*(N : ℂ)) := by
  let ε := T/(N : ℝ)
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : 0<ε := div_pos hT hn
  have ep : (ε : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have m := one_site_moment hc he 1
  have eqfun : (fun x : ℝ => weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^1) =
      fun x : ℝ => ((-I)*(ε : ℂ))*(weight ε c x*(point c x)⁻¹) := by
    funext x; ring
  rw [eqfun,integral_const_mul] at m
  change (-I)*(ε : ℂ)*(N : ℂ)*(_ / mass ε c) = _
  rw [mass_eq hc he]
  have h : (ε : ℂ)=(T : ℂ)/(N : ℂ) := by simp [ε]
  norm_num at m
  field_simp [hp,ep,hn'] at m ⊢
  have heq : (ε : ℂ)*(N : ℂ) = (T : ℂ) := by rw [h]; field_simp [hn']
  rw [← heq]
  linear_combination -(N : ℂ)^2*m

end OMA.Polyakov

/-! Absolute convergence for the test integral in dimension at least five. -/
namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def lineQ (c x : ℝ) := (x^2+c^2)⁻¹

theorem lineQ_pos {c : ℝ} (hc : 0<c) (x : ℝ) : 0<lineQ c x := by
  unfold lineQ; positivity

theorem lineQ_integrable {c b : ℝ} (hc : 0<c) (hb : 1/2<b) :
    Integrable (fun x : ℝ => (lineQ c x)^b) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=2*b)
    (by simpa using (show 1<2*b by linarith))
  have h₁ := (h.comp_mul_left' (inv_ne_zero hc.ne')).const_mul ((c^2)^(-b))
  refine h₁.congr (Eventually.of_forall fun x => ?_)
  have he : c^2 * (1+(c⁻¹*x)^2) = x^2+c^2 := by field_simp [hc.ne'] <;> ring
  have hi : -(2*b)/2 = -b := by ring
  dsimp only
  rw [hi,Real.norm_eq_abs,sq_abs, ← Real.mul_rpow (sq_nonneg c) (by positivity),he,
    lineQ,Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

theorem timeSum_re {N : ℕ} (c ε : ℝ) (x : Fin N → ℝ) :
    (timeSum ε c x).re = ε*c*∑ j, lineQ c (x j) := by
  have h : timeSum ε c x = (ε : ℂ) * ∑ j, (vertical c (x j))⁻¹ := by
    simp only [timeSum,point_inv,← Finset.mul_sum]
    linear_combination -((ε : ℂ)*∑ j, (vertical c (x j))⁻¹)*Complex.I_mul_I
  rw [h, Complex.re_ofReal_mul, Complex.re_sum, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.inv_re,← Complex.sq_norm,vertical_sq,lineQ,div_eq_mul_inv]

theorem weight_norm (c ε x : ℝ) :
    ‖weight ε c x‖ = Real.exp (ε*c)*lineQ c x := by
  rw [weight_vertical]
  simp [Complex.norm_exp, Complex.mul_re, inv_pow, vertical_sq, lineQ]

theorem phi_bound {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    ‖phi R s‖ ≤ (s.re⁻¹)^2 := by
  have hi : 0≤(s⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg hs.le (Complex.normSq_nonneg _)
  have hneg : (-((R : ℂ)^2)/s).re ≤ 0 := by
    rw [div_eq_mul_inv,← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hi
  have he := Real.exp_le_one_iff.mpr hneg
  have hn : s.re ≤ ‖s‖ := Complex.re_le_norm _
  rw [phi,norm_mul,norm_pow,norm_inv,Complex.norm_exp]
  apply (mul_le_of_le_one_right (by positivity) he).trans
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hs.trans_le hn) hs).mpr hn) _

theorem product_bound {N : ℕ} (hN : 5≤N) (u : Fin N → ℝ) (hu : ∀j,0<u j) :
    (∏ j, u j) ≤ (∏ j, (u j)^(1-2/(N : ℝ))) * (∑ j, u j)^2 := by
  have hn : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let b := 2/(N : ℝ)
  have hb : 0≤b := by dsimp [b]; positivity
  have hs : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have e (j) : u j = (u j)^(1-b) * (u j)^b := by
    rw [← Real.rpow_add (hu j), sub_add_cancel, Real.rpow_one]
  calc
    _ = (∏ j, (u j)^(1-b)) * ∏ j, (u j)^b := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => e j)
    _ ≤ (∏ j, (u j)^(1-b)) * ∏ _j : Fin N, (∑ i, u i)^b := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu j).le _)
      apply Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hu j).le _)
      intro j _
      apply Real.rpow_le_rpow (hu j).le _ hb
      exact Finset.single_le_sum (fun i _ => (hu i).le) (Finset.mem_univ j)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast ((∑ i, u i)^b),
        ← Real.rpow_mul hs.le, show b*(N : ℝ)=2 by dsimp [b]; field_simp [hn.ne']]
      norm_num [b]

theorem time_pos {N : ℕ} (hN : 0<N) {ε c : ℝ} (he : 0<ε) (hc : 0<c) (x : Fin N → ℝ) :
    0 < (timeSum ε c x).re := by
  rw [timeSum_re]
  apply mul_pos (mul_pos he hc) (Finset.sum_pos (fun i _ => lineQ_pos hc (x i)) _)
  exact ⟨⟨0,hN⟩,Finset.mem_univ _⟩

/-- This stronger bound also justifies Fubini with four additional Fourier variables. -/
theorem kernel_majorant {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hN : 5≤N) :
    Integrable (fun x : Fin N → ℝ => (∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹)^2) := by
  let b := 1-2/(N : ℝ)
  have hn : (5 : ℝ)≤N := by exact_mod_cast hN
  have hn' : (0 : ℝ)<N := by linarith
  have hb : 1/2 < b := by
    dsimp [b]; rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn']; linarith
  have hprod : Integrable (fun x : Fin N → ℝ => ∏ j, (lineQ c (x j))^b) :=
    Integrable.fin_nat_prod (μ := fun _ => (volume : Measure ℝ)) (fun _ => lineQ_integrable hc hb)
  refine (hprod.const_mul ((Real.exp (ε*c))^N*(ε*c)⁻¹^2)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [timeSum,weight,point]
    fun_prop
  · filter_upwards with x
    let s := ∑ j, lineQ c (x j)
    have hs : 0<s := Finset.sum_pos (fun j _ => lineQ_pos hc (x j)) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    have h2 := product_bound hN (fun j => lineQ c (x j)) (fun j => lineQ_pos hc (x j))
    change (∏ j, lineQ c (x j)) ≤ (∏ j, (lineQ c (x j))^b)*s^2 at h2
    change ‖(∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (sq_nonneg _)),timeSum_re]
    simp only [weight_norm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hs' : s^2 * ((ε*c*s)⁻¹)^2 = (ε*c)⁻¹^2 := by field_simp [hs.ne',he.ne',hc.ne']
    calc
      _ = Real.exp (ε*c)^N * ((∏ j, lineQ c (x j)) * ((ε*c*s)⁻¹)^2) := by dsimp [s]; ring
      _ ≤ Real.exp (ε*c)^N * (((∏ j, (lineQ c (x j))^b)*s^2) * ((ε*c*s)⁻¹)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by positivity)
      _ = _ := by rw [mul_assoc (∏ j, (lineQ c (x j))^b),hs']; ring

theorem absolute_integral {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    Integrable (integrand N T c R) := by
  let ε := T/(N : ℝ)
  have hn : 0<N := by omega
  have he : 0<ε := div_pos hT (by exact_mod_cast hn)
  refine (kernel_majorant he hc hN).mono' ?_ (Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun x : Fin N → ℝ => integrand N T c R x)
    simp only [integrand,phi,timeSum,weight,point]
    fun_prop
  · change ‖(∏ j, weight ε c (x j))*phi R (timeSum ε c x)‖ ≤ _
    rw [norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left (phi_bound (time_pos hn he hc x) R)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def summand (ε c x : ℝ) : ℂ := (-I)*(ε : ℂ)*(point c x)⁻¹

noncomputable def diskSeries (v : ℂ) : ℂ :=
  ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))

theorem summand_bound {ε c : ℝ} (hc : 0<c) (he : 0<ε) (x : ℝ) :
    ‖summand ε c x‖ ≤ ε/c := by
  have hl : c≤‖vertical c x‖ := by simpa using Complex.re_le_norm (vertical c x)
  have hi := (inv_le_inv₀ (hc.trans_le hl) hc).mpr hl
  simp only [summand,point_inv,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hi he.le

/-- Laplace multiplier of the normalized one-site complex weight, at every complex argument. -/
theorem integrated_multiplier {ε c : ℝ} (hc : 0<c) (he : 0<ε) (z : ℂ) :
    (∫ x : ℝ, weight ε c x * Complex.exp (z*summand ε c x)) =
      mass ε c * diskSeries (z*(ε : ℂ)^2) := by
  let F (k : ℕ) (x : ℝ) := weight ε c x * ((z*summand ε c x)^k/(k.factorial : ℂ))
  let B := ‖z‖*(ε/c)
  let G (k : ℕ) (x : ℝ) := ‖weight ε c x‖ * (B^k/(k.factorial : ℝ))
  have hb (x : ℝ) : ‖z*summand ε c x‖ ≤ B := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (summand_bound hc he x) (norm_nonneg _)
  have hw : Integrable (weight ε c) := by
    apply Integrable.of_integral_ne_zero
    change mass ε c ≠ 0
    rw [mass_eq hc he]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast he.ne')
  have hB := NormedSpace.expSeries_div_hasSum_exp B
  have hp : HasSum (fun k => ∫ x : ℝ, F k x)
      (∫ x : ℝ, weight ε c x * Complex.exp (z*summand ε c x)) := by
    apply hasSum_integral_of_dominated_convergence G
    · intro k; dsimp [F,summand,weight,point]; fun_prop
    · intro k; filter_upwards with x
      change ‖weight ε c x * ((z*summand ε c x)^k/(k.factorial : ℂ))‖ ≤ _
      rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) k) (by positivity))
        (norm_nonneg _)
    · filter_upwards with x; exact (hB.mul_left ‖weight ε c x‖).summable
    · refine (hw.norm.mul_const (NormedSpace.exp B)).congr (Eventually.of_forall fun x => ?_)
      exact (hB.mul_left ‖weight ε c x‖).tsum_eq.symm
    · filter_upwards with x
      simpa only [F,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z*summand ε c x)).mul_left (weight ε c x)
  have ht (k : ℕ) : (∫ x : ℝ, F k x) = mass ε c *
      ((z*(ε : ℂ)^2)^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))) := by
    have eq : F k = fun x : ℝ => (z^k/(k.factorial : ℂ)) *
        (weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) := by
      funext x; simp only [F,summand,mul_pow]; ring
    rw [eq,integral_const_mul,one_site_moment hc he,mass_eq hc he]
    push_cast
    rw [pow_succ (ε : ℂ) (2*k),mul_pow z, pow_mul]
    ring
  rw [← hp.tsum_eq, diskSeries, ← tsum_mul_left]
  exact tsum_congr ht

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def energy (t : Fin 4 → ℝ) : ℝ := ∑ i, (t i)^2
noncomputable def phase (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (I*(2*(R : ℂ))*(t 0 : ℂ))
noncomputable def heat (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-s*(energy t : ℂ) + I*(2*(R : ℂ))*(t 0 : ℂ))

theorem heat_factor (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    heat s R t = phase R t * Complex.exp (-s*(energy t : ℂ)) := by
  simp [heat,phase,Complex.exp_add,mul_comm]

private theorem heat_form (s : ℂ) (R : ℝ) :
    heat s R = fun t : Fin 4 → ℝ =>
      Complex.exp (-s*∑ i, (t i : ℂ)^2 +
        ∑ i : Fin 4, (if i=0 then I*(2*(R : ℂ)) else 0)*(t i : ℂ)) := by
  funext t
  simp [heat,energy,ite_mul]

theorem heat_integrable {s : ℂ} (hs : 0<s.re) (R : ℝ) : Integrable (heat s R) := by
  rw [heat_form]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add hs _

theorem heat_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, heat s R t) = (Real.pi : ℂ)^2*phi R s := by
  rw [heat_form, GaussianFourier.integral_cexp_neg_mul_sum_add hs]
  have hsq : (I*(2*(R : ℂ)))^2 = -4*(R : ℂ)^2 := by
    rw [mul_pow,Complex.I_sq]; ring
  simp only [Fintype.card_fin, Nat.cast_ofNat, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_ite_eq', Finset.mem_univ, if_true,hsq]
  rw [show (4 : ℂ)/2=2 by norm_num,Complex.cpow_ofNat,div_pow]
  have hh : -4*(R : ℂ)^2/(4*s) = -((R : ℂ)^2)/s := by ring
  rw [hh,phi]; ring

theorem heat_norm (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    ‖heat s R t‖=Real.exp (-s.re*energy t) := by
  simp [heat,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem heat_norm_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, ‖heat s R t‖) = Real.pi^2*(s.re⁻¹)^2 := by
  simp only [heat_norm]
  have eq : (fun t : Fin 4 → ℝ => Real.exp (-s.re*energy t)) =
      fun t => ∏ i, Real.exp (-s.re*(t i)^2) := by
    funext t; rw [energy, Finset.mul_sum, Real.exp_sum]
  rw [eq,integral_fintype_prod_volume_eq_pow (ι:=Fin 4) (fun u : ℝ => Real.exp (-s.re*u^2)),
    Fintype.card_fin, integral_gaussian, show (4:ℕ)=2*2 by decide, pow_mul,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hs.le)]
  ring

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def joint {N : ℕ} (ε c R : ℝ) (x : Fin N → ℝ) (t : Fin 4 → ℝ) : ℂ :=
  (∏ j, weight ε c (x j)) * heat (timeSum ε c x) R t

theorem joint_integrable {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    Integrable (Function.uncurry (joint (N:=N) ε c R)) (volume.prod volume) := by
  apply (integrable_prod_iff ?_).mpr
  · refine ⟨Eventually.of_forall (fun x => ?_),?_⟩
    · change Integrable (fun t : Fin 4 → ℝ => (∏ j, weight ε c (x j)) * heat (timeSum ε c x) R t)
      exact (heat_integrable (time_pos (by omega : 0<N) he hc x) R).const_mul _
    · refine ((kernel_majorant he hc hN).const_mul (Real.pi^2)).congr
        (Eventually.of_forall fun x => ?_)
      change Real.pi^2*((∏ j, ‖weight ε c (x j)‖)*_) = ∫ t : Fin 4 → ℝ, ‖joint ε c R x t‖
      simp only [joint,norm_mul,norm_prod,integral_const_mul,
        heat_norm_integral (time_pos (by omega : 0<N) he hc x)]
      ring
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun xt : (Fin N → ℝ) × (Fin 4 → ℝ) => joint ε c R xt.1 xt.2)
    simp only [joint,heat,timeSum,energy,weight,point]
    fun_prop

theorem joint_time_integral {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hn : 0<N)
    (R : ℝ) (x : Fin N → ℝ) :
    (∫ t, joint ε c R x t) = (Real.pi : ℂ)^2*((∏ j, weight ε c (x j))*phi R (timeSum ε c x)) := by
  simp only [joint,integral_const_mul,heat_integral (time_pos hn he hc x)]
  ring

theorem joint_site_integral {ε c : ℝ} (he : 0<ε) (hc : 0<c) (N : ℕ) (R : ℝ) (t : Fin 4 → ℝ) :
    (∫ x : Fin N → ℝ, joint ε c R x t) =
      mass ε c ^ N * (phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N) := by
  let u : ℂ := energy t
  have elem (x : Fin N → ℝ) :
      -(timeSum ε c x)*u = ∑ j, (-u)*summand ε c (x j) := by
    simp only [timeSum,summand,← Finset.mul_sum]
    ring
  have eq : (fun x : Fin N → ℝ => joint ε c R x t) = fun x =>
      phase R t * ∏ j, (weight ε c (x j)*Complex.exp ((-u)*summand ε c (x j))) := by
    funext x
    rw [joint,heat_factor,show -(timeSum ε c x)*(energy t : ℂ) = _ from elem x,
      Complex.exp_sum,Finset.prod_mul_distrib]
    ring
  rw [eq, integral_const_mul, integral_fintype_prod_volume_eq_pow (ι:=Fin N)
    (fun v : ℝ => weight ε c v*Complex.exp ((-u)*summand ε c v)),Fintype.card_fin,
    integrated_multiplier hc he, mul_pow]
  dsimp [u]
  ring

theorem normalized_fourier {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    normalized N T c R = ((Real.pi : ℂ)^2)⁻¹ *
      ∫ t : Fin 4 → ℝ, phase R t * diskSeries (-(energy t : ℂ)*((T/(N : ℝ) : ℝ) : ℂ)^2)^N := by
  let ε := T/(N : ℝ)
  have hn : 0<N := by omega
  have he : 0<ε := div_pos hT (by exact_mod_cast hn)
  have hm : mass ε c ≠ 0 := by
    rw [mass_eq hc he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast he.ne')
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs := integral_integral_swap (joint_integrable he hc hN R)
  simp only [joint_time_integral he hc hn, joint_site_integral he hc,
    integral_const_mul] at hs
  change (∫ x : Fin N → ℝ, (∏ j, weight ε c (x j))*phi R (timeSum ε c x)) / mass ε c^N =
    ((Real.pi : ℂ)^2)⁻¹ * ∫ t : Fin 4 → ℝ, phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N
  apply (div_eq_iff (pow_ne_zero _ hm)).mpr
  calc
    _ = ((Real.pi : ℂ)^2)⁻¹ * ((Real.pi : ℂ)^2 *
      ∫ x : Fin N → ℝ, (∏ j, weight ε c (x j))*phi R (timeSum ε c x)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp),one_mul]
    _ = _ := by rw [hs]; ring

/-- The Fourier profile in diffusive coordinates, divided by the Gaussian height at zero. -/
noncomputable def profile (N : ℕ) (a : ℝ) : ℂ :=
  (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, phase a t * diskSeries (-(energy t : ℂ)/(N : ℂ))^N

theorem normalized_profile {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4) * profile N (Real.sqrt N*R/T) := by
  let d := Real.sqrt N/T
  let ε := T/(N : ℝ)
  let F := fun t : Fin 4 → ℝ => phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N
  have hn : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : 0<d := div_pos (Real.sqrt_pos.mpr hn) hT
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : Real.sqrt (N : ℝ)^2 = N := Real.sq_sqrt hn.le
  have hd2 : d^2*ε^2 = (N : ℝ)⁻¹ := by
    dsimp [d,ε]; rw [div_pow,div_pow,hq]; field_simp [hT.ne',hn.ne']
  have hd4 : d^4 = (N : ℝ)^2/T^4 := by
    dsimp [d]; rw [div_pow, show (4:ℕ)=2*2 by decide, pow_mul,hq,pow_mul]
  have eng (t : Fin 4 → ℝ) : energy (d • t) = d^2*energy t := by
    simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have es (t : Fin 4 → ℝ) : F (d • t) = phase (Real.sqrt N*R/T) t *
      diskSeries (-(energy t : ℂ)/(N : ℂ))^N := by
    have hphase : phase R (d • t) = phase (Real.sqrt N*R/T) t := by
      simp only [phase,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      dsimp [d]; push_cast; congr 1; ring
    dsimp only [F]
    rw [hphase,eng,Complex.ofReal_mul]
    congr 3
    have hcast := congrArg (fun z : ℝ => (z : ℂ)) hd2
    push_cast at hcast
    rw [div_eq_mul_inv, ← hcast,Complex.ofReal_pow]
    ring
  have sub := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) F d (hR:=hd.le)
  simp only [Module.finrank_pi,Fintype.card_fin] at sub
  rw [normalized_fourier hT hc hN R]
  change ((Real.pi : ℂ)^2)⁻¹*(∫ t, F t) = _
  unfold profile
  simp_rw [← es]
  rw [sub]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
  have h4 := congrArg (fun z : ℝ => (z : ℂ)) hd4
  push_cast at h4
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h4]
  field_simp [ht,hn',hp] <;> ring

end OMA.Polyakov

namespace OMA.P_mo_203935_R1_H1
open OMA.Polyakov OMA.S_mo_203935
open scoped BigOperators

theorem main : OMA.R_mo_203935_R1.H1 := by
  intro T c hT hc
  refine ⟨?_,?_,?_⟩
  · intro N hN
    exact ⟨mass_eq hc (div_pos hT (by exact_mod_cast hN)),mean_eq hT hc hN⟩
  · intro N hN R; exact absolute_integral hT hc hN R
  · intro N hN R; exact normalized_profile hT hc hN R

end OMA.P_mo_203935_R1_H1

/-! The positive one-dimensional angular integral of the spherical multiplier. -/
namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped BigOperators Topology Real

noncomputable def cosMoment (k : ℕ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, Real.cos θ ^ k
noncomputable def angMoment (k : ℕ) : ℝ :=
  (2/Real.pi)*∫ θ in (0:ℝ)..Real.pi, (Real.sin θ)^2 * (Real.cos θ)^k

theorem cosMoment_step (k : ℕ) : cosMoment (k+2)=((k : ℝ)+1)/((k : ℝ)+2)*cosMoment k := by
  simp [cosMoment, integral_cos_pow]

theorem cosMoment_even (k : ℕ) :
    cosMoment (2*k) = Real.pi*((2*k).factorial : ℝ) / (4^k*(k.factorial : ℝ)^2) := by
  induction k with
  | zero => simp [cosMoment]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,cosMoment_step,ih,
      Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k,pow_succ (4 : ℝ)]
    push_cast
    field_simp <;> ring

theorem cosMoment_odd (k : ℕ) : cosMoment (2*k+1)=0 := by
  induction k with
  | zero => simp [cosMoment]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,cosMoment_step,ih,mul_zero]

theorem angMoment_cos (k : ℕ) : angMoment k =
    (2/Real.pi)*(cosMoment k-cosMoment (k+2)) := by
  unfold angMoment cosMoment
  have hi (m : ℕ) : IntervalIntegrable (fun θ : ℝ => Real.cos θ^m) volume 0 Real.pi :=
    (show Continuous (fun θ : ℝ => Real.cos θ^m) by fun_prop).intervalIntegrable ..
  rw [← intervalIntegral.integral_sub (hi k) (hi (k+2))]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Real.sin_sq, pow_add]; ring

theorem angMoment_even (k : ℕ) :
    angMoment (2*k) = ((2*k).factorial : ℝ)/(4^k*(k.factorial : ℝ)*((k+1).factorial : ℝ)) := by
  rw [angMoment_cos,cosMoment_step,cosMoment_even,Nat.factorial_succ k]
  push_cast
  have hf : (k.factorial : ℝ)≠0 := by positivity
  have h₁ : (k : ℝ)+1≠0 := by positivity
  have h₂ : 2*(k : ℝ)+2≠0 := by positivity
  field_simp [Real.pi_ne_zero,hf,h₁,h₂] <;> ring

theorem angMoment_odd (k : ℕ) : angMoment (2*k+1)=0 := by
  rw [angMoment_cos,cosMoment_step,cosMoment_odd]; ring

noncomputable def angTransform (z : ℂ) : ℂ :=
  (2/(Real.pi : ℂ)) * ∫ θ in (0:ℝ)..Real.pi,
    ((Real.sin θ : ℂ)^2)*Complex.exp (z*(Real.cos θ : ℂ))

theorem angTransform_series (z : ℂ) : angTransform z = diskSeries (z^2/4) := by
  let F (k : ℕ) (θ : ℝ) : ℂ := ((Real.sin θ : ℂ)^2)*((z*(Real.cos θ : ℂ))^k/(k.factorial : ℂ))
  let a (k : ℕ) := (2/(Real.pi : ℂ))*∫ θ in (0:ℝ)..Real.pi, F k θ
  let C (k : ℕ) := ‖z‖^k/(k.factorial : ℝ)
  have hC := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hs : HasSum (fun k => ∫ θ in (0:ℝ)..Real.pi, F k θ)
      (∫ θ in (0:ℝ)..Real.pi, ((Real.sin θ : ℂ)^2)*Complex.exp (z*(Real.cos θ : ℂ))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => C k)
    · intro k; dsimp [F]; fun_prop
    · intro k; filter_upwards with θ
      intro _
      have s := Real.abs_sin_le_one θ
      have c := Real.abs_cos_le_one θ
      have c' : ‖z‖*|Real.cos θ|≤‖z‖ := mul_le_of_le_one_right (norm_nonneg _) c
      simp only [F,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) s)).trans
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) c' k) (by positivity)
    · exact Eventually.of_forall fun _ _ => hC.summable
    · exact intervalIntegrable_const
    · filter_upwards with θ
      intro _
      simpa only [F,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z*(Real.cos θ : ℂ))).mul_left ((Real.sin θ : ℂ)^2)
  have has : HasSum a (angTransform z) := hs.mul_left _
  have value (k : ℕ) : a k = (angMoment k : ℂ)*z^k/(k.factorial : ℂ) := by
    have ee : F k = fun θ : ℝ => (z^k/(k.factorial : ℂ))*
        (((Real.sin θ)^2*(Real.cos θ)^k : ℝ) : ℂ) := by
      funext θ; simp only [F, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]; ring
    dsimp only [a]
    rw [ee,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
    simp only [angMoment,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have hev (k : ℕ) : a (2*k) = (z^2/4)^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ)) := by
    rw [value,angMoment_even]
    push_cast
    rw [pow_mul,div_pow]
    have hf : (((2*k).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf] <;> ring
  have hod (k : ℕ) : a (2*k+1)=0 := by rw [value,angMoment_odd]; simp
  have se := has.summable.comp_injective (i:=fun k : ℕ => 2*k) (by intro a b h; dsimp only at h; omega)
  have so := has.summable.comp_injective (i:=fun k : ℕ => 2*k+1) (by intro a b h; dsimp only at h; omega)
  rw [← has.tsum_eq, ← tsum_even_add_odd se so]
  simp only [hev,hod,tsum_zero,add_zero,diskSeries]

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Finset
open scoped BigOperators Topology Real

noncomputable def radTerm (v : ℝ) (k : ℕ) : ℝ :=
  v^k / ((k.factorial : ℝ)*((k+1).factorial : ℝ))
noncomputable def radial (v : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * radTerm v k

theorem radial_cast (v : ℝ) : diskSeries (-(v : ℂ)) = (radial v : ℂ) := by
  rw [radial,Complex.ofReal_tsum,diskSeries]
  apply tsum_congr; intro k
  simp only [radTerm, Complex.ofReal_mul, Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_neg,Complex.ofReal_one]
  rw [show -(v : ℂ)=(-1)*(v : ℂ) by ring,mul_pow]; ring

theorem radTerm_summable {v : ℝ} (hv : 0≤v) : Summable (radTerm v) := by
  apply Summable.of_nonneg_of_le (g:=radTerm v)
    (fun k => by unfold radTerm; positivity) _ (NormedSpace.expSeries_div_hasSum_exp v).summable
  intro k
  have h : (1 : ℝ)≤(k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  unfold radTerm
  rw [← div_div]
  exact div_le_self (by positivity) h

theorem radTerm_antitone {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) : Antitone (radTerm v) := by
  apply antitone_nat_of_succ_le
  intro k
  have e : radTerm v (k+1) = radTerm v k * (v/(((k : ℝ)+1)*((k : ℝ)+2))) := by
    unfold radTerm
    rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_succ]
    push_cast
    have hf : (k.factorial : ℝ)≠0 := by positivity
    have h₁ : (k : ℝ)+1≠0 := by positivity
    have h₂ : (k : ℝ)+1+1≠0 := by positivity
    have h₃ : (k : ℝ)+2≠0 := by positivity
    field_simp [hf,h₁,h₂,h₃] <;> ring
  rw [e]
  apply mul_le_of_le_one_right (by unfold radTerm; positivity)
  apply (div_le_one (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k : ℝ)]

theorem radial_interval {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    1-v/2 ≤ radial v ∧ radial v ≤ 1-v/2+v^2/12 ∧
    |radial v-(1-v/2+v^2/12)|≤v^3/144 := by
  have hs := radTerm_summable h₀
  have ha := radTerm_antitone h₀ h₂
  have h := hs.tendsto_alternating_series_tsum
  have lower := ha.alternating_series_le_tendsto h 1
  have upper := ha.tendsto_le_alternating_series h 1
  have err := alternating_series_error_bound _ ha hs 3
  change _ ≤ radial v at lower
  change radial v ≤ _ at upper
  change |radial v-_| ≤ _ at err
  norm_num [Finset.sum_range_succ,radTerm,Nat.factorial] at lower upper err
  constructor
  · linarith
  constructor
  · linarith
  · convert err using 2 <;> ring

theorem radial_local {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    0≤radial v ∧ radial v ≤ Real.exp (-v/3) := by
  obtain ⟨lo,hi,_⟩ := radial_interval h₀ h₂
  constructor
  · linarith
  · have h := Real.add_one_le_exp (-v/3)
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₂)]

theorem radial_exp_error {v : ℝ} (h₀ : 0≤v) (h₂ : v≤2) :
    |radial v-Real.exp (-v/2)+v^2/24| ≤ v^3 := by
  have er := (radial_interval h₀ h₂).2.2
  have hv : |-v/2|≤1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have ex := Real.exp_bound (x:=-v/2) hv (n:=3) (by decide)
  rw [abs_of_nonpos (by linarith : -v/2 ≤ 0)] at ex
  norm_num [Finset.sum_range_succ,Nat.factorial] at ex
  rw [abs_le] at er ex ⊢
  constructor <;> nlinarith [pow_nonneg h₀ 3]

theorem radial_zero : radial 0 = 1 := by
  have := radial_interval (v:=0) (by norm_num) (by norm_num)
  norm_num at this
  exact le_antisymm this.2.1 this.1

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped BigOperators Topology Real

/-- A one-dimensional integration by parts, also valid at complex frequency. -/
theorem angular_parts (z : ℂ) :
    z*angTransform z = (2/(Real.pi : ℂ))*∫ θ in (0:ℝ)..Real.pi,
      (Real.cos θ : ℂ)*Complex.exp (z*(Real.cos θ : ℂ)) := by
  let A (θ : ℝ) : ℂ := Real.sin θ
  let E (θ : ℝ) := Complex.exp (z*(Real.cos θ : ℂ))
  have ha (x : ℝ) : HasDerivAt A (Real.cos x : ℂ) x := (Real.hasDerivAt_sin x).ofReal_comp
  have he (x : ℝ) : HasDerivAt E (E x*(z*(-(Real.sin x : ℂ)))) x := by
    simpa only [E,Complex.ofReal_neg] using (((Real.hasDerivAt_cos x).ofReal_comp.const_mul z).cexp)
  have d (x : ℝ) : HasDerivAt (fun θ => A θ * E θ)
      ((Real.cos x : ℂ)*E x-z*((Real.sin x : ℂ)^2*E x)) x := by
    have h := (ha x).mul (he x)
    convert h using 1 <;> first | rfl | (dsimp only [A]; ring) | ring
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=Real.pi) (fun x _ => d x)
    ((show Continuous (fun x : ℝ => (Real.cos x : ℂ)*E x-z*((Real.sin x : ℂ)^2*E x)) by dsimp [E]; fun_prop).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at int
  · simp only [A, Real.sin_pi, Real.sin_zero,Complex.ofReal_zero,zero_mul,sub_zero] at int
    rw [angTransform]
    calc
      _ = (2/(Real.pi : ℂ))*(z*∫ θ in (0:ℝ)..Real.pi, (Real.sin θ : ℂ)^2*E θ) := by dsimp [E]; ring
      _ = _ := by rw [← sub_eq_zero.mp int]
  all_goals apply Continuous.intervalIntegrable; dsimp [E]; fun_prop

theorem angular_decay (z : ℂ) :
    ‖z‖*‖angTransform z‖ ≤ 2*Real.exp |z.re| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi)
    (C:=Real.exp |z.re|) (f:=fun θ : ℝ => (Real.cos θ : ℂ)*Complex.exp (z*(Real.cos θ : ℂ))) (by
      intro θ _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      apply (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one θ)).trans
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |z.re * Real.cos θ| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
  rw [← norm_mul,angular_parts,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num at h ⊢
  have e : 0 ≤ 2/Real.pi := by positivity
  calc
    _ ≤ 2/Real.pi*(Real.exp |z.re| * Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ e
      simpa [abs_of_pos Real.pi_pos, mul_comm] using h
    _ = _ := by field_simp [Real.pi_ne_zero]

theorem radial_decay {v : ℝ} (hv : 0<v) : |radial v| ≤ (Real.sqrt v)⁻¹ := by
  let z := I*(2*(Real.sqrt v : ℂ))
  have hs : 0<Real.sqrt v := Real.sqrt_pos.mpr hv
  have eq : z^2/4 = -(v : ℂ) := by
    dsimp [z]; rw [mul_pow,Complex.I_sq, mul_pow]
    have hc : (Real.sqrt v : ℂ)^2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv.le
    rw [hc]; ring
  have h := angular_decay z
  rw [angTransform_series,eq,radial_cast] at h
  have hre : z.re=0 := by simp [z,Complex.mul_re,Complex.mul_im]
  have hn : ‖z‖=2*Real.sqrt v := by simp [z,abs_of_pos hs]
  rw [hn,hre,abs_zero,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  rw [← one_div,le_div_iff₀ hs]; nlinarith

theorem radial_tail {v : ℝ} (hv : 1≤v) : |radial v| ≤ 3/4 := by
  by_cases h : v≤2
  · obtain ⟨hz,he⟩ := radial_local (by linarith) h
    rw [abs_of_nonneg hz]
    have h₁ := Real.add_one_le_exp (1/3 : ℝ)
    have h₂ : Real.exp (-v/3) ≤ (Real.exp (1/3))⁻¹ := by
      rw [← Real.exp_neg,Real.exp_le_exp]; linarith
    apply he.trans (h₂.trans _)
    rw [← one_div,div_le_iff₀ (Real.exp_pos _)]; linarith
  · have hs := Real.sq_sqrt (by linarith : 0≤v)
    have hz := Real.sqrt_pos.mpr (by linarith : 0<v)
    apply (radial_decay (by linarith)).trans
    rw [← one_div,div_le_iff₀ hz]
    have hr : (4:ℝ)/3 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    linarith

end OMA.Polyakov

namespace OMA.Polyakov
open Filter Real
open scoped Topology

private theorem unit_power_diff {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (n : ℕ) :
    |a^n-b^n| ≤ |a-b| *n := by
  have h := abs_pow_sub_pow_le a b n
  exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀
    (le_trans (abs_nonneg a) (le_max_left ..)) (max_le ha hb)))

theorem unit_power_linear {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (n : ℕ) :
    |a^n-b^n-(n:ℝ)*b^(n-1)*(a-b)| ≤ (n:ℝ)^2*|a-b|^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have id : a^(n+1)-b^(n+1)-((n+1:ℕ):ℝ)*b^((n+1)-1)*(a-b) =
        b*(a^n-b^n-(n:ℝ)*b^(n-1)*(a-b))+(a-b)*(a^n-b^n) := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring
    rw [id]
    calc
      _ ≤ |b*(a^n-b^n-(n:ℝ)*b^(n-1)*(a-b))|+|(a-b)*(a^n-b^n)| := abs_add_le ..
      _ ≤ (n:ℝ)^2*|a-b|^2+|a-b| *(|a-b| *n) := by
        rw [abs_mul,abs_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hb).trans ih)
          (mul_le_mul_of_nonneg_left (unit_power_diff ha hb n) (abs_nonneg _))
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg |a-b|)]

theorem radial_first_bound {v : ℝ} (hv : 0≤v) (hu : v≤1) :
    |radial v-Real.exp (-v/2)| ≤ 2*v^2 := by
  have h:=radial_exp_error hv (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [sq_nonneg v,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hu)]

theorem radial_power_central {u : ℝ} (hu : 0≤u) :
    Tendsto (fun n : ℕ => (n:ℝ)*(radial (u/n)^n - Real.exp (-u/2))) atTop
      (𝓝 (-(u^2)/24*Real.exp (-u/2))) := by
  let a (n : ℕ) := radial (u/n)
  let b (n : ℕ) := Real.exp (-(u/n)/2)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv : Tendsto (fun n : ℕ => u/(n:ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hi.const_mul u
  have he := (tendsto_order.mp hv).2 1 (by norm_num)
  have hp {n : ℕ} (hn : 1≤n) : b n^n=Real.exp (-u/2) := by
    dsimp only [b]
    rw [← Real.exp_nat_mul]
    congr 1
    have hz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp
  have hbp : Tendsto (fun n : ℕ => b n^(n-1)) atTop (𝓝 (Real.exp (-u/2))) := by
    have hb : Tendsto b atTop (𝓝 1) := by
      have hh := (hv.neg.div_const 2).rexp
      simpa [b] using hh
    apply (show Tendsto (fun n : ℕ => Real.exp (-u/2)/b n) atTop (𝓝 (Real.exp (-u/2))) by
      simpa [Pi.div_def] using (tendsto_const_nhds.div hb (by norm_num : (1 : ℝ)≠0))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_eq_iff (Real.exp_ne_zero _), ← hp hn, ← pow_succ]
    congr 1; omega
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^2*(a n-b n)) atTop (𝓝 (-(u^2)/24)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun n : ℕ => -(u^2)/24-u^3/(n:ℝ)) (h:=fun n : ℕ => -(u^2)/24+u^3/(n:ℝ))
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub (hi.const_mul (u^3)))
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds.add (hi.const_mul (u^3)))
    all_goals
      filter_upwards [eventually_ge_atTop 1,he] with n hn hsmall
      have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have err:=radial_exp_error (div_nonneg hu hn'.le) (by linarith : u/(n:ℝ)≤2)
      rw [abs_le] at err
      dsimp [a,b]
      field_simp [hn'.ne'] at err ⊢ <;> nlinarith
  have herr : Tendsto (fun n : ℕ => (n:ℝ)*(a n^n-b n^n-(n:ℝ)*b n^(n-1)*(a n-b n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g:=fun n : ℕ => 4*u^4/(n:ℝ))
    · filter_upwards [eventually_ge_atTop 1,he] with n hn hsmall
      have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have hz:=div_nonneg hu hn'.le
      have hr:=radial_local hz (by linarith : u/(n:ℝ)≤2)
      have ha : |a n|≤1 := by rw [abs_of_nonneg hr.1]; exact hr.2.trans (Real.exp_le_one_iff.mpr (by linarith))
      have hb : |b n|≤1 := by rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_one_iff.mpr; linarith
      have hdiff:=radial_first_bound hz hsmall.le
      change |a n-b n|≤2*(u/(n:ℝ))^2 at hdiff
      rw [abs_mul,abs_of_pos hn']
      calc
        _ ≤ n*((n:ℝ)^2*|a n-b n|^2) := mul_le_mul_of_nonneg_left (unit_power_linear ha hb n) hn'.le
        _ ≤ n*((n:ℝ)^2*(2*(u/(n:ℝ))^2)^2) := by gcongr
        _ = _ := by field_simp; ring
    · simpa [div_eq_mul_inv] using hi.const_mul (4*u^4)
  have hsum := herr.add (hd.mul hbp)
  apply (show Tendsto _ atTop (𝓝 (-(u^2)/24*Real.exp (-u/2))) by simpa only [zero_add] using hsum).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change _ + _ = _
  rw [← hp hn]
  dsimp only [a]; ring

end OMA.Polyakov

namespace OMA.Polyakov
open Filter Real
open scoped Topology

private theorem poly_exp (u : ℝ) (h : 0≤u) :
    (1+u)^5*Real.exp (-u/6) ≤ (120*6^5)*Real.exp (1/6) := by
  have a:=Real.pow_div_factorial_le_exp _ (show 0≤(1+u)/6 by positivity) 5
  norm_num [Nat.factorial] at a
  have b : (1+u)^5 ≤ (120*6^5)*Real.exp ((1+u)/6) := by
    nlinarith
  apply (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]; congr 2; ring

private theorem geometric_tail (n : ℕ) (hn : 6≤n) :
    (n:ℝ)^4*(3/4 : ℝ)^(n-6) ≤ (24*4^4)*Real.exp (6/4) := by
  have hn' : 0≤(n:ℝ) := Nat.cast_nonneg n
  have l : (3/4 : ℝ) ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4 : ℝ)]
  have a:=Real.pow_div_factorial_le_exp _ (show 0≤(n:ℝ)/4 by positivity) 4
  norm_num [Nat.factorial] at a
  have m : (n:ℝ)^4 ≤ (24*4^4)*Real.exp (n/4) := by nlinarith
  calc
    _ ≤ ((24*4^4)*Real.exp (n/4))*(Real.exp (-1/4))^(n-6) := by
      apply mul_le_mul m (pow_le_pow_left₀ (by norm_num) l _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,Nat.cast_sub hn]
      push_cast; congr 2; ring

private theorem central_dominant {n : ℕ} (hn : 2≤n) {u : ℝ} (hu : 0≤u)
    (hs : u/(n:ℝ)≤1) :
    |(n:ℝ)*(radial (u/n)^n-Real.exp (-u/2))| ≤ 2*u^2*Real.exp (-u/6) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let v:=u/(n:ℝ)
  have hv : 0≤v := div_nonneg hu hp.le
  have hc:=radial_local hv (by dsimp only [v]; linarith : v≤2)
  have he : |Real.exp (-v/2)|≤Real.exp (-v/3) := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]; linarith
  have ha := max_le (show |radial v|≤_ by rw [abs_of_nonneg hc.1]; exact hc.2) he
  have m:=abs_pow_sub_pow_le (radial v) (Real.exp (-v/2)) n
  have ee : Real.exp (-u/2) = Real.exp (-v/2)^n := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [v]; field_simp
  have ep : Real.exp (-v/3)^(n-1)≤Real.exp (-u/6) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_sub (by omega : 1≤n)]
    dsimp [v]; push_cast
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hu' := mul_nonneg hu (sub_nonneg.mpr hn')
    field_simp; nlinarith
  rw [abs_mul,abs_of_pos hp,ee]
  change (n:ℝ)*|radial v^n-Real.exp (-v/2)^n| ≤ _
  calc
    _ ≤ n*((|radial v-Real.exp (-v/2)| *n)*max |radial v| |Real.exp (-v/2)|^(n-1)) :=
      mul_le_mul_of_nonneg_left m hp.le
    _ ≤ n*((2*v^2*n)*Real.exp (-u/6)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply mul_le_mul (mul_le_mul_of_nonneg_right (radial_first_bound hv hs) hp.le) _ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left ..)) ha _).trans ep
    _ = _ := by dsimp [v]; field_simp <;> ring

private theorem outer_dominant {n : ℕ} (hn : 6≤n) {u : ℝ} (hs : 1≤u/(n:ℝ)) :
    (1+u)^3 *((n:ℝ)*|radial (u/n)|^n) ≤ 8*((24*4^4)*Real.exp (6/4)) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hun : (n:ℝ)≤u := by simpa using (le_div_iff₀ hp).mp hs
  have hu : 0<u := lt_of_lt_of_le hp hun
  let v:=u/(n:ℝ)
  have hv : 0<v := div_pos hu hp
  have hz := (radial_decay hv)
  have h6 : |radial v|^6 ≤ (n:ℝ)^3/u^3 := by
    have hsq:=Real.sq_sqrt hv.le
    calc
      _ ≤ (Real.sqrt v)⁻¹^6 := pow_le_pow_left₀ (abs_nonneg _) hz _
      _ = _ := by rw [inv_pow,show (6:ℕ)=2*3 by decide,pow_mul,hsq]; dsimp [v]; rw [div_pow,inv_div]
  have p : |radial v|^n ≤ ((n:ℝ)^3/u^3)*(3/4 : ℝ)^(n-6) := by
    calc
      _ = |radial v|^6*|radial v|^(n-6) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul h6 (pow_le_pow_left₀ (abs_nonneg _) (radial_tail hs) _) (by positivity) (by positivity)
  have h₃ : (1+u)^3 ≤ 8*u^3 := by
    calc
      _ ≤ (2*u)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ ≤ (8*u^3)*((n:ℝ)*(((n:ℝ)^3/u^3)*(3/4 : ℝ)^(n-6))) :=
      mul_le_mul h₃ (mul_le_mul_of_nonneg_left p hp.le) (by positivity) (by positivity)
    _ = 8*((n:ℝ)^4*(3/4 : ℝ)^(n-6)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_tail n hn) (by norm_num)

theorem uniform_power : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 6≤n → ∀ u : ℝ, 0≤u →
    |(n:ℝ)*(radial (u/n)^n-Real.exp (-u/2))| ≤ C/(1+u)^3 := by
  let B:ℝ:=(120*6^5)*Real.exp (1/6)
  let D:ℝ:=8*((24*4^4)*Real.exp (6/4))
  have hB : 0≤B := by dsimp [B]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨2*B+D,by positivity,?_⟩
  intro n hn u hu
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h1 : 1≤1+u := by linarith
  have h3 : (1+u)^3≤(1+u)^4 := pow_le_pow_right₀ h1 (by norm_num)
  have h4 : (1+u)^4≤(1+u)^5 := pow_le_pow_right₀ h1 (by norm_num)
  have E := poly_exp u hu
  rw [le_div_iff₀ (by positivity)]
  by_cases h : u/(n:ℝ)≤1
  · have hu2 : u^2≤(1+u)^2 := pow_le_pow_left₀ hu (by linarith) _
    calc
      _ ≤ (2*u^2*Real.exp (-u/6))*(1+u)^3 :=
        mul_le_mul_of_nonneg_right (central_dominant (by omega) hu h) (by positivity)
      _ ≤ 2*((1+u)^5*Real.exp (-u/6)) := by
        calc
          _ ≤ (2*(1+u)^2*Real.exp (-u/6))*(1+u)^3 := by gcongr
          _ = _ := by ring
      _ ≤ _ := by change _≤2*B+D; change _≤B at E; linarith
  · have hs := (lt_of_not_ge h).le
    have hun : (n:ℝ)≤u := by simpa using (le_div_iff₀ hp).mp hs
    have a:=outer_dominant hn hs
    have expbound : Real.exp (-u/2)≤Real.exp (-u/6) := by rw [Real.exp_le_exp]; linarith
    have b : (1+u)^3*((n:ℝ)*Real.exp (-u/2))≤B := by
      calc
        _ ≤ (1+u)^3*((1+u)*Real.exp (-u/6)) := by gcongr <;> linarith
        _ = (1+u)^4*Real.exp (-u/6) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans E
    have ab:=abs_sub (radial (u/n)^n) (Real.exp (-u/2))
    rw [abs_pow,abs_of_pos (Real.exp_pos _)] at ab
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ ((n:ℝ)*(|radial (u/n)|^n+Real.exp (-u/2)))*(1+u)^3 := by gcongr
      _ = (1+u)^3*((n:ℝ)*|radial (u/n)|^n)+(1+u)^3*((n:ℝ)*Real.exp (-u/2)) := by ring
      _ ≤ _ := by change _≤D at a; linarith

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set
open scoped Topology BigOperators Real

theorem energy_nn (t : Fin 4 → ℝ) : 0≤energy t := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sup (t : Fin 4 → ℝ) : ‖t‖^2≤energy t := by
  have h : ‖t‖≤Real.sqrt (energy t) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f:=fun i : Fin 4 => (t i)^2) (fun i _ => sq_nonneg (t i)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt (energy_nn t)] using pow_le_pow_left₀ (norm_nonneg t) h 2

theorem envelope_integrable (C : ℝ) : Integrable (fun t : Fin 4 → ℝ => C/(1+‖t‖^2)^3) := by
  have h:=integrable_rpow_neg_one_add_norm_sq (E:=Fin 4 → ℝ) (μ:=volume) (r:=6) (by norm_num)
  apply (h.const_mul C).congr
  filter_upwards with t
  rw [show (-(6:ℝ)/2)=-(3:ℝ) by norm_num, Real.rpow_neg (by positivity)]
  norm_num [div_eq_mul_inv]

theorem radial_meas : Measurable radial := by
  change Measurable (fun v : ℝ => ∑' k : ℕ, (-1:ℝ)^k*radTerm v k)
  apply Measurable.tsum
  intro k; unfold radTerm; fun_prop

noncomputable def errorIntegrand (a : ℝ) (n : ℕ) (t : Fin 4 → ℝ) : ℂ :=
  phase a t * (((n:ℝ)*(radial (energy t/n)^n-Real.exp (-(energy t)/2)) : ℝ) : ℂ)
noncomputable def errorLimit (a : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  phase a t * ((-(energy t)^2/24*Real.exp (-(energy t)/2) : ℝ) : ℂ)

theorem error_meas (a : ℝ) (n : ℕ) : Measurable (errorIntegrand a n) := by
  have em : Measurable energy := by unfold energy; fun_prop
  have hm : Measurable (fun t : Fin 4 → ℝ => radial (energy t/n)) :=
    radial_meas.comp (by unfold energy; fun_prop)
  unfold errorIntegrand phase
  fun_prop (disch := first | assumption | unfold energy; fun_prop)

theorem phase_size (a : ℝ) (t : Fin 4 → ℝ) : ‖phase a t‖=1 := by
  simp [phase, Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem error_majorant : ∃ C : ℝ, ∀ n : ℕ, 6≤n → ∀ a t,
    ‖errorIntegrand a n t‖ ≤ C/(1+‖t‖^2)^3 := by
  obtain ⟨C,hC,h⟩:=uniform_power
  refine ⟨C,?_⟩
  intro n hn a t
  simp only [errorIntegrand,norm_mul,phase_size,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [← abs_mul]
  apply (h n hn (energy t) (energy_nn t)).trans
  apply div_le_div_of_nonneg_left hC (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith [energy_sup t] : 1+‖t‖^2 ≤ 1+energy t) 3

theorem error_integrable {n : ℕ} (hn : 6≤n) (a : ℝ) : Integrable (errorIntegrand a n) := by
  obtain ⟨C,h⟩:=error_majorant
  exact (envelope_integrable C).mono' (error_meas a n).aestronglyMeasurable
    (Eventually.of_forall (h n hn a))

theorem error_convergence (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ t, errorIntegrand a n t) atTop (𝓝 (∫ t, errorLimit a t)) := by
  obtain ⟨C,h⟩:=error_majorant
  refine tendsto_integral_filter_of_dominated_convergence (fun t : Fin 4 → ℝ => C/(1+‖t‖^2)^3)
    (Eventually.of_forall fun n => (error_meas a n).aestronglyMeasurable) ?_ (envelope_integrable C) ?_
  · filter_upwards [eventually_ge_atTop 6] with n hn
    exact Eventually.of_forall (h n hn a)
  · filter_upwards with t
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (radial_power_central (energy_nn t))).const_mul (phase a t)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set
open scoped Topology BigOperators Real

private abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem radial_measure (f : ℝ → ℝ) :
    (∫ t : Fin 4 → ℝ, f (energy t)) =
      (4:ℝ)*volume.real (Metric.ball (0:E) 1) *
        ∫ r in Ioi (0:ℝ), r^3*f (r^2) := by
  have en (x : E) : energy (WithLp.ofLp x)=‖x‖^2 := by
    simp only [energy,PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,sq_abs]
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding (fun t => f (energy t))
  calc
    _ = ∫ x : E, f (energy (WithLp.ofLp x)) := h.symm
    _ = ∫ x : E, f (‖x‖^2) := by simp only [en]
    _ = _ := by
      have q := integral_fun_norm_addHaar (volume : Measure E) (fun r : ℝ => f (r^2))
      simpa [smul_eq_mul,mul_assoc] using q

private theorem moment_zero :
    (∫ r in Ioi (0:ℝ), r^3*Real.exp (-(r^2)/2)) = 2 := by
  have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=3) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_one,Real.Gamma_two] at h
  calc
    _ = ∫ x in Ioi (0:ℝ), x^3*Real.exp (-(1/2*x^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro x hx; dsimp only; congr 2; ring
    _ = _ := h

private theorem moment_four :
    (∫ r in Ioi (0:ℝ), r^3*((r^2)^2*Real.exp (-(r^2)/2))) = 48 := by
  have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=7) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_one,Real.Gamma_two] at h
  calc
    _ = ∫ r in Ioi (0:ℝ), r^7*Real.exp (-(1/2)*r^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
      dsimp only
      rw [show -(x^2)/2=-(1/2)*x^2 by ring]; ring
    _ = _ := by simpa using h

theorem energy_moment :
    (∫ t : Fin 4 → ℝ, (energy t)^2*Real.exp (-(energy t)/2)) = 96*Real.pi^2 := by
  have con:=radial_measure (fun u => Real.exp (-u/2))
  have mom:=radial_measure (fun u => u^2*Real.exp (-u/2))
  simp only [moment_zero] at con
  simp only [moment_four] at mom
  have hz:=heat_norm_integral (s:=(1/2 : ℂ)) (by norm_num) 0
  simp only [heat_norm] at hz
  have integral : (∫ t : Fin 4 → ℝ,Real.exp (-(energy t)/2))=4*Real.pi^2 := by
    convert hz using 1
    · apply integral_congr_ae; filter_upwards with t; congr 1; norm_num; ring
    · norm_num; ring
  linarith

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped Topology BigOperators Real

private theorem central_heat (a : ℝ) (t : Fin 4 → ℝ) :
    heat (1/2) a t=phase a t*(Real.exp (-(energy t)/2) : ℝ) := by
  rw [heat_factor,Complex.ofReal_exp]
  push_cast; congr 2; ring

private theorem heat_central_integral (a : ℝ) :
    (∫ t, heat (1/2) a t) = (4*(Real.pi : ℂ)^2)*((Real.exp (-2*a^2) : ℝ) : ℂ) := by
  rw [heat_integral (by norm_num),phi,Complex.ofReal_exp]
  push_cast
  have eq : -((a : ℂ)^2)/(1/2) = -2*(a:ℂ)^2 := by ring
  rw [eq]; norm_num; ring

theorem central_difference {n : ℕ} (hn : 6≤n) (a : ℝ) :
    (n:ℂ)*(profile n a-((Real.exp (-2*a^2) : ℝ):ℂ)) =
      (4*(Real.pi : ℂ)^2)⁻¹ * ∫ t,errorIntegrand a n t := by
  have hnc : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hπ : (4*(Real.pi : ℂ)^2)≠0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))
  have eq (t : Fin 4 → ℝ) :
      phase a t*diskSeries (-(energy t : ℂ)/(n:ℂ))^n =
        (n:ℂ)⁻¹*errorIntegrand a n t + heat (1/2) a t := by
    rw [show -(energy t : ℂ)/(n:ℂ) = -((energy t/(n:ℝ) : ℝ):ℂ) by push_cast; ring,
      radial_cast,central_heat,errorIntegrand]
    push_cast
    field_simp; ring
  rw [profile]
  simp_rw [eq]
  rw [integral_add ((error_integrable hn a).const_mul _) (heat_integrable (by norm_num) a),
    integral_const_mul,heat_central_integral]
  field_simp <;> ring

theorem normalized_error_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(profile n a-((Real.exp (-2*a^2) : ℝ):ℂ))) atTop
      (𝓝 ((4*(Real.pi : ℂ)^2)⁻¹*∫ t,errorLimit a t)) := by
  apply ((error_convergence a).const_mul ((4*(Real.pi : ℂ)^2)⁻¹)).congr'
  filter_upwards [eventually_ge_atTop 6] with n hn; exact (central_difference hn a).symm

theorem central_limit (a : ℝ) :
    Tendsto (fun n : ℕ => profile n a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ):ℂ)) := by
  have inv : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using hh
  let g:ℂ:=Real.exp (-2*a^2)
  have cv := (inv.mul (normalized_error_limit a)).add_const g
  apply (show Tendsto _ atTop (𝓝 g) by simpa only [zero_mul,zero_add] using cv).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnc : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  change (n:ℂ)⁻¹*((n:ℂ)*(profile n a-g))+g=profile n a
  field_simp <;> ring

theorem central_first_correction :
    Tendsto (fun n : ℕ => (n:ℂ)*(profile n 0-1)) atTop (𝓝 (-1)) := by
  have id : errorLimit 0=fun t : Fin 4 → ℝ =>
      ((-(1/24:ℝ)*(energy t^2*Real.exp (-(energy t)/2)) : ℝ):ℂ) := by
    funext t; simp only [errorLimit,phase,Complex.ofReal_zero,mul_zero,zero_mul,
      Complex.exp_zero,one_mul]; congr 1; ring
  have cv:=normalized_error_limit 0
  rw [id,integral_complex_ofReal,integral_const_mul,energy_moment] at cv
  have hp : (Real.pi : ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  norm_num at cv
  convert cv using 1
  congr 1; push_cast; field_simp; ring

end OMA.Polyakov

namespace OMA.P_mo_203935_R1_H2
open OMA.Polyakov

theorem main : OMA.R_mo_203935_R1.H2 := ⟨central_limit,central_first_correction⟩

end OMA.P_mo_203935_R1_H2

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

/-- The spherical moment generating function at an imaginary Fourier shift. -/
noncomputable def positiveSeries (v : ℝ) : ℝ := ∑' k : ℕ, radTerm v k

theorem positive_cast (v : ℝ) : (positiveSeries v : ℂ)=diskSeries (v : ℂ) := by
  simp only [positiveSeries,diskSeries,Complex.ofReal_tsum,radTerm,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow, Complex.ofReal_natCast]

theorem positive_pos {v : ℝ} (hv : 0≤v) : 0<positiveSeries v := by
  have h:= (radTerm_summable hv).le_tsum (i:=0) (fun k _ => by unfold radTerm; positivity)
  change radTerm v 0≤positiveSeries v at h
  norm_num [radTerm,Nat.factorial] at h
  linarith

theorem positive_mono {u v : ℝ} (hu : 0≤u) (h : u≤v) : positiveSeries u≤positiveSeries v := by
  apply (radTerm_summable hu).tsum_le_tsum _ (radTerm_summable (hu.trans h))
  intro k; unfold radTerm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu h k) (by positivity)

private theorem factorial_dom (k : ℕ) : 2^k≤(k+1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.factorial_succ (k+1)]
    calc
      _ ≤ (k+1).factorial*2 := Nat.mul_le_mul_right 2 ih
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

theorem positive_strict {v : ℝ} (hv : 0<v) : positiveSeries v<Real.exp (v/2) := by
  let g (k : ℕ) := (v/2)^k/(k.factorial:ℝ)
  have h (k : ℕ) : radTerm v k≤g k := by
    have hf : (2:ℝ)^k≤(k+1).factorial := by exact_mod_cast factorial_dom k
    unfold radTerm g; rw [div_pow,div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_comm]; gcongr
  have hs : radTerm v 2<g 2 := by
    dsimp [radTerm,g]; norm_num [Nat.factorial]; nlinarith [sq_pos_of_pos hv]
  have e := NormedSpace.expSeries_div_hasSum_exp (v/2)
  have b := Summable.tsum_lt_tsum h hs (radTerm_summable hv.le) e.summable
  apply b.trans_eq
  simpa only [g,Real.exp_eq_exp_ℝ] using e.tsum_eq

theorem angular_major (z : ℂ) : ‖angTransform z‖≤positiveSeries (z.re^2/4) := by
  let F (θ : ℝ) : ℂ := (Real.sin θ : ℂ)^2*Complex.exp (z*(Real.cos θ : ℂ))
  let g (θ : ℝ) : ℝ := (Real.sin θ)^2*Real.exp (z.re*Real.cos θ)
  have h := intervalIntegral.norm_integral_le_integral_norm (f:=F) (μ:=volume) Real.pi_pos.le
  have id (θ : ℝ) : ‖F θ‖=g θ := by
    simp only [F,g,norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have val : (2/Real.pi)*(∫ θ in (0:ℝ)..Real.pi, g θ)=positiveSeries (z.re^2/4) := by
    apply Complex.ofReal_injective
    rw [positive_cast]
    have eq := angTransform_series (z.re : ℂ)
    rw [angTransform] at eq
    push_cast
    convert eq using 2
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro θ _; simp only [g,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp]
  rw [angTransform,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,← val]
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [id] using h

theorem disk_entire : Differentiable ℂ diskSeries := by
  intro z
  let R:=‖z‖+1
  have hR : 0<R := by dsimp [R]; positivity
  let F (k : ℕ) (w : ℂ) := w^k/((k.factorial : ℂ)*((k+1).factorial : ℂ))
  have d:=Complex.differentiableOn_tsum_of_summable_norm (F:=F) (U:=Metric.ball (0:ℂ) R)
    (radTerm_summable hR.le) (fun k => by dsimp [F]; fun_prop) Metric.isOpen_ball (by
      intro k w hw
      have hw' : ‖w‖≤R := by simpa only [Metric.mem_ball,dist_zero_right] using (show dist w 0<R from hw).le
      simp only [F,radTerm,norm_div,norm_pow,norm_mul,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw' k) (by positivity))
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  exact (d z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology Real

noncomputable def shiftedMultiplier (q : ℝ) (z : ℂ) : ℂ := diskSeries (-z^2-(q:ℂ))

theorem multiplier_entire (q : ℝ) : Differentiable ℂ (shiftedMultiplier q) := by
  exact disk_entire.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => -z^2-(q:ℂ)))

private theorem square_shift {x h q : ℝ} (hq : 0≤q) {w : ℂ} (hw : w^2=-(⟨x,h⟩:ℂ)^2-q) :
    w.re^2≤h^2 ∧ x^2+q≤h^2+‖w‖^2 := by
  have re:=congrArg Complex.re hw
  have im:=congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re,Complex.mul_im, Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at re im
  have mult : w.re*w.im= -x*h := by linarith
  have sq:=congrArg (fun t:ℝ=>t^2) mult
  change (w.re*w.im)^2=(-x*h)^2 at sq
  have e : (w.re^2-h^2)*(w.im^2+h^2) = -q*h^2 := by
    nlinarith only [sq,congrArg (fun t:ℝ=>t*h^2) re]
  constructor
  · by_contra! H
    by_cases hz : w.im^2+h^2=0
    · have hi : w.im=0 := by nlinarith [sq_nonneg w.im,sq_nonneg h]
      have hh : h=0 := by nlinarith [sq_nonneg w.im,sq_nonneg h]
      simp only [hi,hh] at re H
      nlinarith [sq_nonneg x]
    · have pos : 0<w.im^2+h^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      nlinarith [mul_pos (sub_pos.mpr H) pos,mul_nonneg hq (sq_nonneg h)]
  · rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg w.re]

private theorem angular_shift_repr (x h q : ℝ) :
    ∃ w : ℂ, w^2=-(⟨x,h⟩:ℂ)^2-q ∧ shiftedMultiplier q ⟨x,h⟩=angTransform (2*w) := by
  obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq (-(⟨x,h⟩:ℂ)^2-q) (by decide : 0<2)
  refine ⟨w,hw,?_⟩
  rw [angTransform_series,shiftedMultiplier,← hw]
  congr 1; ring

theorem shift_mgf {x h q H : ℝ} (hq : 0≤q) (hh : |h|≤H) :
    ‖shiftedMultiplier q ⟨x,h⟩‖≤positiveSeries (H^2) := by
  obtain ⟨w,hw,eq⟩:=angular_shift_repr x h q
  obtain ⟨h₁,_⟩:=square_shift hq hw
  rw [eq]
  have u:=angular_major (2*w)
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at u
  apply u.trans (positive_mono (by positivity) _)
  have hh' := pow_le_pow_left₀ (abs_nonneg h) hh 2
  rw [sq_abs] at hh'
  nlinarith

noncomputable def shiftConstant (H : ℝ) : ℝ :=
  (1+H^2)*(positiveSeries (H^2))^2+(Real.exp (2*H))^2

theorem shiftConstant_pos (H : ℝ) : 0<shiftConstant H := by unfold shiftConstant; positivity

theorem shift_decay {x h q H : ℝ} (hq : 0≤q) (hh : |h|≤H) :
    (1+x^2+q)*‖shiftedMultiplier q ⟨x,h⟩‖^2≤ shiftConstant H := by
  obtain ⟨w,hw,eq⟩:=angular_shift_repr x h q
  obtain ⟨h₁,h₂⟩:=square_shift hq hw
  have hr : |w.re|≤H := by
    apply le_trans _ hh
    exact (sq_le_sq.mp h₁)
  have size:=shift_mgf (x:=x) hq hh
  have hh' := pow_le_pow_left₀ (abs_nonneg h) hh 2
  rw [sq_abs] at hh'
  have uu:=angular_decay (2*w)
  simp only [norm_mul,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at uu
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num,← eq] at uu
  have e : ‖w‖*‖shiftedMultiplier q ⟨x,h⟩‖≤Real.exp (2*H) := by
    have h₃ := Real.exp_le_exp.mpr (by linarith : 2*|w.re|≤2*H)
    linarith
  have square:=pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) e 2
  have ms:=pow_le_pow_left₀ (norm_nonneg _) size 2
  calc
    _ ≤ (1+H^2+‖w‖^2)*‖shiftedMultiplier q ⟨x,h⟩‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (1+H^2)*‖shiftedMultiplier q ⟨x,h⟩‖^2+(‖w‖*‖shiftedMultiplier q ⟨x,h⟩‖)^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ms (by positivity)) square

theorem shift_power {x h q H : ℝ} (hq : 0≤q) (hh : |h|≤H) {n : ℕ} (hn : 6≤n) :
    ‖shiftedMultiplier q ⟨x,h⟩‖^n ≤
      (positiveSeries (H^2))^(n-6)*shiftConstant H^3/(1+x^2+q)^3 := by
  have decay:=shift_decay (x:=x) hq hh
  have pow3:=pow_le_pow_left₀ (mul_nonneg (by positivity) (sq_nonneg _)) decay 3
  have id : ‖shiftedMultiplier q ⟨x,h⟩‖^n =
      ‖shiftedMultiplier q ⟨x,h⟩‖^(n-6)*(‖shiftedMultiplier q ⟨x,h⟩‖^2)^3 := by
    rw [← pow_mul,← pow_add]; congr 1; omega
  rw [id,le_div_iff₀ (by positivity)]
  calc
    _ = ‖shiftedMultiplier q ⟨x,h⟩‖^(n-6)*((1+x^2+q)*‖shiftedMultiplier q ⟨x,h⟩‖^2)^3 := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (shift_mgf hq hh) _) pow3
      (by positivity) (pow_nonneg (positive_pos (sq_nonneg H)).le _)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology Real

noncomputable def lineKernel (n : ℕ) (k q : ℝ) (z : ℂ) :=
  Complex.exp (I*(k:ℂ)*z)*(shiftedMultiplier q z)^n

theorem line_entire (n : ℕ) (k q : ℝ) : Differentiable ℂ (lineKernel n k q) := by
  have d:=multiplier_entire q
  unfold lineKernel; fun_prop

theorem line_bound {n : ℕ} (hn : 6≤n) {x h H q : ℝ} (hq : 0≤q) (hy : |h|≤H) (k : ℝ) :
    ‖lineKernel n k q ⟨x,h⟩‖ ≤
      (Real.exp (-k*h)*(positiveSeries (H^2))^(n-6)*shiftConstant H^3)/(1+x^2+q)^3 := by
  rw [lineKernel,norm_mul,norm_pow,Complex.norm_exp]
  have er : (I*(k:ℂ)*(⟨x,h⟩:ℂ)).re= -k*h := by simp [Complex.mul_re,Complex.mul_im]
  rw [er]
  apply (mul_le_mul_of_nonneg_left (shift_power hq hy hn) (Real.exp_pos _).le).trans_eq
  ring

private theorem one_envelope (C : ℝ) : Integrable (fun x : ℝ => C/(1+x^2)^3) := by
  have h:=integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=6) (by norm_num)
  apply (h.const_mul C).congr
  filter_upwards with x
  rw [show (-(6:ℝ)/2)=-(3:ℝ) by norm_num, Real.rpow_neg (by positivity),Real.norm_eq_abs,sq_abs]
  norm_num [div_eq_mul_inv]

theorem mk_line (x y : ℝ) : (x:ℂ)+(y:ℂ)*I = (⟨x,y⟩:ℂ) := by
  apply Complex.ext <;> simp

/-- Shift one Fourier coordinate across a finite-height horizontal strip. -/
theorem rectangle_shift {F : ℂ → ℂ} (hf : Differentiable ℂ F) {h C : ℝ} (hC : 0≤C)
    (bd : ∀ x y : ℝ, y∈uIcc 0 h → ‖F ⟨x,y⟩‖≤C/(1+x^2)^3) :
    (∫ x : ℝ, F ⟨x,0⟩) = ∫ x : ℝ, F ⟨x,h⟩ := by
  let V (x : ℝ) := ∫ y in (0:ℝ)..h, F ⟨x,y⟩
  have vb (x : ℝ) : ‖V x‖ ≤ C*|h|/(1+x^2)^3 := by
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=h)
      (f:=fun y => F ⟨x,y⟩) (C:=C/(1+x^2)^3) (fun y hy => bd x y (Set.uIoc_subset_uIcc hy))
    dsimp only [V]
    apply v.trans_eq
    rw [sub_zero]; ring
  have cint (y : ℝ) (hy : y∈uIcc 0 h) : Integrable (fun x : ℝ => F ⟨x,y⟩) := by
    apply (one_envelope C).mono' _ (Eventually.of_forall fun x => bd x y hy)
    apply Continuous.aestronglyMeasurable
    apply hf.continuous.comp
    simp_rw [← mk_line]
    fun_prop
  have z:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have zm : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp z
  have iz := intervalIntegral_tendsto_integral (cint 0 (left_mem_uIcc ..)) zm z
  have ih := intervalIntegral_tendsto_integral (cint h (right_mem_uIcc ..)) zm z
  have bound : Tendsto (fun n : ℕ => C*|h|/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp z).const_mul (C*|h|)
  have van (s : ℝ) (hs : s^2=1) : Tendsto (fun n : ℕ => V (s*(n:ℝ))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ bound
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ)≤n := by exact_mod_cast hn
    refine (vb (s*n)).trans ?_
    rw [mul_pow,hs,one_mul]
    apply div_le_div_of_nonneg_left (mul_nonneg hC (abs_nonneg h)) (by positivity)
    calc
      _ ≤ 1+(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
      _ ≤ _ := by simpa using pow_le_pow_right₀ (show 1≤1+(n:ℝ)^2 by linarith [sq_nonneg (n:ℝ)]) (show 1≤3 by decide)
  have vp : Tendsto (fun n : ℕ => V (n:ℝ)) atTop (𝓝 0) := by simpa using van 1 (by norm_num)
  have vm : Tendsto (fun n : ℕ => V (-(n:ℝ))) atTop (𝓝 0) := by simpa using van (-1) (by norm_num)
  have eq (n : ℕ) : (∫ x in (-(n:ℝ))..n, F ⟨x,0⟩) - (∫ x in (-(n:ℝ))..n, F ⟨x,h⟩) =
      I*(V (-(n:ℝ))-V (n:ℝ)) := by
    have e:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (⟨-(n:ℝ),0⟩:ℂ) (⟨(n:ℝ),h⟩:ℂ) hf.differentiableOn
    simp only [mk_line,smul_eq_mul] at e
    dsimp only [V]
    linear_combination e
  have lhs:=iz.sub ih
  have rhs : Tendsto (fun n : ℕ => I*(V (-(n:ℝ))-V (n:ℝ))) atTop (𝓝 0) := by
    simpa using (vm.sub vp).const_mul I
  exact sub_eq_zero.mp (tendsto_nhds_unique lhs (rhs.congr fun n => (eq n).symm))

theorem line_shift {n : ℕ} (hn : 6≤n) (k h : ℝ) {q : ℝ} (hq : 0≤q) :
    (∫ x : ℝ, lineKernel n k q ⟨x,0⟩) = ∫ x : ℝ, lineKernel n k q ⟨x,h⟩ := by
  let H:=|h|
  let M:=positiveSeries (H^2)
  have mp : 0<M := positive_pos (sq_nonneg _)
  let C:=Real.exp (|k| *H)*M^(n-6)*shiftConstant H^3
  have hc : 0≤C := by dsimp only [C]; positivity [shiftConstant_pos H]
  apply rectangle_shift (line_entire n k q) hc
  intro x y hy
  have hy' : |y|≤H := by
    rcases mem_uIcc.mp hy with ⟨hy,hhy⟩|⟨hhy,hy⟩
    · dsimp only [H]; rw [abs_of_nonneg hy,abs_of_nonneg (hy.trans hhy)]; exact hhy
    · dsimp only [H]; rw [abs_of_nonpos hy,abs_of_nonpos (hhy.trans hy)]; linarith
  have hh : -k*y≤|k| *H := by
    calc
      _ ≤ |-k*y| := le_abs_self _
      _ ≤ _ := by rw [abs_mul,abs_neg]; exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
  apply (line_bound hn hq hy' k).trans
  apply div_le_div₀ _ _ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  · positivity [positive_pos (sq_nonneg H),shiftConstant_pos H]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh)
      (pow_nonneg mp.le _)) (pow_nonneg (shiftConstant_pos H).le _)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

noncomputable def transverse (t : Fin 4 → ℝ) : ℝ := ∑ j : Fin 3,(t j.succ)^2
noncomputable def lineOn (n : ℕ) (k h : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  lineKernel n k (transverse t) ⟨t 0,h⟩
noncomputable def lineConstant (n : ℕ) (k h : ℝ) : ℝ :=
  Real.exp (-k*h)*positiveSeries (h^2)^(n-6)*shiftConstant |h|^3

theorem lineConstant_nn (n : ℕ) (k h : ℝ) : 0≤lineConstant n k h := by
  have hp:=positive_pos (sq_nonneg h)
  have hc:=shiftConstant_pos |h|
  unfold lineConstant; positivity

theorem split_energy (t : Fin 4 → ℝ) : energy t=(t 0)^2+transverse t := by
  simp only [energy,transverse,Fin.sum_univ_succ (f:=fun i : Fin 4 => (t i)^2)]

theorem four_bound {n : ℕ} (hn : 6≤n) (k h : ℝ) (t : Fin 4 → ℝ) :
    ‖lineOn n k h t‖ ≤ lineConstant n k h/(1+‖t‖^2)^3 := by
  have hh : 0≤transverse t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bd:=line_bound (x:=t 0) hn hh (le_refl |h|) k
  rw [sq_abs,add_assoc,← split_energy t] at bd
  apply bd.trans
  apply div_le_div_of_nonneg_left (lineConstant_nn n k h) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith [energy_sup t]

theorem four_integrable {n : ℕ} (hn : 6≤n) (k h : ℝ) : Integrable (lineOn n k h) := by
  refine (envelope_integrable (lineConstant n k h)).mono' ?_ (Eventually.of_forall (four_bound hn k h))
  apply Continuous.aestronglyMeasurable
  have ds := disk_entire.continuous
  unfold lineOn lineKernel shiftedMultiplier transverse
  simp_rw [← mk_line]
  fun_prop

private theorem four_slices {n : ℕ} (hn : 6≤n) (k h : ℝ) :
    (∫ t : Fin 4 → ℝ,lineOn n k h t) =
      ∫ u : Fin 3 → ℝ, ∫ x : ℝ,lineKernel n k (∑ j,(u j)^2) ⟨x,h⟩ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let g (p : ℝ × (Fin 3 → ℝ)) := lineKernel n k (∑ j,(p.2 j)^2) ⟨p.1,h⟩
  have m:MeasurePreserving e (volume : Measure (Fin 4 → ℝ)) volume :=
    volume_preserving_piFinSuccAbove _ _
  have id : g ∘ e=lineOn n k h := by
    funext t
    simp only [Function.comp_apply,g,e,MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply,Fin.removeNth,Fin.zero_succAbove,lineOn,transverse]
  have hi : Integrable g := (m.integrable_comp_emb e.measurableEmbedding).mp (id ▸ four_integrable hn k h)
  calc
    _ = ∫ p, g p := by rw [← id]; exact m.integral_comp' g
    _ = _ := integral_prod_symm g hi

theorem four_shift {n : ℕ} (hn : 6≤n) (k h : ℝ) :
    (∫ t : Fin 4 → ℝ,lineOn n k 0 t) = ∫ t : Fin 4 → ℝ,lineOn n k h t := by
  rw [four_slices hn,four_slices hn]
  apply integral_congr_ae
  filter_upwards with u
  exact line_shift hn k h (Finset.sum_nonneg fun j _ => sq_nonneg (u j))

noncomputable def envelopeMass : ℝ := ∫ t : Fin 4 → ℝ, 1/(1+‖t‖^2)^3

theorem envelopeMass_nn : 0≤envelopeMass :=
  integral_nonneg fun _ => by positivity

theorem integral_shift_bound {n : ℕ} (hn : 6≤n) (k h : ℝ) :
    ‖∫ t : Fin 4 → ℝ,lineOn n k 0 t‖ ≤ lineConstant n k h*envelopeMass := by
  rw [four_shift hn k h]
  calc
    _ ≤ ∫ t : Fin 4 → ℝ, ‖lineOn n k h t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : Fin 4 → ℝ,lineConstant n k h/(1+‖t‖^2)^3 :=
      integral_mono (four_integrable hn k h).norm (envelope_integrable _) (four_bound hn k h)
    _ = _ := by
      unfold envelopeMass
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t; ring

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

theorem unscaled_profile {n : ℕ} (hn : 0<n) (ρ : ℝ) :
    profile n (Real.sqrt n*ρ) = (4*(Real.pi : ℂ)^2)⁻¹*(n:ℂ)^2*
      ∫ t : Fin 4 → ℝ, lineOn n (2*n*ρ) 0 t := by
  let d:=Real.sqrt (n:ℝ)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hd : 0<d := Real.sqrt_pos.mpr hp
  have hd2 : d^2=(n:ℝ) := Real.sq_sqrt hp.le
  have hd2c : (d:ℂ)^2=(n:ℂ) := by exact_mod_cast hd2
  have hnc : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  let f (t : Fin 4 → ℝ) := phase (d*ρ) t*diskSeries (-(energy t:ℂ)/(n:ℂ))^n
  have eng (t : Fin 4 → ℝ) : energy (d • t) = d^2*energy t := by
    simp [energy,Pi.smul_apply,smul_eq_mul,mul_pow, Finset.mul_sum]
  have form (t : Fin 4 → ℝ) : f (d • t)=lineOn n (2*n*ρ) 0 t := by
    dsimp only [f,lineOn,lineKernel,shiftedMultiplier]
    have eq : (⟨t 0,0⟩:ℂ)=(t 0:ℂ) := rfl
    rw [eq,eng,hd2,Complex.ofReal_mul, Complex.ofReal_natCast,split_energy]
    simp only [phase,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    congr 1
    · congr 1
      calc
        _ = I*(2*((d:ℂ)^2)*(ρ:ℂ))*(t 0:ℂ) := by ring
        _ = _ := by rw [hd2c]
    · congr 2; field_simp <;> ring
  have changeVars := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) f d (hR:=hd.le)
  simp only [Module.finrank_pi,Fintype.card_fin,Complex.real_smul, Complex.ofReal_pow,Complex.ofReal_inv] at changeVars
  simp only [← form]
  rw [changeVars]
  change (4*(Real.pi:ℂ)^2)⁻¹*(∫ t,f t) = _
  have dd : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have d4 : (d:ℂ)^4=(n:ℂ)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hd2c]
  rw [d4]
  field_simp <;> ring

theorem tilt_tail (ρ : ℝ) (hρ : ρ≠0) : ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ᶠ n : ℕ in atTop,
    ‖profile n (Real.sqrt n*ρ)‖ ≤ C*(n:ℝ)^2*Real.exp (-(2*ρ^2+δ)*(n:ℝ)) := by
  let h:=2*ρ
  let M:=positiveSeries (h^2)
  have mh : 0<M := positive_pos (sq_nonneg _)
  have ge : (1:ℝ)≤M := by
    have b:=(radTerm_summable (sq_nonneg h)).le_tsum (i:=0) (fun k _ => by unfold radTerm; positivity)
    simpa [M,positiveSeries,radTerm,Nat.factorial] using b
  have strict:=positive_strict (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hρ))
  have l : Real.log M<2*ρ^2 := by
    apply (Real.log_lt_iff_lt_exp mh).mpr
    change positiveSeries ((2*ρ)^2)<_
    convert strict using 2 <;> ring
  let δ:=2*ρ^2-Real.log M
  let A:=‖(4*(Real.pi:ℂ)^2)⁻¹‖
  let B:=shiftConstant |h|^3*envelopeMass
  have hB : 0≤B := mul_nonneg (pow_nonneg (shiftConstant_pos _).le _) envelopeMass_nn
  refine ⟨δ,A*B,sub_pos.mpr l,mul_nonneg (norm_nonneg _) hB,?_⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hp : (0:ℝ)≤n := Nat.cast_nonneg n
  have eqexp : Real.exp (-(2*n*ρ)*h)*M^n=Real.exp (-(2*ρ^2+δ)*(n:ℝ)) := by
    conv_lhs => arg 2; rw [← Real.exp_log mh,← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1; dsimp [δ,h]; ring
  rw [unscaled_profile (by omega : 0<n) ρ,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  change (A*(n:ℝ)^2)*_ ≤ _
  calc
    _ ≤ (A*(n:ℝ)^2)*(lineConstant n (2*n*ρ) h*envelopeMass) :=
      mul_le_mul_of_nonneg_left (integral_shift_bound hn (2*n*ρ) h) (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    _ = (A*(n:ℝ)^2)*((Real.exp (-(2*n*ρ)*h)*M^(n-6))*B) := by dsimp [lineConstant,M,B]; ring
    _ ≤ (A*(n:ℝ)^2)*((Real.exp (-(2*n*ρ)*h)*M^n)*B) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ge (Nat.sub_le ..)) (Real.exp_pos _).le
    _ = _ := by rw [eqexp]; ring

end OMA.Polyakov

namespace OMA.P_mo_203935_R1_H3
open OMA.Polyakov

theorem main : OMA.R_mo_203935_R1.H3 := tilt_tail

end OMA.P_mo_203935_R1_H3

theorem OMA.solution : type_of% @OMA.S_mo_203935.main :=
  OMA.R_mo_203935_R1.main OMA.P_mo_203935_R1_H1.main OMA.P_mo_203935_R1_H2.main
    OMA.P_mo_203935_R1_H3.main
