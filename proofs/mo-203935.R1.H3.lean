import OMAReductions.R_mo_203935_R1

/-! A sharp exponential tilt for the original four-dimensional Fourier profile.
Source: https://mathoverflow.net/questions/203935
Credit: @seionwon
-/

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

noncomputable def diskSeries (v : ℂ) : ℂ :=
  ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

noncomputable def energy (t : Fin 4 → ℝ) : ℝ := ∑ i, (t i)^2
noncomputable def phase (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (I*(2*(R : ℂ))*(t 0 : ℂ))

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology BigOperators Real

noncomputable def profile (N : ℕ) (a : ℝ) : ℂ :=
  (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, phase a t * diskSeries (-(energy t : ℂ)/(N : ℂ))^N

end OMA.Polyakov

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

theorem OMA.solution : OMA.R_mo_203935_R1.H3 := OMA.Polyakov.tilt_tail
