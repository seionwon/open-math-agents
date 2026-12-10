import OMAStatements.S_mo_387490

/-! Explicit optimized moment integrals for the Laplace density and its exponential tilts. -/
noncomputable section
namespace LaplaceFamily
open MeasureTheory Real Filter Set OMA.S_mo_387490
open scoped ENNReal Topology

def tilt (a : ℝ) (f : ℝ→ℝ) (x : ℝ) := exp (a*x)*f x
def asym (a x : ℝ) := (1-a^2)*tilt a laplace x
def moment (f : ℝ→ℝ) (c x : ℝ) := ∫⁻ y, ENNReal.ofReal (exp (c*(y-x))*f y)
def best (x : ℝ) := x/(1+sqrt (1+x^2))
def profile (x : ℝ) := (1+sqrt (1+x^2))/2*exp (1-sqrt (1+x^2))

theorem factor_shift (f : ℝ→ℝ) (c x : ℝ) :
    moment f c x = ENNReal.ofReal (exp (-c*x))*moment f c 0 := by
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr;intro y
  rw [sub_zero,←ENNReal.ofReal_mul (exp_nonneg _),←mul_assoc,←exp_add]
  congr 3;ring

theorem phi_scale (f : ℝ→ℝ) {d : ℝ} (hd : 0≤d) (x : ℝ) :
    phi (fun y => d*f y) x = ENNReal.ofReal d * phi f x := by
  unfold phi
  rw [ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)]
  congr 1;funext c
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr;intro y
  rw [←ENNReal.ofReal_mul hd];congr 1;ring

/-- Shifting the tilt parameter accounts for both directions and all infinite moments. -/
theorem phi_tilt (f : ℝ→ℝ) (a x : ℝ) :
    phi (tilt a f) x = ENNReal.ofReal (exp (a*x)) * phi f x := by
  have e (c : ℝ) : moment (tilt a f) c x =
      ENNReal.ofReal (exp (a*x))*moment f (c+a) x := by
    unfold moment tilt
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr;intro y
    rw [← ENNReal.ofReal_mul (exp_nonneg _),←mul_assoc,←mul_assoc,←exp_add,←exp_add]
    congr 3;ring
  change (⨅ c : ℝ, moment (tilt a f) c x) = ENNReal.ofReal _ * ⨅ c : ℝ,moment f c x
  simp_rw [e]
  rw [←ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)]
  congr 1
  exact (Equiv.addRight a).surjective.iInf_comp (fun c => moment f c x)

private theorem right_half (r : ℝ) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (exp (r*z))) =
      if r<0 then ENNReal.ofReal (-1/r) else ⊤ := by
  by_cases hr : r<0
  · rw [if_pos hr,←ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hr 0)
      (ae_of_all _ (fun z => exp_nonneg _)),integral_exp_mul_Ioi hr];simp
  · rw [if_neg hr,←top_le_iff]
    have h : (∫⁻ _ : ℝ in Ioi 0, (1:ℝ≥0∞)) = ⊤ := by simp
    rw [←h]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_exp (mul_nonneg (le_of_not_gt hr) hz.le))

private theorem left_half (r : ℝ) :
    (∫⁻ z : ℝ in Iic 0, ENNReal.ofReal (exp (r*z))) =
      if 0<r then ENNReal.ofReal (1/r) else ⊤ := by
  by_cases hr : 0<r
  · rw [if_pos hr,←ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hr 0)
      (ae_of_all _ (fun z => exp_nonneg _)),integral_exp_mul_Iic hr];simp
  · rw [if_neg hr,←top_le_iff]
    have h : (∫⁻ _ : ℝ in Iic 0, (1:ℝ≥0∞)) = ⊤ := by simp
    rw [←h]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_exp (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hr) hz))

theorem laplace_moment (c : ℝ) :
    moment laplace c 0 = if -1<c ∧ c<1 then ENNReal.ofReal (1/(1-c^2)) else ⊤ := by
  have integrand : (fun z => ENNReal.ofReal (exp (c*(z-0))*laplace z)) = fun z =>
      ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal (exp (c*z-|z|)) := by
    funext z
    rw [←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ)),sub_zero,laplace,div_eq_mul_inv,sub_eq_add_neg,exp_add]
    congr 1;ring
  unfold moment
  rw [integrand,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_add_compl _ (measurableSet_Ioi (a:=(0:ℝ))),compl_Ioi]
  have a : (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (exp (c*z-|z|))) =
      ∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (exp ((c-1)*z)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz;dsimp;rw [abs_of_pos (show 0<z from hz)];congr 2;ring
  have b : (∫⁻ z : ℝ in Iic 0, ENNReal.ofReal (exp (c*z-|z|))) =
      ∫⁻ z : ℝ in Iic 0, ENNReal.ofReal (exp ((c+1)*z)) := by
    apply setLIntegral_congr_fun measurableSet_Iic
    intro z hz;dsimp;rw [abs_of_nonpos (show z≤0 from hz)];congr 2;ring
  rw [a,b,right_half,left_half]
  by_cases h : -1<c ∧ c<1
  · rw [if_pos h,if_pos (by linarith [h.2]),if_pos (by linarith [h.1]),
        ←ENNReal.ofReal_add (by rw [div_eq_mul_inv]; exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (inv_nonpos.mpr (by linarith [h.2])))
          (by apply div_nonneg <;> linarith [h.1]),
        ←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
    congr 1
    have e : 0<1-c^2 := by nlinarith [mul_pos (show 0<c+1 by linarith [h.1]) (show 0<1-c by linarith [h.2])]
    field_simp [show c-1≠0 by linarith [h.2],show c+1≠0 by linarith [h.1],e.ne'];ring
  · rw [if_neg h]
    by_cases hr : c-1<0
    · rw [if_neg (show ¬0<c+1 by grind),add_top,ENNReal.mul_top (by norm_num)]
    · rw [if_neg hr,top_add,ENNReal.mul_top (by norm_num)]

theorem best_properties (x : ℝ) :
    -1<best x ∧ best x<1 ∧ (1-(best x)^2)*x=2*best x ∧
    (1-(best x)^2)*(1+sqrt (1+x^2))=2 ∧ best x*x=sqrt (1+x^2)-1 := by
  have s := Real.sq_sqrt (show 0≤1+x^2 by positivity)
  have p := Real.sqrt_nonneg (1+x^2)
  have d : 0<1+sqrt (1+x^2) := by linarith
  have a : x<sqrt (1+x^2) := by nlinarith
  have b : -x<sqrt (1+x^2) := by nlinarith
  unfold best
  refine ⟨(lt_div_iff₀ d).mpr (by linarith),(div_lt_iff₀ d).mpr (by linarith),?_,?_,?_⟩
  · field_simp;nlinarith [congrArg (fun t : ℝ => x*t) s]
  · field_simp;nlinarith [congrArg (fun t : ℝ => (1+sqrt (1+x^2))*t) s]
  · field_simp;nlinarith

/-- The minimized Laplace moment, including the explicit minimizer at every point. -/
theorem phi_laplace (x : ℝ) : phi laplace x = ENNReal.ofReal (profile x) := by
  obtain ⟨l,u,station,norm,pu⟩ := best_properties x
  have d : 0<1-(best x)^2 := by
    nlinarith [mul_pos (show 0<1-best x by linarith) (show 0<1+best x by linarith)]
  have atBest : moment laplace (best x) x = ENNReal.ofReal (profile x) := by
    rw [factor_shift,laplace_moment,if_pos ⟨l,u⟩,←ENNReal.ofReal_mul (exp_nonneg _)]
    congr 1
    rw [neg_mul,pu,show -(sqrt (1+x^2)-1)=1-sqrt (1+x^2) by ring]
    unfold profile
    field_simp;nlinarith [congrArg (fun b : ℝ => exp (1-sqrt (1+x^2))*b) norm]
  change (⨅ c : ℝ,moment laplace c x) = _
  refine le_antisymm ((iInf_le _ (best x)).trans_eq atBest) (le_iInf (fun c => ?_))
  rw [←atBest,factor_shift laplace (best x) x,factor_shift laplace c x,laplace_moment (best x),laplace_moment c,if_pos ⟨l,u⟩]
  by_cases hc : -1<c ∧ c<1
  · rw [if_pos hc,←ENNReal.ofReal_mul (exp_nonneg _),←ENNReal.ofReal_mul (exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have dc : 0<1-c^2 := by nlinarith [mul_pos (show 0<1-c by linarith [hc.2]) (show 0<1+c by linarith [hc.1])]
    have e : 1-c^2 ≤ (1-(best x)^2)*exp ((best x-c)*x) := by
      calc
        _ ≤ (1-(best x)^2)*(1+(best x-c)*x) := by
          nlinarith [sq_nonneg (c-best x),congrArg (fun t : ℝ => (best x-c)*t) station]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((best x-c)*x)]) d.le
    have eh := mul_le_mul_of_nonneg_left e (exp_nonneg (-(best x)*x))
    rw [←mul_assoc, mul_comm (exp _) (1-(best x)^2),mul_assoc,←exp_add,
      show -(best x)*x+(best x-c)*x=-c*x by ring] at eh
    simpa only [mul_one_div] using (div_le_div_iff₀ d dc).mpr (by linarith)
  · rw [if_neg hc,ENNReal.mul_top ((ENNReal.ofReal_ne_zero_iff).mpr (exp_pos _))]
    exact le_top

end LaplaceFamily
#print axioms LaplaceFamily.phi_tilt
#print axioms LaplaceFamily.phi_laplace
namespace LaplaceFamily
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

noncomputable def weight (x : ℝ) : ℝ := (1+2*x)*exp (-2*x)
noncomputable def ratio (x : ℝ) : ℝ := exp x * profile x/(1+2*x)
private noncomputable def logRatio (x : ℝ) := x+log (profile x)-log (1+2*x)

theorem profile_pos (x : ℝ) : 0<profile x := by unfold profile;positivity

theorem profile_deriv (x : ℝ) : HasDerivAt profile (-best x*profile x) x := by
  have xs : 0 < 1+x^2 := by positivity
  have sq := (((hasDerivAt_id x).pow 2).const_add 1).sqrt xs.ne'
  have d := ((sq.const_add 1).div_const 2).mul ((sq.const_sub 1).exp)
  convert! d using 1
  dsimp [profile,best]
  have ss := sqrt_pos_of_pos xs
  have s1 : 0 < 1+sqrt (1+x^2) := by positivity
  field_simp
  ring

private theorem log_ratio_deriv {x : ℝ} (hx : 0≤x) : HasDerivAt logRatio
    (1-best x-2/(1+2*x)) x := by
  have pos : 0<1+2*x := by linarith
  have d := (hasDerivAt_id x).add ((profile_deriv x).log (profile_pos x).ne')
  have e := ((((hasDerivAt_id x).const_mul 2).const_add 1).log pos.ne')
  convert! d.sub e using 1
  dsimp
  field_simp [(profile_pos x).ne'];ring

private theorem log_ratio_slope {x : ℝ} (hx : 0≤x) : 1-best x-2/(1+2*x)≤0 := by
  obtain ⟨l,u,station,_,_⟩ := best_properties x
  have positive : 0<1+best x := by linarith
  have id : ((1-best x)*(1+2*x)-2)*(1+best x) = -(1-best x)^2 := by nlinarith
  have h : (1-best x)*(1+2*x)-2≤0 :=
    nonpos_of_mul_nonpos_left (id.le.trans (neg_nonpos.mpr (sq_nonneg _))) positive
  exact sub_nonpos.mpr ((le_div_iff₀ (by linarith : 0<1+2*x)).mpr (by linarith))

theorem ratio_antitone : AntitoneOn ratio (Ici (0:ℝ)) := by
  have h : AntitoneOn logRatio (Ici (0:ℝ)) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici _) (fun x hx => (log_ratio_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (log_ratio_deriv (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => log_ratio_slope (interior_subset hx))
  have id (x : ℝ) (hx : 0≤x) : exp (logRatio x)=ratio x := by
    unfold logRatio ratio
    rw [exp_sub,exp_add,exp_log (profile_pos x),exp_log (by linarith : 0<1+2*x)]
  intro x hx y hy hxy
  rw [←id x hx,←id y hy]
  exact exp_le_exp.mpr (h hx hy hxy)

theorem ratio_mem {x : ℝ} (hx : 0≤x) : ratio x∈Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (mul_nonneg (exp_nonneg _) (profile_pos _).le) (by linarith)
  · calc
      ratio x ≤ ratio 0 := ratio_antitone (a:=0) (by simp) hx hx
      _ = 1 := by norm_num [ratio,profile]

/-- Exponential integral of the magnitude density of the average of two unit
Laplace variables. This analytical identity also suffices to normalize the density. -/
theorem polynomial_exp_half {r : ℝ} (hr : 0<r) :
    IntegrableOn (fun x : ℝ => (1+2*x)*exp (-r*x)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0,(1+2*x)*exp (-r*x)) = 1/r+2/r^2 := by
  let f := fun x : ℝ => (1+2*x)*exp (-r*x)
  let H := fun x : ℝ => -((1+2*x)/r+2/r^2)*exp (-r*x)
  have d (x : ℝ) : HasDerivAt H (f x) x := by
    have a := (((((hasDerivAt_id x).const_mul 2).const_add 1).div_const r).add_const (2/r^2)).neg
    have b := ((hasDerivAt_id x).const_mul (-r)).exp
    convert! a.mul b using 1
    dsimp [f]
    field_simp;ring
  have pos (x : ℝ) (hx : x∈Ioi (0:ℝ)) : 0≤f x :=
    mul_nonneg (by have h : 0<x := hx;linarith) (exp_nonneg _)
  have t0 : Tendsto (fun x : ℝ => exp (-r*x)) atTop (𝓝 0) := by
    simpa only [rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) r hr
  have t1 : Tendsto (fun x : ℝ => x*exp (-r*x)) atTop (𝓝 0) := by
    simpa only [rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) r hr
  have limit : Tendsto H atTop (𝓝 0) := by
    have h := ((t0.add (t1.const_mul 2)).div_const r |>.add (t0.const_mul (2/r^2))).neg
    convert! h using 1
    · ext x;dsimp [H];ring
    · simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => d x) pos limit,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => d x) pos limit]
  simp [H]

end LaplaceFamily
#print axioms LaplaceFamily.ratio_antitone
namespace LaplaceFamily
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

noncomputable def average : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (weight x))
noncomputable def kernel (a x : ℝ) := cosh (2*a*x)

private theorem weight_meas : Measurable (fun x => ENNReal.ofReal (weight x)) := by
  unfold weight;fun_prop

private theorem weight_nn {x : ℝ} (hx : 0≤x) : 0≤weight x :=
  mul_nonneg (by linarith) (exp_nonneg _)

instance average_probability : IsProbabilityMeasure average := by
  constructor
  change (volume.restrict (Ioi (0:ℝ))).withDensity _ univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold weight
  rw [←ofReal_integral_eq_lintegral_ofReal (polynomial_exp_half (r:=2) (by norm_num)).1
        ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => weight_nn hx.le))]
  change ENNReal.ofReal (∫ x : ℝ in Ioi 0,(1+2*x)*exp (-(2:ℝ)*x)) = 1
  rw [(polynomial_exp_half (r:=2) (by norm_num)).2];norm_num

private theorem average_support : ∀ᵐ x ∂average, 0≤x :=
  (ae_withDensity_iff weight_meas).mpr ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
    (fun _ hx _ => hx.le))

theorem integral_average (g : ℝ→ℝ) :
    (∫ x,g x ∂average) = ∫ x in Ioi (0:ℝ), weight x*g x := by
  unfold average
  rw [integral_withDensity_eq_integral_toReal_smul weight_meas
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (ENNReal.ofReal (weight x)).toReal * g x = weight x * g x
  rw [ENNReal.toReal_ofReal (weight_nn hx.le)]

theorem integrable_average (g : ℝ→ℝ) :
    Integrable g average ↔ IntegrableOn (fun x => weight x*g x) (Ioi 0) := by
  unfold average
  rw [integrable_withDensity_iff_integrable_smul' weight_meas
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (weight_nn hx.le),smul_eq_mul]

theorem kernel_moment {a : ℝ} (hl : -1<a) (hu : a<1) :
    Integrable (kernel a) average ∧ (∫ x,kernel a x ∂average) = 1/(1-a^2)^2 := by
  let u := 2-2*a
  let v := 2+2*a
  have pu : 0<u := by dsimp [u];linarith
  have pv : 0<v := by dsimp [v];linarith
  let F := fun (r x : ℝ) => (1+2*x)*exp (-r*x)
  have split : (fun x => weight x*kernel a x) = fun x => (F u x+F v x)/2 := by
    funext x
    unfold weight kernel F u v
    rw [cosh_eq]
    have e : exp (-(2-2*a)*x)=exp (-2*x)*exp (2*a*x) := by rw [←exp_add];congr 1;ring
    have g : exp (-(2+2*a)*x)=exp (-2*x)*exp (-(2*a*x)) := by rw [←exp_add];congr 1;ring
    rw [e,g];ring
  have iu : IntegrableOn (F u) (Ioi 0) := (polynomial_exp_half pu).1
  have iv : IntegrableOn (F v) (Ioi 0) := (polynomial_exp_half pv).1
  refine ⟨(integrable_average _).mpr (by rw [split];exact (iu.add iv).div_const 2),?_⟩
  rw [integral_average,split,integral_div,integral_add iu iv,(polynomial_exp_half pu).2,
      (polynomial_exp_half pv).2]
  have p : 0<1-a^2 := by nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  rw [show 1-a^2=u*v/4 by dsimp [u,v];ring]
  field_simp [pu.ne',pv.ne']
  dsimp [u,v];ring

theorem ratio_integrable : Integrable ratio average := by
  apply Integrable.of_bound (C:=1)
  · apply Measurable.aestronglyMeasurable;unfold ratio profile;fun_prop
  · filter_upwards [average_support] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (ratio_mem hx).1]
    exact (ratio_mem hx).2

theorem kernel_ratio_integrable {a : ℝ} (hl : -1<a) (hu : a<1) :
    Integrable (fun x => ratio x*kernel a x) average := by
  apply Integrable.mono' (kernel_moment hl hu).1
  · apply Measurable.aestronglyMeasurable;unfold ratio kernel profile;fun_prop
  · filter_upwards [average_support] with x hx
    have h : 0≤kernel a x := (cosh_pos (2*a*x)).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ratio_mem hx).1 h)]
    exact mul_le_of_le_one_left h (ratio_mem hx).2

/-- The elementary opposite-monotonicity integral inequality under the explicit
reference probability measure. Each integration uses only first moments. -/
theorem ratio_covariance {a : ℝ} (hl : -1<a) (hu : a<1) :
    (∫ x,ratio x*kernel a x ∂average) ≤
      (∫ x,ratio x ∂average)*(∫ x,kernel a x ∂average) := by
  have ir := ratio_integrable
  have ik := (kernel_moment hl hu).1
  have ib := kernel_ratio_integrable hl hu
  have mon : MonotoneOn (kernel a) (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    apply cosh_le_cosh.mpr
    rw [abs_mul (2*a) x,abs_mul (2*a) y,abs_of_nonneg (show 0≤x from hx),abs_of_nonneg (show 0≤y from hy)]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  have point {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
      ratio x*kernel a x+ratio y*kernel a y ≤ ratio x*kernel a y+kernel a x*ratio y := by
    rcases le_total x y with h|h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ratio_antitone hx hy h))
        (sub_nonpos.mpr (mon hx hy h))]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ratio_antitone hy hx h))
        (sub_nonpos.mpr (mon hy hx h))]
  have inner (x : ℝ) (hx : 0≤x) :
      ratio x*kernel a x+(∫ y,ratio y*kernel a y ∂average)
        ≤ ratio x*(∫ y,kernel a y ∂average)+kernel a x*(∫ y,ratio y ∂average) := by
    have hi := integral_mono_ae ((integrable_const (ratio x*kernel a x)).add ib)
      ((ik.const_mul (ratio x)).add (ir.const_mul (kernel a x)))
      (average_support.mono (fun y hy => point hx hy))
    change (∫ y,ratio x*kernel a x+ratio y*kernel a y ∂average) ≤
      ∫ y,ratio x*kernel a y+kernel a x*ratio y ∂average at hi
    simpa only [integral_add (integrable_const _) ib,integral_add (ik.const_mul _) (ir.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul] using hi
  have outer := integral_mono_ae (ib.add (integrable_const (∫ y,ratio y*kernel a y ∂average)))
    ((ir.mul_const _).add (ik.mul_const _)) (average_support.mono (fun x hx => inner x hx))
  change (∫ x,ratio x*kernel a x+(∫ y,ratio y*kernel a y ∂average) ∂average) ≤
      ∫ x,ratio x*(∫ y,kernel a y ∂average)+kernel a x*(∫ y,ratio y ∂average) ∂average at outer
  rw [integral_add ib (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_add (ir.mul_const _) (ik.mul_const _),integral_mul_const,integral_mul_const] at outer
  linarith

end LaplaceFamily
#print axioms LaplaceFamily.ratio_covariance
namespace LaplaceFamily
open MeasureTheory Real Set Filter OMA.S_mo_387490
open scoped ENNReal Topology

private theorem halves (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z,g z) = ∫⁻ z in Ioi 0, g z+g (-z) := by
  have mp : MeasurePreserving (fun z : ℝ => -z) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self volume⟩
  have e := mp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding g (Iio (0:ℝ))
  have cut : (fun x : ℝ => -x) ⁻¹' Iio (0:ℝ) = Ioi 0 := by ext x;simp
  rw [cut,restrict_Iio_eq_restrict_Iic] at e
  rw [←lintegral_add_compl g (measurableSet_Ioi (a:=(0:ℝ))), compl_Ioi,←e,lintegral_add_left hg]

theorem asym_representation {a : ℝ} (hl : -1<a) (hu : a<1) :
    bConst (asym a) = ENNReal.ofReal ((1-a^2)^2*(∫ x,ratio x*kernel a x ∂average)) := by
  let d := 1-a^2
  have hd : 0<d := by dsimp [d];nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  let A := fun x : ℝ => d^2*exp (2*a*x)*profile x*laplace x
  have lap (x : ℝ) : 0≤laplace x := by unfold laplace;positivity
  have nn (x : ℝ) : 0≤A x := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (exp_nonneg _)) (profile_pos _).le) (lap _)
  have e (x : ℝ) : phi (asym a) x * ENNReal.ofReal (asym a x) = ENNReal.ofReal (A x) := by
    change phi (fun y=>d*tilt a laplace y) x * ENNReal.ofReal (d*(exp (a*x)*laplace x)) = _
    rw [phi_scale _ hd.le,phi_tilt,phi_laplace,
        ←ENNReal.ofReal_mul (exp_nonneg _),←ENNReal.ofReal_mul hd.le,←ENNReal.ofReal_mul
          (mul_nonneg hd.le (mul_nonneg (exp_nonneg _) (profile_pos _).le))]
    congr 1
    dsimp [A];rw [show 2*a*x=a*x+a*x by ring_nf,exp_add];ring_nf
  have m : Measurable (fun x => ENNReal.ofReal (A x)) := by
    unfold A profile laplace;fun_prop
  have partner : ∀ x : ℝ, 0<x → A x+A (-x)=d^2*(weight x*(ratio x*kernel a x)) := by
    intro x hx
    have wr : weight x*ratio x=profile x*exp (-x) := by
      unfold weight ratio
      have D : 1+2*x ≠ 0 := by linarith
      field_simp [D]
      rw [show -x=(-2*x)+x by ring_nf,exp_add];ring_nf
    have even : profile (-x)=profile x := by simp [profile]
    have lp : laplace x=exp (-x)/2 := by simp [laplace,abs_of_pos hx]
    have lm : laplace (-x)=exp (-x)/2 := by simp [laplace,abs_of_pos hx]
    dsimp [A]
    rw [even,lp,lm,←mul_assoc (weight x),wr]
    unfold kernel
    rw [cosh_eq,show 2*a*(-x)=-(2*a*x) by ring];ring_nf
  have hi := (integrable_average _).mp (kernel_ratio_integrable hl hu)
  have hii : IntegrableOn (fun x=>d^2*(weight x*(ratio x*kernel a x))) (Ioi 0) :=
    hi.const_mul _
  unfold bConst
  simp_rw [e]
  rw [halves _ m]
  calc
    _ = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (d^2*(weight x*(ratio x*kernel a x))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [←ENNReal.ofReal_add (nn x) (nn (-x)),partner x hx]
    _ = ENNReal.ofReal (∫ x in Ioi (0:ℝ),d^2*(weight x*(ratio x*kernel a x))) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hii
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (weight_nn hx.le)
        (mul_nonneg (ratio_mem hx.le).1 (cosh_pos _).le))
    _ = _ := by rw [integral_const_mul,integral_average]

/-- The standard symmetric law bounds every one-dimensional asymmetric Laplace law
up to translation and common scale. The two slope rates of asym a are 1-a and 1+a. -/
theorem asymmetric_laplace_bound {a : ℝ} (hl : -1<a) (hu : a<1) :
    bConst (asym a) ≤ bConst laplace := by
  have zero : asym 0 = laplace := by ext x;simp [asym,tilt]
  have center : bConst laplace = ENNReal.ofReal (∫ x,ratio x ∂average) := by
    have e := asym_representation (a:=0) (by norm_num) (by norm_num)
    simpa [zero,kernel] using e
  rw [asym_representation hl hu,center]
  apply ENNReal.ofReal_le_ofReal
  have d : 0<1-a^2 := by nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  have e := ratio_covariance hl hu
  rw [(kernel_moment hl hu).2,mul_one_div] at e
  have q := (le_div_iff₀ (sq_pos_of_pos d)).mp e
  linarith

end LaplaceFamily
#print axioms LaplaceFamily.asymmetric_laplace_bound
namespace LaplaceFamily
open MeasureTheory Real OMA.S_mo_387490
open scoped ENNReal

theorem asym_is_density {a : ℝ} (hl : -1<a) (hu : a<1) : IsLogConcaveDensity (asym a) := by
  let d := 1-a^2
  have D : 0<d := by dsimp [d];nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  have eq (x : ℝ) : asym a x=(d/2)*exp (a*x-|x|) := by
    unfold asym tilt laplace
    rw [sub_eq_add_neg (a*x) |x|,exp_add];dsimp [d];ring
  refine ⟨by unfold asym tilt laplace;fun_prop,fun x => by rw [eq];positivity,?_,?_⟩
  · intro x y t ht hu'
    let u := 1-t
    have un : 0≤u := by dsimp [u];linarith
    have sum : u+t=1 := by dsimp [u];ring
    have k : 0<d/2 := by positivity
    change (asym a x)^u*(asym a y)^t ≤ asym a (u*x+t*y)
    rw [eq,eq,eq,Real.mul_rpow k.le (exp_nonneg _),Real.mul_rpow k.le (exp_nonneg _),
        ←exp_mul,←exp_mul]
    calc
      _ = ((d/2)^u*(d/2)^t)*exp ((a*x-|x|)*u+(a*y-|y|)*t) := by rw [exp_add];ring
      _ ≤ _ := by
        rw [←rpow_add k,sum,rpow_one]
        apply mul_le_mul_of_nonneg_left _ k.le
        apply exp_le_exp.mpr
        have h := abs_add_le (u*x) (t*y)
        rw [abs_mul,abs_mul,abs_of_nonneg un,abs_of_nonneg ht] at h
        linarith
  · change (∫⁻ x,ENNReal.ofReal (d*tilt a laplace x))=1
    simp_rw [ENNReal.ofReal_mul D.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have m : (∫⁻ x,ENNReal.ofReal (tilt a laplace x))=moment laplace a 0 := by simp [tilt,moment]
    rw [m,laplace_moment,if_pos ⟨hl,hu⟩,←ENNReal.ofReal_mul D.le]
    change ENNReal.ofReal (d*(1/d))=1
    rw [mul_one_div,div_self D.ne',ENNReal.ofReal_one]

end LaplaceFamily
#print axioms LaplaceFamily.asym_is_density
