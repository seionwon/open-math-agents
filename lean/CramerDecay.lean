import OMAReductions.R_mo_387490_R1

noncomputable section

/-! Exponential-quantile comparison for the one-dimensional optimized Chernoff functional.
Mathematical source: https://mathoverflow.net/questions/387490 .
The sharp symmetric log-concave result is Brazitikos–Chasapis, arXiv:2405.07253, Thm. 1.3.
The one-sided estimates below also apply on general probability spaces. -/
namespace CramerTransport
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Infimum of the shifted exponential moments, allowing infinite moments. -/
def decay (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ c : ℝ, ∫⁻ z, ENNReal.ofReal (exp (c*(X z-x))) ∂μ

theorem decay_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (x : ℝ) :
    decay μ X x ≤ 1 := by
  exact (iInf_le _ (0:ℝ)).trans_eq (by simp)

/-- An affine lower support to V at x bounds the optimized tilt through any
nonnegative multiple of V. This works with either orientation of the real coordinate. -/
theorem decay_le_support (μ : Measure Ω) (X V : Ω → ℝ) (x v a k : ℝ) (hk : 0 ≤ k)
    (h : ∀ᵐ z ∂μ, a*(X z-x) ≤ V z-v) :
    decay μ X x ≤ ∫⁻ z, ENNReal.ofReal (exp (k*(V z-v))) ∂μ := by
  apply (iInf_le _ (k*a)).trans
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hz hk

/-- The unit-rate exponential law is the image law of minus the logarithm of an
atomless tail rank. Its shifted tilted integral has this exact value for k < 1. -/
theorem exp_shift_integral (k v : ℝ) (hk : k < 1) :
    (∫⁻ z : ℝ, ENNReal.ofReal (exp (k*(z-v))) ∂ProbabilityTheory.expMeasure 1)
      = ENNReal.ofReal (exp (-k*v)/(1-k)) := by
  have law : ProbabilityTheory.expMeasure 1 =
      volume.withDensity (ProbabilityTheory.exponentialPDF 1) := rfl
  rw [law,lintegral_withDensity_eq_lintegral_mul _ (by
        exact (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal) (by fun_prop)]
  let f := fun z : ℝ => exp (-k*v) * exp ((k-1)*z)
  have h : (fun z : ℝ => ProbabilityTheory.exponentialPDF 1 z * ENNReal.ofReal (exp (k*(z-v)))) =
      (Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (f z)) := by
    funext z
    by_cases hz : 0 ≤ z
    · rw [indicator_of_mem (show z∈Ici (0:ℝ) from hz),ProbabilityTheory.exponentialPDF_of_nonneg hz,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [f,one_mul, ←exp_add]
      ring_nf
    · rw [indicator_of_notMem (show z∉Ici (0:ℝ) from hz),ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge hz),zero_mul]
  change (∫⁻ z : ℝ, ProbabilityTheory.exponentialPDF 1 z * ENNReal.ofReal (exp (k*(z-v)))) = _
  rw [h, lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]
  have hi : IntegrableOn f (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : k-1<0) 0).const_mul _
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by dsimp [f]; positivity))]
  congr 1
  change (∫ z in Ioi (0:ℝ), exp (-k*v)*exp ((k-1)*z)) = _
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : k-1<0)]
  field_simp
  ring_nf
  simp
  rw [show 1-k = -(-1+k) by ring,inv_neg]

theorem single_tail (μ : Measure Ω) (X V : Ω → ℝ) (hV : Measurable V)
    (hlaw : μ.map V = ProbabilityTheory.expMeasure 1) (x v a : ℝ) (hv : 1 ≤ v)
    (h : ∀ᵐ z ∂μ, a*(X z-x) ≤ V z-v) :
    decay μ X x ≤ ENNReal.ofReal (v*exp (1-v)) := by
  let k := 1-1/v
  have hv0 : 0<v := by linarith
  have hk0 : 0≤k := by dsimp [k];apply sub_nonneg.mpr; exact (div_le_one hv0).mpr hv
  have hk1 : k<1 := by dsimp [k]; have := one_div_pos.mpr hv0; linarith
  apply (decay_le_support μ X V x v a k hk0 h).trans_eq
  rw [←lintegral_map (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (exp (k*(y-v)))))
    hV,hlaw,exp_shift_integral k v hk1]
  have hx : -k*v=1-v := by dsimp [k]; field_simp; ring
  rw [hx]
  congr 1
  dsimp [k]
  field_simp
  ring

/-- The paired exponential integrand comparison at a supporting line of a concave
transformation of the magnitude. It holds before taking any expectations. -/
theorem symmetric_kernel (u y U Y a b t : ℝ) (ht : 0≤t) (ha : 0≤a)
    (hb : 0≤b) (hu : 0≤u) (hU : 0≤U) (h : U≤a*u+b) (hy : Y=a*y+b) :
    exp (-t*Y) * cosh (t*U) ≤ exp (-(t*a)*y) * cosh ((t*a)*u) := by
  have a0 : 0 ≤ t*U := mul_nonneg ht hU
  have step : cosh (t*U) ≤ cosh (t*(a*u+b)) :=
    (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (by positivity)];gcongr))
  apply (mul_le_mul_of_nonneg_left step (exp_nonneg _)).trans
  rw [hy, Real.cosh_eq,Real.cosh_eq,mul_div_assoc',mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mul_add, ← exp_add]
  apply add_le_add
  · apply exp_le_exp.mpr;ring_nf; rfl
  · apply exp_le_exp.mpr;nlinarith [mul_nonneg ht hb]

end CramerTransport

namespace CramerTransport
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

/-- Loss from the trivial bound one in one of the two exponential-rank tails. -/
noncomputable def loss (v : ℝ) : ℝ := if 1 ≤ v then 1-v*exp (1-v) else 0

theorem vexp_le_one (v : ℝ) : v*exp (1-v) ≤ 1 := by
  calc
    _ ≤ exp (v-1)*exp (1-v) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        linarith [Real.add_one_le_exp (v-1)]
    _ = 1 := by rw [←exp_add];ring_nf;simp

theorem loss_mem (v : ℝ) : loss v ∈ Icc (0:ℝ) 1 := by
  unfold loss
  split_ifs with h
  · exact ⟨sub_nonneg.mpr (vexp_le_one v), by have := exp_pos (1-v);nlinarith⟩
  · simp

@[fun_prop] theorem measurable_loss : Measurable loss := by
  unfold loss
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- The exact expected one-tail improvement. -/
theorem exp_loss_integral :
    (∫ z, loss z ∂ProbabilityTheory.expMeasure 1) = 1/(4*exp 1) := by
  have law : ProbabilityTheory.expMeasure 1 =
      volume.withDensity (ProbabilityTheory.exponentialPDF 1) := rfl
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (ProbabilityTheory.exponentialPDF 1) from
        (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  let D := fun z : ℝ => exp (-z)*(1-z*exp (1-z))
  have e : (fun z : ℝ => (ProbabilityTheory.exponentialPDF 1 z).toReal • loss z) =
      (Ici (1:ℝ)).indicator D := by
    funext z
    by_cases hz : 1≤z
    · rw [indicator_of_mem (show z∈Ici (1:ℝ) from hz),
        ProbabilityTheory.exponentialPDF_of_nonneg (show 0≤z by linarith),
        ENNReal.toReal_ofReal (by positivity)]
      simp [D,loss,hz,smul_eq_mul]
    · simp [loss,hz]
  rw [e,integral_indicator measurableSet_Ici,←restrict_Ioi_eq_restrict_Ici]
  let H := fun z : ℝ => -exp (-z) + (2*z+1)*exp (1-2*z)/4
  have deriv (z : ℝ) : HasDerivAt H (D z) z := by
    have h1 := (hasDerivAt_id z).neg.exp.neg
    have h2 := (((hasDerivAt_id z).const_mul 2).add_const 1).mul
      ((((hasDerivAt_id z).const_mul 2).const_sub 1).exp)
    convert! h1.add (h2.div_const 4) using 1
    dsimp [D]
    rw [show 1-2*z=(-z)+(1-z) by ring,exp_add]
    ring
  have pos (z : ℝ) (_ : z∈Ioi (1:ℝ)) : 0≤D z :=
    mul_nonneg (exp_nonneg _) (sub_nonneg.mpr (vexp_le_one z))
  have t1 : Tendsto (fun z : ℝ => exp (-z)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have t2 : Tendsto (fun z : ℝ => z * exp (-(2*z))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 2 (by norm_num)
  have t3 : Tendsto (fun z : ℝ => exp (-(2*z))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) 2 (by norm_num)
  have t : Tendsto H atTop (𝓝 0) := by
    have h := t1.neg.add (((t2.const_mul 2).add t3).const_mul (exp 1) |>.div_const 4)
    convert! h using 1
    · ext z
      dsimp [H]
      rw [sub_eq_add_neg (1:ℝ), exp_add]
      ring
    · norm_num
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => deriv z) pos t]
  norm_num [H,Real.exp_neg]
  ring

end CramerTransport

namespace CramerTransport
open MeasureTheory Real Filter Set
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_decay (μ : Measure Ω) (X : Ω→ℝ) : Measurable (decay μ X) := by
  let M := fun c : ℝ => ∫⁻ z, ENNReal.ofReal (exp (c*X z)) ∂μ
  have eq (c x : ℝ) : (∫⁻ z, ENNReal.ofReal (exp (c*(X z-x))) ∂μ) =
      ENNReal.ofReal (exp (-c*x))*M c := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    rw [←ENNReal.ofReal_mul (exp_nonneg _), ←exp_add]
    congr 2;ring
  have continuous_shift (c : ℝ) :
      Continuous (fun x : ℝ => ENNReal.ofReal (exp (-c*x))*M c) := by
    by_cases h : M c = ⊤
    · simp only [h,ENNReal.mul_top ((ENNReal.ofReal_ne_zero_iff).mpr (exp_pos _))]
      exact continuous_const
    · exact (ENNReal.continuous_mul_const h).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
  apply measurable_of_Iio
  intro a
  have e : (decay μ X) ⁻¹' Iio a = ⋃ c : ℝ, (fun x : ℝ =>
      ENNReal.ofReal (exp (-c*x))*M c) ⁻¹' Iio a := by
    ext x
    simp only [preimage,mem_ofPred_eq,mem_Iio,decay,iInf_lt_iff,mem_iUnion,eq]
  rw [e]
  exact (isOpen_iUnion (fun c => isOpen_Iio.preimage (continuous_shift c))).measurableSet

/-- Two disjoint exponential-rank tails, each admitting an affine lower support,
give the constant 1-1/(2e). For an atomless bi-log-concave law take minus the
logarithms of the CDF and of the survival function. -/
theorem two_tail_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (X V W : Ω→ℝ)
    (hX : Measurable X) (hV : Measurable V) (hW : Measurable W)
    (lv : μ.map V = ProbabilityTheory.expMeasure 1) (lw : μ.map W = ProbabilityTheory.expMeasure 1)
    (disj : ∀ᵐ z ∂μ, 1≤V z → W z < 1)
    (sv : ∀ᵐ z ∂μ, 1≤V z → ∃ a : ℝ, ∀ᵐ t ∂μ, a*(X t-X z) ≤ V t-V z)
    (sw : ∀ᵐ z ∂μ, 1≤W z → ∃ a : ℝ, ∀ᵐ t ∂μ, a*(X t-X z) ≤ W t-W z) :
    (∫ z, (decay μ X (X z)).toReal ∂μ) ≤ 1-1/(2*exp 1) := by
  have prob (z : Ω) : (decay μ X (X z)).toReal≤1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (decay_le_one μ X (X z))).trans_eq (by simp)
  have integ : Integrable (fun z => (decay μ X (X z)).toReal) μ :=
    Integrable.of_bound (((measurable_decay μ X).ennreal_toReal.comp hX).aestronglyMeasurable) 1
      (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg];exact prob z))
  have iLoss (A : Ω→ℝ) (hA : Measurable A) : Integrable (fun z => loss (A z)) μ :=
    Integrable.of_bound ((measurable_loss.comp hA).aestronglyMeasurable) 1
      (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (loss_mem _).1];exact (loss_mem _).2))
  have mean (A : Ω→ℝ) (hA : Measurable A) (lh : μ.map A = ProbabilityTheory.expMeasure 1) :
      (∫ z,loss (A z) ∂μ) = 1/(4*exp 1) := by
    rw [←integral_map hA.aemeasurable measurable_loss.aestronglyMeasurable,lh,exp_loss_integral]
  have le : ∀ᵐ z ∂μ, (decay μ X (X z)).toReal ≤ 1-loss (V z)-loss (W z) := by
    filter_upwards [disj,sv,sw] with z d v w
    by_cases hv : 1≤V z
    · obtain ⟨a,ha⟩ := v hv
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (single_tail μ X V hV lv (X z) (V z) a hv ha)
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (exp_nonneg _))] at h
      simpa [loss,hv,not_le.mpr (d hv)] using h
    · by_cases hw : 1≤W z
      · obtain ⟨a,ha⟩ := w hw
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (single_tail μ X W hW lw (X z) (W z) a hw ha)
        rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (exp_nonneg _))] at h
        simpa [loss,hv,hw] using h
      · simpa [loss,hv,hw] using prob z
  apply (integral_mono_ae integ (((integrable_const 1).sub (iLoss V hV)).sub (iLoss W hW)) le).trans_eq
  change (∫ z, (1-loss (V z))-loss (W z) ∂μ) = _
  rw [integral_sub (show Integrable (fun z => 1-loss (V z)) μ from (integrable_const 1).sub (iLoss V hV)) (iLoss W hW),
      integral_sub (integrable_const 1) (iLoss V hV),mean V hV lv,mean W hW lw]
  simp
  ring

end CramerTransport
#print axioms CramerTransport.two_tail_bound

/-! The law of either negative-log tail rank of an atomless real law is exponential. -/
namespace CramerRanks
open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal Topology

def unitLaw : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw,Real.volume_Ioo]⟩

theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨(monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq.mpr ?_,
    ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self⟩
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf,measure_singleton] at h
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))

/-- A direct probability-integral transform; constant stretches of the CDF are allowed. -/
theorem cdf_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ) = unitLaw := by
  let F : ℝ → ℝ := cdf μ
  have hc : Continuous F := continuous_cdf μ
  have hm : Monotone F := monotone_cdf μ
  let : IsProbabilityMeasure (μ.map F) := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  change μ.map F = unitLaw
  apply Measure.ext_of_Iic
  intro p
  rw [Measure.map_apply hc.measurable measurableSet_Iic]
  change μ (F ⁻¹' Iic p) = volume.restrict (Ioo (0:ℝ) 1) (Iic p)
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases hp : p < 1
  · have sub : Iic p ∩ Ioo 0 1 = Ioc 0 p := by ext x;simp;grind
    rw [sub,volume_Ioc,sub_zero]
    obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp)).exists
    have hb' : p < F b := hb
    let S := F ⁻¹' Iic p
    by_cases hn : S.Nonempty
    · have hbd : BddAbove S := ⟨b,fun z hz => by
        have hz' : F z ≤ p := hz
        exact le_of_not_gt (fun hbz => (not_le.mpr hb') ((hm hbz.le).trans hz'))⟩
      have top : sSup S ∈ S := (isClosed_Iic.preimage hc).csSup_mem hn hbd
      have top' : F (sSup S) ≤ p := top
      obtain ⟨z,hz⟩ := intermediate_value_univ (sSup S) b hc (show p∈Icc _ _ from ⟨top',hb'.le⟩)
      have hzS : z ∈ S := hz.le
      have e : F (sSup S) = p := le_antisymm top' (hz ▸ hm (le_csSup hbd hzS))
      have seteq : F ⁻¹' Iic p = Iic (sSup S) :=
        Set.ext (fun x => ⟨fun hx => le_csSup hbd hx,fun hx => (hm hx).trans top'⟩)
      rw [seteq,←ofReal_cdf μ,←e]
    · have hzero : p≤0 := by
        by_contra! h
        obtain ⟨z,hz⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds h)).exists
        exact hn ⟨z,hz.le⟩
      rw [show F ⁻¹' Iic p=∅ from Set.not_nonempty_iff_eq_empty.mp hn, measure_empty,
          ENNReal.ofReal_eq_zero.mpr hzero]
  · have H : F ⁻¹' Iic p = univ := eq_univ_iff_forall.mpr
        (fun x => (cdf_le_one μ x).trans (le_of_not_gt hp))
    have S : Iic p ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.mpr (fun x hx => hx.2.le.trans (le_of_not_gt hp))
    rw [H,S,measure_univ,Real.volume_Ioo];norm_num

theorem neglog_uniform (complement : Bool) :
    unitLaw.map (fun p => -log (if complement then 1-p else p)) = expMeasure 1 := by
  let A := fun p : ℝ => -log (if complement then 1-p else p)
  have hm : Measurable A := by cases complement <;> dsimp [A] <;> fun_prop
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (unitLaw.map A) := Measure.isProbabilityMeasure_map hm.aemeasurable
  change unitLaw.map A = expMeasure 1
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic,←ofReal_cdf (expMeasure 1),cdf_expMeasure_eq (by norm_num)]
  change volume.restrict (Ioo (0:ℝ) 1) (A ⁻¹' Iic t) = _
  rw [Measure.restrict_apply (hm measurableSet_Iic)]
  have cond (u : ℝ) (hu : 0<u) : -log u ≤ t ↔ exp (-t) ≤ u := by
    rw [←Real.le_log_iff_exp_le hu]
    constructor <;> intro h <;> linarith
  have et : 0 < exp (-t) := exp_pos _
  by_cases ht : 0≤t
  · have het : exp (-t)≤1 := exp_le_one_iff.mpr (by linarith)
    simp only [if_pos ht,one_mul]
    cases complement
    · have S : A ⁻¹' Iic t ∩ Ioo 0 1 = Ico (exp (-t)) 1 := by
        ext p;change (-log p≤t ∧ 0<p ∧ p<1) ↔ _
        constructor
        · rintro ⟨h,hp,hp'⟩;exact ⟨(cond p hp).mp h,hp'⟩
        · rintro ⟨h,hp⟩;exact ⟨(cond p (et.trans_le h)).mpr h,et.trans_le h,hp⟩
      rw [S,volume_Ico]
    · have S : A ⁻¹' Iic t ∩ Ioo 0 1 = Ioc 0 (1-exp (-t)) := by
        ext p;change (-log (1-p)≤t ∧ 0<p ∧ p<1) ↔ _
        constructor
        · rintro ⟨h,hp,hp'⟩;have e := (cond (1-p) (by linarith)).mp h;exact ⟨hp,by linarith⟩
        · rintro ⟨hp,h⟩;have v : p≤1-exp (-t) := h
          exact ⟨(cond (1-p) (by linarith)).mpr (by linarith),hp,by linarith⟩
      rw [S,volume_Ioc,sub_zero]
  · simp only [if_neg ht,ENNReal.ofReal_zero]
    have S : A ⁻¹' Iic t ∩ Ioo 0 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hx,hp,hp'⟩
      have v : 0 < (if complement then 1-p else p) ∧ (if complement then 1-p else p) < 1 := by
        cases complement <;> simp <;> constructor <;> linarith
      have z := Real.log_neg v.1 v.2
      change -log (if complement then 1-p else p) ≤ t at hx
      linarith
    rw [S,measure_empty]

theorem cdf_tail_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (complement : Bool) :
    μ.map (fun x => -log (if complement then 1-cdf μ x else cdf μ x)) = expMeasure 1 := by
  have hm : Measurable (fun p : ℝ => -log (if complement then 1-p else p)) := by
    cases complement <;> simp <;> fun_prop
  change μ.map ((fun p : ℝ => -log (if complement then 1-p else p)) ∘ cdf μ) = _
  rw [←Measure.map_map hm (continuous_cdf μ).measurable,cdf_uniform,neglog_uniform]

end CramerRanks
#print axioms CramerRanks.cdf_tail_law


/-! One-dimensional log-concavity yields affine support of both cumulative hazards.
This uses the upstream reduction's log-density concavity on the positive support. -/
namespace CramerHazard
open MeasureTheory Real Set Filter OMA.S_mo_387490
open scoped ENNReal Topology

def rightMass (f : ℝ→ℝ) (x : ℝ) := ∫ z in Ioi x,f z
def leftMass (f : ℝ→ℝ) (x : ℝ) := ∫ z in Iic x,f z
def domain (f : ℝ→ℝ) := interior {x : ℝ | 0 < f x}

theorem integrable_density {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) : Integrable f := by
  apply (lintegral_ofReal_ne_top_iff_integrable hf.1.aestronglyMeasurable (ae_of_all _ hf.2.1)).mp
  rw [hf.2.2.2];exact ENNReal.one_ne_top

/-- The order-two determinant inequality for translates of a log-concave function. -/
theorem translate_product {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {x y h : ℝ}
    (hxy : x ≤ y) (hh : 0≤h) : f x * f (y+h) ≤ f y * f (x+h) := by
  have nn := hf.2.1
  by_cases hx : f x=0
  · simp [hx,mul_nonneg (nn _) (nn _)]
  by_cases hy : f (y+h)=0
  · simp [hy,mul_nonneg (nn _) (nn _)]
  by_cases eq : y+h=x
  · have e : x=y := by linarith
    have z : h=0 := by linarith
    simp [e,z]
  have pos : 0<y+h-x := by grind
  let t := (y-x)/(y+h-x)
  have ht : 0≤t := div_nonneg (by linarith) pos.le
  have ht' : t≤1 := (div_le_one pos).mpr (by linarith)
  have m : (1-t)*x+t*(y+h)=y := by dsimp [t];field_simp;ring
  have n : t*x+(1-t)*(y+h)=x+h := by dsimp [t];field_simp;ring
  have a := hf.2.2.1 x (y+h) t ht ht'
  have b := hf.2.2.1 x (y+h) (1-t) (by linarith) (by linarith)
  rw [m] at a
  rw [show 1-(1-t)=t by ring,n] at b
  have e (v : ℝ) (hv : 0<v) : v^(1-t) * v^t=v := by
    rw [←Real.rpow_add hv,sub_add_cancel,Real.rpow_one]
  calc
    f x * f (y+h) = (f x^(1-t)*f (y+h)^t) * (f x^t*f (y+h)^(1-t)) := by
      calc
        _ = (f x^(1-t)*f x^t)*(f (y+h)^(1-t)*f (y+h)^t) :=
          congrArg₂ (·*·) (e (f x) (lt_of_le_of_ne (nn _) (Ne.symm hx))).symm
            (e (f (y+h)) (lt_of_le_of_ne (nn _) (Ne.symm hy))).symm
        _ = _ := by ring
    _ ≤ _ := mul_le_mul a b (mul_nonneg (Real.rpow_nonneg (nn _) _) (Real.rpow_nonneg (nn _) _)) (nn y)

private theorem shift_integral (f : ℝ→ℝ) (x : ℝ) (upper : Bool) :
    (∫ t in (if upper then Ioi 0 else Iic 0), f (t+x)) =
       ∫ t in (if upper then Ioi x else Iic x), f t := by
  have e : (fun t : ℝ=>t+x) ⁻¹' (if upper then Ioi x else Iic x) =
      (if upper then Ioi 0 else Iic 0) := by cases upper <;> ext t <;> simp
  rw [←e]
  exact (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (Homeomorph.addRight x).measurableEmbedding _ _

/-- The ordinary and reverse hazards have opposite monotonicities. -/
theorem cross_mass {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {x y : ℝ} (hxy : x≤y) :
    f x*rightMass f y ≤ f y*rightMass f x ∧ f y*leftMass f x ≤ f x*leftMass f y := by
  have hi := integrable_density hf
  have shift (z : ℝ) : Integrable (fun t : ℝ => f (t+z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hi
  constructor
  · change f x * (∫ t in Ioi y,f t) ≤ f y * (∫ t in Ioi x,f t)
    rw [←show (∫ t in Ioi 0,f (t+y)) = (∫ t in Ioi y,f t) from shift_integral f y true,
        ←show (∫ t in Ioi 0,f (t+x)) = (∫ t in Ioi x,f t) from shift_integral f x true,
        ←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae ((shift y).integrableOn.const_mul _) ((shift x).integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [add_comm] using translate_product hf hxy (show 0≤t from ht.le)
  · change f y * (∫ t in Iic x,f t) ≤ f x * (∫ t in Iic y,f t)
    rw [←show (∫ t in Iic 0,f (t+x)) = (∫ t in Iic x,f t) from shift_integral f x false,
        ←show (∫ t in Iic 0,f (t+y)) = (∫ t in Iic y,f t) from shift_integral f y false,
        ←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae ((shift x).integrableOn.const_mul _) ((shift y).integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have a := translate_product hf (x:=t+x) (y:=t+y) (h := -t) (by linarith) (by linarith [show t≤0 from ht])
    rw [show t+y+-t=y by ring,show t+x+-t=x by ring] at a
    simpa [mul_comm] using a

theorem density_continuous {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {x : ℝ} (hx : x∈domain f) :
    ContinuousAt f x := by
  have hc : ContinuousOn (fun y => exp (log (f y))) (domain f) :=
    Real.continuous_exp.comp_continuousOn (LogConcaveTail.log_density_concave f hf.2.2.1).continuousOn_interior
  have eq : (domain f).EqOn (fun y => exp (log (f y))) f :=
    fun y hy => Real.exp_log (show 0<f y from (interior_subset (s:={x : ℝ | 0<f x}) hy))
  exact (hc.congr eq.symm).continuousAt (isOpen_interior.mem_nhds hx)

/-- Positive density on both sides of an interior support point gives positive tail ranks. -/
theorem masses_pos {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {x : ℝ} (hx : x∈domain f) :
    0<rightMass f x ∧ 0<leftMass f x := by
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have inside {z : ℝ} (h : |z-x| < ε) : z ∈ Function.support f := by
    have hz : z∈domain f := ball (by simpa [Real.dist_eq] using h)
    exact (show 0<f z from (interior_subset (s:={x : ℝ | 0<f x}) hz)).ne'
  have hi := integrable_density hf
  have pos (s : Set ℝ) (a b : ℝ) (hab : a<b) (hin : Ioo a b ⊆ Function.support f ∩ s) :
      0 < ∫ t in s,f t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf.2.1) hi.integrableOn).mpr
    apply lt_of_lt_of_le _ (measure_mono hin)
    rw [volume_Ioo];exact ENNReal.ofReal_pos.mpr (by linarith)
  constructor
  · apply pos (Ioi x) x (x+ε) (by linarith)
    rintro y ⟨h1,h2⟩;exact ⟨inside (abs_lt.mpr ⟨by linarith,by linarith⟩),h1⟩
  · apply pos (Iic x) (x-ε) x (by linarith)
    rintro y ⟨h1,h2⟩;exact ⟨inside (abs_lt.mpr ⟨by linarith,by linarith⟩),h2.le⟩

theorem mass_deriv {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {x : ℝ} (hx : x∈domain f) :
    HasDerivAt (rightMass f) (-f x) x ∧ HasDerivAt (leftMass f) (f x) x := by
  have hi := integrable_density hf
  have d := intervalIntegral.integral_hasDerivAt_right (a:=0) hi.intervalIntegrable
      hf.1.stronglyMeasurable.stronglyMeasurableAtFilter (density_continuous hf hx)
  have right : rightMass f = fun u => rightMass f 0 - ∫ t in (0:ℝ)..u,f t := by
    funext u
    have e := intervalIntegral.integral_Ioi_sub_Ioi' (a:=0) (b:=u) hi.integrableOn hi.integrableOn
    dsimp [rightMass];linarith
  have left : leftMass f = fun u => (∫ t in (0:ℝ)..u,f t) + leftMass f 0 := by
    funext u
    have e := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=u) hi.integrableOn hi.integrableOn
    dsimp [leftMass];linarith
  rw [right,left]
  exact ⟨d.const_sub _,d.add_const _⟩

end CramerHazard
#print axioms CramerHazard.cross_mass
#print axioms CramerHazard.mass_deriv

namespace CramerHazard
open MeasureTheory Real Set Filter OMA.S_mo_387490
open scoped ENNReal Topology

noncomputable def potential (f : ℝ→ℝ) (right : Bool) (x : ℝ) :=
  -log (if right then rightMass f x else leftMass f x)
noncomputable def rate (f : ℝ→ℝ) (right : Bool) (x : ℝ) :=
  if right then f x/rightMass f x else -f x/leftMass f x

theorem potential_deriv {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (right : Bool) {x : ℝ}
    (hx : x∈domain f) : HasDerivAt (potential f right) (rate f right x) x := by
  obtain ⟨dr,dl⟩ := mass_deriv hf hx
  obtain ⟨pr,pl⟩ := masses_pos hf hx
  cases right
  · change HasDerivAt (fun z => -log (leftMass f z)) (-f x/leftMass f x) x
    convert! (dl.log pl.ne').neg using 1; simp [neg_div]
  · change HasDerivAt (fun z => -log (rightMass f z)) (f x/rightMass f x) x
    convert! (dr.log pr.ne').neg using 1; simp [neg_div]

theorem convex_potential {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (right : Bool) :
    ConvexOn ℝ (domain f) (potential f right) := by
  have hD : Convex ℝ (domain f) := (LogConcaveTail.log_density_concave f hf.2.2.1).1.interior
  have hO : IsOpen (domain f) := isOpen_interior
  apply MonotoneOn.convexOn_of_deriv hD
  · exact fun x hx => (potential_deriv hf right hx).continuousAt.continuousWithinAt
  · rw [hO.interior_eq]
    exact fun x hx => (potential_deriv hf right hx).differentiableAt.differentiableWithinAt
  · rw [hO.interior_eq]
    intro x hx y hy hxy
    rw [(potential_deriv hf right hx).deriv,(potential_deriv hf right hy).deriv]
    obtain ⟨prx,plx⟩ := masses_pos hf hx
    obtain ⟨pry,ply⟩ := masses_pos hf hy
    obtain ⟨r,l⟩ := cross_mass hf hxy
    cases right
    · change -f x/leftMass f x ≤ -f y/leftMass f y
      apply (div_le_div_iff₀ plx ply).mpr;nlinarith
    · exact (div_le_div_iff₀ prx pry).mpr r

theorem tangent {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (right : Bool) {x y : ℝ}
    (hx : x∈domain f) (hy : y∈domain f) :
    rate f right x*(y-x) ≤ potential f right y - potential f right x := by
  have h := convex_potential hf right
  have d := potential_deriv hf right hx
  rcases lt_trichotomy x y with xy|rfl|yx
  · have le := h.le_slope_of_hasDerivAt hx hy xy d
    rw [slope_def_field] at le
    exact (le_div_iff₀ (sub_pos.mpr xy)).mp le
  · simp
  · have le := h.slope_le_of_hasDerivAt hy hx yx d
    rw [slope_def_field] at le
    have e := (div_le_iff₀ (sub_pos.mpr yx)).mp le
    linarith

end CramerHazard
#print axioms CramerHazard.tangent

namespace CramerBound
open MeasureTheory Real Set Filter ProbabilityTheory OMA.S_mo_387490 CramerHazard
open scoped ENNReal Topology

/-- The distribution associated to the very density used in the upstream statement. -/
noncomputable def law (f : ℝ→ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem law_probability {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) : IsProbabilityMeasure (law f) := by
  exact ⟨by simpa [law,withDensity_apply] using hf.2.2.2⟩

theorem law_set {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) {s : Set ℝ} (hs : MeasurableSet s) :
    (law f).real s = ∫ x in s,f x := by
  rw [measureReal_def,law,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal (integrable_density hf).integrableOn (ae_of_all _ hf.2.1),
    ENNReal.toReal_ofReal (integral_nonneg hf.2.1)]

theorem cdf_masses {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    cdf (law f) x = leftMass f x ∧ 1-cdf (law f) x=rightMass f x := by
  let : IsProbabilityMeasure (law f) := law_probability hf
  rw [cdf_eq_real]
  refine ⟨law_set hf measurableSet_Iic,?_⟩
  rw [←show (law f).real (Ioi x)=rightMass f x from law_set hf measurableSet_Ioi,
    ←compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]

theorem potential_as_rank {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (r : Bool) :
    potential f r = fun x => -log (if r then 1-cdf (law f) x else cdf (law f) x) := by
  funext x
  have e := cdf_masses hf x
  cases r
  · simp only [potential,Bool.false_eq_true,if_false,e.1]
  · simp only [potential,if_true,e.2]

theorem ae_domain {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) :
    ∀ᵐ x ∂law f, x∈domain f := by
  apply (ae_withDensity_iff hf.1.ennreal_ofReal).mpr
  filter_upwards [LogConcaveTail.ae_interior_or_zero hf.2.2.1 hf.2.1] with x hx h
  rcases hx with hx|hx
  · exact hx
  · exact False.elim (h (by simp [hx]))

theorem tail_separation {s t : ℝ} (hs : 0<s) (ht : 0<t) (h : s+t=1)
    (large : 1≤ -log s) : -log t < 1 := by
  have e : (2:ℝ)<exp 1 := by have z:=Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num);linarith
  by_contra! other
  have a : s≤exp (-1) := by simpa [Real.exp_log hs] using exp_le_exp.mpr (show log s ≤ -1 by linarith)
  have b : t≤exp (-1) := by simpa [Real.exp_log ht] using exp_le_exp.mpr (show log t ≤ -1 by linarith)
  have c : 2*exp (-1)<1 := by rw [exp_neg,←div_eq_mul_inv];exact (div_lt_one (exp_pos _)).mpr e
  linarith

theorem phi_law {f : ℝ→ℝ} (hf : IsLogConcaveDensity f) (x : ℝ) :
    phi f x = CramerTransport.decay (law f) id x := by
  unfold phi CramerTransport.decay law
  congr 1
  funext c
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.1.ennreal_ofReal (by fun_prop)]
  apply lintegral_congr
  intro y
  dsimp
  rw [ENNReal.ofReal_mul (exp_nonneg _),mul_comm]

/-- The general estimate in the exact notation of the MO 387490 statement. The
general upper estimate in Proposition 1.4 of Brazitikos–Chasapis is 1-1/(4e). -/
theorem logconcave_bound (f : ℝ→ℝ) (hf : IsLogConcaveDensity f) :
    bConst f ≤ ENNReal.ofReal (1-1/(2*exp 1)) := by
  let μ := law f
  let : IsProbabilityMeasure μ := law_probability hf
  let : NullSingletonClass μ := ⟨fun x => by simp [μ,law]⟩
  have hm (r : Bool) : Measurable (potential f r) := by
    rw [potential_as_rank hf]
    have c := (CramerRanks.continuous_cdf μ).measurable
    cases r
    · change Measurable (fun x => -log (cdf μ x));fun_prop
    · change Measurable (fun x => -log (1-cdf μ x));fun_prop
  have hl (r : Bool) : μ.map (potential f r)=expMeasure 1 := by
    rw [potential_as_rank hf];exact CramerRanks.cdf_tail_law μ r
  have supports (r : Bool) : ∀ᵐ z ∂μ, 1≤potential f r z → ∃ a : ℝ,
      ∀ᵐ t ∂μ, a*(id t-id z) ≤ potential f r t - potential f r z := by
    filter_upwards [ae_domain hf] with z hz _
    exact ⟨rate f r z,(ae_domain hf).mono (fun t ht => tangent hf r hz ht)⟩
  have separate : ∀ᵐ z ∂μ, 1 ≤ potential f true z → potential f false z < 1 := by
    filter_upwards [ae_domain hf] with z hz h
    obtain ⟨s,t⟩ := masses_pos hf hz
    obtain ⟨l,r⟩ := cdf_masses hf z
    exact tail_separation (s:=rightMass f z) (t:=leftMass f z) s t (by linarith) h
  have B := CramerTransport.two_tail_bound μ id (potential f true) (potential f false)
    measurable_id (hm true) (hm false) (hl true) (hl false) separate (supports true) (supports false)
  have meas := CramerTransport.measurable_decay μ id
  have hi : Integrable (fun x => (CramerTransport.decay μ id x).toReal) μ :=
    Integrable.of_bound meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (CramerTransport.decay_le_one μ id x)).trans_eq (by simp)))
  have E : bConst f = ENNReal.ofReal (∫ x,(CramerTransport.decay μ id x).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))]
    simp_rw [ENNReal.ofReal_toReal ((CramerTransport.decay_le_one μ id _).trans_lt ENNReal.one_lt_top).ne]
    change (∫⁻ x,phi f x*ENNReal.ofReal (f x)) =
      ∫⁻ x, CramerTransport.decay μ id x ∂volume.withDensity (fun x => ENNReal.ofReal (f x))
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.1.ennreal_ofReal meas]
    apply lintegral_congr
    intro x
    change phi f x * _ = _ * CramerTransport.decay μ id x
    rw [phi_law hf,mul_comm]
  rw [E]
  exact ENNReal.ofReal_le_ofReal B

end CramerBound
#print axioms CramerBound.logconcave_bound
