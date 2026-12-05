import Mathlib

/-!
# Gamma scale mixtures in central windows
The density of each conditional scale differs from the unit scale by a
simple exponential factor. For a window with logarithmic mean one, the
unit scale uniquely maximizes its probability, for every positive shape.
The gamma normalizing constant cancels. Credit: @seionwon, MO 127916.
-/
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OMA.ChiSquareCentralWindows

def kernel (D t : ℝ) := Real.exp ((D-1)*Real.log t-D*t)
def primitive (D x : ℝ) := ∫ t in (1:ℝ)..x, kernel D t
def window (D l u q : ℝ) := primitive D (u/q) - primitive D (l/q)
def densityRatio (D x q : ℝ) := Real.exp (D*(Real.log q⁻¹+x*(1-q⁻¹)))

/-- The central density of a gamma scale mixture is maximized at unit scale. -/
theorem center_strict {D q : ℝ} (hD : 0 < D) (hq : 0 < q) (hd : q ≠ 1) :
    densityRatio D 1 q < 1 := by
  have hi : q⁻¹ ≠ 1 := by simpa using hd
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hq) hi
  unfold densityRatio
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_pos_of_neg hD (by linarith)

private theorem kernel_cont {D x : ℝ} (hx : 0 < x) : ContinuousAt (kernel D) x := by
  unfold kernel
  fun_prop (disch := positivity)

private theorem kernel_int {D x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (kernel D) volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact (kernel_cont ((lt_min hx hy).trans_le ht.1)).continuousWithinAt

private theorem prim_deriv {D x : ℝ} (hx : 0 < x) : HasDerivAt (primitive D) (kernel D x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (kernel_int one_pos hx)
    (show Measurable (kernel D) by unfold kernel;fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
    (kernel_cont hx)

theorem window_integral {D l u q : ℝ} (hl : 0 < l) (hu : 0 < u) (hq : 0 < q) :
    window D l u q = ∫ t in l/q..u/q, kernel D t := by
  have a := kernel_int (D:=D) one_pos (div_pos hl hq)
  have b := kernel_int (D:=D) (div_pos hl hq) (div_pos hu hq)
  have h := intervalIntegral.integral_add_adjacent_intervals a b
  unfold window primitive
  linarith

private theorem endpoint_ratio {D l u q : ℝ} (hl : 0 < l) (hu : 0 < u) (hq : 0 < q)
    (hc : Real.log u - Real.log l = u-l) :
    u*kernel D (u/q) = (l*kernel D (l/q))*Real.exp (D*(u-l)*(1-1/q)) := by
  unfold kernel
  conv_lhs => lhs; rw [← Real.exp_log hu]
  conv_rhs => lhs; lhs; rw [← Real.exp_log hl]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  rw [Real.log_div hu.ne' hq.ne',Real.log_div hl.ne' hq.ne']
  have eq : Real.log u = Real.log l+(u-l) := by linarith
  rw [eq]
  ring

private theorem win_deriv {D l u q : ℝ} (hl : 0 < l) (hu : 0 < u) (hq : 0 < q)
    (hc : Real.log u - Real.log l = u-l) :
    HasDerivAt (window D l u)
      (l*kernel D (l/q)/q^2*(1-Real.exp (D*(u-l)*(1-1/q)))) q := by
  have divd (c : ℝ) : HasDerivAt (fun z : ℝ => c/z) (-c/q^2) q := by
    apply ((hasDerivAt_const q c).div (hasDerivAt_id q) hq.ne').congr_deriv
    simp
  apply (((prim_deriv (D:=D) (div_pos hu hq)).comp q (divd u)).sub
    ((prim_deriv (D:=D) (div_pos hl hq)).comp q (divd l))).congr_deriv
  have eq := endpoint_ratio (D:=D) hl hu hq hc
  field_simp [hq.ne'] at *
  linear_combination -eq

theorem window_strict {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hlu : l < u)
    (hc : Real.log u - Real.log l = u-l) {q : ℝ} (hq : 0 < q) (hne : q ≠ 1) :
    window D l u q < window D l u 1 := by
  have cont {t : ℝ} (ht : 0 < t) := (win_deriv (D:=D) hl (hl.trans hlu) ht hc).continuousAt
  have pos (t : ℝ) (ht : 0 < t) : 0 < l*kernel D (l/t)/t^2 := by unfold kernel; positivity
  rcases lt_or_gt_of_ne hne with low | high
  · have hm : StrictMonoOn (window D l u) (Ioc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (fun t ht => (cont ht.1).continuousWithinAt)
      rw [interior_Ioc]
      intro t ht
      rw [(win_deriv (D:=D) hl (hl.trans hlu) ht.1 hc).deriv]
      apply mul_pos (pos t ht.1)
      apply sub_pos.mpr
      apply Real.exp_lt_one_iff.mpr
      apply mul_neg_of_pos_of_neg (mul_pos hD (sub_pos.mpr hlu))
      have := (lt_div_iff₀ ht.1).mpr (show 1*t < 1 by linarith [ht.2])
      linarith
    exact hm ⟨hq,low.le⟩ ⟨one_pos,le_rfl⟩ low
  · have hm : StrictAntiOn (window D l u) (Ici 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici ..) (fun t ht => (cont (one_pos.trans_le ht)).continuousWithinAt)
      rw [interior_Ici]
      intro t ht
      change (1:ℝ) < t at ht
      have ht' : 0 < t := one_pos.trans ht
      rw [(win_deriv (D:=D) hl (hl.trans hlu) ht' hc).deriv]
      apply mul_neg_of_pos_of_neg (pos t ht')
      apply sub_neg.mpr
      apply Real.one_lt_exp_iff.mpr
      apply mul_pos (mul_pos hD (sub_pos.mpr hlu))
      have := (div_lt_iff₀ ht').mpr (show 1 < 1*t by linarith [ht])
      linarith
    exact hm (a:=(1:ℝ)) (b:=q) (by simp) (by simpa using high.le) high

theorem logarithmicMeanEndpoints {r : ℝ} (hr : 1 < r) :
    let l := Real.log r/(r-1)
    0 < l ∧ l < r*l ∧ Real.log (r*l) - Real.log l = r*l-l := by
  let l := Real.log r/(r-1)
  have h : 0 < l := div_pos (Real.log_pos hr) (sub_pos.mpr hr)
  change 0 < l ∧ l < r*l ∧ _
  refine ⟨h,by nlinarith [mul_pos (sub_pos.mpr hr) h],?_⟩
  rw [Real.log_mul (one_pos.trans hr).ne' h.ne']
  dsimp [l]
  field_simp [sub_ne_zero.mpr hr.ne']
  ring

theorem mixture_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Ω → ℝ) (hQ : ∀ᵐ w ∂μ, 0 < Q w) {D l u : ℝ}
    (hD : 0 < D) (hl : 0 < l) (hlu : l < u) (hc : Real.log u-Real.log l=u-l)
    (hi : Integrable (fun w => window D l u (Q w)) μ) :
    (∫ w, window D l u (Q w) ∂μ) ≤ window D l u 1 := by
  calc _ ≤ ∫ _w, window D l u 1 ∂μ := by
         apply integral_mono_ae hi (integrable_const _)
         filter_upwards [hQ] with w hw
         by_cases eq : Q w=1
         · rw [eq]
         · exact (window_strict hD hl hlu hc hw eq).le
       _ = _ := by simp

/-- Equality in the mixture bound characterizes the constant scale. -/
theorem mixture_eq_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Ω → ℝ) (hQ : ∀ᵐ w ∂μ, 0 < Q w) {D l u : ℝ}
    (hD : 0 < D) (hl : 0 < l) (hlu : l < u) (hc : Real.log u-Real.log l=u-l)
    (hi : Integrable (fun w => window D l u (Q w)) μ) :
    (∫ w, window D l u (Q w) ∂μ) = window D l u 1 ↔ ∀ᵐ w ∂μ, Q w = 1 := by
  have le : (fun w => window D l u (Q w)) ≤ᵐ[μ] (fun _ => window D l u 1) := by
    filter_upwards [hQ] with w h
    by_cases he : Q w=1
    · simp [he]
    · exact (window_strict hD hl hlu hc h he).le
  have e := integral_eq_iff_of_ae_le hi (integrable_const (window D l u 1)) le
  simp only [integral_const,probReal_univ,one_smul] at e
  rw [e]
  constructor
  · intro a
    filter_upwards [hQ,a] with w h eq
    by_contra ne
    exact (window_strict hD hl hlu hc h ne).ne eq
  · intro a
    filter_upwards [a] with w h
    simp [h]

private theorem ratio_bound {D x q : ℝ} (hD : 0 < D) (hq : 0 < q)
    (hlo : 1/2 ≤ x) (hhi : x ≤ 2) :
    ‖densityRatio D x q‖ ≤ Real.exp (D*(1-Real.log (1/2))) := by
  have hx : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (mul_pos hx (inv_pos.mpr hq))
  rw [Real.log_mul hx.ne' (inv_ne_zero hq.ne')] at h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hlo
  unfold densityRatio
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith

private theorem density_cont_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hm : Measurable Q)
    (hq : ∀ᵐ w ∂μ, 0 < Q w) {D : ℝ} (hD : 0 < D) :
    ContinuousOn (fun x => ∫ w, densityRatio D x (Q w) ∂μ) (Icc (1/2:ℝ) 2) := by
  apply continuousOn_of_dominated (bound:=fun _ => Real.exp (D*(1-Real.log (1/2))))
  · intro x _
    apply Measurable.aestronglyMeasurable
    unfold densityRatio;fun_prop
  · intro x hx
    filter_upwards [hq] with w hw using ratio_bound hD hw hx.1 hx.2
  · exact integrable_const _
  · apply Eventually.of_forall
    intro w;unfold densityRatio;fun_prop

/-- A positive scale mixture with positive probability away from one has a
strictly smaller normalized density on a whole neighbourhood of the mean. -/
theorem density_near_center {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hm : Measurable Q)
    (hq : ∀ᵐ w ∂μ, 0 < Q w) (hn : ¬ ∀ᵐ w ∂μ, Q w=1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ x : ℝ in 𝓝 1, (∫ w, densityRatio D x (Q w) ∂μ) < 1 := by
  let F (x : ℝ) (w : Ω) := densityRatio D x (Q w)
  have meas (x : ℝ) : Measurable (F x) := by dsimp [F,densityRatio];fun_prop
  have hct : ContinuousAt (fun x => ∫ w, F x w ∂μ) 1 :=
    (density_cont_on μ hm hq hD).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have fi : Integrable (F 1) μ := by
    apply (integrable_const (Real.exp (D*(1-Real.log (1/2))))).mono' (meas 1).aestronglyMeasurable
    filter_upwards [hq] with w hw using ratio_bound hD hw (by norm_num) (by norm_num)
  have fle : F 1 ≤ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hq] with w hw
    by_cases eq : Q w=1
    · simp [F,densityRatio,eq]
    · exact (center_strict hD hw eq).le
  have c : (∫ w, F 1 w ∂μ) < 1 := by
    have li := integral_mono_ae fi (integrable_const 1) fle
    have ei := integral_eq_iff_of_ae_le fi (integrable_const 1) fle
    simp only [integral_const,probReal_univ,one_smul] at li ei
    apply lt_of_le_of_ne li
    intro eq
    apply hn
    filter_upwards [hq,ei.mp eq] with w hw he
    by_contra hne
    exact (center_strict hD hw hne).ne he
  exact hct.tendsto.eventually_lt_const c

/-- For each fixed nontrivial positive mixture, small symmetric windows
carry strictly less probability than for the unmixed gamma distribution.
The positive gamma normalizing constant is the same on both sides. -/
theorem symmetric_window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hm : Measurable Q)
    (hq : ∀ᵐ w ∂μ, 0 < Q w) (hn : ¬ ∀ᵐ w ∂μ, Q w=1) {D : ℝ} (hD : 0 < D) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e ∈ Ioc 0 e₀,
      (∫ x in (1-e)..(1+e), kernel D x * (∫ w, densityRatio D x (Q w) ∂μ)) <
      ∫ x in (1-e)..(1+e), kernel D x := by
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp (density_near_center μ hm hq hn hD)
  refine ⟨min (δ/2) (1/2),lt_min (by positivity) (by norm_num),?_⟩
  intro e he
  have ep := he.1
  have ed := he.2.trans (min_le_left _ _)
  have es := he.2.trans (min_le_right _ _)
  have inside : Icc (1-e) (1+e) ⊆ Icc (1/2:ℝ) 2 :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hker : ContinuousOn (kernel D) (Icc (1-e) (1+e)) := fun x hx =>
    (kernel_cont (by linarith [(inside hx).1])).continuousWithinAt
  have less : ∀ x ∈ Icc (1-e) (1+e),
      kernel D x * (∫ w, densityRatio D x (Q w) ∂μ) < kernel D x := by
    intro x hx
    apply mul_lt_of_lt_one_right (Real.exp_pos _)
    apply hf
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (hker.mul ((density_cont_on μ hm hq hD).mono inside)) hker
    (fun x hx => (less x ⟨hx.1.le,hx.2⟩).le)
  exact ⟨1,⟨by linarith,by linarith⟩,less 1 ⟨by linarith,by linarith⟩⟩

def slopeBound (D : ℝ) := (D+4)*Real.exp (D*(1+Real.log 4))

private theorem ratio_deriv (D q x : ℝ) : HasDerivAt (fun t => densityRatio D t q)
    (densityRatio D x q * (D*(1-q⁻¹))) x := by
  apply (((((hasDerivAt_id x).mul_const (1-q⁻¹)).const_add (Real.log q⁻¹)).const_mul D).exp).congr_deriv
  simp [densityRatio]

private theorem slope_bound {D x q : ℝ} (hD : 0 < D) (hq : 0 < q)
    (hx : x ∈ Icc (1/2:ℝ) 2) :
    ‖densityRatio D x q * (D*(1-q⁻¹))‖ ≤ slopeBound D := by
  let v := q⁻¹
  let E := Real.exp (D*(1+Real.log 4))
  let z := D*v/4
  have hv : 0 < v := inv_pos.mpr hq
  have hz : 0 ≤ z := by dsimp [z];positivity
  have L := Real.log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ)<4))
  rw [Real.log_div hv.ne' (by norm_num)] at L
  have expo : D*(Real.log v+x*(1-v)) ≤ D*(1+Real.log 4)+(-z) := by
    calc _ ≤ D*(1+Real.log 4-v/4) := by
              apply mul_le_mul_of_nonneg_left _ hD.le
              nlinarith [hx.2,mul_nonneg (sub_nonneg.mpr hx.1) hv.le]
         _ = _ := by dsimp [z];ring
  have F : densityRatio D x q ≤ E*Real.exp (-z) := by
    simpa [densityRatio,E,v,Real.exp_add] using Real.exp_le_exp.mpr expo
  have absbound : |1-v| ≤ 1+v := by rw [abs_le];constructor <;> linarith
  have small : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ze : z*Real.exp (-z) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one z).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have core : D*((1+v)*Real.exp (-z)) ≤ D+4 := by
    dsimp only [z] at ze ⊢
    nlinarith [mul_le_mul_of_nonneg_left small hD.le]
  have fp : 0 < densityRatio D x q := Real.exp_pos _
  have epos : 0 < E := Real.exp_pos _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos fp,abs_of_pos hD]
  change densityRatio D x q*(D*|1-v|) ≤ slopeBound D
  calc _ ≤ (E*Real.exp (-z))*(D*(1+v)) :=
         mul_le_mul F (mul_le_mul_of_nonneg_left absbound hD.le)
           (mul_nonneg hD.le (abs_nonneg _)) (mul_nonneg epos.le (Real.exp_pos _).le)
       _ = (D*((1+v)*Real.exp (-z)))*E := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right core epos.le

theorem scale_lipschitz {D q x y : ℝ} (hD : 0 < D) (hq : 0 < q)
    (hx : x ∈ Icc (1/2:ℝ) 2) (hy : y ∈ Icc (1/2:ℝ) 2) :
    |densityRatio D y q-densityRatio D x q| ≤ slopeBound D*|y-x| := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=fun t => densityRatio D t q) (fun t _ => (ratio_deriv D q t).differentiableAt) _ (convex_Icc ..) hx hy
  intro t ht
  rw [(ratio_deriv D q t).deriv]
  exact slope_bound hD hq ht

/-- The same Lipschitz modulus holds for every mixing law; no scale moment
or scale support bounds are required. -/
theorem mixed_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hm : Measurable Q)
    (hq : ∀ᵐ w ∂μ, 0 < Q w) {D x y : ℝ} (hD : 0 < D)
    (hx : x ∈ Icc (1/2:ℝ) 2) (hy : y ∈ Icc (1/2:ℝ) 2) :
    |(∫ w, densityRatio D y (Q w) ∂μ) - ∫ w, densityRatio D x (Q w) ∂μ| ≤
      slopeBound D * |y-x| := by
  have fi {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 2) : Integrable (fun w => densityRatio D t (Q w)) μ := by
    apply (integrable_const (Real.exp (D*(1-Real.log (1/2))))).mono'
    · apply Measurable.aestronglyMeasurable
      unfold densityRatio;fun_prop
    · filter_upwards [hq] with w hw using ratio_bound hD hw ht.1 ht.2
  rw [← integral_sub (fi hy) (fi hx),← Real.norm_eq_abs]
  calc _ ≤ ∫ w, ‖densityRatio D y (Q w) - densityRatio D x (Q w)‖ ∂μ := norm_integral_le_integral_norm _
       _ ≤ ∫ _w, slopeBound D*|y-x| ∂μ := by
         apply integral_mono_ae ((fi hy).sub (fi hx)).norm (integrable_const _)
         filter_upwards [hq] with w hw using scale_lipschitz hD hw hx hy
       _ = _ := by simp

theorem deficit_radius {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hm : Measurable Q)
    (hq : ∀ᵐ w ∂μ, 0 < Q w) {D x : ℝ} (hD : 0 < D) (hx : x ∈ Icc (1/2:ℝ) 2)
    (hgap : |x-1| < (1-∫ w, densityRatio D 1 (Q w) ∂μ)/slopeBound D) :
    (∫ w, densityRatio D x (Q w) ∂μ) < 1 := by
  have hc : 0 < slopeBound D := by unfold slopeBound;positivity
  have h := mixed_lipschitz μ hm hq hD (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 2) hx
  rw [lt_div_iff₀ hc] at hgap
  linarith [(abs_le.mp h).2]

end OMA.ChiSquareCentralWindows
