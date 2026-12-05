import OMAStatements.S_mo_63225
import Mathlib

/-! Restriction and extension of eigenspaces, with an explicit coefficient matrix.
Credit: @seionwon. -/
open Set MeasureTheory Filter OMA.S_mo_63225
noncomputable section
namespace OMA.P_mo_63225

private theorem cut_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (k f : X → ℝ)
    (hf : ∀ᵐ x ∂μ, x ∉ B → f x = 0) :
    (∫ x in A, k x * f x ∂μ) = ∫ x in A ∩ B, k x * f x ∂μ := by
  rw [← setIntegral_indicator hB]
  apply setIntegral_congr_ae hA
  filter_upwards [hf] with x hx
  intro _
  by_cases h : x ∈ B <;> simp [h,hx]

private theorem overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k : X → X → ℝ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : X → ℝ) {r : ℝ} (hr : r≠0) :
    (window μ k A B f =ᵐ[μ] fun y => r*f y) ↔
      (f =ᵐ[μ] fun y => r⁻¹ * window μ k (A∩B) B f y) := by
  have outside (S : Set X) (x : X) (h : x∉B) : window μ k S B f x=0 := by
    simp [window,h]
  have eqw (hf : ∀ᵐ x ∂μ, x∉B → f x=0) : window μ k A B f=window μ k (A∩B) B f := by
    unfold window
    congr 1
    funext y
    exact cut_integral μ hA hB _ _ hf
  constructor
  · intro e
    have hs : ∀ᵐ x ∂μ, x∉B → f x=0 := by
      filter_upwards [e] with x ex
      intro hx
      exact (mul_eq_zero.mp ((outside A x hx).symm.trans ex).symm).resolve_left hr
    rw [eqw hs] at e
    filter_upwards [e] with y hy
    change window μ k (A∩B) B f y = r*f y at hy
    change f y = r⁻¹ * window μ k (A∩B) B f y
    rw [hy]; field_simp
  · intro e
    have hs : ∀ᵐ x ∂μ, x∉B → f x=0 := by
      filter_upwards [e] with x ex
      intro hx
      simpa [outside (A∩B) x hx] using ex
    rw [eqw hs]
    filter_upwards [e] with y hy
    change f y = r⁻¹ * window μ k (A∩B) B f y at hy
    change window μ k (A∩B) B f y = r*f y
    rw [hy]; field_simp

private theorem boxes {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k : X → X → ℝ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : X → ℝ) {r : ℝ} (hr : r≠0) :
    let J := A∩B
    ((window μ k A B f =ᵐ[μ] fun y => r*f y) ↔
      (window μ k J J (J.indicator f) =ᵐ[μ] fun y => r*J.indicator f y) ∧
      (f =ᵐ[μ] fun y => r⁻¹*window μ k J B (J.indicator f) y)) ∧
      (μ J=0 → window μ k A B (window μ k A B f) =ᵐ[μ] fun _ => 0) := by
  classical
  let J := A∩B
  have hj : MeasurableSet J := hA.inter hB
  have heq (S : Set X) : window μ k J S (J.indicator f) = window μ k J S f := by
    unfold window
    congr 1
    funext y
    apply setIntegral_congr_fun hj
    intro x hx
    simp [hx]
  change ((_) ↔ (_ ∧ _)) ∧ _
  change ((window μ k A B f =ᵐ[μ] fun y => r*f y) ↔
      (window μ k J J (J.indicator f) =ᵐ[μ] fun y => r*J.indicator f y) ∧
      (f =ᵐ[μ] fun y => r⁻¹*window μ k J B (J.indicator f) y)) ∧ _
  rw [heq J,heq B,overlap μ k hA hB f hr]
  refine ⟨⟨fun e => ⟨?_,e⟩,fun e => e.2⟩,?_⟩
  · filter_upwards [e] with y hy
    by_cases hyj : y∈J
    · have hyb : y∈B := hyj.2
      change f y = r⁻¹*window μ k J B f y at hy
      simp [window,hyb] at hy
      simp [window,hyj,hy,hr]
    · simp [window,hyj]
  · intro hz
    have hs : ∀ᵐ x ∂μ, x∉B → window μ k A B f x=0 :=
      Eventually.of_forall fun x hx => by simp [window,hx]
    apply Eventually.of_forall
    intro y
    by_cases hy : y∈B
    · simp only [window,Set.indicator_of_mem hy]
      change (∫ x in A, k x y * window μ k A B f x ∂μ) = 0
      rw [cut_integral μ hA hB _ _ hs]
      simp [show μ.restrict (A∩B)=0 from Measure.restrict_eq_zero.mpr hz]
    · simp [window,hy]

private theorem term_bound {c : ℕ → ℝ} {C D R x : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ j, |c j| ≤ C*D^j) (hx : |x| ≤ R) (j : ℕ) :
    |c j*x^j/j.factorial| ≤ C*((D*R)^j/j.factorial) := by
  rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
  calc
    _ ≤ (C*D^j)*R^j/j.factorial := by gcongr; exact hc j
    _ = _ := by rw [mul_pow]; ring

private theorem series_sum (c : ℕ → ℝ) (hc : growth c) (x : ℝ) :
    HasSum (fun j : ℕ => c j*x^j/j.factorial) (series c x) := by
  obtain ⟨C,D,hC,hD,H⟩ := hc
  apply Summable.hasSum
  apply ((Real.summable_pow_div_factorial (D*|x|)).mul_left C).of_norm_bounded
  intro j
  exact term_bound hC hD H le_rfl j

private theorem integrate_series (ν : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g ν)
    (R : ℝ) (hx : ∀ᵐ x ∂ν, |x| ≤ R) (c : ℕ → ℝ) (hc : growth c) :
    HasSum (fun j : ℕ => c j / j.factorial * ∫ x, g x*x^j ∂ν)
      (∫ x, g x * series c x ∂ν) := by
  obtain ⟨C,D,hC,hD,H⟩ := hc
  let b (j : ℕ) := C*((D*R)^j/j.factorial)
  have hb : Summable b := (Real.summable_pow_div_factorial (D*R)).mul_left C
  have hsum := hasSum_integral_of_dominated_convergence (μ:=ν)
    (F:=fun j x => g x*(c j*x^j/j.factorial))
    (f:=fun x => g x*series c x) (fun j x => |g x| * b j)
    (fun j => hg.aestronglyMeasurable.mul (by fun_prop))
    (fun j => by
      filter_upwards [hx] with x h
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (term_bound hC hD H h j) (abs_nonneg _))
    (Eventually.of_forall fun x => hb.mul_left |g x|)
    (by
      have eqn : (fun x => ∑' j, |g x| * b j) = fun x => |g x| * (∑' j, b j) := by
        funext x; exact tsum_mul_left
      rw [eqn]; exact hg.abs.mul_const _)
    (Eventually.of_forall fun x => (series_sum c ⟨C,D,hC,hD,H⟩ x).mul_left (g x))
  apply hsum.congr_fun
  intro j
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

private def moments (ν : Measure ℝ) (f : ℝ → ℝ) (j : ℕ) :=
  ∫ x, bell x * f x * x^j ∂ν

private theorem int_bell {ν : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => bell x * f x) ν := by
  apply hf.bdd_mul (c:=1)
  · unfold bell; fun_prop
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,bell,abs_of_pos (Real.exp_pos _)]
      change Real.exp _ ≤ 1
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg x]

private theorem moments_growth (ν : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f ν)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ᵐ x ∂ν, |x| ≤ R) : growth (moments ν f) := by
  let g := fun x => bell x*f x
  have hg : Integrable g ν := int_bell hf
  refine ⟨∫ x, |g x| ∂ν,R,integral_nonneg fun _ => abs_nonneg _,hR,?_⟩
  intro j
  change ‖∫ x, g x*x^j ∂ν‖ ≤ _
  calc
    _ ≤ ∫ x, ‖g x*x^j‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |g x| * R^j ∂ν := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hg.abs.mul_const _)
      filter_upwards [hx] with x h
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      gcongr
    _ = _ := integral_mul_const _ _

private theorem exponential_series (y x : ℝ) : series (fun j => y^j) x = Real.exp (x*y) := by
  unfold series
  rw [Real.exp_eq_exp_ℝ]
  rw [← (NormedSpace.expSeries_div_hasSum_exp (x*y)).tsum_eq]
  apply tsum_congr
  intro j; rw [mul_pow]; ring

private theorem kernel_series (ν : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f ν)
    {R : ℝ} (hx : ∀ᵐ x ∂ν, |x| ≤ R) (y : ℝ) :
    (∫ x, kernel x y*f x ∂ν) = bell y * series (moments ν f) y := by
  have gy : growth (fun j : ℕ => y^j) :=
    ⟨1,|y|,zero_le_one,abs_nonneg _,fun j => by simp⟩
  have hm := (integrate_series ν _ (int_bell hf) R hx (fun j => y^j) gy).tsum_eq
  have serie : series (moments ν f) y = ∫ x, (bell x*f x)*Real.exp (x*y) ∂ν := by
    simp only [exponential_series] at hm
    rw [← hm]
    apply tsum_congr
    intro j
    unfold moments; ring
  rw [serie,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have eqn : kernel x y = bell y * bell x * Real.exp (x*y) := by
    unfold kernel bell
    rw [← Real.exp_add,← Real.exp_add]
    congr 1; ring
  change kernel x y * f x = bell y * (bell x * f x * Real.exp (x*y))
  rw [eqn]; ring

private theorem coefficients_of_extension {J B : Set ℝ} (hJ : MeasurableSet J)
    (hcpt : IsCompact J) (hJB : J ⊆ B) {R : ℝ}
    (hx : ∀ᵐ x ∂volume.restrict J, |x| ≤ R)
    (f : ℝ → ℝ) (c : ℕ → ℝ) (hc : growth c) {r : ℝ} (hr : r≠0)
    (he : f =ᵐ[volume] OMA.S_mo_63225.extend B r c) (i : ℕ) :
    HasSum (fun j => c j / j.factorial * momentMatrix J i j)
      (r * moments (volume.restrict J) f i) := by
  let g := fun x : ℝ => Real.exp (-x^2)*x^i
  have hg : IntegrableOn g J := by
    apply ContinuousOn.integrableOn_compact hcpt
    unfold g
    fun_prop
  have hs := integrate_series (volume.restrict J) g hg R hx c hc
  have M (j : ℕ) : momentMatrix J i j = ∫ x in J, g x*x^j := by
    unfold momentMatrix g
    simp [pow_add,mul_assoc]
  simp only [M]
  convert hs using 1
  unfold moments
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hJ] with x heq hxj
  have heq' : f x = r⁻¹ * bell x * series c x := by simpa [OMA.S_mo_63225.extend,hJB hxj] using heq
  rw [heq']
  have eh : bell x * bell x = Real.exp (-x^2) := by
    unfold bell
    rw [← Real.exp_add]; congr 1;ring
  dsimp [g]
  rw [← eh]
  field_simp

private theorem intervals (a b s t r : ℝ) (hr : r≠0) (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    let A := Icc a b
    let B := Icc s t
    let J := A∩B
    (window volume kernel A B f =ᵐ[volume] fun y => r*f y) ↔
      ∃ c : ℕ → ℝ, growth c ∧
        (∀ i, HasSum (fun j => c j / j.factorial * momentMatrix J i j) (r*c i)) ∧
        f =ᵐ[volume] OMA.S_mo_63225.extend B r c := by
  classical
  let A := Icc a b
  let B := Icc s t
  let J := A∩B
  let ν := (volume : Measure ℝ).restrict J
  let R := |a| + |b|
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have compact : IsCompact J := isCompact_Icc.inter_right isClosed_Icc
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using compact.measure_lt_top (μ:=volume)⟩
  have hfν : Integrable f ν := (hf.restrict J).integrable (by norm_num)
  have hx : ∀ᵐ x ∂ν, |x| ≤ R := by
    filter_upwards [ae_restrict_mem (μ:=volume) hJ] with x h
    have ha : a ≤ x := h.1.1
    have hb : x ≤ b := h.1.2
    apply abs_le.mpr
    dsimp [R]
    constructor <;> linarith [abs_nonneg a,abs_nonneg b,le_abs_self b,neg_abs_le a]
  let c₀ := moments ν f
  have gc : growth c₀ := moments_growth ν f hfν (by dsimp [R]; positivity) hx
  have lift : (fun y => r⁻¹ * window volume kernel J B f y) = OMA.S_mo_63225.extend B r c₀ := by
    funext y
    by_cases hy : y∈B
    · simp only [window,OMA.S_mo_63225.extend,Set.indicator_of_mem hy]
      rw [show (∫ x in J, kernel x y*f x) = bell y*series c₀ y from kernel_series ν f hfν hx y]
      ring
    · simp [window,OMA.S_mo_63225.extend,hy]
  change (window volume kernel A B f =ᵐ[volume] fun y => r*f y) ↔ _
  rw [overlap volume kernel measurableSet_Icc measurableSet_Icc f hr,lift]
  constructor
  · intro he
    exact ⟨c₀,gc,coefficients_of_extension hJ compact Set.inter_subset_right hx f c₀ gc hr he,he⟩
  · rintro ⟨c,hc,matrix,he⟩
    have eqn : c=c₀ := by
      funext i
      have h1 := coefficients_of_extension hJ compact Set.inter_subset_right hx f c hc hr he i
      exact mul_left_cancel₀ hr ((matrix i).unique h1)
    rwa [← eqn]

theorem classified : type_of% @OMA.S_mo_63225.main := by
  refine ⟨intervals,?_⟩
  intro d W A B hA hB r hr f _
  exact boxes volume (gauss W) hA hB f hr

end OMA.P_mo_63225

theorem OMA.solution : type_of% @OMA.S_mo_63225.main := OMA.P_mo_63225.classified
