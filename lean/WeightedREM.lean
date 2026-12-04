import Mathlib

/-! Quantile bounds for a sum calibrated by clipped independent summands.
The argument applies on general probability spaces, including Gaussian product measures. -/
namespace WeightedREM
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma clipped_second (Y : ι → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (between : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1)
    (half : (∫ ω, ∑ i, Y i ω ∂μ) = 1/2) :
    (∫ ω, (∑ i, Y i ω)^2 ∂μ) ≤ 3/4 := by
  classical
  let S : Ω → ℝ := ∑ i, Y i
  have hs : MemLp S 2 μ := memLp_finsetSum' _ (fun i _ => hY i)
  have e : (∫ ω, S ω ∂μ) = 1/2 := by simpa [S,Finset.sum_apply] using half
  have add := IndepFun.variance_sum (μ := μ) (s := Finset.univ) (X := Y)
    (fun i _ => hY i) (fun _ _ _ _ h => ind h)
  have one (i : ι) : variance (Y i) μ ≤ ∫ ω, Y i ω ∂μ := by
    rw [variance_eq_sub (hY i)]
    have integ := (hY i).integrable (by norm_num)
    have sq : (∫ ω, (Y i ω)^2 ∂μ) ≤ ∫ ω, Y i ω ∂μ := by
      apply integral_mono (hY i).integrable_sq integ
      intro ω
      nlinarith [mul_nonneg (between i ω).1 (sub_nonneg.mpr (between i ω).2)]
    simp only [Pi.pow_apply] at *
    linarith [sq_nonneg (∫ ω, Y i ω ∂μ)]
  have bound : variance S μ ≤ 1/2 := by
    calc
      _ = ∑ i, variance (Y i) μ := add
      _ ≤ ∑ i, ∫ ω, Y i ω ∂μ := Finset.sum_le_sum (fun i _ => one i)
      _ = _ := by rw [← integral_finsetSum (f := Y) _ (fun i _ => (hY i).integrable (by norm_num))]; exact half
  rw [variance_eq_sub hs,e] at bound
  simp only [Pi.pow_apply] at bound
  change (∫ ω, (∑ i, Y i ω)^2 ∂μ) ≤ _
  simpa [S,Finset.sum_apply] using (show (∫ ω, (S ω)^2 ∂μ) ≤ 3/4 by linarith)

lemma quantiles (Z S : Ω → ℝ) (mZ : Measurable Z) (hS : MemLp S 2 μ)
    (nonneg : ∀ ω, 0 ≤ S ω) (below : ∀ ω, S ω ≤ Z ω)
    (high : ∀ ω, 1 < Z ω → 1 ≤ S ω)
    (mean : (∫ ω, S ω ∂μ) = 1/2) (second : (∫ ω, (S ω)^2 ∂μ) ≤ 3/4) :
    μ.real {ω | 1 < Z ω} ≤ 1/2 ∧ 1/12 ≤ μ.real {ω | 1/4 ≤ Z ω} := by
  classical
  let A := {ω | 1 < Z ω}
  let B := {ω | 1/4 ≤ Z ω}
  have ma : MeasurableSet A := measurableSet_lt measurable_const mZ
  have mb : MeasurableSet B := measurableSet_le measurable_const mZ
  have si := hS.integrable (by norm_num)
  have ai : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator ma
  have bi : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator mb
  constructor
  · change μ.real A ≤ _
    rw [← integral_indicator_one ma,← mean]
    apply integral_mono ai si
    intro ω
    by_cases h : ω ∈ A
    · simpa [Set.indicator_of_mem h] using high ω h
    · simpa [Set.indicator_of_notMem h] using nonneg ω
  · have lower (ω : Ω) : 2/3*(S ω-1/4) - (1/9)*(S ω)^2 ≤ B.indicator 1 ω := by
      by_cases h : ω ∈ B
      · simp only [Set.indicator_of_mem h,Pi.one_apply]
        nlinarith [sq_nonneg (S ω-3)]
      · simp only [Set.indicator_of_notMem h]
        have hz : Z ω < 1/4 := lt_of_not_ge h
        nlinarith [below ω,sq_nonneg (S ω)]
    have si1 : Integrable (fun ω => S ω-1/4) μ := si.sub (integrable_const _)
    have si2 := hS.integrable_sq
    have h := integral_mono ((si1.const_mul (2/3)).sub (si2.const_mul (1/9))) bi lower
    simp only [Pi.sub_apply] at h
    rw [integral_sub (si1.const_mul _) (si2.const_mul _)] at h
    simp only [integral_const_mul,integral_sub si (integrable_const _),integral_const,
      mean,integral_indicator_one mb] at h
    simp at h
    change (1:ℝ)/12 ≤ μ.real B
    linarith

lemma clipping_at_one (a : ι → ℝ) (pos : ∀ i, 0 ≤ a i) (large : 1 < ∑ i, a i) :
    1 ≤ ∑ i, min (a i) 1 := by
  classical
  by_cases here : ∃ i, 1 ≤ a i
  · obtain ⟨i,hi⟩ := here
    calc
      1 = min (a i) 1 := (min_eq_right hi).symm
      _ ≤ _ := Finset.single_le_sum (fun j _ => le_min (pos j) zero_le_one) (Finset.mem_univ i)
  · push Not at here
    simpa [fun i => min_eq_left (here i).le] using large.le

/-- The two probability bounds from the original nonnegative independent
summands. The deterministic calibration is the only moment input. -/
theorem calibrated_sum (X : ι → Ω → ℝ) (m : ∀ i, Measurable (X i))
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (nonneg : ∀ i ω, 0 ≤ X i ω)
    (half : (∫ ω, ∑ i, min (X i ω) 1 ∂μ) = 1/2) :
    μ.real {ω | 1 < ∑ i, X i ω} ≤ 1/2 ∧
    1/12 ≤ μ.real {ω | 1/4 ≤ ∑ i, X i ω} := by
  classical
  let Y : ι → Ω → ℝ := fun i ω => min (X i ω) 1
  have rangeY (i : ι) (ω : Ω) : 0 ≤ Y i ω ∧ Y i ω ≤ 1 :=
    ⟨le_min (nonneg i ω) zero_le_one,min_le_right _ _⟩
  have meas (i : ι) : Measurable (Y i) := (m i).min measurable_const
  have lp (i : ι) : MemLp (Y i) 2 μ := by
    apply memLp_of_bounded (a := 0) (b := 1) _ (meas i).aestronglyMeasurable
    exact Filter.Eventually.of_forall (rangeY i)
  have independent : Pairwise fun i j => IndepFun (Y i) (Y j) μ := by
    intro i j ne
    apply (ind ne).comp (φ := fun (v : ℝ) => min v 1) (ψ := fun (v : ℝ) => min v 1)
      (measurable_id.min measurable_const) (measurable_id.min measurable_const)
  have varBound := clipped_second μ Y lp independent rangeY half
  apply quantiles μ (fun ω => ∑ i, X i ω) (fun ω => ∑ i, Y i ω)
  · exact Finset.measurable_fun_sum _ (fun i _ => m i)
  · exact memLp_finsetSum _ (fun i _ => lp i)
  · exact fun ω => Finset.sum_nonneg (fun i _ => (rangeY i ω).1)
  · exact fun ω => Finset.sum_le_sum (fun i _ => min_le_left _ _)
  · exact fun ω => clipping_at_one (fun i => X i ω) (fun i => nonneg i ω)
  · exact half
  · exact varBound

end WeightedREM
