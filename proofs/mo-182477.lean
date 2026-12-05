import OMAStatements.S_mo_182477
import Mathlib

-- Credit: @seionwon
open MeasureTheory ProbabilityTheory Set Filter Finset Real Matrix Polynomial OMA.S_mo_182477
open scoped Topology ENNReal
noncomputable section
namespace OMA.P_mo_182477

private theorem adjacent {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    level x j.succ-level x j.castSucc=gap (x j) := by
  classical
  unfold level
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i : Fin n, if i=j then gap (x j) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases he : i=j
      · subst i; simp
      · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        by_cases h : i.val < j.val
        · simp [Fin.val_succ,h,show i.val<j.val+1 by omega,he]
        · simp [Fin.val_succ,h,show ¬i.val<j.val+1 by omega,he]
    _ = _ := by simp

private theorem mono_level {n : ℕ} (x : Fin n → ℝ) : Monotone (level x) := by
  intro i j h
  apply sum_le_sum
  intro k _
  change (if k.val < i.val then gap (x k) else 0) ≤ if k.val < j.val then gap (x k) else 0
  have hij : i.val ≤ j.val := h
  split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _ | omega

private theorem line_surv (s : ℝ) (hs : 0 ≤ s) :
    (expMeasure 1).real {x : ℝ | s < gap x}=survival s := by
  have eq : {x : ℝ | s < gap x} = Set.Ioi ((π/4)*s^2) := by
    ext x
    change (s < Real.sqrt (4*x/π)) ↔ (π/4)*s^2 < x
    rw [Real.lt_sqrt hs,lt_div_iff₀ Real.pi_pos]
    constructor <;> intro h <;> linarith
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [eq,← compl_Iic,measureReal_compl measurableSet_Iic,← cdf_eq_real,cdf_expMeasure_eq (by norm_num)]
  have hnon : 0 ≤ (π/4)*s^2 := by positivity
  simp [hnon,survival,neg_mul]

private theorem joint (n : ℕ) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (draws n).real {x | ∀ i : Fin n, u i < level x i.succ-level x i.castSucc} =
      ∏ i, survival (u i) := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  simp_rw [adjacent]
  have eq : {x : Fin n → ℝ | ∀ i, u i < gap (x i)} =
      Set.pi univ (fun i => {x : ℝ | u i < gap x}) := by ext x; simp
  rw [eq,draws,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => line_surv _ (hu i)

private theorem int_surv : (∫ t in Ioi (0:ℝ), survival t)=1 := by
  have hp := Real.pi_ne_zero
  unfold survival
  rw [integral_gaussian_Ioi,show π/(π/4)=4 by field_simp]
  norm_num

private theorem integrated (s : ℝ) (hs : 0 ≤ s) : void s=1-∫ t in (0:ℝ)..s, survival t := by
  have he : void s = ∫ t in Ioi s, survival t := by
    unfold void
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact line_surv t (hs.trans (le_of_lt ht))
  rw [he]
  have hi : Integrable survival := integrable_exp_neg_mul_sq (by positivity : 0 < π/4)
  linarith [intervalIntegral.integral_interval_add_Ioi (a:=(0:ℝ)) (b:=s) hi.integrableOn hi.integrableOn,int_surv]

private theorem dvoid {s : ℝ} (hs : 0 < s) : HasDerivAt void (-survival s) s := by
  have hc : Continuous survival := by unfold survival;fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hf : HasDerivAt (fun y => 1-∫ t in (0:ℝ)..y, survival t) (-survival s) s := by
    simpa using h.const_sub 1
  apply hf.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with y hy
  exact integrated y hy.le

private theorem ddsurv (s : ℝ) : HasDerivAt (fun x => -survival x) (wigner s) s := by
  have h : HasDerivAt (fun x : ℝ => -(π/4)*x^2) (-(π/4)*(2*s)) s := by
    apply (((hasDerivAt_id s).pow 2).const_mul (-(π/4))).congr_deriv
    simp
  apply h.exp.neg.congr_deriv
  unfold wigner survival
  ring

theorem classified : type_of% @OMA.S_mo_182477.main := by
  refine ⟨?_,joint,?_,integrated,?_⟩
  · intro n x Q
    refine ⟨?_,?_,mono_level x,adjacent x⟩
    · simp [ensemble,charpoly_diagonal]
    · intro h
      simp [ensemble,h,Matrix.transpose_mul,mul_assoc]
  · simpa using integrated 0 le_rfl
  · intro s hs
    refine ⟨dvoid hs,(ddsurv s).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hs] with y hy
    exact (dvoid hy).deriv

end OMA.P_mo_182477

theorem OMA.solution : type_of% @OMA.S_mo_182477.main := OMA.P_mo_182477.classified
