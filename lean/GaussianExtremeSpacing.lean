import Mathlib

/-! Mills bounds and the conditional top spacing for a log chi-square with
one degree of freedom. The tail below omits the common normalizing constant. -/
namespace GaussianExtremeSpacing

open Filter MeasureTheory Set Real
open scoped Topology Interval

noncomputable def density (x : ℝ) := exp (-(x^2)/2)
noncomputable def tail (x : ℝ) := ∫ u in Ioi x, density u

lemma density_pos (x : ℝ) : 0 < density x := exp_pos _
lemma density_cont : Continuous density := by unfold density; fun_prop
lemma density_integrable : Integrable density := by
  have h := integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)
  convert h using 1
  funext x
  unfold density
  congr 1
  ring

lemma density_deriv (x : ℝ) : HasDerivAt density (-x * density x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg).div_const 2).exp
  apply h.congr_deriv
  simp [density]
  ring

lemma tail_deriv (x : ℝ) : HasDerivAt tail (-density x) x := by
  have eq : tail = fun y => tail 0 - ∫ u in (0:ℝ)..y, density u := by
    funext y
    have := intervalIntegral.integral_Ioi_sub_Ioi' (a:=0) (b:=y)
      (μ:=volume) density_integrable.integrableOn density_integrable.integrableOn
    unfold tail
    linarith
  rw [eq]
  convert (intervalIntegral.integral_hasDerivAt_right
    (density_cont.intervalIntegrable 0 x) density_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    density_cont.continuousAt).const_sub (tail 0) using 1

lemma tail_zero : Tendsto tail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id

lemma density_zero : Tendsto density atTop (𝓝 0) := by
  have q : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  change Tendsto (fun x : ℝ => exp (-(x^2)/2)) atTop (𝓝 0)
  simp_rw [neg_div]
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp q)

lemma positive_limit_barrier {f f' : ℝ → ℝ} (h : ∀ x, 0<x → HasDerivAt f (f' x) x)
    (sign : ∀ x, 0<x → f' x ≤ 0) (vanish : Tendsto f atTop (𝓝 0)) (x : ℝ) (hx : 0<x) :
    0 ≤ f x := by
  have mono : AntitoneOn f (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h y (interior_subset hy)).differentiableAt.differentiableWithinAt) (by
      intro y hy; rw [interior_Ioi] at hy; rw [(h y hy).deriv]; exact sign y hy)
  apply le_of_tendsto vanish
  filter_upwards [eventually_ge_atTop x] with y hy
  exact mono hx (hx.trans_le hy) hy

lemma mills_upper (z : ℝ) (hz : 0<z) : tail z ≤ density z/z := by
  have der (x : ℝ) (hx : 0<x) : HasDerivAt (fun t => density t/t-tail t) (-density x/x^2) x := by
    apply (((density_deriv x).div (hasDerivAt_id x) hx.ne').sub (tail_deriv x)).congr_deriv
    dsimp only [id_eq]
    field_simp
    ring
  have lim : Tendsto (fun x : ℝ => density x/x-tail x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((density_zero.mul tendsto_inv_atTop_zero).sub tail_zero)
  have := positive_limit_barrier der (fun x _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (density_pos x).le) (sq_nonneg x)) lim z hz
  linarith

lemma mills_lower (z : ℝ) (hz : 0<z) : z*density z/(1+z^2) ≤ tail z := by
  let a := fun x : ℝ => x*density x/(1+x^2)
  have der (x : ℝ) (_hx : 0<x) : HasDerivAt (fun t => tail t-a t) (-(2*density x)/(1+x^2)^2) x := by
    have dx := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2))
    have dn : (fun t : ℝ => 1+t^2) x ≠ 0 := by dsimp; positivity
    apply ((tail_deriv x).sub (((hasDerivAt_id x).mul (density_deriv x)).div dx dn)).congr_deriv
    dsimp
    field_simp
    ring
  have limA : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero' _ _ density_zero
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      dsimp [a]; positivity [density_pos x]
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      dsimp [a]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<1+x^2)).mpr
      have h : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1/2)]
      calc x*density x ≤ (1+x^2)*density x := mul_le_mul_of_nonneg_right h (density_pos x).le
        _ = _ := by ring
  have lim : Tendsto (fun t => tail t-a t) atTop (𝓝 0) := by simpa using tail_zero.sub limA
  have h := positive_limit_barrier der (fun x _ => div_nonpos_of_nonpos_of_nonneg (by have := density_pos x; linarith) (sq_nonneg _)) lim z hz
  exact sub_nonneg.mp h

lemma tail_pos {z : ℝ} (hz : 0<z) : 0 < tail z :=
  lt_of_lt_of_le (div_pos (mul_pos hz (density_pos _)) (by positivity)) (mills_lower z hz)

noncomputable def hazard (z : ℝ) : ℝ := z*density z/(2*tail z)
noncomputable def cost (z v : ℝ) : ℝ := log (tail z) - log (tail (z*exp (v/2)))
noncomputable def base (z v : ℝ) : ℝ := z^2*(exp v-1)/2

lemma hazard_bounds {z : ℝ} (hz : 0<z) : z^2/2 ≤ hazard z ∧ hazard z ≤ (z^2+1)/2 := by
  have t := tail_pos hz
  have U := (le_div_iff₀ hz).mp (mills_upper z hz)
  have D := (div_le_iff₀ (by positivity : 0<1+z^2)).mp (mills_lower z hz)
  unfold hazard
  constructor
  · apply (le_div_iff₀ (by positivity : 0<2*tail z)).mpr
    nlinarith [mul_le_mul_of_nonneg_left U hz.le]
  · apply (div_le_iff₀ (by positivity : 0<2*tail z)).mpr
    nlinarith

lemma radius_deriv (z v : ℝ) : HasDerivAt (fun s => z*exp (s/2)) (z*exp (v/2)/2) v := by
  apply ((((hasDerivAt_id v).div_const 2).exp).const_mul z).congr_deriv
  dsimp
  ring

lemma cost_deriv {z : ℝ} (hz : 0<z) (v : ℝ) : HasDerivAt (cost z) (hazard (z*exp (v/2))) v := by
  have q := tail_pos (mul_pos hz (exp_pos (v/2)))
  apply ((((tail_deriv _).comp v (radius_deriv z v)).log q.ne').const_sub (log (tail z))).congr_deriv
  unfold hazard
  simp only [Function.comp_apply]
  ring

lemma base_deriv (z v : ℝ) : HasDerivAt (base z) ((z*exp (v/2))^2/2) v := by
  apply ((((Real.hasDerivAt_exp v).sub_const 1).const_mul (z^2)).div_const 2).congr_deriv
  rw [mul_pow,←Real.exp_nat_mul]
  congr 2
  norm_num
  ring

lemma mono_from_deriv {f d : ℝ → ℝ} (h : ∀ v, HasDerivAt f (d v) v) (sd : ∀ v, 0≤d v) : Monotone f :=
  monotone_of_deriv_nonneg (fun v => (h v).differentiableAt) (fun v => (h v).deriv ▸ sd v)

lemma conditional_cost {z v : ℝ} (hz : 0<z) (hv : 0≤v) :
    base z v ≤ cost z v ∧ cost z v ≤ base z v + v/2 := by
  have lower := mono_from_deriv (fun s => (cost_deriv hz s).sub (base_deriv z s))
    (fun s => sub_nonneg.mpr (hazard_bounds (mul_pos hz (exp_pos (s/2)))).1)
  have upper := mono_from_deriv (fun s => ((base_deriv z s).add ((hasDerivAt_id s).div_const 2)).sub (cost_deriv hz s))
    (fun s => by have h := (hazard_bounds (mul_pos hz (exp_pos (s/2)))).2; linarith)
  have l := lower hv
  have u := upper hv
  simp only [Pi.sub_apply,Pi.add_apply,id_eq,zero_div,Real.exp_zero,mul_one,sub_self,base,cost] at l u ⊢
  constructor <;> linarith

noncomputable def chance (z v : ℝ) := 1 - tail (z*exp (v/2))/tail z

lemma chance_bounds {z v : ℝ} (hz : 0<z) (hv : 0≤v) :
    1-exp (-base z v) ≤ chance z v ∧ chance z v ≤ 1-exp (-(base z v+v/2)) := by
  obtain ⟨l,u⟩ := conditional_cost hz hv
  have R : exp (-cost z v) = tail (z*exp (v/2))/tail z := by
    rw [cost,neg_sub,Real.exp_sub,Real.exp_log (tail_pos (mul_pos hz (exp_pos _))),Real.exp_log (tail_pos hz)]
  unfold chance
  rw [← R]
  constructor <;> apply sub_le_sub_left <;> apply exp_le_exp.mpr <;> linarith

lemma hazard_deriv {z : ℝ} (hz : 0<z) : HasDerivAt hazard
    (density z/(2*tail z) * (1-z^2+2*hazard z)) z := by
  have t := tail_pos hz
  apply (((hasDerivAt_id z).mul (density_deriv z)).div ((tail_deriv z).const_mul 2) (by
    change 2*tail z ≠ 0; positivity)).congr_deriv
  simp only [id_eq,Pi.mul_apply]
  unfold hazard
  field_simp
  ring

lemma hazard_increasing : MonotoneOn hazard (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun z hz => (hazard_deriv hz).continuousAt.continuousWithinAt)
    (fun z hz => (hazard_deriv (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [interior_Ioi] at hz
  rw [(hazard_deriv hz).deriv]
  have h := (hazard_bounds hz).1
  apply mul_nonneg (by have p := density_pos z; have t := tail_pos hz; positivity)
  linarith

lemma cost_radius_deriv (v : ℝ) {z : ℝ} (hz : 0<z) : HasDerivAt (fun x => cost x v)
    (2*(hazard (z*exp (v/2))-hazard z)/z) z := by
  have t := tail_pos hz
  have u := tail_pos (mul_pos hz (exp_pos (v/2)))
  apply (((tail_deriv z).log t.ne').sub (((tail_deriv _).comp z ((hasDerivAt_id z).mul_const (exp (v/2)))).log u.ne')).congr_deriv
  unfold hazard
  dsimp only [id_eq,one_mul,Function.comp_apply,Pi.mul_apply]
  field_simp
  ring

lemma chance_increasing {v : ℝ} (hv : 0≤v) : MonotoneOn (fun z => chance z v) (Ioi 0) := by
  have mono : MonotoneOn (fun z => cost z v) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun z hz => (cost_radius_deriv v hz).continuousAt.continuousWithinAt)
      (fun z hz => (cost_radius_deriv v (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [interior_Ioi] at hz
    rw [(cost_radius_deriv v hz).deriv]
    apply div_nonneg _ hz.le
    have zz : z ≤ z*exp (v/2) := le_mul_of_one_le_right hz.le (Real.one_le_exp (by linarith))
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hazard_increasing hz (mul_pos hz (exp_pos _)) zz))
  intro a ha b hb hab
  have rep (z : ℝ) (hz : 0<z) : chance z v = 1-exp (-cost z v) := by
    rw [chance,cost,neg_sub,Real.exp_sub,Real.exp_log (tail_pos (mul_pos hz (exp_pos _))),Real.exp_log (tail_pos hz)]
  change chance a v ≤ chance b v
  rw [rep a ha,rep b hb]
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mono ha hb hab))) _

end GaussianExtremeSpacing
