import Mathlib

/-!
# Empty zonotopes for the random square chord model
Finite midpoint directional measures for the corner of MathOverflow 283979.
The mixed determinants determine both polygon area and first-order hitting
probability. The analytic connection to random chords is in square-chords.txt.
Credit: @seionwon.
-/
open Finset Real MeasureTheory Filter
open scoped BigOperators Topology

namespace SquareChordConstants

theorem sums (m : ℕ) :
    (∑ i∈range m, (i:ℝ)) = m*(m-1)/2 ∧
    (∑ i∈range m, (i:ℝ)^2) = m*(m-1)*(2*m-1)/6 := by
  induction m with
  | zero => norm_num
  | succ m ih => simp only [sum_range_succ,ih.1,ih.2,Nat.cast_add,Nat.cast_one];constructor <;> ring

theorem endpoint_sum (m : ℕ) :
    (∑ i∈range m, |(m:ℝ)-i|)=(m:ℝ)*(m+1)/2 := by
  calc
    _ = ∑ i∈range m, ((m:ℝ)-(i:ℝ)) := by
      apply sum_congr rfl
      intro i hi
      exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le))
    _ = _ := by rw [sum_sub_distrib,(sums m).1];simp;ring

theorem pair_differences (m : ℕ) :
    (∑ i∈range m, ∑ j∈range m, |(i:ℝ)-j|)=(m:ℝ)*(m-1)*(m+1)/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have expand (i : ℕ) : (∑ j∈range (m+1), |(i:ℝ)-j|) =
        (∑ j∈range m, |(i:ℝ)-j|)+|(m:ℝ)-i| := by
      rw [sum_range_succ,abs_sub_comm (m:ℝ)]
    simp only [expand,sum_range_succ (n:=m) (f:=fun i=>(∑ j∈range m, |(i:ℝ)-j|)+|(m:ℝ)-i|),
      sum_add_distrib,ih,endpoint_sum,sub_self,abs_zero,add_zero,Nat.cast_add,Nat.cast_one]
    ring

noncomputable def midpoint (m i : ℕ) : ℝ := ((i:ℝ)+1/2)/(m:ℝ)

theorem midpoint_mem {m i : ℕ} (hi : i < m) : midpoint m i∈Set.Icc (0:ℝ) 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have e : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  exact ⟨by dsimp [midpoint];positivity,(div_le_one hm).mpr (by linarith)⟩

theorem uniform_abs {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, |u-s|)=s^2-s+1/2 := by
  have c (a b : ℝ) : IntervalIntegrable (fun u : ℝ => |u-s|) volume a b :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable ..
  rw [← intervalIntegral.integral_add_adjacent_intervals (c 0 s) (c s 1)]
  have l : (∫ u in (0:ℝ)..s, |u-s|) = ∫ u in (0:ℝ)..s, (s-u) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs.1]
    intro u hu;exact (abs_of_nonpos (sub_nonpos.mpr hu.2)).trans (by ring)
  have r : (∫ u in s..1, |u-s|) = ∫ u in s..1, (u-s) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs.2]
    intro u hu;exact abs_of_nonneg (sub_nonneg.mpr hu.1)
  rw [l,r,intervalIntegral.integral_sub (f:=fun _ : ℝ=>s) (g:=fun u : ℝ=>u) (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_sub (f:=fun u : ℝ=>u) (g:=fun _ : ℝ=>s) (continuous_id.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
  simp [integral_id,intervalIntegral.integral_const];ring

theorem midpoint_first {m : ℕ} (hm : 0 < m) :
    (∑ i∈range m, midpoint m i)/(m:ℝ) = 1/2 := by
  have h : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp only [midpoint,←sum_div,sum_add_distrib,(sums m).1,sum_const,card_range,nsmul_eq_mul]
  field_simp;ring

theorem midpoint_second {m : ℕ} (hm : 0 < m) :
    (∑ i∈range m, (midpoint m i)^2)/(m:ℝ) = 1/3-1/(12*(m:ℝ)^2) := by
  have h : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have e (i : ℕ) : (midpoint m i)^2=((i:ℝ)^2+i+1/4)/(m:ℝ)^2 := by dsimp [midpoint];ring
  simp only [e,←sum_div,sum_add_distrib,(sums m).1,(sums m).2,sum_const,card_range,nsmul_eq_mul]
  field_simp;ring

theorem midpoint_pair {m : ℕ} (hm : 0 < m) :
    (∑ i∈range m, ∑ j∈range m, |midpoint m i-midpoint m j|)/(m:ℝ)^2 =
      1/3-1/(3*(m:ℝ)^2) := by
  have h : 0<(m:ℝ) := by exact_mod_cast hm
  have e (i j : ℕ) : |midpoint m i-midpoint m j|=|(i:ℝ)-j|/(m:ℝ) := by
    dsimp [midpoint];rw [←sub_div,abs_div,abs_of_pos h];congr 2;ring
  simp only [e,←sum_div,pair_differences]
  field_simp;ring

theorem mixed_pair {m : ℕ} (hm : 0 < m) :
    (∑ i∈range m, ∫ u in (0:ℝ)..1, |u-midpoint m i|)/(m:ℝ) = 1/3 - 1/(12*(m:ℝ)^2) := by
  have h : 0<(m:ℝ) := by exact_mod_cast hm
  have integral : (∑ i∈range m, ∫ u in (0:ℝ)..1, |u-midpoint m i|)=
      ∑ i∈range m, ((midpoint m i)^2-midpoint m i+1/2) := by
    apply sum_congr rfl
    intro i hi;exact uniform_abs (midpoint_mem (mem_range.mp hi))
  rw [integral,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,add_div,sub_div,
    midpoint_first hm,midpoint_second hm]
  field_simp;ring

/-- Symmetric pairs of generators: the two axes contribute 2; the mixed
axis/continuous pairs contribute 6; the two transverse segments contribute 3/2. -/
noncomputable def polyArea (m : ℕ) : ℝ :=
  (2+6+2*((∑ i∈range m, ∑ j∈range m, |midpoint m i-midpoint m j|)/(m:ℝ)^2)+3/2)/72

noncomputable def hitWidth (m : ℕ) : ℝ :=
  (2+6+2*((∑ i∈range m, ∫ u in (0:ℝ)..1, |u-midpoint m i|)/(m:ℝ))+3/2)/36

theorem geometry {m : ℕ} (hm : 0 < m) :
    polyArea m=(61-4/(m:ℝ)^2)/432 ∧ hitWidth m=(61-1/(m:ℝ)^2)/216 := by
  simp only [polyArea,hitWidth,midpoint_pair hm,mixed_pair hm]
  constructor <;> ring

theorem empty_body_constant {m : ℕ} (hm : 0 < m) :
    4*polyArea m/(hitWidth m)^2 = 432*(61-4/(m:ℝ)^2)/(61-1/(m:ℝ)^2)^2 := by
  rw [(geometry hm).1,(geometry hm).2,div_pow,div_div_eq_mul_div];ring

theorem first_polygon : 4*polyArea 1/(hitWidth 1)^2=171/25 := by
  rw [empty_body_constant (by decide : 0<1)];norm_num

theorem constants_tendsto :
    Tendsto (fun m : ℕ => 4*polyArea m/(hitWidth m)^2) atTop (𝓝 (432/61:ℝ)) := by
  have h : Tendsto (fun m : ℕ => (1:ℝ)/(m:ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,one_div,inv_pow,zero_pow (by decide : 2≠0)] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2)
  have hr : ContinuousAt (fun z : ℝ => 432*(61-4*z)/(61-z)^2) 0 := by fun_prop (disch:=norm_num)
  have limit := hr.tendsto.comp h
  apply Tendsto.congr' _ (show Tendsto (fun m : ℕ => 432*(61-4*(1/(m:ℝ)^2))/(61-1/(m:ℝ)^2)^2) atTop
    (𝓝 (432/61:ℝ)) from by convert limit using 1 <;> first | rfl | norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [empty_body_constant hm];ring

end SquareChordConstants
