import Mathlib

open Set MeasureTheory Real
open scoped Interval
namespace BVProfile

noncomputable def f (x : ℝ) : ℝ := (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x
def g (x : ℝ) : ℝ := max 0 (min x (2-x))
noncomputable def K (x y : ℝ) : ℝ := f x*f y*((g y-g x)*(y-x)/|y-x|^3)

lemma g_on {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : g x = x := by
  rw [g, min_eq_left (by linarith [hx.2]), max_eq_right hx.1]

lemma kernel (x y : ℝ) : K x y =
    if x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 then |y-x|⁻¹ else 0 := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · by_cases hy : y ∈ Icc (0:ℝ) 1
    · simp only [K, f, indicator_of_mem hx, indicator_of_mem hy, g_on hx, g_on hy,
        if_pos (And.intro hx hy), one_mul]
      calc
        (y-x)*(y-x)/|y-x|^3 = |y-x|^2/|y-x|^3 := by rw [sq_abs, pow_two]
        _ = _ := by
          by_cases hz : |y-x| = 0
          · simp [hz]
          · field_simp
    · simp [K, f, hy]
  · simp [K, f, hx]

lemma profiles {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    (∫ x : ℝ, K x (x+h)) + (∫ x : ℝ, K x (x-h)) = 2 * ((1-h)/h) := by
  have pos : (fun x => K x (x+h)) = (Icc (0:ℝ) (1-h)).indicator (fun _ => h⁻¹) := by
    funext x
    have sets : x ∈ Icc (0:ℝ) 1 ∧ x+h ∈ Icc (0:ℝ) 1 ↔ x ∈ Icc (0:ℝ) (1-h) := by
      simp only [mem_Icc]
      constructor
      · rintro ⟨⟨a,b⟩,c,d⟩
        constructor <;> linarith
      · rintro ⟨a,b⟩
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    simp only [kernel, sets, Set.indicator, add_sub_cancel_left, abs_of_pos hh]
  have neg : (fun x => K x (x-h)) = (Icc h 1).indicator (fun _ => h⁻¹) := by
    funext x
    have sets : x ∈ Icc (0:ℝ) 1 ∧ x-h ∈ Icc (0:ℝ) 1 ↔ x ∈ Icc h 1 := by
      simp only [mem_Icc]
      constructor
      · rintro ⟨⟨a,b⟩,c,d⟩
        constructor <;> linarith
      · rintro ⟨a,b⟩
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    simp only [kernel, sets, Set.indicator, show x-h-x = -h by ring, abs_neg, abs_of_pos hh]
  rw [pos, neg, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le h1]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, two_mul]

noncomputable def I (ε : ℝ) : ℝ :=
  ∫ h in ε..(1/2:ℝ), (∫ x : ℝ, K x (x+h)) + (∫ x : ℝ, K x (x-h))

theorem exact_profile {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1/2) :
    I ε = 2 * Real.log (1/(2*ε)) - 1 + 2*ε := by
  have away : (0:ℝ) ∉ [[ε,1/2]] := notMem_uIcc_of_lt hε (by norm_num)
  have hi : IntervalIntegrable (fun h : ℝ => h⁻¹) volume ε (1/2) :=
    (continuousOn_inv₀.mono (by simpa only [Set.subset_compl_singleton_iff] using away)).intervalIntegrable
  calc
    I ε = ∫ h in ε..(1/2:ℝ), 2*(h⁻¹-1) := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [uIcc_of_le hle] at hh
      have hp := hε.trans_le hh.1
      dsimp only
      rw [profiles hp (by linarith [hh.2])]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi intervalIntegrable_const,
        integral_inv_of_pos hε (by norm_num), intervalIntegral.integral_const]
      rw [show (1/2:ℝ)/ε = 1/(2*ε) by ring]
      simp only [smul_eq_mul, mul_one]
      ring

end BVProfile
