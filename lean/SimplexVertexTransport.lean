import Mathlib

/-! Scalar optimality certificate for sending a prescribed mass to the nearest
nonzero vertex of a symmetric simplex. It compares arbitrary randomized
assignments. No atomlessness is needed when a threshold can split ties. -/

namespace SimplexVertexTransport
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If an allocation selects all positive excesses over a threshold and rejects
all negative ones, then it saves at least as much expected cost as every
equal-mass randomized allocation. Ties may be assigned either way or split. -/
theorem threshold_optimal (gain select other : X → ℝ) (t : ℝ)
    (hw : ∀ x, 0 ≤ other x ∧ other x ≤ 1)
    (below : ∀ x, gain x < t → select x = 0)
    (above : ∀ x, t < gain x → select x = 1)
    (his : Integrable select μ) (hiw : Integrable other μ)
    (hsg : Integrable (fun x => select x * gain x) μ)
    (hwg : Integrable (fun x => other x * gain x) μ)
    (mass : (∫ x, select x ∂μ) = ∫ x, other x ∂μ) :
    (∫ x, other x * gain x ∂μ) ≤ ∫ x, select x * gain x ∂μ := by
  have point (x : X) :
      other x * gain x - other x * t ≤ select x * gain x - select x * t := by
    rcases lt_trichotomy (gain x) t with h | h | h
    · rw [below x h]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hw x).1 (sub_nonpos.mpr h.le)]
    · simp [h]
    · rw [above x h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw x).2) (sub_nonneg.mpr h.le)]
  have h := integral_mono (hwg.sub (hiw.mul_const t)) (hsg.sub (his.mul_const t)) point
  change (∫ x, other x * gain x - other x * t ∂μ) ≤
    (∫ x, select x * gain x - select x * t ∂μ) at h
  rw [integral_sub hwg (hiw.mul_const t), integral_sub hsg (his.mul_const t),
    integral_mul_const, integral_mul_const, mass] at h
  linarith

/-- A lower certificate compares every destination, and is tight for the chosen
one. This inequality is pointwise and applies to any finite collection of sites. -/
theorem dual_point {ι : Type*} [Fintype ι] (cost potential weight : ι → ℝ) (m : ℝ)
    (bound : ∀ j, m ≤ cost j - potential j) (hw : ∀ j, 0 ≤ weight j)
    (mass : ∑ j, weight j = 1) :
    m + (∑ j, weight j*potential j) ≤ ∑ j, weight j*cost j := by
  have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hw j))
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul] at h
  linarith

/-- With the triangle normalized to area 1/2, the origin cell mass is 2u²
and integration of the largest coordinate over its square contributes 4u³/3. -/
theorem right_triangle_value (u : ℝ) (hu : 0 < u) (mass : 2*u^2=1/3) :
    (1/3:ℝ) + 2/3 - 2*(1/2-4*u^3/3) = 2*Real.sqrt 6/27 := by
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hpos := Real.sqrt_nonneg (6:ℝ)
  have hs : 6*u = Real.sqrt 6 := by
    have factor : (6*u-Real.sqrt 6)*(6*u+Real.sqrt 6) = 0 := by nlinarith
    rcases mul_eq_zero.mp factor with h | h <;> linarith
  have cube : u^3 = u/6 := by nlinarith [congrArg (fun z : ℝ => u*z) mass]
  rw [cube, ← hs]
  ring

end SimplexVertexTransport
#print axioms SimplexVertexTransport.threshold_optimal
#print axioms SimplexVertexTransport.dual_point
#print axioms SimplexVertexTransport.right_triangle_value
