import Mathlib

/-! Scalar certificates for two-block Ritz preconditioning. The variables s,t
are the norms of the two orthogonal projections, and eps bounds the norm of the
off-diagonal block. The determinant conditions avoid square roots in certificates. -/

namespace RitzBlockBounds

theorem quadratic_lower (a ell eps s t : ℝ) (h : ell < 1)
    (det : eps ^ 2 ≤ (1 - ell) * (a - ell)) :
    ell * (s ^ 2 + t ^ 2) ≤ s ^ 2 - 2 * eps * s * t + a * t ^ 2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  calc
    0 ≤ ((1 - ell) * s - eps * t) ^ 2 + ((1 - ell) * (a - ell) - eps ^ 2) * t ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg _))
    _ = (1 - ell) * (s ^ 2 - 2 * eps * s * t + a * t ^ 2 - ell * (s ^ 2 + t ^ 2)) := by ring

theorem quadratic_upper (b upper eps s t : ℝ) (h : 1 < upper)
    (det : eps ^ 2 ≤ (upper - 1) * (upper - b)) :
    s ^ 2 + 2 * eps * s * t + b * t ^ 2 ≤ upper * (s ^ 2 + t ^ 2) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  calc
    0 ≤ ((upper - 1) * s - eps * t) ^ 2 + ((upper - 1) * (upper - b) - eps ^ 2) * t ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg _))
    _ = (upper - 1) * (upper * (s ^ 2 + t ^ 2) - (s ^ 2 + 2 * eps * s * t + b * t ^ 2)) := by ring

end RitzBlockBounds
