import Mathlib

namespace FrobeniusColumns
open Real

/-- With a nilpotent coupling, the two coordinates are r log(r)/2 and 1/r. -/
noncomputable def y₁ (r : ℝ) := r*log r/2
noncomputable def dy₁ (r : ℝ) := (log r+1)/2
noncomputable def y₂ (r : ℝ) := r⁻¹
noncomputable def dy₂ (r : ℝ) := -(r^2)⁻¹

theorem exact_example (r : ℝ) (hr : 0 < r) :
    HasDerivAt y₁ (dy₁ r) r ∧ HasDerivAt y₂ (dy₂ r) r ∧
    HasDerivAt dy₁ (-dy₁ r/r + y₁ r/r^2 + y₂ r) r ∧
    HasDerivAt dy₂ (-dy₂ r/r + y₂ r/r^2) r := by
  have h := Real.hasDerivAt_log hr.ne'
  have hi := (hasDerivAt_id r).inv hr.ne'
  refine ⟨?_,?_,?_,?_⟩
  · apply (((hasDerivAt_id r).mul h).div_const 2).congr_deriv
    dsimp [dy₁]
    field_simp
  · apply hi.congr_deriv
    dsimp [dy₂]
    ring
  · apply ((h.add_const 1).div_const 2).congr_deriv
    dsimp [dy₁, y₁, y₂]
    field_simp
    ring
  · apply (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg).congr_deriv
    dsimp [dy₂, y₂]
    field_simp
    ring

/-- Radial change of variables for a general vector-valued solution, checked
one coordinate at a time. f and g are the coordinate and its derivative;
h is the corresponding coordinate of the forcing A Y. -/
theorem radial_change {r h : ℝ} (hr : 0 < r) (f g : ℝ → ℝ)
    (hf : HasDerivAt f (g r) r) (hg : HasDerivAt g (-g r/r+f r/r^2+h) r) :
    HasDerivAt (fun t => t*(f t-t*g t)/2) (-r^2*h/2) r ∧
    HasDerivAt (fun t => (f t/t+g t)/2) (h/2) r := by
  constructor
  · apply (((hasDerivAt_id r).mul (hf.sub ((hasDerivAt_id r).mul hg))).div_const 2).congr_deriv
    dsimp
    field_simp
    ring
  · apply (((hf.div (hasDerivAt_id r) hr.ne').add hg).div_const 2).congr_deriv
    dsimp
    field_simp
    ring

end FrobeniusColumns
