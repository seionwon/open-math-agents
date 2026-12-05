import Mathlib

/-! Occupation and excursion moments for the turning walk in a line
arrangement, after fixing its incidence-state transition matrix. -/

namespace LineEscapeIdentities

open Matrix
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- The incoming probability deficit injects the same expected number of
visits into every state, for any transient doubly substochastic kernel. -/
theorem boundary_occupation (P F : Matrix S S ℚ) (h : (1-P)*F = 1) :
    ((fun _ : S => (1:ℚ)) ᵥ* (1-P)) ᵥ* F = fun _ => 1 := by
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

/-- Boundary-injected walks have mean length |S|/D, where D is total
injection mass. This equation retains the unnormalised injection. -/
theorem first_moment (P F : Matrix S S ℚ) (h : (1-P)*F = 1) :
    (fun _ : S => (1:ℚ)) ᵥ* (1-P) ⬝ᵥ (F *ᵥ (fun _ => 1)) = Fintype.card S := by
  rw [Matrix.dotProduct_mulVec, boundary_occupation P F h]
  simp [dotProduct]

/-- A point chosen uniformly in the incidence states sees the length-biased
residual excursion; its mean is determined by the entrance second moment. -/
theorem second_moment (P F : Matrix S S ℚ) (h : (1-P)*F = 1) :
    let one := fun _ : S => (1:ℚ)
    let tau := F *ᵥ one
    let delta := one ᵥ* (1-P)
    delta ⬝ᵥ (2 • (F *ᵥ tau) - tau) = 2*(∑ s, tau s)-Fintype.card S := by
  dsimp only
  rw [dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec,
      boundary_occupation P F h, first_moment P F h]
  simp [dotProduct, two_smul, two_mul]

/-- Sinusoidal modes on each length-(n-1) path diagonalize its symmetric
nearest-neighbor averaging operator with Dirichlet endpoint values. -/
theorem path_mode (k θ : ℝ) :
    (Real.sin ((k-1)*θ) + Real.sin ((k+1)*θ))/2 =
       Real.cos θ * Real.sin (k*θ) := by
  rw [sub_mul,add_mul,one_mul,Real.sin_sub,Real.sin_add]
  ring

end LineEscapeIdentities
#print axioms LineEscapeIdentities.first_moment
#print axioms LineEscapeIdentities.second_moment
