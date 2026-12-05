import Mathlib

/-!
# Exact Wigner spacings in finite matrix and particle ensembles
Source: https://mathoverflow.net/questions/182477
Credit: @seionwon

Take cumulative positive gaps as the positions of a pinned chain. Its
nearest-neighbour potential is πs²/4-log(s), in units of temperature.
An orthogonal conjugate of the diagonal matrix of the same positions has
these eigenvalues. The joint survival formula determines every spacing
in every dimension. The stationary empty-window transform is the
integrated Palm spacing survival divided by the mean spacing, here one.
-/
namespace OMA.S_mo_182477
open Matrix Polynomial MeasureTheory ProbabilityTheory Set Finset Real
noncomputable section

def gap (x : ℝ) := Real.sqrt (4*x/π)
def level {n : ℕ} (x : Fin n → ℝ) (j : Fin (n+1)) :=
  ∑ i, if i.val < j.val then gap (x i) else 0
def ensemble {n : ℕ} (x : Fin n → ℝ) (Q : (Matrix (Fin (n+1)) (Fin (n+1)) ℝ)ˣ) :=
  Q.val * Matrix.diagonal (level x) * Q.val⁻¹
def draws (n : ℕ) := Measure.pi fun _ : Fin n => expMeasure 1
def survival (s : ℝ) := Real.exp (-(π/4)*s^2)
def wigner (s : ℝ) := (π/2)*s*survival s
def void (s : ℝ) := ∫ t in Ioi s, (expMeasure 1).real {x : ℝ | t<gap x}

theorem main :
    (∀ n : ℕ, ∀ x : Fin n → ℝ, ∀ Q : (Matrix (Fin (n+1)) (Fin (n+1)) ℝ)ˣ,
      (ensemble x Q).charpoly = ∏ j, (X-C (level x j)) ∧
      (Q.val⁻¹ = Q.val.transpose → (ensemble x Q).transpose = ensemble x Q) ∧
      Monotone (level x) ∧ ∀ i : Fin n, level x i.succ-level x i.castSucc = gap (x i)) ∧
    (∀ n : ℕ, ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) →
      (draws n).real {x | ∀ i : Fin n, u i < level x i.succ-level x i.castSucc} =
      ∏ i, survival (u i)) ∧
    void 0 = 1 ∧
    (∀ s : ℝ, 0 ≤ s → void s = 1 - ∫ t in (0:ℝ)..s, survival t) ∧
    (∀ s : ℝ, 0 < s → HasDerivAt void (-survival s) s ∧ HasDerivAt (deriv void) (wigner s) s) := by
  sorry

end
end OMA.S_mo_182477
