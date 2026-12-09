import Mathlib

/-!
# Preconditioning shifted graph Laplacians in factored form

Source: https://mathoverflow.net/questions/143288
Credit: @seionwon

The first estimate transfers a spectral sparsifier to the shifted system used
in shift-and-invert iteration. The second construction uses the given factors
`D - S B Sᵀ`. After diagonal scaling it corrects any selected eigenmodes. The
inverse is a diagonal solve with a rank-limited update. The full preconditioned
eigenvalue relation specifies which remaining modes control convergence.
-/

open Matrix
noncomputable section
namespace OMA.S_mo_143288

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def energy {n : ℕ} (M : Square n) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

def shift {n : ℕ} (M : Square n) (c : ℝ) : Square n := M + c • (1 : Square n)

def lap {n m : ℕ} (d : Fin n → ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (B : Square m) : Square n :=
  diagonal d - S * B * Sᵀ

def scale {n : ℕ} (d : Fin n → ℝ) (c : ℝ) : Square n := diagonal (fun i => (Real.sqrt (d i + c))⁻¹)

def normalized {n m : ℕ} (d : Fin n → ℝ) (c : ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (B : Square m) : Square n :=
  scale d c * (S * B * Sᵀ) * scale d c

def correction {n : ℕ} (keep : Finset (Fin n)) (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ keep then θ i / (1 - θ i) else 0

def inverseAction {n : ℕ} (T U : Square n) (keep : Finset (Fin n)) (θ : Fin n → ℝ) : Square n :=
  T * (1 + U * diagonal (correction keep θ) * Uᵀ) * T

def correctedSpectrum {n : ℕ} (keep : Finset (Fin n)) (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ keep then 1 else 1 - θ i

theorem main :
    (∀ (n : ℕ) (L H : Square n) (c a b : ℝ), 0 < c → 0 < a → a ≤ 1 → 1 ≤ b → H.PosSemidef →
      (∀ x, a * energy H x ≤ energy L x ∧ energy L x ≤ b * energy H x) →
      (shift H c).PosDef ∧ ∀ x, a * energy (shift H c) x ≤ energy (shift L c) x ∧
        energy (shift L c) x ≤ b * energy (shift H c) x) ∧
    (∀ (n m : ℕ) (d : Fin n → ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (B : Square m) (c : ℝ),
      0 < c → (∀ i, 0 ≤ d i) → B.IsHermitian →
      (∃ (U : Square n) (θ : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
        normalized d c S B * U = U * diagonal θ) ∧
      (∀ (U : Square n) (θ : Fin n → ℝ) (keep : Finset (Fin n)),
        Uᵀ * U = 1 → normalized d c S B * U = U * diagonal θ →
        (∀ i ∈ keep, θ i ≠ 1) →
        inverseAction (scale d c) U keep θ * shift (lap d S B) c * (scale d c * U) =
          (scale d c * U) * diagonal (correctedSpectrum keep θ))) := by
  sorry

end OMA.S_mo_143288
