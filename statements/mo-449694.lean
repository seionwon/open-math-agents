import Mathlib

/-!
# Canonical path bounds for countably infinite continuous-time Markov chains
Source: https://mathoverflow.net/questions/449694
Credit: @seionwon

Anderson, Cappelletti, Fan and Kim, SIAM Journal on Applied Dynamical Systems (2025),
https://doi.org/10.1137/24M1665933, §2.4, equations (58)–(59), gives the
countable continuous-time congestion criterion. Here both orientations are
summed. Thus each of the double sums in the inequality is twice its usual
variance or Dirichlet-form normalization. Rates may depend on the state,
and the extended nonnegative sums allow an infinite energy.

The concrete birth–death example on the natural numbers has birth rates
λ(k+1), death rates μk, and geometric stationary law with ratio ρ=λ/μ.
The monotone, unit-length paths yield the same finite congestion 1/(μ−λ)
at every edge. The observable k attains that Poincaré ratio.
-/

open scoped ENNReal Classical
open Finset

namespace OMA.S_mo_449694

inductive Walk {α : Type*} : α → α → List (α × α) → Prop
  | nil (x : α) : Walk x x []
  | cons {x z y : α} {es : List (α × α)} (rest : Walk z y es) : Walk x y ((x,z)::es)

noncomputable def squaredJump (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x^2)

noncomputable def load {α : Type*} (π : α → ℝ≥0∞) (paths : α → α → List (α × α))
    (e : α × α) : ℝ≥0∞ :=
  ∑' x, ∑' y, π x * π y * ((paths x y).length : ℝ≥0∞) * ((paths x y).count e : ℝ≥0∞)

noncomputable def mass (ρ : ℝ) (i : ℕ) : ℝ := (1-ρ)*ρ^i

noncomputable def lineLoad (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ∑' d : ℕ, mass ρ i * mass ρ (k+1+d) * ((k:ℝ)+1+d-i)

theorem main :
    (∀ (α : Type) [Countable α] (π : α → ℝ≥0∞) (q : α → α → ℝ≥0∞)
       (paths : α → α → List (α × α)) (C : ℝ≥0∞),
       (∑' x, π x) = 1 → C < ∞ → (∀ x y, Walk x y (paths x y)) →
       (∀ e : α × α, load π paths e ≤ C * (π e.1 * q e.1 e.2)) → ∀ f : α → ℝ,
         (∑' x, ∑' y, π x * π y * squaredJump (f y - f x)) ≤
           C * ∑' e : α × α, (π e.1 * q e.1 e.2) * squaredJump (f e.2 - f e.1)) ∧
    (∀ birth death : ℝ, 0 < birth → birth < death →
      let ρ := birth/death
      (∑' i : ℕ, mass ρ i) = 1 ∧
      (∑' k : ℕ, mass ρ k * k) = ρ/(1-ρ) ∧
      (∀ k : ℕ, mass ρ k * (birth*(k+1)) = mass ρ (k+1) * (death*(k+1))) ∧
      (∀ k : ℕ, lineLoad ρ k / (mass ρ k * (birth*(k+1))) = 1/(death-birth)) ∧
      (∑' k : ℕ, mass ρ k * ((k:ℝ) - ρ/(1-ρ))^2) =
        (1/(death-birth)) * (∑' k : ℕ, mass ρ k * (birth*(k+1)))) := by
  sorry

end OMA.S_mo_449694
