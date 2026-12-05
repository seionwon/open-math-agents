import Mathlib

/-!
# Asymptotic behaviour of a coupled regular-singular ODE

Source: https://mathoverflow.net/questions/359966
Credit: @seionwon

For the displayed constant-matrix model this describes all solutions, locally
at zero, without an assumption about the relative sizes of their coordinates.
The first component of the trajectory is Y and the second is Y'.
-/
namespace OMA.S_mo_359966
open Filter Set
open scoped Topology
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Phase (n : ℕ) := V n × V n
abbrev Operator (n : ℕ) := V n →L[ℝ] V n

def field {n : ℕ} (A : Operator n) (r : ℝ) : Phase n →L[ℝ] Phase n :=
  let p := ContinuousLinearMap.fst ℝ (V n) (V n)
  let q := ContinuousLinearMap.snd ℝ (V n) (V n)
  q.prod ((r^2)⁻¹ • p - r⁻¹ • q + A.comp p)

def Solves {n : ℕ} (A : Operator n) (R : ℝ) (Y : ℝ → Phase n) : Prop :=
  ∀ r ∈ Ioo 0 R, HasDerivAt Y (field A r (Y r)) r

/-- Y = v/r + (Av/2) r log r + b r + o(r), with vector-valued error. -/
def Expansion {n : ℕ} (A : Operator n) (Y : ℝ → Phase n) (p : Phase n) : Prop :=
  Tendsto (fun r : ℝ => r • (Y r).1) (𝓝[>] 0) (𝓝 p.1) ∧
  Tendsto (fun r : ℝ => r⁻¹ • ((Y r).1 - r⁻¹ • p.1) - (Real.log r/2) • A p.1)
    (𝓝[>] 0) (𝓝 p.2)

/-- Coefficients of the regular Frobenius series with leading term r. -/
def a : ℕ → ℝ
  | 0 => 1
  | k+1 => a k / (4*(k+1:ℕ)*(k+2:ℕ))

/-- Coefficients of the nonlogarithmic correction of the singular column. -/
def c : ℕ → ℝ
  | 0 => 0
  | k+1 => (c k - (2*(k+1:ℕ)+1)*a (k+1)) / (4*(k+1:ℕ)*(k+2:ℕ))

def tailR {n} (A : Operator n) (r : ℝ) : Operator n :=
  ∑' k : ℕ, (a (k+1) * r^(2*k)) • A^(k+1)

def tailS {n} (A : Operator n) (r : ℝ) : Operator n :=
  ∑' k : ℕ, (c (k+1) * r^(2*k)) • A^(k+2)

def regular {n} (A : Operator n) (r : ℝ) : Operator n :=
  r • ContinuousLinearMap.id ℝ (V n) + r^3 • tailR A r

def singular {n} (A : Operator n) (r : ℝ) : Operator n :=
  r⁻¹ • ContinuousLinearMap.id ℝ (V n) +
    (Real.log r/2) • (regular A r).comp A + r^3 • tailS A r

def jet {n} (F : ℝ → Operator n) (r : ℝ) : V n →L[ℝ] Phase n :=
  (F r).prod (deriv F r)

def family {n} (A : Operator n) (r : ℝ) : Phase n →L[ℝ] Phase n :=
  (jet (singular A) r).comp (ContinuousLinearMap.fst ℝ (V n) (V n)) +
    (jet (regular A) r).comp (ContinuousLinearMap.snd ℝ (V n) (V n))

def err {n} (A : Operator n) (p : Phase n) (r : ℝ) : V n :=
  r^2 • (tailR A r p.2 + tailS A r p.1) +
  (r^2 * Real.log r / 2) • tailR A r (A p.1)

theorem main : ∀ (n : ℕ) (A : Operator n) (R : ℝ), 0 < R →
    (∀ Y, Solves A R Y → ∃! p, Expansion A Y p) ∧
    (∀ p, ∃ Y, Solves A R Y ∧ Expansion A Y p) := by
  sorry

end
end OMA.S_mo_359966
