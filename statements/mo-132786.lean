import Mathlib

/-! Simultaneously testing an unknown split into two intercepts with a shared
slope, under Gaussian simple linear regression. Source: https://mathoverflow.net/questions/132786.
Credit: @seionwon -/

open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OMA.S_mo_132786

abbrev Data (n : ℕ) := Fin n → ℝ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def residual {n : ℕ} (x y : Data n) (b : ℝ) (i : Fin n) := y i-b*x i

def crossingSlopes {n : ℕ} (x y : Data n) : Finset ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun p => (y p.1-y p.2)/(x p.1-x p.2)

def samples (c : Finset ℝ) : Finset ℝ :=
  {0} ∪ c ∪ c.image (fun v => v-1) ∪ c.image (fun v => v+1) ∪
    (c ×ˢ c).image (fun p => (p.1+p.2)/2)

def candidates {n : ℕ} (x y : Data n) : Finset (Finset (Fin n)) :=
  {∅} ∪ ((samples (crossingSlopes x y)) ×ˢ (Finset.univ : Finset (Fin n))).image
    (fun p => Finset.univ.filter fun i => residual x y p.1 i ≤ residual x y p.1 p.2)

def loss {n : ℕ} (x y : Data n) (s : Finset (Fin n)) (a d b : ℝ) : ℝ :=
  ∑ i, (residual x y b i - if i ∈ s then a else d)^2

def allFit {n : ℕ} (x y : Data n) : ℝ≥0∞ :=
  ⨅ (s : Finset (Fin n)) (a : ℝ) (d : ℝ) (b : ℝ), ENNReal.ofReal (loss x y s a d b)

def scanFit {n : ℕ} (x y : Data n) : ℝ≥0∞ :=
  ⨅ (s : ↥(candidates x y)) (a : ℝ) (d : ℝ) (b : ℝ), ENNReal.ofReal (loss x y s a d b)

def groupMean {n : ℕ} (s : Finset (Fin n)) (z : Data n) : ℝ :=
  (∑ i ∈ s, z i) / s.card

def centered {n : ℕ} (s : Finset (Fin n)) (z : Data n) (i : Fin n) : ℝ :=
  z i - groupMean s z

def groupCross {n : ℕ} (s : Finset (Fin n)) (x y : Data n) : ℝ :=
  ∑ i ∈ s, centered s x i * centered s y i

def withinCross {n : ℕ} (s : Finset (Fin n)) (x y : Data n) : ℝ :=
  groupCross s x y + groupCross sᶜ x y

/-- Least squares for one split. Lean's real division by zero selects slope
zero when both groups have constant design. Empty groups have mean zero. -/
def fittedLoss {n : ℕ} (s : Finset (Fin n)) (x y : Data n) : ℝ :=
  let b := withinCross s x y / withinCross s x x
  loss x y s (groupMean s y - b*groupMean s x) (groupMean sᶜ y - b*groupMean sᶜ x) b

def finiteScan {n : ℕ} (x y : Data n) : ℝ≥0∞ :=
  ⨅ s : ↥(candidates x y), ENNReal.ofReal (fittedLoss s.val x y)

def ones (n : ℕ) : E n := WithLp.toLp 2 (fun _ => 1)
def nuisance {n : ℕ} (x : E n) : Submodule ℝ (E n) := Submodule.span ℝ {ones n,x}

def standardized {n : ℕ} (x y : E n) : E n :=
  let r := y - (nuisance x).starProjection y
  ‖r‖⁻¹ • r

def discrepancy {n : ℕ} (x y : E n) : ℝ≥0∞ :=
  allFit (WithLp.ofLp x) (WithLp.ofLp (standardized x y))

def lowerRank {m : ℕ} (v : Fin m → ℝ≥0∞) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i => v i ≤ v j).card

/-- The first entry is the observed null response. All remaining entries
are independent standard Gaussian simulations at the same fixed design. -/
def testScores {n B : ℕ} (x : E n) (a b σ : ℝ) (z : Fin (B+1) → E n) (i : Fin (B+1)) :
    ℝ≥0∞ := discrepancy x (if i=0 then a • ones n+b • x+σ • z i else z i)

def nullDraws (n B : ℕ) := Measure.pi (fun _ : Fin (B+1) => stdGaussian (E n))

/-- A polynomial-size scan computes the optimum over every split and the
resulting Gaussian Monte Carlo test controls the global rejection probability. -/
theorem main : ∀ (n B : ℕ) (x y : E n) (a b σ : ℝ) (r : ℕ), 0 < σ →
    (candidates (WithLp.ofLp x) (WithLp.ofLp y)).card ≤ 1+(1+3*n^2+n^4)*n ∧
    finiteScan (WithLp.ofLp x) (WithLp.ofLp y) = allFit (WithLp.ofLp x) (WithLp.ofLp y) ∧
    ((B+1 : ℕ) : ℝ≥0∞) * (nullDraws n B)
      {z | lowerRank (testScores x a b σ z) 0 ≤ r} ≤ r := by
  sorry

end OMA.S_mo_132786
