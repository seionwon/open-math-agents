import Mathlib

/-!
# A finite-sample confidence interval for a logistic location with Gaussian noise
Source: https://mathoverflow.net/questions/256536
Credit: @seionwon

Each independent observation is u + s log(U/(1−U)) + Z, where U is uniform
on [0,1] and Z is an independent centered Gaussian with unknown variance.
The endpoint values of the quantile on the two null boundary points are
immaterial. Invert the two one-sided sign-randomization tests of the sample
mean. With k rejected sign assignments per tail, coverage is at least
1−2k/2ⁿ. The closed interval is obtained from the kth smallest and kth
largest nonempty subset means, with k=0 giving the whole line. Counting
ties on both sides preserves the stated coverage. This supplies a
finite-sample alternative to the approximate Student interval in the source.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

namespace OMA.S_mo_256536

abbrev Seed := unitInterval × ℝ

noncomputable def seedLaw (n : ℕ) (v : ℝ≥0) : Measure (Fin n → Seed) :=
  Measure.pi fun _ => (volume : Measure unitInterval).prod (gaussianReal 0 v)

noncomputable def error (s : ℝ) (z : Seed) : ℝ :=
  s*Real.log ((z.1:ℝ)/(1-(z.1:ℝ))) + z.2

noncomputable def observations {n : ℕ} (u s : ℝ) (z : Fin n → Seed) (i : Fin n) : ℝ :=
  u + error s (z i)

noncomputable def subsum {n : ℕ} (x : Fin n → ℝ) (u : ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, (x i-u)

noncomputable def subsetMean {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∑ i ∈ A, x i)/A.card

noncomputable def interval {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Set ℝ :=
  {u | k < (univ.filter (fun A : Finset (Fin n) => subsum x u A ≤ 0)).card ∧
       k < (univ.filter (fun A : Finset (Fin n) => 0 ≤ subsum x u A)).card}

theorem main :
    (∀ (n k : ℕ) (x : Fin n → ℝ) (u : ℝ), u ∈ interval k x ↔
      k ≤ (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ subsetMean x A ≤ u)).card ∧
      k ≤ (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ u ≤ subsetMean x A)).card) ∧
    (∀ (n k : ℕ) (u s : ℝ) (v : ℝ≥0), 0 < s →
      ((2^n - 2*k : ℕ) : ℝ≥0∞) ≤ (2:ℝ≥0∞)^n *
        seedLaw n v {z | u ∈ interval k (observations u s z)}) := by
  sorry

end OMA.S_mo_256536
