import Mathlib

/-!
# Conductance of a rejected random coordinate update on the unit cube

Source: https://mathoverflow.net/questions/125849
Credit: @seionwon

The explicit update in the question uses the selected coordinate's own value
divided by n−1 and adds uniform noise on [−ε,ε]. Rejection fixes the whole
point. The displayed numerator integrates over Lebesgue measure. The usual
stationary conductance integrates over the stationary measure. Both use the
strict mass constraint from the source. The estimates for small noise draw
on the project's analysis by @davidNbreslauer. For noise at least one the
chain is a lazy uniform coordinate refresh and the common value is exact.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_125849

abbrev State (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (State n) := Set.pi Set.univ fun _ => Set.Icc 0 1

noncomputable def cubeVolume (n : ℕ) : Measure (State n) :=
  Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Icc 0 1)

noncomputable def update {n : ℕ} (x : State n) (i : Fin n) (t : ℝ) : State n :=
  let y := x i / ((n : ℝ) - 1) + t
  if y ∈ Set.Icc 0 1 then Function.update x i y else x

noncomputable def noise (ε : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (-ε) ε)

noncomputable def transition {n : ℕ} (ε : ℝ) (x : State n) (A : Set (State n)) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, noise ε ((update x i) ⁻¹' A)

def stationary {n : ℕ} (ε : ℝ) (π : Measure (State n)) : Prop :=
  IsProbabilityMeasure π ∧ π (cube n) = 1 ∧
    ∀ A : Set (State n), MeasurableSet A → (∫⁻ x, transition ε x A ∂π) = π A

noncomputable def conductance {n : ℕ} (ε : ℝ) (π reference : Measure (State n)) : ℝ≥0∞ :=
  ⨅ A : Set (State n), ⨅ (_ : MeasurableSet A ∧ 0 < π A ∧ π A < 1 / 2),
    (∫⁻ x in A, transition ε x Aᶜ ∂reference) / π A

/-- Quantitative lower and upper bounds for every dimension in which the
    update is defined and every positive noise radius. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
      (∃! π : Measure (State n), stationary ε π) ∧
      ∀ π : Measure (State n), stationary ε π →
        let φ := conductance ε π π
        let φdx := conductance ε π (cubeVolume n)
        let e := ENNReal.ofReal ε
        (1 ≤ ε → π = cubeVolume n ∧ φ = 1 / (4 * n * e) ∧ φdx = φ) ∧
        (ε ≤ 1 → 3 ≤ n →
          1 / (8 * n : ℝ≥0∞) ≤ φ ∧ φ ≤ 1 / n ∧
          e^n / (8 * n) ≤ φdx ∧ φdx ≤ 8 * e^n / n) ∧
        (ε ≤ 1 → n = 2 → π = cubeVolume n ∧ e / 512 ≤ φ ∧ φ ≤ e ∧ φdx = φ) := by
  sorry

end OMA.S_mo_125849
