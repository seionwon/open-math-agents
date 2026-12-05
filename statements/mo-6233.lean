import Mathlib

/-! Order statistics for a point sampled with normalized surface measure on
the real Euclidean unit sphere. Source: https://mathoverflow.net/questions/6233
Credit: @seionwon -/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise
noncomputable section

namespace OMA.S_mo_6233

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitSphere (n : ℕ) := sphere (0 : Vec n) 1

/-- Number of coordinates whose squared magnitude exceeds the squared cutoff. -/
def above {n : ℕ} (a : ℝ) (f : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i => a < f i).card

/-- The ith largest magnitude is at most x when fewer than i coordinates exceed x. -/
def sphericalCDF (n k : ℕ) (x : ℝ) : ℝ :=
  let σ := (volume : Measure (Vec n)).toSphere
  σ.real {u : UnitSphere n | above (x^2) (fun i => ((u : Vec n) i)^2) < k} / σ.real univ

/-- Upper corner and mesh size of the integer box indexed by z at resolution m+1. -/
def corner {n : ℕ} (m : ℕ) (z : Fin n → ℤ) (i : Fin n) : ℝ :=
  ((z i : ℝ)+1)/(m+1 : ℕ)

def mesh (m : ℕ) : ℝ := 1/(m+1 : ℕ)

def upperEnergy {n : ℕ} (m : ℕ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, (|corner m z i|+mesh m)^2

def lowerEnergy {n : ℕ} (m : ℕ) (z : Fin n → ℤ) (i : Fin n) : ℝ :=
  (max 0 (|corner m z i|-mesh m))^2

/-- Explicit integer-grid mass. A contributing box has every |z_i+1|<m+1.
At rational squared cutoffs its membership tests use rational arithmetic. -/
def gridMass (n k : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (∑' z : Fin n → ℤ, if upperEnergy m z < 1 ∧
      k ≤ above (x^2*upperEnergy m z) (lowerEnergy m z) then
      (1 : ℝ≥0∞)/(m+1 : ℕ)^n else 0).toReal

/-- The cumulative distribution of the kth largest coordinate magnitude is the
limit of explicit finite integer-grid counts for every rank and threshold. -/
theorem main : ∀ (n k : ℕ), 0 < n → 1 ≤ k → k ≤ n →
    ∀ (x : ℝ), x ∈ Icc (0:ℝ) 1 →
    Tendsto (fun m => 1 - gridMass n k x m / gridMass n 0 x m) atTop
      (𝓝 (sphericalCDF n k x)) := by
  sorry

end OMA.S_mo_6233
