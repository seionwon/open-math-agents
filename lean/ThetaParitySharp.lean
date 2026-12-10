import Mathlib

/-!
# Integer energy of a path to the antipodal marked residue

For a fixed horizon the integer Gaussian weights are powers of a single
variable. These lemmas locate the first possible power and characterize
every minimizing path, including a path that stops at an earlier visit.
-/

namespace ThetaParitySharp
open Finset
variable {ι : Type*} [Fintype ι]

theorem integer_gap_nonnegative (x h : ℤ) : 0 ≤ (x-h)*(x-h-1) := by
  by_cases H : x ≤ h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem energy_identity (x : ι → ℤ) (h : ℤ) :
    (∑ i, x i ^ 2) - ((2*h+1)*(∑ i, x i) - Fintype.card ι*h*(h+1)) =
      ∑ i, (x i-h)*(x i-h-1) := by
  simp only [show ∀ i, (x i-h)*(x i-h-1) = x i^2 - (2*h+1)*x i+h*(h+1) by
    intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem energy_ge (x : ι → ℤ) (h : ℤ) :
    (2*h+1)*(∑ i, x i) - Fintype.card ι*h*(h+1) ≤ ∑ i, x i^2 := by
  have H := energy_identity x h
  have H' := Finset.sum_nonneg (s := (univ : Finset ι))
    (fun i _ => integer_gap_nonnegative (x i) h)
  omega

theorem energy_eq_iff (x : ι → ℤ) (h : ℤ) :
    (∑ i, x i^2) = (2*h+1)*(∑ i, x i) - Fintype.card ι*h*(h+1) ↔
      ∀ i, x i = h ∨ x i = h+1 := by
  rw [← sub_eq_zero, energy_identity]
  constructor
  · intro H i
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (univ : Finset ι)) => integer_gap_nonnegative (x j) h)).mp H i (mem_univ i)
    rcases mul_eq_zero.mp each with H | H
    · left; omega
    · right; omega
  · intro H
    exact Finset.sum_eq_zero fun i _ => by rcases H i with hi | hi <;> rw [hi] <;> ring

theorem marked_lift (m k : ℤ) (hm : 0 < m) :
    m ≤ |m + (2*m+1)*k| ∧ (|m + (2*m+1)*k| = m ↔ k = 0) := by
  rcases lt_trichotomy k 0 with h | h | h
  · have H := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ 2*m+1 by omega)
    rw [abs_of_nonpos (by linarith : m+(2*m+1)*k ≤ 0)]
    constructor <;> omega
  · subst k; simp [abs_of_pos hm]
  · have H := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*m+1 by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ m+(2*m+1)*k)]
    constructor <;> omega

theorem balanced_energy (t h r : ℤ) :
    (2*h+1)*(t*h+r) - t*h*(h+1) = (t-r)*h^2+r*(h+1)^2 := by ring

/-- The chosen indices can be the first t time steps. Reflection replaces a
negative lift by its positive distance while preserving its energy. -/
theorem hitting_energy [DecidableEq ι] (x : ι → ℤ) (s : Finset ι)
    (m k h : ℤ) (hm : 0 < m) (hh : 0 ≤ h)
    (hit : ∑ i ∈ s, x i = m + (2*m+1)*k) :
    (2*h+1)*m - Fintype.card ι*h*(h+1) ≤ ∑ i, x i^2 := by
  classical
  let y : ι → ℤ := fun i => if i ∈ s then
    (if 0 ≤ m+(2*m+1)*k then x i else -x i) else 0
  have mass : ∑ i, y i = |m+(2*m+1)*k| := by
    by_cases H : 0 ≤ m+(2*m+1)*k
    · simp [y, H, Finset.sum_ite_mem, hit, abs_of_nonneg H]
    · simp [y, H, Finset.sum_ite_mem, Finset.sum_neg_distrib, hit, abs_of_neg (lt_of_not_ge H)]
  have cost : (∑ i, y i^2) ≤ ∑ i, x i^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s
    · by_cases H : 0 ≤ m+(2*m+1)*k <;> simp [y, hi, H]
    · simpa [y, hi] using (sq_nonneg (x i))
  have A := energy_ge y h
  rw [mass] at A
  have B := mul_le_mul_of_nonneg_left (marked_lift m k hm).1 (show 0 ≤ 2*h+1 by omega)
  omega

/-- The least possible exponent is reached only in the positive nearest lift.
When h is positive every time is used; when h=0 the zero and unit increments
are the remaining degeneracy. -/
theorem hitting_minimizers [DecidableEq ι] (x : ι → ℤ) (s : Finset ι)
    (m k h : ℤ) (hm : 0 < m) (hh : 0 ≤ h)
    (hit : ∑ i ∈ s, x i = m + (2*m+1)*k)
    (opt : ∑ i, x i^2 = (2*h+1)*m - Fintype.card ι*h*(h+1)) :
    k = 0 ∧ (∀ i ∉ s, x i = 0) ∧
      (∀ i, (if i ∈ s then x i else 0) = h ∨ (if i ∈ s then x i else 0) = h+1) := by
  classical
  let y : ι → ℤ := fun i => if i ∈ s then x i else 0
  have sm : ∑ i, y i = m+(2*m+1)*k := by simp [y, Finset.sum_ite_mem, hit]
  have sy : ∑ i, y i^2 ≤ ∑ i, x i^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [y, hi, sq_nonneg]
  have sn : (∑ i, (-y i)^2) = ∑ i, y i^2 := by simp
  have bound : (2*h+1)*|m+(2*m+1)*k| - Fintype.card ι*h*(h+1) ≤ ∑ i, y i^2 := by
    by_cases H : 0 ≤ m+(2*m+1)*k
    · simpa [sm, abs_of_nonneg H] using energy_ge y h
    · have B := energy_ge (fun i => -y i) h
      rw [Finset.sum_neg_distrib, sn, sm] at B
      simpa [abs_of_neg (lt_of_not_ge H)] using B
  have absle : |m+(2*m+1)*k| ≤ m := by
    by_contra! H
    have := mul_lt_mul_of_pos_left H (show 0 < 2*h+1 by omega)
    omega
  have hk := (marked_lift m k hm).2.mp (le_antisymm absle (marked_lift m k hm).1)
  subst k
  simp only [mul_zero, add_zero] at sm bound
  rw [abs_of_pos hm] at bound
  have eqcost : (∑ i, y i^2) = ∑ i, x i^2 := by omega
  refine ⟨rfl, ?_, ?_⟩
  · have z : ∑ i, (x i^2-y i^2) = 0 := by rw [Finset.sum_sub_distrib, eqcost]; omega
    have pos : ∀ i ∈ (univ : Finset ι), 0 ≤ x i^2-y i^2 := by
      intro i _
      by_cases hi : i ∈ s <;> simp [y, hi, sq_nonneg]
    intro i hi
    have Z := (Finset.sum_eq_zero_iff_of_nonneg pos).mp z i (mem_univ i)
    simpa [y, hi] using Z
  · apply (energy_eq_iff y h).mp
    rw [sm, eqcost, opt]

end ThetaParitySharp
