import Mathlib

/-! Algebra used in finite Foster sums and in the massive tree Green kernel.
MO 195557. The matrix identity allows graphs with several components by
removing one grounded row from each component's incidence matrix. -/
namespace CayleyResistance

/-- B is the reduced incidence matrix and K is the inverse grounded Laplacian.
The quadratic form of each column is its unit edge's effective resistance. -/
theorem foster {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (B : Matrix V E ℝ) (K : Matrix V V ℝ) (inv : K * (B * B.transpose) = 1) :
    (∑ e, (B.transpose * K * B) e e) = (Fintype.card V : ℝ) := by
  change (B.transpose * K * B).trace = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, inv, Matrix.trace_one]

/-- Finite branch voltage ratios, starting with a free outer boundary. -/
noncomputable def branch (q s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1/(s-q*branch q s n)

theorem branch_bounds {q s a : ℝ} (hq : 0 < q) (ha : 0 < a) (ha1 : a < 1)
    (hs : 1 < s-q) (haeq : a*s=1+q*a^2) (n : ℕ) :
    a ≤ branch q s n ∧ branch q s n ≤ 1 := by
  induction n with
  | zero => exact ⟨ha1.le, le_rfl⟩
  | succ n ih =>
    have hden : 1 < s-q*branch q s n := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr ih.2)]
    change a ≤ 1/(s-q*branch q s n) ∧ 1/(s-q*branch q s n) ≤ 1
    constructor
    · apply (le_div_iff₀ (by linarith : 0 < s-q*branch q s n)).2
      nlinarith [mul_nonneg (mul_nonneg hq.le ha.le) (sub_nonneg.mpr ih.1)]
    · apply (div_le_iff₀ (by linarith : 0 < s-q*branch q s n)).2
      linarith

/-- The exact cross ratio of the two fixed points at every finite depth. -/
theorem branch_cross_ratio {q s a b : ℝ} (hq : 0 < q) (ha : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hs : 1 < s-q) (haeq : a*s=1+q*a^2) (hbeq : b*s=1+q*b^2)
    (n : ℕ) : (branch q s n-a)/(b-branch q s n) = (a/b)^n*((1-a)/(b-1)) := by
  induction n with
  | zero => simp [branch]
  | succ n ih =>
    let t := branch q s n
    have ht : t ≤ 1 := (branch_bounds hq ha ha1 hs haeq n).2
    have hd : 0 < s-q*t := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr ht)]
    have hbt : b-t ≠ 0 := by linarith
    have hbn : b ≠ 0 := by linarith
    have left : 1/(s-q*t)-a = q*a*(t-a)/(s-q*t) := by
      field_simp [hd.ne']; nlinarith
    have right : b-1/(s-q*t) = q*b*(b-t)/(s-q*t) := by
      field_simp [hd.ne']; nlinarith
    change (1/(s-q*t)-a)/(b-1/(s-q*t)) = _
    rw [left, right]
    calc
      _ = (a/b)*((t-a)/(b-t)) := by field_simp [hq.ne',hbt,hbn,hd.ne']
      _ = _ := by rw [show (t-a)/(b-t) = _ from ih, pow_succ]; ring

end CayleyResistance
