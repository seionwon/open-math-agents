import Mathlib

/-!
# Interlacing row counts by binomial determinants

A strict particle row x of length n encodes a partition after removing
the staircase. Successive rows satisfy x_i <= y_i < x_(i+1).
The branching determinant also works with separate restrictions on
every coordinate of the next row. It is the lower-row counting oracle
for boxed symmetric plane partitions, MathOverflow 206630.
-/
namespace PlaneDet
open Finset Matrix

def weight {n : ℕ} (x : Fin n → ℕ) : ℤ :=
  Matrix.det (fun i j : Fin n => (Nat.choose (x i) j.val : ℤ))

private theorem choose_sum (h j : ℕ) :
    (∑ k ∈ range h, (k.choose j : ℤ)) = h.choose (j+1) := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,Nat.choose_succ_succ]; push_cast; ring

private theorem choose_interval {lo hi : ℕ} (h : lo ≤ hi) (j : ℕ) :
    (∑ k ∈ Ico lo hi, (k.choose j : ℤ)) =
      (hi.choose (j+1) : ℤ) - lo.choose (j+1) := by
  rw [sum_Ico_eq_sub _ h,choose_sum,choose_sum]

/-- Exact count weighted by the lower-row determinant for independent
allowed sets. In particular, some coordinates may already be fixed. -/
theorem allowed_sets {n : ℕ} (A : Fin n → Finset ℕ) :
    (∑ x ∈ Fintype.piFinset A, weight x) =
    Matrix.det (fun i j : Fin n => ∑ k ∈ A i, (k.choose j.val : ℤ)) := by
  classical
  let f := (Matrix.detRowAlternating (n:=Fin n) (R:=ℤ)).toMultilinearMap
  have h := f.map_sum_finset (fun (_ : Fin n) (k : ℕ) (j : Fin n) => (k.choose j.val : ℤ)) A
  change (∑ x ∈ Fintype.piFinset A, f (fun i j => ((x i).choose j.val : ℤ))) = _
  rw [←h]
  change Matrix.det (fun i : Fin n => ∑ k ∈ A i, (fun j : Fin n => (k.choose j.val : ℤ))) = _
  congr 1
  funext i j
  simp

theorem intervals {n : ℕ} (lo hi : Fin n → ℕ) (valid : ∀ i, lo i ≤ hi i) :
    (∑ x ∈ Fintype.piFinset (fun i => Ico (lo i) (hi i)), weight x) =
    Matrix.det (fun i j : Fin n => ((hi i).choose (j.val+1) : ℤ) - (lo i).choose (j.val+1)) := by
  rw [allowed_sets]
  congr 1
  funext i j
  exact choose_interval (valid i) _

private def difference (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i => Fin.cases ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) 0)
    (fun j k => (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) j.succ k - (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) j.castSucc k) i

private theorem difference_det (n : ℕ) : (difference n).det = 1 := by
  have lower : (difference n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [difference,Matrix.one_apply,ne_of_lt h]
    | succ i =>
      have hs : i.castSucc ≠ j := ne_of_lt (lt_trans i.castSucc_lt_succ h)
      simp [difference,Matrix.one_apply,ne_of_lt h,hs]
  rw [det_of_isLowerTriangular _ lower]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.cases with
  | zero => simp [difference]
  | succ i => simp [difference,Matrix.one_apply,ne_of_lt i.castSucc_lt_succ]

private theorem diff_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (j : Fin (n+1)) : (difference n * A) 0 j = A 0 j := by
  change ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) * A) 0 j = _
  simp

private theorem diff_succ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i : Fin n) (j : Fin (n+1)) :
    (difference n * A) i.succ j = A i.succ j - A i.castSucc j := by
  change (∑ k, ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i.succ k - (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i.castSucc k)*A k j) = _
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  change ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) * A) i.succ j - ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) * A) i.castSucc j = _
  simp

private theorem differences_first {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (one : ∀ i, A i 0=1) :
    A.det=Matrix.det (fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ) := by
  have same : (difference n * A).det=A.det := by rw [det_mul,difference_det,one_mul]
  rw [←same,det_succ_column_zero,Fin.sum_univ_succ]
  simp [diff_zero,diff_succ,one,Matrix.submatrix]
  rfl

/-- The binomial determinant equals the sum for every possible interlacing predecessor. -/
theorem branching {n : ℕ} (x : Fin (n+1) → ℕ) (sorted : Monotone x) :
    weight x = ∑ y ∈ Fintype.piFinset (fun i : Fin n => Ico (x i.castSucc) (x i.succ)), weight y := by
  rw [intervals (fun i => x i.castSucc) (fun i => x i.succ) (fun i => sorted i.castSucc_le_succ)]
  exact differences_first (fun i j : Fin (n+1) => ((x i).choose j.val : ℤ)) (by simp)

/-- The actual number of interlacing chains, defined independently by row enumeration. -/
def chains : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n+1, x => ∑ y ∈ Fintype.piFinset (fun i : Fin n => Ico (x i.castSucc) (x i.succ)), chains n y

private theorem lower_sorted {n : ℕ} (x : Fin (n+1) → ℕ) (y : Fin n → ℕ)
    (hx : Monotone x) (h : y ∈ Fintype.piFinset (fun i : Fin n => Ico (x i.castSucc) (x i.succ))) :
    StrictMono y := by
  intro i j hij
  have hi := mem_Ico.mp (Fintype.mem_piFinset.mp h i)
  have hj := mem_Ico.mp (Fintype.mem_piFinset.mp h j)
  have mid : i.succ ≤ j.castSucc := by exact_mod_cast (show i.val+1≤j.val from hij)
  exact lt_of_lt_of_le hi.2 (le_trans (hx mid) hj.1)

/-- This is the integer identity used by every lower-row conditional count. -/
theorem chains_eq {n : ℕ} (x : Fin n → ℕ) (sorted : Monotone x) :
    (chains n x : ℤ) = weight x := by
  induction n with
  | zero => exact (Matrix.det_isEmpty).symm
  | succ n ih =>
    rw [chains,branching x sorted,Nat.cast_sum]
    refine sum_congr rfl (fun y hy => ?_)
    exact ih y (lower_sorted x y sorted hy).monotone

/-- Vandermonde form of the completion weight. Column scaling of the falling
factorials is the same argument as in Mathlib's LinearAlgebra.Vandermonde. -/
theorem scaled_weight {n : ℕ} (x : Fin n → ℕ) :
    (∏ j : Fin n, (j.val.factorial : ℤ)) * weight x =
    (Matrix.vandermonde fun i => (x i : ℤ)).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (x i : ℤ))
    (fun i => descPochhammer ℤ i) (fun i => descPochhammer_natDegree ℤ i)
    (fun i => monic_descPochhammer ℤ i)]
  symm
  unfold weight
  convert! Matrix.det_mul_row (fun (i : Fin n) => (i.val.factorial : ℤ))
    (Matrix.of fun i j : Fin n => ((x i).choose j.val : ℤ)) using 2
  ext i j
  simp only [Matrix.of_apply,descPochhammer_eval_eq_descFactorial]
  exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _

end PlaneDet
#print axioms PlaneDet.intervals
#print axioms PlaneDet.branching
#print axioms PlaneDet.chains_eq
#print axioms PlaneDet.scaled_weight
