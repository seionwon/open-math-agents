import Mathlib

/-! Independent sign fields, tilted determinant sums, and the annealed bound
for MathOverflow 460013. -/

namespace IsingDisorderTilt

open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1

def signedRows (Q : Matrix I I ℝ) (s : I → Bool) : Matrix I I ℝ :=
  fun i j => (1 : Matrix I I ℝ) i j + sign (s i)*Q i j

/-- Arbitrary site weights factor through determinant multilinearity. -/
theorem weighted_rows (Q : Matrix I I ℝ) (w : I → Bool → ℝ) :
    (∑ s : I → Bool, (∏ i, w i (s i))*(signedRows Q s).det) =
    Matrix.det (fun i j => (w i true + w i false)*(1 : Matrix I I ℝ) i j +
                  (w i true - w i false)*Q i j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → ℝ) [⋀^I]→ₗ[ℝ] ℝ).toMultilinearMap
  let R (i : I) (b : Bool) : I → ℝ := fun j => (1 : Matrix I I ℝ) i j + sign b*Q i j
  have he := D.map_sum (fun (i : I) (b : Bool) => w i b • R i b)
  have hs (s : I → Bool) : D (fun i => w i (s i) • R i (s i)) =
      (∏ i, w i (s i))*(signedRows Q s).det := by
    exact D.map_smul_univ (fun i => w i (s i)) (fun i => R i (s i))
  symm
  calc
    _ = D (fun i => ∑ b : Bool, w i b • R i b) := by
      change Matrix.det _ = Matrix.det _
      congr 1
      funext i j
      simp [R,sign]
      ring
    _ = _ := he.trans (Finset.sum_congr rfl fun s _ => hs s)

/-- Any orientation-reversing orthogonal matrix has a zero in this sum. -/
theorem det_plus_zero (O : Matrix I I ℝ) (hO : O*Oᵀ=1) (hdet : O.det = -1) :
    (1+O).det=0 := by
  have he : O*(Oᵀ+1)=1+O := by simp [Matrix.mul_add,hO]
  have ht : (Oᵀ+1).det=(1+O).det := by
    calc _ = ((O+1)ᵀ).det := by rw [Matrix.transpose_add,Matrix.transpose_one]
         _ = _ := by rw [Matrix.det_transpose,add_comm]
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,hdet,ht] at h
  linarith

/-- A normalized positive weighted arithmetic mean bounds the tilted
geometric mean. No independence of the observables is used. -/
theorem log_tilt {S : Type*} [Fintype S] (p f t : S → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hf : ∀ i, 0 < f i)
    (hz : 0 < ∑ i, p i*(f i*Real.exp (t i))) :
    ∑ i, p i*Real.log (f i) ≤
      Real.log (∑ i, p i*(f i*Real.exp (t i))) - ∑ i, p i*t i := by
  let Z := ∑ i, p i*(f i*Real.exp (t i))
  have hZ : 0 < Z := hz
  have h (i : S) : p i*(Real.log (f i)+t i-Real.log Z) ≤
      p i*((f i*Real.exp (t i))/Z-1) := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have hi := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hf i) (Real.exp_pos (t i))) hZ)
    rwa [Real.log_div (mul_ne_zero (hf i).ne' (Real.exp_ne_zero _)) hZ.ne',
      Real.log_mul (hf i).ne' (Real.exp_ne_zero _), Real.log_exp] at hi
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hs,one_mul,mul_one,mul_div_assoc',← Finset.sum_div] at hsum
  change (∑ i, p i*Real.log (f i)) ≤ Real.log Z - ∑ i, p i*t i
  change _ ≤ Z/Z-1 at hsum
  rw [div_self hZ.ne',sub_self] at hsum
  linarith

end IsingDisorderTilt
#print axioms IsingDisorderTilt.weighted_rows
#print axioms IsingDisorderTilt.log_tilt
