import OMAStatements.S_mo_143288
import Mathlib

/-! Spectral transfer under shifting, and corrections of selected normalized modes.
Source: https://mathoverflow.net/questions/143288. Credit: @seionwon. -/

open OMA.S_mo_143288 Matrix

private theorem shifted_energy {n : ℕ} (L : Square n) (c : ℝ) (x : Fin n → ℝ) :
    energy (shift L c) x = energy L x + c * (x ⬝ᵥ x) := by
  simp only [energy, shift, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private theorem transfer {n : ℕ} (L H : Square n) (c a b : ℝ) (hc : 0 < c) (ha : a ≤ 1) (hb : 1 ≤ b)
    (hH : H.PosSemidef) (hLH : ∀ x, a * energy H x ≤ energy L x ∧ energy L x ≤ b * energy H x) :
    (shift H c).PosDef ∧ ∀ x, a * energy (shift H c) x ≤ energy (shift L c) x ∧
      energy (shift L c) x ≤ b * energy (shift H c) x := by
  refine ⟨Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hc), ?_⟩
  intro x
  have xx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have s := mul_nonneg hc.le xx
  have lo := mul_le_mul_of_nonneg_right ha s
  have hi := mul_le_mul_of_nonneg_right hb s
  simp only [one_mul] at lo hi
  simp only [shifted_energy, mul_add]
  exact ⟨add_le_add (hLH x).1 lo, add_le_add (hLH x).2 hi⟩

private theorem orthogonal_modes {n m : ℕ} (d : Fin n → ℝ) (c : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (B : Square m) (hB : B.IsHermitian) : ∃ (U : Square n) (θ : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      normalized d c S B * U = U * diagonal θ := by
  have bt : Bᵀ = B := by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have hn : (normalized d c S B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [normalized, scale, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose, bt, Matrix.mul_assoc]
  let U : Square n := hn.eigenvectorUnitary
  have u1 : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hn.eigenvectorUnitary
  have u2 : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hn.eigenvectorUnitary
  have dec : normalized d c S B = U * diagonal hn.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hn.spectral_theorem
  refine ⟨U, hn.eigenvalues, u1, u2, ?_⟩
  calc
    normalized d c S B * U = (U * diagonal hn.eigenvalues * Uᵀ) * U := congrArg (· * U) dec
    _ = U * diagonal hn.eigenvalues := by rw [Matrix.mul_assoc _ Uᵀ U, u1, Matrix.mul_one]

private theorem scaled_system {n m : ℕ} (d : Fin n → ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (B : Square m)
    (c : ℝ) (hc : 0 < c) (hd : ∀ i, 0 ≤ d i) :
    scale d c * shift (lap d S B) c * scale d c = 1 - normalized d c S B := by
  have hshift : shift (lap d S B) c = diagonal (fun i => d i + c) - S * B * Sᵀ := by
    rw [shift, lap, Matrix.smul_one_eq_diagonal]
    rw [show diagonal d - S * B * Sᵀ + diagonal (fun _ => c) = diagonal d + diagonal (fun _ => c) - S * B * Sᵀ by abel]
    rw [← Matrix.diagonal_add]
  have hdiag : scale d c * diagonal (fun i => d i + c) * scale d c = 1 := by
    simp only [scale, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have hp := add_pos_of_nonneg_of_pos (hd i) hc
    have hs := Real.sq_sqrt hp.le
    have hn := (Real.sqrt_pos.mpr hp).ne'
    change (Real.sqrt (d i+c))⁻¹ * (d i+c) * (Real.sqrt (d i+c))⁻¹ = 1
    field_simp
    nlinarith
  rw [hshift, Matrix.mul_sub, Matrix.sub_mul, hdiag]
  rfl

private theorem corrected_modes {n : ℕ} (U T M K : Square n) (θ : Fin n → ℝ) (keep : Finset (Fin n))
    (hs : T * M * T = 1 - K) (hu : Uᵀ * U = 1) (hk : K * U = U * diagonal θ)
    (hn : ∀ i ∈ keep, θ i ≠ 1) :
    inverseAction T U keep θ * M * (T * U) = (T * U) * diagonal (correctedSpectrum keep θ) := by
  let C := diagonal (correction keep θ)
  have lift : (1 + U * C * Uᵀ) * U = U * (1 + C) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (U*C) Uᵀ U, hu, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
  have remaining : (1 - K) * U = U * (1 - diagonal θ) := by rw [Matrix.sub_mul, Matrix.one_mul, hk, Matrix.mul_sub, Matrix.mul_one]
  have modes : (1 + C) * (1 - diagonal θ) = diagonal (correctedSpectrum keep θ) := by
    have h1 : (1 : Square n) = diagonal (fun _ => 1) := Matrix.diagonal_one.symm
    simp only [h1, C, Matrix.diagonal_add, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (1 + correction keep θ i) * (1 - θ i) = correctedSpectrum keep θ i
    by_cases hi : i ∈ keep
    · have hne : 1 - θ i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hn i hi))
      simp only [correction, correctedSpectrum, if_pos hi]
      field_simp
      ring
    · simp [correction, correctedSpectrum, hi]
  calc
    inverseAction T U keep θ * M * (T * U) = T * ((1 + U * C * Uᵀ) * ((T*M*T)*U)) := by simp only [inverseAction,C,Matrix.mul_assoc]
    _ = T * (U * ((1+C) * (1-diagonal θ))) := by rw [hs, remaining, ← Matrix.mul_assoc (1+U*C*Uᵀ) U _, lift, Matrix.mul_assoc]
    _ = T * U * diagonal (correctedSpectrum keep θ) := by rw [modes, Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  constructor
  · intro n L H c a b hc _ ha hb hH hl
    exact transfer L H c a b hc ha hb hH hl
  · intro n m d S B c hc hd hB
    refine ⟨orthogonal_modes d c S B hB, ?_⟩
    intro U θ keep hu he hn
    exact corrected_modes U (scale d c) (shift (lap d S B) c)
      (normalized d c S B) θ keep (scaled_system d S B c hc hd) hu he hn
