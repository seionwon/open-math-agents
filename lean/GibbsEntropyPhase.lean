import Mathlib

/-! Coefficients of the entropy gap between face and Hamming-ball codes
for the three-site inhibitory cyclic Gibbs field (MathOverflow 111568). -/

namespace GibbsEntropyPhase

open Set

def coeff (p : ℕ) (a : ℝ) : ℝ := (1+a)^p + 2*(1-a)^p - 3

theorem coeff_two (a : ℝ) : coeff 2 a = a*(3*a-2) := by
  unfold coeff
  ring

theorem coeff_high_pos (k : ℕ) {a : ℝ} (ha : a ∈ Icc (1/2 : ℝ) 1) :
    0 < coeff (4+k) a := by
  obtain ⟨h₀,h₁⟩ := ha
  have hbase : (3/2:ℝ) ≤ 1+a := by linarith
  have hfour : (3/2:ℝ)^4 ≤ (1+a)^4 := by gcongr
  have hone : 1 ≤ (1+a)^k := one_le_pow₀ (show (1:ℝ) ≤ 1+a by linarith)
  have hpos : 0 ≤ (1-a)^(4+k) := pow_nonneg (by linarith) _
  have hmul := mul_le_mul_of_nonneg_left hone (show 0 ≤ (1+a)^4 by positivity)
  unfold coeff
  rw [pow_add]
  norm_num at hfour
  linarith

theorem coeff_strictMono (k : ℕ) : StrictMonoOn (coeff (k+2)) (Icc (1/2 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold coeff
    fun_prop
  intro a ha
  have ⟨h₀,h₁⟩ := interior_subset ha
  have h₀' : 0 ≤ 1-a := by linarith
  have h₁' : 1-a ≤ 1 := by linarith
  have hlow : (1-a)^(k+1) ≤ 1-a := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ h₀' h₁') h₀').trans_eq (one_mul _)
  have hhigh : 1+a ≤ (1+a)^(k+1) := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (n := k) (show (1:ℝ) ≤ 1+a by linarith))
      (show 0 ≤ 1+a by linarith)
  have hdiff : 0 < (1+a)^(k+1) - 2*(1-a)^(k+1) := by linarith
  have hd : HasDerivAt (coeff (k+2))
      (((k:ℝ)+2)*((1+a)^(k+1)-2*(1-a)^(k+1))) a := by
    unfold coeff
    have hplus := ((hasDerivAt_const a (1:ℝ)).add (hasDerivAt_id a)).pow (k+2)
    have hminus := ((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).pow (k+2)
    apply ((hplus.add (hminus.const_mul 2)).sub_const 3).congr_deriv
    push_cast
    simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub, mul_one, mul_neg]
    ring
  rw [hd.deriv]
  positivity

theorem monotone_tail_term {a b d e : ℝ} (ha : a ∈ Icc (1/2 : ℝ) 1)
    (hb : b ∈ Icc (1/2 : ℝ) 1) (hab : a ≤ b) (hd : 0 ≤ d) (hde : d ≤ e) (k j : ℕ) :
    d^j * coeff (k+4) a ≤ e^j * coeff (k+4) b := by
  have hpos : 0 ≤ coeff (k+4) a := by simpa [Nat.add_comm] using (coeff_high_pos k ha).le
  have hc : coeff (k+4) a ≤ coeff (k+4) b := by
    simpa [Nat.add_assoc] using (coeff_strictMono (k+2)).monotoneOn ha hb hab
  exact mul_le_mul (pow_le_pow_left₀ hd hde j) hc hpos (pow_nonneg (hd.trans hde) _)

theorem biases (q : ℝ) :
    let Z := 4+3*q+q^3
    Z-2*(2+q+q^3) = (1-q)*(q+q^2) ∧
    Z-2*(3*q+q^3) = (1-q)*(q+q^2+4) ∧
    Z-2*(1+2*q+q^3) = (1-q)*(q+q^2+2) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

end GibbsEntropyPhase
#print axioms GibbsEntropyPhase.coeff_strictMono
#print axioms GibbsEntropyPhase.monotone_tail_term
