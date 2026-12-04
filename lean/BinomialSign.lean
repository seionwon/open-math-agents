import Mathlib

/-!
# Opposite signs in binomial finite differences

These lemmas check the reduction of the original sign question to a
coefficient domination problem for exponentially decaying sequences, and
the coefficient estimates in the analytic proof.
-/

namespace BinomialSign
open Finset Filter
open scoped Topology

def GeometricDecay {E : Type*} [Norm E] (a : ℕ → E) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ n, ‖a n‖ ≤ C*q^n

def Alt (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ)*a k*(-1)^(n-k)

theorem alt_difference (a : ℕ → ℝ) (n : ℕ) :
    Alt a n = ((fwdDiff 1)^[n] a) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro k _
  simp [zsmul_eq_mul]
  ring

theorem sign_identity (a : ℕ → ℝ) (n : ℕ) :
    Alt (fun k => a (k+1)-a k) n * Alt (fun k => a (k+1)+a k) n =
      (((fwdDiff 1)^[n] a) 1)^2 - (((fwdDiff 1)^[n] a) 0)^2 := by
  have hl : Alt (fun k => a (k+1)-a k) n = Alt (fun k => a (k+1)) n - Alt a n := by
    simp only [Alt,mul_sub,sub_mul,sum_sub_distrib]
  have hr : Alt (fun k => a (k+1)+a k) n = Alt (fun k => a (k+1)) n + Alt a n := by
    simp only [Alt,mul_add,add_mul,sum_add_distrib]
  rw [hl,hr,alt_difference,alt_difference,fwdDiff_iter_comp_add]
  simp only [zero_add]
  ring

theorem decay_from_ratios {a : ℕ → ℝ} (pos : ∀ k, 0<a k) {m : ℕ}
    (drop : a (m+1)<a m) (conc : ∀ k, a k*a (k+2) < (a (k+1))^2) :
    GeometricDecay a := by
  let q := a (m+1)/a m
  have hq : 0<q := div_pos (pos _) (pos _)
  have uq : q<1 := (div_lt_one (pos _)).2 drop
  have decrease : Antitone fun k => a (k+1)/a k := by
    apply antitone_nat_of_succ_le
    intro k
    apply (div_le_div_iff₀ (pos _) (pos _)).2
    have t := conc k
    nlinarith
  let C := ∑ k ∈ range (m+1), a k / q^k
  have cpos : 0 ≤ C := sum_nonneg fun k _ => (div_pos (pos _) (pow_pos hq _)).le
  have early (k : ℕ) (hk : k ≤ m) : a k ≤ C*q^k := by
    apply (div_le_iff₀ (pow_pos hq _)).1
    exact single_le_sum (fun j _ => (div_pos (pos j) (pow_pos hq j)).le)
      (mem_range.mpr (by omega : k < m + 1))
  have late (k : ℕ) : a (m+k) ≤ C*q^(m+k) := by
    induction k with
    | zero => simpa using early m le_rfl
    | succ k ih =>
      have ratio : a (m+k+1)/a (m+k) ≤ q := decrease (Nat.le_add_right m k)
      have step := (div_le_iff₀ (pos _)).1 ratio
      have last := mul_le_mul_of_nonneg_left ih hq.le
      rw [Nat.add_succ,pow_succ]
      nlinarith
  refine ⟨C,q,cpos,hq,uq,?_⟩
  intro k
  rw [Real.norm_eq_abs,abs_of_pos (pos _)]
  by_cases e : k ≤ m
  · exact early _ e
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ k)
    exact late _

theorem decay_diff {E : Type*} [SeminormedAddCommGroup E] {a : ℕ → E} (ha : GeometricDecay a) :
    GeometricDecay (fwdDiff 1 a) := by
  obtain ⟨C,q,hC,hq,uq,bound⟩ := ha
  refine ⟨C*(1+q),q,by positivity,hq,uq,?_⟩
  intro n
  change ‖a (n+1)-a n‖ ≤ _
  have b := bound (n+1)
  rw [pow_succ] at b
  nlinarith [norm_sub_le (a (n+1)) (a n),bound n]

theorem decay_iterate {E : Type*} [SeminormedAddCommGroup E] {a : ℕ → E} (ha : GeometricDecay a) (N : ℕ) :
    GeometricDecay ((fwdDiff 1)^[N] a) := by
  induction N with
  | zero => exact ha
  | succ j ih => simpa only [Function.iterate_succ_apply'] using decay_diff ih

theorem decay_tends_zero {E : Type*} [SeminormedAddCommGroup E] {a : ℕ → E} (ha : GeometricDecay a) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨C,q,_,hq,uq,bound⟩ := ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le uq).const_mul C
  rw [mul_zero] at t
  exact squeeze_zero (fun _ => norm_nonneg _) bound t

theorem iter_diff_nonzero {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} (ha : GeometricDecay a)
    (nonzero : a ≠ 0) (N : ℕ) : ((fwdDiff 1)^[N] a) ≠ 0 := by
  induction N with
  | zero => exact nonzero
  | succ j ih =>
    intro h
    let b := (fwdDiff 1)^[j] a
    have eq (n : ℕ) : b (n+1) = b n := by
      have e := congrFun h n
      simpa only [Function.iterate_succ_apply',fwdDiff,Pi.zero_apply,sub_eq_zero] using e
    have con (n : ℕ) : b n = b 0 := by induction n with
                                        | zero => rfl
                                        | succ n ih => exact (eq n).trans ih
    have t := decay_tends_zero (decay_iterate ha j)
    change Tendsto b atTop (𝓝 0) at t
    have t' : Tendsto b atTop (𝓝 (b 0)) := by
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => b 0) atTop (𝓝 (b 0))).congr
        (fun n => (con n).symm)
    exact ih (funext fun n => (con n).trans (tendsto_nhds_unique t' t))

/-- An opposite-sign index above each prescribed lower bound follows from
the one-index statement for all geometrically decaying sequences. -/
theorem arbitrarily_late (single : ∀ a : ℕ → ℝ, GeometricDecay a → a ≠ 0 →
      ∃ n : ℕ, |((fwdDiff 1)^[n] a) 1| < |((fwdDiff 1)^[n] a) 0|)
    {a : ℕ → ℝ} (decay : GeometricDecay a) (nz : a ≠ 0) (N : ℕ) :
    ∃ n ≥ N, Alt (fun k => a (k+1)-a k) n * Alt (fun k => a (k+1)+a k) n < 0 := by
  obtain ⟨j,hj⟩ := single _ (decay_iterate decay N) (iter_diff_nonzero decay nz N)
  refine ⟨j+N, Nat.le_add_left _ _, ?_⟩
  rw [sign_identity,Function.iterate_add_apply]
  have hab := abs_nonneg (((fwdDiff 1)^[j] ((fwdDiff 1)^[N] a)) 1)
  nlinarith [sq_abs (((fwdDiff 1)^[j] ((fwdDiff 1)^[N] a)) 1),
    sq_abs (((fwdDiff 1)^[j] ((fwdDiff 1)^[N] a)) 0),
    mul_pos (sub_pos.mpr hj) (lt_of_le_of_lt hab hj)]


/-- The circle product-rule estimates contain a geometric convolution after
division by the derivative factorial. The constants are uniform in the
circle radius. -/
theorem convolution_bound {U : ℕ → ℝ} {rho C B K D : ℝ}
    (gap : 0 < 1-rho) (c0 : 0 ≤ C) (b0 : 0 ≤ B) (bk : B<K) (d0 : 0≤D)
    (small : C*(B/(K-B)) ≤ (1-rho)/2) (base : 2*C ≤ (1-rho)*D)
    (rec : ∀ j, (1-rho)*U j ≤ C*B^j + C*∑ i ∈ range j, B^(i+1)*U (j-(i+1))) :
    ∀ j, U j ≤ D*K^j := by
  have kpos : 0<K := b0.trans_lt bk
  have hBK : 0 ≤ B/K := div_nonneg b0 kpos.le
  have h1 : B/K < 1 := (div_lt_one kpos).mpr bk
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have f (i : ℕ) (hi : i<j) :
        B^(i+1)*U (j-(i+1)) ≤ D*K^j*(B/K)^(i+1) := by
      have prev := ih (j-(i+1)) (by omega)
      have ij : j-(i+1)+(i+1)=j := by omega
      calc
        _ ≤ B^(i+1)*(D*K^(j-(i+1))) := mul_le_mul_of_nonneg_left prev (pow_nonneg b0 _)
        _ = _ := by
          rw [div_pow]
          have pk : K^(j-(i+1))*K^(i+1) = K^j := by rw [← pow_add,ij]
          field_simp
          linear_combination B^(i+1)*D*pk
    have ps : (∑ i ∈ range j, (B/K)^(i+1)) ≤ B/(K-B) := by
      have le := (summable_geometric_of_lt_one hBK h1).sum_le_tsum (range j)
        (fun i _ => pow_nonneg hBK i)
      rw [tsum_geometric_of_lt_one hBK h1] at le
      simp only [pow_succ]
      rw [← sum_mul]
      calc _ ≤ (1-B/K)⁻¹*(B/K) := mul_le_mul_of_nonneg_right le hBK
           _ = _ := by field_simp
    have sumBound : (∑ i ∈ range j, B^(i+1)*U (j-(i+1))) ≤ D*K^j*(B/(K-B)) := by
      calc
        _ ≤ ∑ i ∈ range j, D*K^j*(B/K)^(i+1) := sum_le_sum fun i hi => f i (mem_range.mp hi)
        _ = D*K^j * ∑ i ∈ range j, (B/K)^(i+1) := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ps (by positivity)
    have r := rec j
    have x := mul_le_mul_of_nonneg_left sumBound c0
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 bk.le j) c0
    have k0 := pow_nonneg kpos.le j
    have z := mul_le_mul_of_nonneg_right base k0
    have w := mul_le_mul_of_nonneg_right small (mul_nonneg d0 k0)
    exact (mul_le_mul_iff_right₀ gap).mp (by nlinarith)

/-- Uniform bounds on all normalized derivatives enlarge the Taylor disk:
a coefficient is controlled at every radius R+t with Kt<1. -/
theorem binomial_enlargement {R t K D : ℝ} (t0 : 0≤t) (K0 : 0≤K)
    (D0 : 0≤D) (kt : K*t<1) (u : ℕ → ℝ)
    (bound : ∀ n j, j≤n → |u n| *(n.choose j : ℝ)*R^(n-j) ≤ D*K^j) (n : ℕ) :
    |u n| *(R+t)^n ≤ D/(1-K*t) := by
  rw [add_comm R t,add_pow,Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), D*(K*t)^j := by
      apply sum_le_sum
      intro j hj
      have b := mul_le_mul_of_nonneg_right (bound n j (by have := mem_range.mp hj; omega)) (pow_nonneg t0 j)
      rw [mul_pow]
      nlinarith
    _ = D*∑ j ∈ range (n+1), (K*t)^j := (mul_sum ..).symm
    _ ≤ _ := by
      have b := (summable_geometric_of_lt_one (mul_nonneg K0 t0) kt).sum_le_tsum (range (n+1))
        (fun i _ => pow_nonneg (mul_nonneg K0 t0) i)
      rw [tsum_geometric_of_lt_one (mul_nonneg K0 t0) kt] at b
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left b D0

end BinomialSign
#print axioms BinomialSign.sign_identity
#print axioms BinomialSign.decay_from_ratios
#print axioms BinomialSign.convolution_bound
#print axioms BinomialSign.binomial_enlargement

#print axioms BinomialSign.arbitrarily_late
