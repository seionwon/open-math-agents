import OMAStatements.S_mo_171394
import Mathlib

/-!
# Opposite signs in binomial finite differences

Bobby Ocean asked whether the two binomial transforms of the adjacent
differences and sums of a positive, strictly unimodal, log-concave real
sequence have opposite signs at some order. This file proves that they
do so at arbitrarily high orders for every nonzero geometrically decaying
real sequence. The complex version compares the norms of the iterated
forward differences at one and zero. The proof uses the ordinary
generating function of the binomial transform and circle Parseval bounds
at the boundary of its Taylor disk.

Source: https://mathoverflow.net/questions/171394
Proof: @seionwon.
-/

noncomputable section
namespace BinomialSign

/-! ## Finite differences and coefficient bounds -/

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


/-! ## Fourier series on the unit circle -/

open scoped BigOperators ComplexConjugate
open Finset Filter MeasureTheory

abbrev UnitAngle := AddCircle (1 : ℝ)
abbrev circleMeasure : Measure UnitAngle := AddCircle.haarAddCircle
abbrev circleLp := ContinuousMap.toLp (E := ℂ) 2 circleMeasure ℂ
abbrev circleRealLp := ContinuousMap.toLp (E := ℝ) 2 circleMeasure ℝ

private theorem complex_sum_sq {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {v : ℕ → U} (orth : Orthonormal ℂ v) (b : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ n ∈ s, b n • v n‖^2 = ∑ n ∈ s, ‖b n‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),orth.inner_sum]
  change (∑ n ∈ s, (starRingEnd ℂ) (b n) * b n).re = _
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro n _
  rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp

private theorem orth_nat :
    Orthonormal ℂ (fun n : ℕ => (fourierLp (T := (1 : ℝ)) 2 (n : ℤ))) :=
  orthonormal_fourier.comp ((↑) : ℕ → ℤ) Nat.cast_injective

def angleSeries (b : ℕ → ℂ) (F : C(UnitAngle, ℂ)) : Prop :=
  HasSum (fun n : ℕ => b n • fourier (T := (1 : ℝ)) (n : ℤ)) F

theorem circle_domination {b h : ℕ → ℂ} {F H : C(UnitAngle, ℂ)}
    (f : angleSeries b F) (g : angleSeries h H) (dom : ∀ n, ‖b n‖ ≤ ‖h n‖) :
    ‖circleLp F‖ ≤ ‖circleLp H‖ := by
  have lf := (circleLp.hasSum f).tendsto_sum_nat.norm
  have lg := (circleLp.hasSum g).tendsto_sum_nat.norm
  apply le_of_tendsto_of_tendsto' lf lg
  intro m
  simp only [map_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖∑ n ∈ range m, b n • fourierLp 2 (n : ℤ)‖^2 ≤
    ‖∑ n ∈ range m, h n • fourierLp 2 (n : ℤ)‖^2
  rw [complex_sum_sq orth_nat, complex_sum_sq orth_nat]
  exact sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (dom n) 2

theorem coeff_le_circle {b : ℕ → ℂ} {F : C(UnitAngle, ℂ)}
    (f : angleSeries b F) (j : ℕ) : ‖b j‖ ≤ ‖circleLp F‖ := by
  have lf := (circleLp.hasSum f).tendsto_sum_nat.norm
  apply ge_of_tendsto lf
  filter_upwards [eventually_gt_atTop j] with m hm
  simp only [map_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖b j‖^2 ≤ ‖∑ n ∈ range m, b n • fourierLp 2 (n : ℤ)‖^2
  rw [complex_sum_sq orth_nat]
  exact single_le_sum (fun n _ => sq_nonneg ‖b n‖) (mem_range.mpr hm)

def pointNorm (F : C(UnitAngle, ℂ)) : C(UnitAngle, ℝ) :=
  ⟨fun x => ‖F x‖, F.continuous.norm⟩

private theorem circle_point_norm (F : C(UnitAngle, ℂ)) :
    ‖circleRealLp (pointNorm F)‖ = ‖circleLp F‖ := by
  have e : ∀ᵐ x ∂circleMeasure,
      ‖circleRealLp (pointNorm F) x‖ = ‖circleLp F x‖ := by
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) circleMeasure (pointNorm F),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleMeasure F] with x hx hy
    rw [hx,hy]
    simp [pointNorm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge))

private theorem norm_one_circle_le :
    ‖circleRealLp (ContinuousMap.const UnitAngle (1 : ℝ))‖ ≤ 1 := by
  have op : ‖circleRealLp‖ ≤ 1 := by
    simpa [measureUnivNNReal] using ContinuousMap.toLp_norm_le (E := ℝ) (p := 2) (𝕜 := ℝ) circleMeasure
  have le := circleRealLp.le_opNorm (ContinuousMap.const UnitAngle (1 : ℝ))
  simpa using le.trans (mul_le_mul_of_nonneg_right op (norm_nonneg _))

theorem circle_majorant {ι : Type*} (s : Finset ι) (H G : C(UnitAngle, ℂ))
    (F : ι → C(UnitAngle, ℂ)) {c rho : ℝ} (c0 : 0 ≤ c) (r0 : 0 ≤ rho)
    {w : ι → ℝ} (w0 : ∀ i ∈ s, 0 ≤ w i)
    (bound : ∀ x, ‖H x‖ ≤ c + rho * ‖G x‖ + ∑ i ∈ s, w i * ‖F i x‖) :
    ‖circleLp H‖ ≤ c + rho * ‖circleLp G‖ + ∑ i ∈ s, w i * ‖circleLp (F i)‖ := by
  let v : C(UnitAngle, ℝ) := c • ContinuousMap.const UnitAngle 1 +
    rho • pointNorm G + ∑ i ∈ s, w i • pointNorm (F i)
  have cmp : ‖circleLp H‖ ≤ ‖circleRealLp v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleMeasure H,
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) circleMeasure v] with x hx hy
    rw [hx,hy,Real.norm_eq_abs]
    apply (bound x).trans
    change _ ≤ |(c • ContinuousMap.const UnitAngle (1 : ℝ) +
      rho • pointNorm G + ∑ i ∈ s, w i • pointNorm (F i)) x|
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
      ContinuousMap.sum_apply,smul_eq_mul,mul_one,pointNorm,ContinuousMap.coe_mk]
    exact le_abs_self _
  apply cmp.trans
  dsimp only [v]
  simp only [map_add,map_smul,map_sum]
  have first := calc
    ‖c • circleRealLp (ContinuousMap.const UnitAngle (1 : ℝ))‖ =
        c * ‖circleRealLp (ContinuousMap.const UnitAngle (1 : ℝ))‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg c0]
    _ ≤ c := by simpa using mul_le_mul_of_nonneg_left norm_one_circle_le c0
  have second : ‖rho • circleRealLp (pointNorm G)‖ = rho * ‖circleLp G‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,circle_point_norm]
  have third : ‖∑ i ∈ s, w i • circleRealLp (pointNorm (F i))‖ ≤
      ∑ i ∈ s, w i * ‖circleLp (F i)‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w0 i hi),circle_point_norm]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add first second.le)) third)

theorem fourier_nat_pow (x : UnitAngle) (n : ℕ) :
    fourier (n : ℤ) x = (fourier 1 x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem angle_of_pointwise {b : ℕ → ℂ} {F : C(UnitAngle, ℂ)}
    (absSum : Summable fun n => ‖b n‖)
    (pt : ∀ x, HasSum (fun n => b n * (fourier 1 x)^n) (F x)) : angleSeries b F := by
  let u (n : ℕ) := b n • (fourier (T := (1 : ℝ)) (n : ℤ))
  have hu : Summable u := absSum.of_norm_bounded fun n => by
    simp [u,norm_smul,fourier_norm]
  have same : (∑' n, u n) = F := by
    ext x
    have h := (ContinuousMap.evalCLM ℂ x).hasSum hu.hasSum
    change HasSum (fun n => u n x) ((∑' n, u n) x) at h
    apply h.unique
    simpa only [u,ContinuousMap.smul_apply,smul_eq_mul,fourier_nat_pow] using pt x
  exact same ▸ hu.hasSum


/-! ## Taylor expansions on concentric circles -/

open Finset Filter Metric

/-- The derivative divided by its Taylor factorial. -/
def jet (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f z

theorem jet_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (jet f j) z := by
  have d (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k f) z := by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact analyticAt_const.mul (d j)

theorem jet_jet (f : ℂ → ℂ) (j k : ℕ) (z : ℂ) :
    jet (jet f j) k z = ((k+j).choose j : ℂ) * jet f (k+j) z := by
  have hd : iteratedDeriv k (jet f j) z =
      (j.factorial : ℂ)⁻¹ * iteratedDeriv (k+j) f z := by
    change iteratedDeriv k (fun x => (j.factorial : ℂ)⁻¹ * iteratedDeriv j f x) z = _
    rw [iteratedDeriv_const_mul_field]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (jet f j) z =
    ((k+j).choose j : ℂ) * (((k+j).factorial : ℂ)⁻¹ * iteratedDeriv (k+j) f z)
  rw [hd]
  have hc : ((k+j).choose j : ℂ) * (k.factorial : ℂ) * (j.factorial : ℂ) =
      ((k+j).factorial : ℂ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have fk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have fj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have fkj : ((k+j).factorial : ℂ) ≠ 0 := by exact_mod_cast (k+j).factorial_ne_zero
  field_simp [fk,fj,fkj]
  linear_combination (iteratedDeriv (k+j) f z) * hc.symm

theorem jet_taylor {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ => ((k+j).choose j : ℂ) * jet f (k+j) 0 * z^k) (jet f j z) := by
  have d : DifferentiableOn ℂ (jet f j) (ball 0 R) :=
    fun x hx => ((jet_analytic (hf x hx) j).differentiableAt).differentiableWithinAt
  have sum := Complex.hasSum_taylorSeries_on_ball d (show z ∈ ball 0 R by simpa using hz)
  convert! sum using 1
  ext k
  simp only [sub_zero,smul_eq_mul]
  rw [← jet_jet]
  unfold jet
  ring

def circlePoint (r : ℝ) (x : UnitAngle) : ℂ := (r : ℂ) * fourier 1 x

theorem norm_circlePoint {r : ℝ} (hr : 0 ≤ r) (x : UnitAngle) :
    ‖circlePoint r x‖ = r := by
  have e : ‖fourier 1 x‖ = 1 := Circle.norm_coe _
  simp only [circlePoint,norm_mul,e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

def jetCircle {R r : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hr : 0 ≤ r) (hrR : r < R) (j : ℕ) : C(UnitAngle, ℂ) where
  toFun x := jet f j (circlePoint r x)
  continuous_toFun := by
    have hj : ContinuousOn (jet f j) (ball 0 R) :=
      fun x hx => (jet_analytic (hf x hx) j).continuousAt.continuousWithinAt
    apply hj.comp_continuous (show Continuous (circlePoint r) from
      continuous_const.mul (fourier 1).continuous)
    intro x
    simpa only [mem_ball,dist_zero_right,norm_circlePoint hr] using hrR

def circularCoeff (b : ℕ → ℂ) (j : ℕ) (r : ℝ) (k : ℕ) : ℂ :=
  ((k+j).choose j : ℂ) * b (k+j) * (r : ℂ)^k

theorem circularTaylor {R r : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hr : 0 ≤ r) (hrR : r < R) (j : ℕ) :
    angleSeries (circularCoeff (fun n => jet f n 0) j r) (jetCircle hf hr hrR j) := by
  apply angle_of_pointwise
  · have mem : ‖(r : ℂ)‖ < R := by simpa [abs_of_nonneg hr] using hrR
    exact (jet_taylor hf j mem).summable.norm
  · intro x
    have e := jet_taylor hf j (show ‖circlePoint r x‖ < R by rwa [norm_circlePoint hr])
    convert! e using 1
    ext k
    simp only [circlePoint,circularCoeff,mul_pow]
    ring


/-! ## Cauchy estimates and the product rule -/

open Metric Finset Filter Set
open scoped Topology

theorem compact_jets {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (incl : K ⊆ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ z ∈ K, ∀ j, ‖jet f j z‖ ≤ C*B^j := by
  obtain ⟨d,hd,sub⟩ := hK.exists_cthickening_subset_open hU incl
  have compact : IsCompact (cthickening d K) := hK.cthickening
  have fc : ContinuousOn (fun z => ‖f z‖) (cthickening d K) :=
    (hf.continuousOn.mono sub).norm
  obtain ⟨M,hM⟩ := compact.bddAbove_image fc
  refine ⟨max M 0,d⁻¹,le_max_right _ _,inv_pos.mpr hd,?_⟩
  intro z hz j
  have cb := closedBall_subset_cthickening hz d
  have hol := hf.differentiableOn.diffContOnCl_ball (cb.trans sub)
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hd hol
    (C := max M 0) (fun w hw => (hM (mem_image_of_mem _ (cb (sphere_subset_closedBall hw)))).trans (le_max_left _ _))
  have fac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  rw [jet,norm_mul,norm_inv,show ‖(j.factorial : ℂ)‖ = (j.factorial : ℝ) by simp,← div_eq_inv_mul]
  apply (div_le_iff₀ fac).mpr
  calc
    _ ≤ _ := b
    _ = _ := by rw [inv_pow]; ring

theorem jet_add {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (j : ℕ) :
    jet (fun x => f x + g x) j z = jet f j z + jet g j z := by
  simp only [jet,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem jet_product {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (j : ℕ) :
    jet (fun x => f x * g x) j z = ∑ i ∈ range (j+1), jet f i z * jet g (j-i) z := by
  change (j.factorial : ℂ)⁻¹ * iteratedDeriv j (f * g) z = _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := by have := mem_range.mp hi; omega
  have hfac : (j.choose i : ℂ) * (i.factorial : ℂ) * ((j-i).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have fi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have fj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have fij : ((j-i).factorial : ℂ) ≠ 0 := by exact_mod_cast (j-i).factorial_ne_zero
  unfold jet
  field_simp [fi,fj,fij]
  linear_combination (iteratedDeriv i f z * iteratedDeriv (j-i) g z) * hfac

theorem jet_germ {f g : ℂ → ℂ} {z : ℂ} (e : f =ᶠ[𝓝 z] g) (j : ℕ) :
    jet f j z = jet g j z := by
  unfold jet
  rw [e.iteratedDeriv_eq j]

@[simp] theorem zeroth_jet (f : ℂ → ℂ) (z : ℂ) : jet f 0 z = f z := by simp [jet]

theorem multiplier_estimate {G H m p : ℂ → ℂ} {z : ℂ} (g : AnalyticAt ℂ G z)
    (hm : AnalyticAt ℂ m z) (hp : AnalyticAt ℂ p z)
    (e : H =ᶠ[𝓝 z] fun w => m w * G w + p w) {C B rho : ℝ}
    (small : ‖m z‖ ≤ rho) (mb : ∀ i, ‖jet m i z‖ ≤ C*B^i)
    (pb : ∀ i, ‖jet p i z‖ ≤ C*B^i) (j : ℕ) :
    ‖jet H j z‖ ≤ C*B^j + rho * ‖jet G j z‖ +
      ∑ i ∈ range j, C*B^(i+1)*‖jet G (j-(i+1)) z‖ := by
  have hmG : AnalyticAt ℂ (fun w => m w * G w) z := hm.mul g
  rw [jet_germ e,jet_add hmG hp,jet_product hm g,sum_range_succ']
  simp only [zeroth_jet,Nat.sub_zero]
  change ‖(∑ i ∈ range j, jet m (i+1) z * jet G (j-(i+1)) z) + m z * jet G j z + jet p j z‖ ≤ _
  have rest : ‖∑ i ∈ range j, jet m (i+1) z * jet G (j-(i+1)) z‖ ≤
      ∑ i ∈ range j, C*B^(i+1)*‖jet G (j-(i+1)) z‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (mb _) (norm_nonneg _)
  have first : ‖m z * jet G j z‖ ≤ rho * ‖jet G j z‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_add_le ..).trans (add_le_add rest first)) (pb j)
    _ = _ := by ring


/-! ## Connectedness of the continuation domain inside each disk -/

open Set Metric Complex

def regularSet (q : ℝ) : Set ℂ := {z | q*‖z‖ < ‖1+z‖}

theorem regular_open (q : ℝ) : IsOpen (regularSet q) :=
  isOpen_lt (continuous_const.mul continuous_norm) ((continuous_const.add continuous_id).norm)

private theorem one_add_sq (z : ℂ) : ‖1+z‖^2 = 1 + ‖z‖^2 + 2*z.re := by
  simp [Complex.sq_norm,Complex.normSq_add]

private theorem rotate_right (z : ℂ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    z.re ≤ (circleMap 0 ‖z‖ (t*z.arg)).re := by
  have hz : circleMap 0 ‖z‖ z.arg = z := by
    rw [circleMap_zero, norm_mul_exp_arg_mul_I]
  calc
    z.re = ‖z‖ * Real.cos z.arg := by conv_lhs => rw [← hz, circleMap_zero_re]
    _ ≤ ‖z‖ * Real.cos (t*z.arg) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Real.cos_abs z.arg, ← Real.cos_abs (t*z.arg)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_arg_le_pi _)
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    _ = _ := (circleMap_zero_re ..).symm

theorem regular_disk_paths {q R : ℝ} (q1 : q < 1) (R0 : 0 < R) :
    IsPathConnected (ball (0 : ℂ) R ∩ regularSet q) := by
  refine ⟨0,⟨mem_ball_self R0, by simp [regularSet]⟩,?_⟩
  intro z hz
  have zr : ‖z‖ < R := by simpa using hz.1
  have hq : q*‖z‖ < ‖1+z‖ := hz.2
  have posSegment : JoinedIn (ball (0 : ℂ) R ∩ regularSet q) 0 (‖z‖ : ℂ) := by
    apply JoinedIn.ofLine (f := fun t : ℝ => ((t*‖z‖ : ℝ) : ℂ))
    · fun_prop
    · simp
    · simp
    · rintro _ ⟨t,ht,rfl⟩
      have prod : 0 ≤ t*‖z‖ := mul_nonneg ht.1 (norm_nonneg _)
      have upper := mul_le_of_le_one_left (norm_nonneg z) ht.2
      have qB := mul_le_of_le_one_left prod q1.le
      constructor
      · simpa [mem_ball, abs_of_nonneg ht.1] using upper.trans_lt zr
      · change q*‖((t*‖z‖:ℝ):ℂ)‖ < ‖1+((t*‖z‖:ℝ):ℂ)‖
        rw [← ofReal_one,← ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg prod,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t*‖z‖)]
        linarith
  apply posSegment.trans
  apply JoinedIn.ofLine (f := fun t : ℝ => circleMap 0 ‖z‖ (t*z.arg))
  · fun_prop
  · simp [circleMap]
  · simp [circleMap_zero, norm_mul_exp_arg_mul_I]
  · rintro _ ⟨t,ht,rfl⟩
    let w := circleMap 0 ‖z‖ (t*z.arg)
    have wn : ‖w‖ = ‖z‖ := by simp [w, norm_circleMap_zero]
    have sq : ‖1+z‖^2 ≤ ‖1+w‖^2 := by
      rw [one_add_sq,one_add_sq,wn]
      linarith [rotate_right z ht]
    have le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq
    change w ∈ ball 0 R ∩ regularSet q
    exact ⟨by simpa only [mem_ball,dist_zero_right,wn] using zr, by
      change q*‖w‖ < ‖1+w‖
      rw [wn]
      exact hq.trans_le le⟩


/-! ## The binomial generating function -/

open Set Filter Metric FormalMultilinearSeries
open scoped Topology

def ser (b : ℕ → ℂ) := ofScalars ℂ b
def sumFunction (b : ℕ → ℂ) := (ser b).sum

theorem geometric_radius {b : ℕ → ℂ} {q C : ℝ} (hq : 0 < q) (bound : ∀ n, ‖b n‖ ≤ C*q^n) :
    ENNReal.ofReal q⁻¹ ≤ (ser b).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hq).le]
  apply (ser b).le_radius_of_bound C
  intro n
  rw [ser,ofScalars_norm]
  change ‖b n‖ * (q⁻¹)^n ≤ C
  calc
    _ ≤ C*q^n*(q⁻¹)^n := mul_le_mul_of_nonneg_right (bound n) (by positivity)
    _ = C := by rw [inv_pow]; field_simp

theorem in_series_ball {b : ℕ → ℂ} {C q : ℝ} (hq : 0 < q) (hb : ∀ n, ‖b n‖ ≤ C*q^n)
    {w : ℂ} (inside : q*‖w‖ < 1) : w ∈ eball (0 : ℂ) (ser b).radius := by
  apply eball_subset_eball (geometric_radius hq hb)
  rw [eball_ofReal,mem_ball,dist_zero_right,← one_div]
  exact (lt_div_iff₀ hq).mpr (by linarith)

theorem sum_on_ball {b : ℕ → ℂ} (p : 0 < (ser b).radius) {w : ℂ}
    (inside : w ∈ eball (0 : ℂ) (ser b).radius) :
    HasSum (fun n : ℕ => b n * w^n) (sumFunction b w) := by
  have e := ((ser b).hasFPowerSeriesOnBall p).hasSum inside
  simpa only [ser,ofScalars_apply_eq,smul_eq_mul,zero_add,sumFunction] using e

theorem jet_of_power_series {f : ℂ → ℂ} {b : ℕ → ℂ} {z : ℂ}
    (h : HasFPowerSeriesAt f (ser b) z) (n : ℕ) : jet f n z = b n := by
  have eq := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  have c := congrFun (ofScalars_series_injective ℂ ℂ eq) n
  simpa [jet,div_eq_inv_mul] using c

theorem jet_mul_coord_succ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jet (fun z => z*f z) (n+1) 0 = jet f n 0 := by
  have hcoord (i : ℕ) : jet (fun z : ℂ => z) i 0 = if i = 1 then 1 else 0 := by
    have hp := iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (m := 1) (n := i)
    simp only [pow_one,Nat.factorial_one] at hp
    by_cases hi : i = 1
    · subst i
      simp [jet,hp]
    · simp [jet,hp,hi]
  rw [jet_product (f := fun z : ℂ => z) analyticAt_id hf]
  simp only [hcoord,ite_mul,one_mul,zero_mul]
  simp

theorem jet_const_succ (c : ℂ) (n : ℕ) : jet (fun _ : ℂ => c) (n+1) 0 = 0 := by
  simp [jet,iteratedDeriv_const]

def mobius (z : ℂ) := z/(1+z)
def shifted (a : ℕ → ℂ) (l k : ℕ) := a (l+k)
def continuation (a : ℕ → ℂ) (l : ℕ) (z : ℂ) :=
  sumFunction (shifted a l) (mobius z) / (1+z)

theorem shifted_bound {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (l k : ℕ) : ‖shifted a l k‖ ≤ C*q^k := by
  apply (bound (l+k)).trans
  rw [pow_add]
  have t : q^l ≤ 1 := pow_le_one₀ q0.le q1.le
  nlinarith [mul_le_mul_of_nonneg_right t (mul_nonneg C0 (pow_nonneg q0.le k))]

theorem mobius_regular {q : ℝ} (q0 : 0 ≤ q) {z : ℂ} (h : z ∈ regularSet q) :
    1+z ≠ 0 ∧ q * ‖mobius z‖ < 1 := by
  change q*‖z‖ < ‖1+z‖ at h
  have den := (mul_nonneg q0 (norm_nonneg _)).trans_lt h
  refine ⟨norm_pos_iff.mp den,?_⟩
  rw [mobius,norm_div,← mul_div_assoc]
  exact (div_lt_one den).2 h

theorem continuation_analytic {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (l : ℕ) :
    AnalyticOnNhd ℂ (continuation a l) (regularSet q) := by
  intro z hz
  obtain ⟨den,inn⟩ := mobius_regular q0.le hz
  have hA := (ser (shifted a l)).analyticOnNhd _ (in_series_ball q0 (shifted_bound C0 q0 q1 bound l) inn)
  have hz' : AnalyticAt ℂ mobius z := analyticAt_id.div (analyticAt_const.add analyticAt_id) den
  exact (hA.comp hz').div (analyticAt_const.add analyticAt_id) den

theorem continuation_zero (a : ℕ → ℂ) (l : ℕ) : continuation a l 0 = a l := by
  change ofScalarsSum (shifted a l) (mobius 0) / (1+0) = _
  simp [mobius,shifted]

theorem continuation_shift {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (l : ℕ) {z : ℂ} (hz : z ∈ regularSet q) :
    continuation a l z + z * continuation a l z = a l + z * continuation a (l+1) z := by
  obtain ⟨den,inn⟩ := mobius_regular q0.le hz
  let w := mobius z
  have ha (t : ℕ) : HasSum (fun k : ℕ => shifted a t k * w^k) (sumFunction (shifted a t) w) := by
    have inside := in_series_ball q0 (shifted_bound C0 q0 q1 bound t) inn
    exact sum_on_ball (bot_le.trans_lt (mem_eball.mp inside)) inside
  have tail := (ha (l+1)).mul_left w
  have add : sumFunction (shifted a l) w = a l + w * sumFunction (shifted a (l+1)) w := by
    rw [← (ha l).tsum_eq, ← tail.tsum_eq, (ha l).summable.tsum_eq_zero_add]
    simp only [shifted,pow_zero,mul_one,Nat.add_zero]
    congr 1
    apply tsum_congr
    intro k
    rw [pow_succ]
    have en : l+(k+1) = l+1+k := by omega
    rw [en]
    ring
  change sumFunction (shifted a l) w / (1+z) + z*(sumFunction (shifted a l) w/(1+z)) =
    a l + z * (sumFunction (shifted a (l+1)) w/(1+z))
  rw [add]
  dsimp only [w,mobius]
  field_simp

theorem binomial_jets {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (n l : ℕ) :
    jet (continuation a l) n 0 = ((fwdDiff 1)^[n] a) l := by
  have reg : (0 : ℂ) ∈ regularSet q := by simp [regularSet]
  have analytic (k : ℕ) : AnalyticAt ℂ (continuation a k) 0 :=
    continuation_analytic C0 q0 q1 bound k 0 reg
  induction n generalizing l with
  | zero => simp [continuation_zero]
  | succ n ih =>
    have id : (fun z => continuation a l z + z*continuation a l z) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => a l + z*continuation a (l+1) z) := by
      filter_upwards [(regular_open q).mem_nhds reg] with z hz
      exact continuation_shift C0 q0 q1 bound l hz
    have eq := jet_germ id (n+1)
    have mult (t : ℕ) : AnalyticAt ℂ (fun z => z*continuation a t z) 0 :=
      analyticAt_id.mul (analytic t)
    rw [jet_add (analytic l) (mult l),jet_add analyticAt_const (mult (l+1)),
      jet_const_succ,zero_add,jet_mul_coord_succ (analytic l),jet_mul_coord_succ (analytic (l+1))] at eq
    rw [Function.iterate_succ_apply',fwdDiff,← ih (l+1),← ih l]
    linear_combination eq


/-! ## Extension of the Taylor radius from uniform circle estimates -/

open Set Metric Filter Finset
open scoped Topology

theorem enlarge_from_jets {G H : ℂ → ℂ} {R rho C B : ℝ} (R0 : 0 < R)
    (g : AnalyticOnNhd ℂ G (ball 0 R)) (h : AnalyticOnNhd ℂ H (ball 0 R))
    (dom : ∀ n, ‖jet G n 0‖ ≤ ‖jet H n 0‖)
    (rho0 : 0 ≤ rho) (rho1 : rho < 1) (C0 : 0 ≤ C) (B0 : 0 ≤ B)
    (pt : ∀ z : ℂ, R/2 ≤ ‖z‖ → ‖z‖ < R → ∀ j,
      ‖jet H j z‖ ≤ C*B^j + rho*‖jet G j z‖ +
        ∑ i ∈ range j, C*B^(i+1)*‖jet G (j-(i+1)) z‖) :
    ENNReal.ofReal R < (FormalMultilinearSeries.ofScalars ℂ (fun n => jet G n 0)).radius := by
  let gap := 1-rho
  have gp : 0 < gap := sub_pos.mpr rho1
  let K := B + (1 + (2*C*B)/gap)
  let D := 2*C/gap
  have d0 : 0 ≤ D := div_nonneg (by positivity) gp.le
  have cb0 : 0 ≤ 2*C*B/gap := by positivity
  have bk : B < K := by dsimp [K]; linarith
  have kp := B0.trans_lt bk
  have small : C*(B/(K-B)) ≤ (1-rho)/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr bk)).mpr
    change C*B ≤ gap / 2 * (K - B)
    dsimp only [K]
    field_simp [gp.ne']
    nlinarith
  have base : 2*C ≤ (1-rho)*D := by
    change 2*C ≤ gap*(2*C/gap)
    field_simp [gp.ne']
    linarith
  have coeff_bound (r : ℝ) (hr : R/2 ≤ r) (rr : r < R) (n j : ℕ) (jn : j ≤ n) :
      ‖jet G n 0‖*(n.choose j : ℝ)*r^(n-j) ≤ D*K^j := by
    have r0 : 0 ≤ r := by linarith
    let U (i : ℕ) := ‖circleLp (jetCircle g r0 rr i)‖
    have estimate (a : ℕ) : (1-rho)*U a ≤ C*B^a +
        C * (∑ i ∈ Finset.range a, B^(i+1)*U (a-(i+1))) := by
      have d := circle_domination (circularTaylor g r0 rr a) (circularTaylor h r0 rr a)
        (fun k => by
          simp only [circularCoeff,norm_mul]
          gcongr
          apply dom)
      have p := circle_majorant (range a) (jetCircle h r0 rr a) (jetCircle g r0 rr a)
        (fun i => jetCircle g r0 rr (a-(i+1))) (c := C*B^a) (by positivity) rho0
        (w := fun i => C*B^(i+1)) (fun i _ => by positivity) (fun x => by
          have rge : R/2 ≤ ‖circlePoint r x‖ := by simpa only [norm_circlePoint r0] using hr
          have rlt : ‖circlePoint r x‖ < R := by simpa only [norm_circlePoint r0] using rr
          exact pt _ rge rlt a)
      have both := d.trans p
      change U a ≤ C*B^a + rho*U a + ∑ i ∈ range a, C*B^(i+1)*U (a-(i+1)) at both
      simp only [Finset.mul_sum,mul_assoc] at both ⊢
      linarith only [both]
    have uj := convolution_bound (U := U) gp C0 B0 bk d0 small base estimate j
    have co := (coeff_le_circle (circularTaylor g r0 rr j) (n-j)).trans uj
    simpa only [circularCoeff,Nat.sub_add_cancel jn,norm_mul,norm_pow,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r0,mul_comm (n.choose j : ℝ) ‖jet G n 0‖]
      using co
  have limit_bound (n j : ℕ) (hn : j ≤ n) :
      ‖jet G n 0‖*(n.choose j : ℝ)*R^(n-j) ≤ D*K^j := by
    have tend : ContinuousAt (fun r : ℝ => ‖jet G n 0‖*(n.choose j : ℝ)*r^(n-j)) R := by fun_prop
    apply le_of_tendsto (tend.continuousWithinAt (s := Iio R))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self R0))] with r lo hi
    exact coeff_bound r (le_of_lt hi) lo n j hn
  let t := 1/(2*K)
  have t0 : 0 < t := by dsimp [t]; positivity
  have kt : K*t < 1 := by dsimp [t]; field_simp; linarith
  let r : NNReal := ⟨R+t,by linarith⟩
  have rad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n => jet G n 0)).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ (D/(1-K*t))
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    have b := binomial_enlargement t0.le kp.le d0 kt (fun n => ‖jet G n 0‖)
      (by simpa only [abs_of_nonneg (norm_nonneg _)] using limit_bound) n
    rw [show (r : ℝ) = R+t by rfl]
    simpa only [abs_of_nonneg (norm_nonneg _)] using b
  apply lt_of_lt_of_le _ rad
  rw [ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal R < ENNReal.ofReal (R+t)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg R0.le).mpr (lt_add_of_pos_right _ t0)


/-! ## The regular and contracting portions of the circle -/

open Set Metric Filter
open scoped Topology

def multFactor (z : ℂ) : ℂ := (1+z)/z
def poleTerm (b z : ℂ) : ℂ := -b/z

theorem multiplier_analytic {z : ℂ} (nz : z ≠ 0) : AnalyticAt ℂ multFactor z :=
  (analyticAt_const.add analyticAt_id).div analyticAt_id nz

theorem pole_analytic {z : ℂ} (nz : z ≠ 0) (b : ℂ) : AnalyticAt ℂ (poleTerm b) z :=
  analyticAt_const.div analyticAt_id nz

theorem window_estimate {R q rho : ℝ} (R0 : 0 < R) (qr : q < rho) (rho0 : 0 ≤ rho)
    {G H F : ℂ → ℂ} (g : AnalyticOnNhd ℂ G (ball 0 R)) (f : AnalyticOnNhd ℂ F (regularSet q))
    (agrees : EqOn G F (ball 0 R ∩ regularSet q)) {b : ℂ}
    (he : ∀ z ∈ ball 0 R, z ≠ 0 → H =ᶠ[𝓝 z] fun w => multFactor w * G w + poleTerm b w) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ z : ℂ, R/2 ≤ ‖z‖ → ‖z‖ < R → ∀ j,
      ‖jet H j z‖ ≤ C*B^j + rho*‖jet G j z‖ +
        ∑ i ∈ Finset.range j, C*B^(i+1)*‖jet G (j-(i+1)) z‖ := by
  let ann : Set ℂ := closedBall 0 R ∩ {z | R/2 ≤ ‖z‖}
  let arc : Set ℂ := ann ∩ {z | rho*‖z‖ ≤ ‖1+z‖}
  let S : Set ℂ := {0}ᶜ
  have aK : IsCompact ann := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have bK : IsCompact arc := aK.inter_right (isClosed_le (continuous_const.mul continuous_norm)
    ((continuous_const.add continuous_id).norm))
  have aS : ann ⊆ S := by
    intro z hz
    have lo : R/2 ≤ ‖z‖ := hz.2
    exact norm_pos_iff.mp (by linarith)
  have bS : arc ⊆ regularSet q ∩ S := by
    rintro z ⟨az,cond⟩
    have zpos := norm_pos_iff.mpr (aS az)
    exact ⟨(mul_lt_mul_of_pos_right qr zpos).trans_le cond,aS az⟩
  have oS : IsOpen S := isClosed_singleton.isOpen_compl
  obtain ⟨c1,b1,c1pos,b1pos,mBound⟩ := compact_jets aK oS aS
    (f := multFactor) (fun _ hz => multiplier_analytic hz)
  obtain ⟨c2,b2,c2pos,b2pos,pBound⟩ := compact_jets aK oS aS
    (f := poleTerm b) (fun _ hz => pole_analytic hz b)
  let extH := fun w => multFactor w * F w + poleTerm b w
  have eh : AnalyticOnNhd ℂ extH (regularSet q ∩ S) := fun z hz =>
    ((multiplier_analytic hz.2).mul (f z hz.1)).add (pole_analytic hz.2 b)
  obtain ⟨c3,b3,c3pos,b3pos,hBound⟩ := compact_jets bK ((regular_open q).inter oS) bS eh
  let C := max c1 (max c2 c3)
  let B := max b1 (max b2 b3)
  have C0 : 0 ≤ C := c1pos.trans (le_max_left _ _)
  have B0 : 0 ≤ B := b1pos.le.trans (le_max_left _ _)
  have up {u v : ℝ} (uC : u ≤ C) (v0 : 0 ≤ v) (vB : v ≤ B) (j : ℕ) :
      u*v^j ≤ C*B^j := mul_le_mul uC (pow_le_pow_left₀ v0 vB j) (pow_nonneg v0 _) C0
  refine ⟨C,B,C0,B0,?_⟩
  intro z lo hi j
  have mem : z ∈ ball (0 : ℂ) R := by simpa using hi
  have az : z ∈ ann := ⟨ball_subset_closedBall mem,lo⟩
  have nz : z ≠ 0 := aS az
  have eq := he z mem nz
  by_cases reg : rho*‖z‖ ≤ ‖1+z‖
  · have arcZ : z ∈ arc := ⟨az,reg⟩
    have loc := agrees.eventuallyEq_of_mem ((isOpen_ball.inter (regular_open q)).mem_nhds
      (show z ∈ ball 0 R ∩ regularSet q from ⟨mem,(bS arcZ).1⟩))
    have locH : H =ᶠ[𝓝 z] extH := by
      filter_upwards [eq,loc] with w hw heq
      simpa only [extH,heq] using hw
    rw [jet_germ locH]
    apply (hBound z arcZ j).trans
    have lim := up ((le_max_right c2 c3).trans (le_max_right c1 _)) b3pos.le
      ((le_max_right b2 b3).trans (le_max_right b1 _)) j
    have nonneg : 0 ≤ ∑ i ∈ Finset.range j, C*B^(i+1)*‖jet G (j-(i+1)) z‖ := by positivity
    linarith [mul_nonneg rho0 (norm_nonneg (jet G j z))]
  · have sm : ‖multFactor z‖ ≤ rho := by
      rw [multFactor,norm_div,div_le_iff₀ (norm_pos_iff.mpr nz)]
      exact (lt_of_not_ge reg).le
    apply multiplier_estimate (g z mem) (multiplier_analytic nz) (pole_analytic nz b) eq sm
    · exact fun i => (mBound z az i).trans (up (le_max_left _ _) b1pos.le (le_max_left _ _) i)
    · exact fun i => (pBound z az i).trans (up ((le_max_left c2 c3).trans (le_max_right _ _))
        b2pos.le ((le_max_left b2 b3).trans (le_max_right _ _)) i)


/-! ## The Taylor radius and the shifted sequence -/

open Set Metric Filter FormalMultilinearSeries
open scoped Topology

theorem regular_identity {q R : ℝ} (q1 : q < 1) (R0 : 0 < R) {G F : ℂ → ℂ}
    (gd : AnalyticOnNhd ℂ G (ball 0 R)) (fd : AnalyticOnNhd ℂ F (regularSet q))
    (germ : G =ᶠ[𝓝 0] F) : EqOn G F (ball 0 R ∩ regularSet q) :=
  (gd.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (fd.mono inter_subset_right)
    (regular_disk_paths q1 R0).isConnected.isPreconnected
    ⟨mem_ball_self R0, by simp [regularSet]⟩ germ

private theorem at_infinity :
    Tendsto (fun z : ℂ => (1+z)⁻¹) (cocompact ℂ) (𝓝 0) ∧
      (∀ᶠ z : ℂ in cocompact ℂ, 1+z ≠ 0) ∧ Tendsto mobius (cocompact ℂ) (𝓝 1) := by
  have invt : Tendsto (fun z : ℂ => (1+z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_const_add_cobounded 1)
  have dn : ∀ᶠ z : ℂ in cocompact ℂ, 1+z ≠ 0 := by
    filter_upwards [(isCompact_singleton (x := (-1 : ℂ))).compl_mem_cocompact] with z hz
    have nz : z ≠ -1 := hz
    intro e
    apply nz
    linear_combination e
  refine ⟨invt,dn,?_⟩
  have t := (tendsto_const_nhds (x := (1 : ℂ))).sub invt
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [dn] with z nz
  change 1-(1+z)⁻¹ = z/(1+z)
  field_simp
  ring

theorem continuation_infinity {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (l : ℕ) :
    Tendsto (continuation a l) (cocompact ℂ) (𝓝 0) ∧
      ∀ᶠ z : ℂ in cocompact ℂ, z ∈ regularSet q := by
  obtain ⟨invt,dn,mt⟩ := at_infinity
  have inn : q * ‖(1 : ℂ)‖ < 1 := by simpa using q1
  have A := (ser (shifted a l)).analyticOnNhd _ (in_series_ball q0 (shifted_bound C0 q0 q1 bound l) inn)
  constructor
  · change Tendsto (fun z => (ser (shifted a l)).sum (mobius z) / (1+z)) _ _
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using (A.continuousAt.tendsto.comp mt).mul invt
  · have near := (mt.norm.const_mul q).eventually (Iio_mem_nhds inn)
    filter_upwards [dn,near] with z nz hz
    change q*‖mobius z‖ < 1 at hz
    rw [mobius,norm_div,← mul_div_assoc,div_lt_one (norm_pos_iff.mpr nz)] at hz
    exact hz

theorem jets_power_germ {F : ℂ → ℂ} (a : AnalyticAt ℂ F 0) :
    HasFPowerSeriesAt F (ser (fun n => jet F n 0)) 0 := by
  simpa [ser,jet,div_eq_inv_mul] using a.hasFPowerSeriesAt

theorem sum_germ {F : ℂ → ℂ} {b : ℕ → ℂ} (h : HasFPowerSeriesAt F (ser b) 0) :
    0 < (ser b).radius ∧ sumFunction b =ᶠ[𝓝 0] F := by
  obtain ⟨r,p⟩ := h
  have rad := p.r_pos.trans_le p.r_le
  refine ⟨rad,?_⟩
  have equal := ((ser b).hasFPowerSeriesOnBall rad).mono p.r_pos p.r_le
  exact (equal.unique p).eventuallyEq_of_mem (eball_mem_nhds _ p.r_pos)

theorem identically_zero_of_differences {a : ℕ → ℂ} (ha : ∀ n, ((fwdDiff 1)^[n] a) 0 = 0) : a = 0 := by
  have all (k : ℕ) : ∀ n, ((fwdDiff 1)^[n] a) k = 0 := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      intro n
      have t := ih (n+1)
      rw [Function.iterate_succ_apply',fwdDiff,ih n,sub_zero] at t
      exact t
  exact funext fun k => all k 0

theorem represent_on_disk {b : ℕ → ℂ} {q R : ℝ} {F : ℂ → ℂ} (q1 : q < 1)
    (R0 : 0 < R) (mem : ball 0 R ⊆ eball (0 : ℂ) (ser b).radius)
    (f : AnalyticOnNhd ℂ F (regularSet q)) (eq : sumFunction b =ᶠ[𝓝 0] F) :
    EqOn (sumFunction b) F (ball 0 R ∩ regularSet q) :=
  regular_identity q1 R0 ((ser b).analyticOnNhd.mono mem) f eq

theorem finite_radius {a : ℕ → ℂ} {q C : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (q1 : q < 1)
    (bound : ∀ n, ‖a n‖ ≤ C*q^n) (nz : a ≠ 0) {b : ℕ → ℂ}
    (eqb : ∀ n, b n = ((fwdDiff 1)^[n] a) 0)
    (eq : sumFunction b =ᶠ[𝓝 0] continuation a 0) : (ser b).radius ≠ ⊤ := by
  intro top
  have gd : Differentiable ℂ (sumFunction b) := fun z =>
    ((ser b).analyticOnNhd z (by simp [top])).differentiableAt
  have equals : EqOn (sumFunction b) (continuation a 0) (regularSet q) := by
    intro z hz
    have sz : 0 < ‖z‖+1 := by positivity
    apply represent_on_disk q1 sz (by simp [top]) (continuation_analytic C0 q0 q1 bound 0) eq
    exact ⟨by simp, hz⟩
  obtain ⟨t,reg⟩ := continuation_infinity C0 q0 q1 bound 0
  have zero := gd.eq_const_of_tendsto_cocompact (t.congr' (equals.symm.eventuallyEq_of_mem reg))
  apply nz
  apply identically_zero_of_differences
  intro n
  rw [← eqb n,← jet_of_power_series (((ser b).hasFPowerSeriesOnBall (by simp [top])).hasFPowerSeriesAt) n]
  change jet (sumFunction b) n 0 = _
  rw [zero]
  simp [jet]

def shiftSum (G : ℂ → ℂ) := fun z => G z + dslope G 0 z

theorem shift_analytic {G : ℂ → ℂ} {R : ℝ} (R0 : 0 < R) (g : AnalyticOnNhd ℂ G (ball 0 R)) :
    AnalyticOnNhd ℂ (shiftSum G) (ball 0 R) := by
  have h := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) R0)).mpr g.differentiableOn
  exact (g.differentiableOn.add h).analyticOnNhd isOpen_ball

theorem shift_representation (G : ℂ → ℂ) {z : ℂ} (nz : z ≠ 0) :
    shiftSum G =ᶠ[𝓝 z] fun w => multFactor w * G w + poleTerm (G 0) w := by
  filter_upwards [isOpen_ne.mem_nhds nz] with w hw
  simp only [shiftSum,dslope_of_ne G hw,slope,vsub_eq_sub,sub_zero,smul_eq_mul,multFactor,poleTerm]
  field_simp
  ring

theorem jet_from_coeff {P : FormalMultilinearSeries ℂ ℂ ℂ} {f : ℂ → ℂ} {z : ℂ}
    (p : HasFPowerSeriesAt f P z) (n : ℕ) : jet f n z = P.coeff n := by
  have eq := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n)
    (p.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries p)
  simpa only [coeff_ofScalars,jet,div_eq_inv_mul] using eq

theorem shift_coefficients {b : ℕ → ℂ} (rad : 0 < (ser b).radius) (n : ℕ) :
    jet (shiftSum (sumFunction b)) n 0 = b n + b (n+1) := by
  have h : HasFPowerSeriesAt (sumFunction b) (ser b) 0 := ((ser b).hasFPowerSeriesOnBall rad).hasFPowerSeriesAt
  have hs := h.has_fpower_series_dslope_fslope
  change jet (fun w => sumFunction b w + dslope (sumFunction b) 0 w) n 0 = _
  rw [jet_add h.analyticAt hs.analyticAt,jet_of_power_series h,jet_from_coeff hs,coeff_fslope,
    ser,coeff_ofScalars]

/-! ## Opposite signs at arbitrarily high orders -/

open Set Metric Filter
open scoped Topology

theorem strict_difference_complex {a : ℕ → ℂ} (decay : GeometricDecay a) (nz : a ≠ 0) :
    ∃ n : ℕ, ‖((fwdDiff 1)^[n] a) 1‖ < ‖((fwdDiff 1)^[n] a) 0‖ := by
  by_contra! domination
  obtain ⟨C,q,C0,q0,q1,bound⟩ := decay
  let F := continuation a 0
  let b (n : ℕ) := jet F n 0
  have eqb (n : ℕ) : b n = ((fwdDiff 1)^[n] a) 0 := binomial_jets C0 q0 q1 bound _ _
  have f : AnalyticOnNhd ℂ F (regularSet q) := continuation_analytic C0 q0 q1 bound 0
  have origin : (0 : ℂ) ∈ regularSet q := by simp [regularSet]
  have Fpower : HasFPowerSeriesAt F (ser b) 0 := jets_power_germ (f 0 origin)
  obtain ⟨pos,germ⟩ := sum_germ Fpower
  have fin := finite_radius C0 q0 q1 bound nz eqb germ
  let R := (ser b).radius.toReal
  have R0 : 0 < R := ENNReal.toReal_pos pos.ne' fin
  have ER : ENNReal.ofReal R = (ser b).radius := ENNReal.ofReal_toReal fin
  have disk : ball (0 : ℂ) R = eball 0 (ser b).radius := by rw [← Metric.eball_ofReal,ER]
  let G := sumFunction b
  have g : AnalyticOnNhd ℂ G (ball 0 R) := by rw [disk]; exact (ser b).analyticOnNhd
  have power : HasFPowerSeriesAt G (ser b) 0 := ((ser b).hasFPowerSeriesOnBall pos).hasFPowerSeriesAt
  have realb (n : ℕ) : jet G n 0 = b n := jet_of_power_series power n
  have dom (n : ℕ) : ‖jet G n 0‖ ≤ ‖jet (shiftSum G) n 0‖ := by
    rw [realb n,shift_coefficients pos,eqb n,eqb (n+1),Function.iterate_succ_apply',fwdDiff,zero_add]
    simpa only [add_sub_cancel] using domination n
  have agrees : EqOn G F (ball 0 R ∩ regularSet q) := regular_identity q1 R0 g f germ
  let rho := (q+1)/2
  have qr : q < rho := by dsimp [rho]; linarith
  have r0 : 0 ≤ rho := q0.le.trans qr.le
  have r1 : rho < 1 := by dsimp [rho]; linarith
  obtain ⟨C',B,c0,b0,win⟩ := window_estimate R0 qr r0 g f agrees
    (fun z _ nz' => shift_representation G nz')
  have large := enlarge_from_jets R0 g (shift_analytic R0 g) dom r0 r1 c0 b0 win
  have equal : (fun n => jet G n 0) = b := funext realb
  rw [equal,ER] at large
  exact lt_irrefl _ large

private theorem complex_diff (a : ℕ → ℝ) (n k : ℕ) :
    ((fwdDiff 1)^[n] (fun k => (a k : ℂ))) k = (((fwdDiff 1)^[n] a) k : ℂ) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',fwdDiff,Complex.ofReal_sub,ih]

theorem strict_difference_real (a : ℕ → ℝ) (decay : GeometricDecay a) (nz : a ≠ 0) :
    ∃ n : ℕ, |((fwdDiff 1)^[n] a) 1| < |((fwdDiff 1)^[n] a) 0| := by
  let b (k : ℕ) : ℂ := a k
  have bd : GeometricDecay b := by
    obtain ⟨C,q,C0,q0,q1,h⟩ := decay
    exact ⟨C,q,C0,q0,q1,fun k => by simpa only [b,Complex.norm_real] using h k⟩
  have bn : b ≠ 0 := by
    intro eq
    apply nz
    funext k
    have hk := congrFun eq k
    change (a k : ℂ) = 0 at hk
    exact_mod_cast hk
  obtain ⟨n,hn⟩ := strict_difference_complex bd bn
  exact ⟨n,by simpa only [b,complex_diff,Complex.norm_real,Real.norm_eq_abs] using hn⟩

/-- Every nonzero exponentially decaying real sequence has opposite signs
at arbitrarily high orders. -/
theorem opposite_signs_arbitrarily_late {a : ℕ → ℝ} (decay : GeometricDecay a) (nz : a ≠ 0) (N : ℕ) :
    ∃ n ≥ N, Alt (fun k => a (k+1)-a k) n * Alt (fun k => a (k+1)+a k) n < 0 :=
  arbitrarily_late strict_difference_real decay nz N

/-- The hypotheses of Bobby Ocean's question imply the stronger conclusion
with an arbitrary prescribed lower bound N. -/
theorem original_sign_question (a : ℕ → ℝ) (pos : ∀ k, 0 < a k)
    (unimodal : ∃ m : ℕ, (∀ k, k < m → a k < a (k+1)) ∧ (∀ k, m ≤ k → a (k+1) < a k))
    (logconcave : ∀ k : ℕ, 1 ≤ k → a (k-1)*a (k+1) < (a k)^2) (N : ℕ) :
    ∃ n ≥ N, Alt (fun k => a (k+1)-a k) n * Alt (fun k => a (k+1)+a k) n < 0 := by
  obtain ⟨m,_,fall⟩ := unimodal
  have decay := decay_from_ratios pos (fall m le_rfl) (fun k => by
    simpa only [Nat.add_sub_cancel,Nat.add_assoc] using logconcave (k+1) (by omega))
  apply opposite_signs_arbitrarily_late decay _ N
  intro eq
  have h := pos 0
  simp [eq] at h

end BinomialSign
end


theorem OMA.solution : type_of% @OMA.S_mo_171394.main := by
  intro a pos peak concave
  obtain ⟨n, _, neg⟩ := BinomialSign.original_sign_question a pos peak concave 0
  exact ⟨n,neg⟩
