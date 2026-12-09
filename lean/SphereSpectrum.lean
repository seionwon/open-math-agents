import Mathlib

/-!
# Spectrum of the chordal exponential kernel on a sphere
Source: https://mathoverflow.net/questions/391248
Credit: @seionwon

Use normalized surface area. Expand the kernel in powers of v=(1+⟪x,y⟫)/2.
The binomial coefficients of 1−(1−v)^p, their finite Cauchy products, and an
exponential series give a formula valid at every scale and exponent. The two
finite products in powerLevel are the eigenvalues of v^j at harmonic degree l.
The indicated number of orthonormal eigenfunctions gives each degree's multiplicity.
The ordering holds in particular for the Laplace and Gaussian cases. Above
exponent two a three-point quadratic form on the sphere can be negative.
-/

open MeasureTheory Finset Real
open scoped ENNReal RealInnerProductSpace BigOperators

namespace OMA.S_mo_391248

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0:E d) 1

noncomputable def uniform (d : ℕ) : Measure (Sphere d) :=
  let μ := (volume : Measure (E d)).toSphere
  (μ Set.univ)⁻¹ • μ

noncomputable def kernel {d : ℕ} (c β : ℝ) (x y : Sphere d) : ℝ :=
  exp (-c * dist (x:E d) (y:E d) ^ β)

noncomputable def halfKernel {d : ℕ} (x y : Sphere d) : ℝ :=
  (1+inner ℝ (x:E d) (y:E d))/2

/-- Homogeneous harmonic polynomials give the spherical harmonics upon restriction. -/
def harmonic {d : ℕ} (l : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  P.IsHomogeneous l ∧ ∑ i : Fin d, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0

noncomputable def restrictPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Sphere d) : ℝ :=
  MvPolynomial.eval (fun i => (x:E d) i) P

def multiplicity (d l : ℕ) := (d+l-2).choose l+
  if l=0 then 0 else (d+l-3).choose (l-1)

noncomputable def powerLevel (d j l : ℕ) : ℝ :=
  (∏ i∈range j, (((d-1:ℕ):ℝ)+2*(i:ℝ))/(2*(((d-1:ℕ):ℝ)+i))) *
  ∏ i∈range l, ((j-i:ℕ):ℝ)/(((d-1:ℕ):ℝ)+j+i)

/-- Remainder after truncating the binomial expansion of 1−(1−v)^p at v=1. -/
noncomputable def binomialRemainder (p : ℝ) (n : ℕ) : ℝ := (-1:ℝ)^n * Ring.choose (p-1) n

noncomputable def atom (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => binomialRemainder p n - binomialRemainder p (n+1)

noncomputable def powerCoeff (p : ℝ) : ℕ → ℕ → ℝ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => ∑ i∈range (n+1), atom p i*powerCoeff p k (n-i)

noncomputable def weight (c β : ℝ) (k j : ℕ) : ℝ :=
  let A := c*(2:ℝ)^β
  exp (-A) * (A^k/(Nat.factorial k:ℝ)) * powerCoeff (β/2) k j

noncomputable def eigen (d : ℕ) (c β : ℝ) (l : ℕ) : ℝ :=
  ∑' z : ℕ × ℕ, weight c β z.1 z.2 * powerLevel d z.2 l

abbrev Index (d : ℕ) := Σ l : ℕ, Fin (multiplicity d l)

def signs : Fin 3 → ℝ := ![1,-2,1]

end OMA.S_mo_391248
open OMA.S_mo_391248 Finset Real MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace SphereSpectrum

theorem residual_zero (p : ℝ) : binomialRemainder p 0=1 := by simp [binomialRemainder]

theorem choose_step (p : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*Ring.choose p (n+1)=Ring.choose p n*(p-n) := by
  have h:=Ring.choose_smul_choose p (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right,show n.succ-n=1 by omega,Ring.choose_one_right,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] using h

theorem residual_step (p : ℝ) (n : ℕ) :
    binomialRemainder p (n+1)=binomialRemainder p n*(((n:ℝ)+1-p)/(n+1)) := by
  have h:=choose_step (p-1) n
  dsimp [binomialRemainder]
  have den : (n:ℝ)+1≠0 := by positivity
  have hdiv : Ring.choose (p-1) (n+1)=Ring.choose (p-1) n*(p-1-n)/(n+1) :=
    (eq_div_iff den).mpr (by linarith only [h])
  rw [pow_succ,hdiv];ring

theorem atom_diff (p : ℝ) (n : ℕ) : atom p (n+1)=binomialRemainder p n-binomialRemainder p (n+1) := rfl

theorem atom_closed (p : ℝ) (n : ℕ) :
    atom p n=if n=0 then 0 else (-1:ℝ)^(n+1)*Ring.choose p n := by
  cases n with
  | zero => simp [atom]
  | succ n =>
    have h:=Ring.choose_succ_succ (p-1) n
    rw [sub_add_cancel] at h
    simp only [atom,Nat.add_one_ne_zero,if_false,binomialRemainder,pow_succ,h]
    ring

theorem atom_pos_range {p : ℝ} (hp : 0≤p) (h1 : p≤1) (n : ℕ) : 0≤atom p n := by
  have hr (k : ℕ) : 0≤binomialRemainder p k := by
    induction k with
    | zero => rw [residual_zero];norm_num
    | succ k ih =>
      rw [residual_step]
      exact mul_nonneg ih (div_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by positivity))
  cases n with
  | zero => simp [atom]
  | succ n =>
    rw [atom_diff,residual_step]
    have ratio : ((n:ℝ)+1-p)/(n+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left ratio (hr n)]

theorem atom_one (p : ℝ) : atom p 1=p := by norm_num [atom_closed,Ring.choose_one_right]

theorem abs_atom_summable {p : ℝ} (hp : 0<p) : Summable (fun n => |atom p n|) := by
  obtain ⟨M,hM⟩:=exists_nat_gt p
  have tail (n : ℕ) (hn : M≤n) :
      |atom p (n+1)|=|binomialRemainder p n|-|binomialRemainder p (n+1)| := by
    let t := ((n:ℝ)+1-p)/(n+1)
    have hnr : (M:ℝ)≤n := by exact_mod_cast hn
    have t0 : 0≤t := div_nonneg (by linarith) (by positivity)
    have t1 : t≤1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [atom_diff,residual_step]
    change |binomialRemainder p n-binomialRemainder p n*t|=|binomialRemainder p n|-|binomialRemainder p n*t|
    rw [show binomialRemainder p n-binomialRemainder p n*t=binomialRemainder p n*(1-t) by ring,abs_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0]
    ring
  have total (k : ℕ) :
      ∑ i∈range k, |atom p (i+(M+1))|=|binomialRemainder p M|-|binomialRemainder p (k+M)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,show k+(M+1)=(k+M)+1 by omega,tail _ (by omega)]
      rw [show k+1+M=(k+M)+1 by omega];ring
  apply (summable_nat_add_iff (M+1)).mp
  exact summable_of_sum_range_le (c:=|binomialRemainder p M|) (fun _=>abs_nonneg _) (fun k=>by
    rw [total];linarith [abs_nonneg (binomialRemainder p (k+M))])

theorem atom_series {p x : ℝ} (hp : 0<p) (hx : x∈Icc (0:ℝ) 1) :
    HasSum (fun n => atom p n*x^n) (1-(1-x)^p) := by
  have hsum (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : Summable (fun n => atom p n*y^n) := by
    apply (abs_atom_summable hp).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)
  have interior {y : ℝ} (hy : y∈Ico (0:ℝ) 1) :
      HasSum (fun n => atom p n*y^n) (1-(1-y)^p) := by
    have hball : -y∈Metric.eball (0:ℝ) 1 := by
      rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg hy.1,← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hy.2
    have B := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=p)).hasSum hball
    have bin : HasSum (fun n : ℕ => Ring.choose p n*(-y)^n) ((1-y)^p) := by
      simpa only [binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,zero_add,sub_eq_add_neg] using B
    have one : HasSum (fun n : ℕ => if n=0 then (1:ℝ) else 0) 1 := hasSum_ite_eq _ _
    apply (one.sub bin).congr_fun
    intro n
    cases n with
    | zero => simp [atom]
    | succ n =>
      simp only [atom_closed,Nat.add_one_ne_zero,if_false,zero_sub]
      rw [show -y=(-1:ℝ)*y by ring,mul_pow,pow_succ (-1:ℝ) (n+1)]
      ring
  let v (y : ℝ) := max 0 (min y 1)
  have hv (y : ℝ) : v y∈Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
  have cv : Continuous v := by dsimp [v];fun_prop
  have hl : Continuous (fun y => ∑' n, atom p n*(v y)^n) :=
    continuous_tsum (fun n => continuous_const.mul (cv.pow n)) (abs_atom_summable hp) (fun n y=>by
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (hv y).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hv y).1 (hv y).2))
  have ht : Continuous (fun y => 1-(1-v y)^p) :=
    continuous_const.sub ((continuous_const.sub cv).rpow_const (fun _=>Or.inr hp.le))
  have eq : Set.EqOn (fun y => ∑' n, atom p n*(v y)^n) (fun y => 1-(1-v y)^p) (Ico (0:ℝ) 1) := by
    intro y hy
    have h : v y=y := by dsimp [v];rw [min_eq_left hy.2.le,max_eq_right hy.1]
    simpa only [h] using (interior hy).tsum_eq
  have e := eq.closure hl ht
  rw [closure_Ico (by norm_num : (0:ℝ)≠1)] at e
  have e' := e hx
  have h : v x=x := by dsimp [v];rw [min_eq_left hx.2,max_eq_right hx.1]
  apply (hsum x hx).hasSum_iff.mpr
  simpa only [h] using e'

theorem power_abs {p : ℝ} (hp : 0<p) (k : ℕ) :
    Summable (fun n => |powerCoeff p k n|) ∧
    (∑' n, |powerCoeff p k n|) ≤ (∑' n, |atom p n|)^k := by
  induction k with
  | zero =>
    have h : HasSum (fun n => |powerCoeff p 0 n|) 1 := by
      simpa [powerCoeff,apply_ite abs] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
    exact ⟨h.summable,by rw [h.tsum_eq,pow_zero]⟩
  | succ k ih =>
    have ha := abs_atom_summable hp
    have co := hasSum_sum_range_mul_of_summable_norm (f:=fun n => |atom p n|)
      (g:=fun n => |powerCoeff p k n|) (by simpa using ha) (by simpa using ih.1)
    have bd (n : ℕ) : |powerCoeff p (k+1) n| ≤
        ∑ i∈range (n+1), |atom p i| * |powerCoeff p k (n-i)| := by
      simpa only [powerCoeff,abs_mul] using Finset.abs_sum_le_sum_abs
        (fun i => atom p i*powerCoeff p k (n-i)) (range (n+1))
    have hs := co.summable.of_nonneg_of_le (fun n => abs_nonneg _) bd
    refine ⟨hs,?_⟩
    calc
      _ ≤ _ := hs.tsum_le_tsum bd co.summable
      _ = _ := co.tsum_eq
      _ ≤ _ := by rw [pow_succ'];exact mul_le_mul_of_nonneg_left ih.2 (tsum_nonneg fun _=>abs_nonneg _)

theorem power_series {p x : ℝ} (hp : 0<p) (hx : x∈Icc (0:ℝ) 1) (k : ℕ) :
    HasSum (fun n => powerCoeff p k n*x^n) ((1-(1-x)^p)^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
    intro n
    by_cases h : n=0 <;> simp [powerCoeff,h]
  | succ k ih =>
    have a := atom_series hp hx
    have C := hasSum_sum_range_mul_of_summable_norm a.summable.norm ih.summable.norm
    rw [a.tsum_eq,ih.tsum_eq,←pow_succ'] at C
    apply C.congr_fun
    intro n
    rw [powerCoeff,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have e : i+(n-i)=n := Nat.add_sub_of_le (by simpa using hi)
    rw [show x^n=x^i*x^(n-i) by rw [←pow_add,e]]
    ring

theorem weight_abs {c β : ℝ} (hc : 0<c) (hβ : 0<β) :
    Summable (fun z : ℕ×ℕ => |weight c β z.1 z.2|) := by
  let A := c*(2:ℝ)^β
  let S := ∑' n, |atom (β/2) n|
  have hA : 0<A := by dsimp [A];positivity
  have hp : 0<β/2 := by linarith
  have pos (k : ℕ) : 0≤exp (-A)*(A^k/(k.factorial:ℝ)) := by positivity
  have w (k j : ℕ) : |weight c β k j|=exp (-A)*(A^k/(k.factorial:ℝ))*|powerCoeff (β/2) k j| := by
    change |exp (-A)*(A^k/(k.factorial:ℝ))*_|=_
    rw [abs_mul,abs_of_nonneg (pos k)]
  apply (summable_prod_of_nonneg (fun z => abs_nonneg (weight c β z.1 z.2))).mpr
  constructor
  · intro k
    simp only [w]
    exact (power_abs hp k).1.mul_left _
  · have dom := (Real.summable_pow_div_factorial (A*S)).mul_left (exp (-A))
    apply dom.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    intro k
    simp only [w,tsum_mul_left,mul_pow]
    calc
      _ ≤ (exp (-A)*(A^k/(k.factorial:ℝ)))*S^k := mul_le_mul_of_nonneg_left (power_abs hp k).2 (pos k)
      _ = _ := by ring

theorem weight_series {c β x : ℝ} (hc : 0<c) (hβ : 0<β) (hx : x∈Icc (0:ℝ) 1) :
    HasSum (fun z : ℕ×ℕ => weight c β z.1 z.2*x^z.2)
      (exp (-(c*(2:ℝ)^β)*(1-x)^(β/2))) := by
  let A := c*(2:ℝ)^β
  let B := 1-(1-x)^(β/2)
  have hp : 0<β/2 := by linarith
  have hs := (weight_abs hc hβ).of_norm_bounded (f:=fun z : ℕ×ℕ => weight c β z.1 z.2*x^z.2) (fun z=>by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2))
  have row (k : ℕ) : (∑' j, weight c β k j*x^j)=exp (-A)*((A*B)^k/(k.factorial:ℝ)) := by
    change (∑' j, exp (-A)*(A^k/(k.factorial:ℝ))*powerCoeff (β/2) k j*x^j)=_
    simp only [mul_assoc,tsum_mul_left,(power_series hp hx k).tsum_eq,mul_pow]
    dsimp [B];ring
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  simp only [row,tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp (A*B)).tsum_eq,←Real.exp_eq_exp_ℝ,
    ←Real.exp_add]
  congr 1
  dsimp [A,B];ring

theorem coefficients_nonnegative {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (k j : ℕ) :
    0≤powerCoeff p k j := by
  induction k generalizing j with
  | zero => simp [powerCoeff];split <;> norm_num
  | succ k ih =>
    exact sum_nonneg fun i _ => mul_nonneg (atom_pos_range hp hp1 _) (ih _)

theorem coefficients_diagonal {p : ℝ} (hp : 0<p) (hp1 : p≤1) (k : ℕ) :
    0<powerCoeff p k k := by
  induction k with
  | zero => norm_num [powerCoeff]
  | succ k ih =>
    rw [powerCoeff]
    apply sum_pos' (fun i _ => mul_nonneg (atom_pos_range hp.le hp1 _) (coefficients_nonnegative hp.le hp1 _ _))
    refine ⟨1,by simp,?_⟩
    simpa [atom_one] using mul_pos hp ih

theorem level_nonnegative (d j l : ℕ) : 0≤powerLevel d j l := by
  exact mul_nonneg (prod_nonneg fun _ _=> by positivity) (prod_nonneg fun _ _=>by positivity)

theorem level_factor {d : ℕ} (hd : 2≤d) (j i : ℕ) :
    ((j-i:ℕ):ℝ)/(((d-1:ℕ):ℝ)+j+i) ≤ 1 := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have h : ((j-i:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast Nat.sub_le j i
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem level_le_one {d : ℕ} (hd : 2≤d) (j l : ℕ) : powerLevel d j l ≤ 1 := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  apply mul_le_one₀
  · apply prod_le_one (fun _ _=>by positivity)
    intro i _
    apply (div_le_one (by positivity)).mpr
    linarith
  · apply prod_nonneg;intros;positivity
  · exact prod_le_one (fun _ _=>by positivity) (fun i _=>level_factor hd j i)

theorem level_succ (d j l : ℕ) : powerLevel d j (l+1) =
    powerLevel d j l * (((j-l:ℕ):ℝ)/(((d-1:ℕ):ℝ)+j+l)) := by
  simp only [powerLevel,prod_range_succ,mul_assoc]

theorem level_decreases {d : ℕ} (hd : 2≤d) (j l : ℕ) :
    powerLevel d j (l+1)≤powerLevel d j l := by
  rw [level_succ]
  exact mul_le_of_le_one_right (level_nonnegative ..) (level_factor hd ..)

theorem level_vanishes (d j l : ℕ) (h : j<l) : powerLevel d j l=0 := by
  unfold powerLevel
  have z : (∏ i∈range l, ((j-i:ℕ):ℝ)/(((d-1:ℕ):ℝ)+j+i))=0 :=
    prod_eq_zero (mem_range.mpr h) (by simp)
  rw [z,mul_zero]

theorem level_diagonal {d : ℕ} (hd : 2≤d) (l : ℕ) : 0<powerLevel d l l := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  apply mul_pos (prod_pos fun _ _=>by positivity)
  apply prod_pos
  intro i hi
  have h : 0<l-i := Nat.sub_pos_of_lt (mem_range.mp hi)
  positivity

theorem weights_nonnegative {c β : ℝ} (hc : 0<c) (h : 0<β) (h' : β≤2) (k j : ℕ) :
    0≤weight c β k j := by
  unfold weight
  exact mul_nonneg (by positivity) (coefficients_nonnegative (by linarith) (by linarith) k j)

theorem weights_diagonal {c β : ℝ} (hc : 0<c) (h : 0<β) (h' : β≤2) (k : ℕ) :
    0<weight c β k k := by
  unfold weight
  exact mul_pos (by positivity) (coefficients_diagonal (by linarith) (by linarith) k)

theorem level_summable {d : ℕ} (hd : 2≤d) {c β : ℝ} (hc : 0<c) (h : 0<β) (l : ℕ) :
    Summable (fun z : ℕ×ℕ => weight c β z.1 z.2*powerLevel d z.2 l) :=
  (weight_abs hc h).of_norm_bounded (fun z=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (level_nonnegative ..)]
    exact mul_le_of_le_one_right (abs_nonneg _) (level_le_one hd ..))

theorem positive_levels {d : ℕ} (hd : 2≤d) {c β : ℝ} (hc : 0<c) (h : 0<β) (h' : β≤2) :
    (∀ l, 0<eigen d c β l) ∧ StrictAnti (eigen d c β) := by
  constructor
  · intro l
    exact (level_summable hd hc h l).tsum_pos
      (fun z => mul_nonneg (weights_nonnegative hc h h' ..) (level_nonnegative ..)) (l,l)
      (mul_pos (weights_diagonal hc h h' _) (level_diagonal hd _))
  · apply strictAnti_nat_of_succ_lt
    intro l
    apply Summable.tsum_lt_tsum (i:=(l,l)) (hf:=level_summable hd hc h (l+1)) (hg:=level_summable hd hc h l)
    · intro z
      exact mul_le_mul_of_nonneg_left (level_decreases hd ..) (weights_nonnegative hc h h' ..)
    · exact mul_lt_mul_of_pos_left (by rw [level_vanishes d l (l+1) (by omega)];exact level_diagonal hd l)
        (weights_diagonal hc h h' _)

theorem unit_norm {d : ℕ} (x : Sphere d) : ‖(x:E d)‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

theorem squared_power {s β : ℝ} (hs : 0 ≤ s) : s ^ β = (s ^ 2) ^ (β/2) := by
  conv_lhs => rw [show β=(2:ℝ)*(β/2) by ring,Real.rpow_mul hs]
  norm_num

theorem small_negative (c : ℝ) {p : ℝ} (hp : 1<p) :
    ∃ h : ℝ, 0<h ∧ h<1 ∧ 4-(4-h)^p+c*h^p*((4-h)^p)^2<0 := by
  let G (h : ℝ) := 4-(4-h)^p+c*h^p*((4-h)^p)^2
  have cg : Continuous G := by
    dsimp [G]
    have cp : Continuous (fun x : ℝ => x^p) := continuous_id.rpow_const (fun _=> Or.inr (by linarith))
    have cd : Continuous (fun x : ℝ => (4-x)^p) := (continuous_const.sub continuous_id).rpow_const
      (fun _=> Or.inr (by linarith))
    exact (continuous_const.sub cd).add ((continuous_const.mul cp).mul (cd.pow 2))
  have pow4 : (4:ℝ)<4^p := by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<4) hp
  have g0 : G 0<0 := by simp [G,Real.zero_rpow (by linarith : p≠0)];linarith
  have hG : ∀ᶠ h in 𝓝[>] (0:ℝ), G h<0 :=
    (cg.continuousAt.eventually_lt continuousAt_const g0).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ h in 𝓝[>] (0:ℝ), h<1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hp0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  exact (hp0.and (h1.and hG)).exists

theorem exp_neg_upper (x : ℝ) (hx : 0≤x) : exp (-x)≤1-x+x^2 := by
  have H := Real.add_one_le_exp x
  have H1 : 0 < x+1 := by linarith
  calc
    exp (-x) = 1/exp x := by rw [Real.exp_neg,one_div]
    _ ≤ 1/(x+1) := one_div_le_one_div_of_le H1 H
    _ ≤ _ := (div_le_iff₀ H1).mpr (by nlinarith [mul_nonneg hx (sq_nonneg x)])

theorem kernel_at_sq {d : ℕ} (c β : ℝ) (x y : Sphere d) (s : ℝ)
    (hs : dist (x:E d) (y:E d)^2=s) : kernel c β x y=exp (-c*s^(β/2)) := by
  rw [kernel,squared_power (dist_nonneg),hs]

theorem negative_three {d : ℕ} (hd : 2≤d) {c β : ℝ} (hc : 0<c) (hβ : 2<β) :
    ∃ x : Fin 3 → Sphere d, (∑ i, ∑ j, signs i*signs j*kernel c β (x i) (x j))<0 := by
  let p := β/2
  have hp : 1<p := by dsimp [p];linarith
  obtain ⟨h,h0,h1,hG⟩:=small_negative c hp
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i≠j := by intro h;have := congrArg Fin.val h;dsimp [i,j] at this;omega
  let v (a b : ℝ) : E d := EuclideanSpace.single i a + EuclideanSpace.single j b
  have dot (a b s t : ℝ) : inner ℝ (v a b) (v s t)=a*s+b*t := by
    simp [v,inner_add_left,inner_add_right,EuclideanSpace.inner_single_left,hij,Ne.symm hij]
  have vsq (a b : ℝ) : ‖v a b‖^2=a^2+b^2 := by rw [←real_inner_self_eq_norm_sq,dot];ring
  have dsq (a b s t : ℝ) : dist (v a b) (v s t)^2=(a-s)^2+(b-t)^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,vsq,vsq,dot];ring
  let u := 1-h/2
  let w := Real.sqrt (h-h^2/4)
  have hw : w^2=h-h^2/4 := Real.sq_sqrt (by nlinarith [mul_pos h0 (sub_pos.mpr h1)])
  have unit (a b : ℝ) (e : a^2+b^2=1) : v a b ∈ Metric.sphere (0:E d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [vsq a b,norm_nonneg (v a b)]
  let L : Sphere d := ⟨v u w,unit _ _ (by dsimp [u];nlinarith)⟩
  let M : Sphere d := ⟨v 1 0,unit _ _ (by norm_num)⟩
  let R : Sphere d := ⟨v u (-w),unit _ _ (by dsimp [u];nlinarith)⟩
  have dl : dist (L:E d) (M:E d)^2=h := by change dist (v u w) (v 1 0)^2=_;rw [dsq];dsimp [u];nlinarith
  have dr : dist (M:E d) (R:E d)^2=h := by change dist (v 1 0) (v u (-w))^2=_;rw [dsq];dsimp [u];nlinarith
  have dfar : dist (L:E d) (R:E d)^2=h*(4-h) := by change dist (v u w) (v u (-w))^2=_;rw [dsq];nlinarith
  let q := c*h^p
  let a := (4-h)^p
  have hq : 0<q := by dsimp [q];positivity
  have ha : 0<a := Real.rpow_pos_of_pos (by linarith) _
  have diag (y : Sphere d) : kernel c β y y=1 := by simp [kernel,Real.zero_rpow (by linarith : β≠0)]
  have symm (x y : Sphere d) : kernel c β x y=kernel c β y x := by simp [kernel,dist_comm]
  have el : kernel c β L M=exp (-q) := by rw [kernel_at_sq _ _ L M h dl];simp [q,p]
  have er : kernel c β M R=exp (-q) := by rw [kernel_at_sq _ _ M R h dr];simp [q,p]
  have ef : kernel c β L R=exp (-(q*a)) := by
    rw [kernel_at_sq _ _ L R _ dfar,Real.mul_rpow h0.le (by linarith)];dsimp [q,a,p];ring_nf
  refine ⟨![L,M,R],?_⟩
  simp only [Fin.sum_univ_three]
  change (1*1*kernel c β L L + 1*(-2)*kernel c β L M + 1*1*kernel c β L R) +
    ((-2)*1*kernel c β M L + (-2)*(-2)*kernel c β M M + (-2)*1*kernel c β M R) +
    (1*1*kernel c β R L + 1*(-2)*kernel c β R M + 1*1*kernel c β R R) < 0
  rw [diag,diag,diag,symm M L,symm R L,symm R M,el,er,ef]
  have lo:=Real.add_one_le_exp (-q)
  have hi:=exp_neg_upper (q*a) (mul_nonneg hq.le ha.le)
  have ng : 2*q*(4-a+q*a^2)<0 := mul_neg_of_pos_of_neg (by positivity) hG
  nlinarith only [ng,lo,hi]

theorem chord_range {d : ℕ} (x y : Sphere d) : halfKernel x y ∈ Icc (0:ℝ) 1 := by
  have h := abs_real_inner_le_norm (x:E d) (y:E d)
  rw [unit_norm,unit_norm,one_mul,abs_le] at h
  unfold halfKernel
  constructor <;> linarith [h.1,h.2]

theorem kernel_series {d : ℕ} {c β : ℝ} (hc : 0<c) (hβ : 0<β) (x y : Sphere d) :
    HasSum (fun z : ℕ×ℕ => weight c β z.1 z.2*(halfKernel x y)^z.2) (kernel c β x y) := by
  have v := chord_range x y
  have dsq : dist (x:E d) (y:E d)^2=4*(1-halfKernel x y) := by
    simp only [dist_eq_norm,norm_sub_sq_real,unit_norm,halfKernel];ring
  rw [kernel_at_sq c β x y _ dsq,Real.mul_rpow (by norm_num) (sub_nonneg.mpr v.2)]
  have r4 : (4:ℝ)^(β/2)=(2:ℝ)^β := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using (squared_power (s:=(2:ℝ)) (β:=β) (by norm_num)).symm
  rw [r4,show -c*((2:ℝ)^β*(1-halfKernel x y)^(β/2)) = -(c*2^β)*(1-halfKernel x y)^(β/2) by ring]
  exact weight_series hc hβ v

theorem spectral_transfer {d : ℕ} {c β : ℝ} (hc : 0<c) (hβ : 0<β)
    (B : HilbertBasis (Index d) ℝ (Lp ℝ 2 (uniform d)))
    (hB : ∀ i j, ∀ᵐ x ∂uniform d,
      (∫ y, halfKernel x y^j * (B i) y ∂uniform d)=powerLevel d j i.1*(B i) x) :
    ∀ i, ∀ᵐ x ∂uniform d,
      (∫ y, kernel c β x y * (B i) y ∂uniform d)=eigen d c β i.1*(B i) x := by
  let : IsFiniteMeasure (uniform d) := ⟨by
    dsimp only [uniform];rw [Measure.smul_apply]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
  intro i
  have bi : Integrable (fun y => (B i) y) (uniform d) := (Lp.memLp (B i)).integrable (by norm_num)
  filter_upwards [ae_all_iff.mpr (hB i)] with x hx
  let f (z : ℕ×ℕ) (y : Sphere d) := weight c β z.1 z.2*(halfKernel x y^z.2*(B i) y)
  have cont : Continuous (fun y : Sphere d => halfKernel x y) := by
    unfold halfKernel
    exact (continuous_const.add (continuous_const.inner continuous_subtype_val)).div_const _
  have range_bound (j : ℕ) (y : Sphere d) : ‖halfKernel x y^j‖≤1 := by
    rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg (chord_range x y).1]
    exact pow_le_one₀ (chord_range x y).1 (chord_range x y).2
  have fi (z : ℕ×ℕ) : Integrable (f z) (uniform d) :=
    (bi.bdd_mul (cont.pow z.2).aestronglyMeasurable (ae_of_all _ (range_bound z.2))).const_mul _
  have integral_bound (z : ℕ×ℕ) : (∫ y, ‖f z y‖ ∂uniform d) ≤
      |weight c β z.1 z.2| * (∫ y, ‖(B i) y‖ ∂uniform d) := by
    rw [←integral_const_mul]
    apply integral_mono (fi z).norm (bi.norm.const_mul _)
    intro y
    dsimp only [f]
    rw [norm_mul,norm_mul,Real.norm_eq_abs (weight ..)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (range_bound _ _)) (abs_nonneg _)
  have fs : Summable (fun z : ℕ×ℕ => ∫ y, ‖f z y‖ ∂uniform d) :=
    ((weight_abs hc hβ).mul_right _).of_nonneg_of_le (fun _ => integral_nonneg fun _=>norm_nonneg _) integral_bound
  calc
    _ = ∫ y, ∑' z, f z y ∂uniform d := by
      apply integral_congr_ae
      filter_upwards with y
      rw [←(kernel_series hc hβ x y).tsum_eq,←tsum_mul_right]
      apply tsum_congr
      intro z
      dsimp only [f];ring
    _ = ∑' z, ∫ y, f z y ∂uniform d := (integral_tsum_of_summable_integral_norm fi fs).symm
    _ = _ := by
      rw [eigen,←tsum_mul_right]
      apply tsum_congr
      intro z
      dsimp only [f]
      rw [integral_const_mul,hx z.2]
      ring

theorem trace_transfer {d : ℕ} (hd : 2≤d) {c β : ℝ} (hc : 0<c) (hβ : 0<β)
    (hrow : ∀ j, ∑ l∈range (j+1), (OMA.S_mo_391248.multiplicity d l:ℝ)*powerLevel d j l=1) :
    HasSum (fun l => (OMA.S_mo_391248.multiplicity d l:ℝ)*eigen d c β l) 1 ∧
      Summable (fun l => (OMA.S_mo_391248.multiplicity d l:ℝ)*|eigen d c β l|) := by
  let m (j l : ℕ) := (OMA.S_mo_391248.multiplicity d l:ℝ)*powerLevel d j l
  let w (z : ℕ×ℕ) := weight c β z.1 z.2
  let f (a : (ℕ×ℕ)×ℕ) := w a.1*m a.1.2 a.2
  have mpos (j l : ℕ) : 0 ≤ m j l := mul_nonneg (Nat.cast_nonneg _) (level_nonnegative ..)
  have row (j : ℕ) : HasSum (m j) 1 := by
    rw [←hrow j]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    simp only [Finset.mem_range,not_lt] at hl
    dsimp only [m]
    rw [level_vanishes _ _ _ (by omega),mul_zero]
  have absrow (z : ℕ×ℕ) : HasSum (fun l => |f (z,l)|) |w z| := by
    have e := (row z.2).mul_left |w z|
    rw [mul_one] at e
    exact e.congr_fun (fun l => by dsimp only [f];rw [abs_mul,abs_of_nonneg (mpos ..)])
  have af : Summable (fun a : (ℕ×ℕ)×ℕ => |f a|) :=
    (summable_prod_of_nonneg (fun a=>abs_nonneg (f a))).mpr ⟨fun z => (absrow z).summable,by
      simpa only [(absrow _).tsum_eq] using (weight_abs hc hβ)⟩
  have sf : Summable f := (summable_abs_iff.mp af)
  have sw1 : HasSum w 1 := by
    have hw:=weight_series hc hβ (x:=1) (by norm_num : (1:ℝ)∈Set.Icc 0 1)
    simpa [w,Real.zero_rpow (by linarith : β/2≠0)] using hw
  have zrow (z : ℕ×ℕ) : HasSum (fun l => f (z,l)) (w z) := by
    simpa only [mul_one] using (row z.2).mul_left (w z)
  have ftot : HasSum f 1 := sf.hasSum_iff.mpr (by
    rw [sf.tsum_prod];simpa only [(zrow _).tsum_eq] using sw1.tsum_eq)
  have per (l : ℕ) : HasSum (fun z : ℕ×ℕ => f (z,l)) ((OMA.S_mo_391248.multiplicity d l:ℝ)*eigen d c β l) := by
    apply ((level_summable hd hc hβ l).hasSum.mul_left (OMA.S_mo_391248.multiplicity d l:ℝ)).congr_fun
    intro z;dsimp only [f,m,w];ring
  have flip : HasSum (fun a : ℕ×(ℕ×ℕ) => f a.swap) 1 := (Equiv.prodComm ℕ (ℕ×ℕ)).hasSum_iff.mpr ftot
  have ht := flip.prod_fiberwise per
  refine ⟨ht,?_⟩
  have mult_abs (l : ℕ) : |(OMA.S_mo_391248.multiplicity d l:ℝ)|=(OMA.S_mo_391248.multiplicity d l:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  simpa only [Real.norm_eq_abs,abs_mul,mult_abs] using ht.summable.norm
/- The degree masses satisfy the conservative three-term recurrence from
multiplication by (1+t)/2. This argument uses only the finite products. -/

theorem level_zero_step (d j : ℕ) :
    powerLevel d (j+1) 0=powerLevel d j 0 *
      ((((d-1:ℕ):ℝ)+2*j)/(2*(((d-1:ℕ):ℝ)+j))) := by
  simp only [powerLevel,prod_range_zero,mul_one,prod_range_succ]

theorem level_shift {d : ℕ} (hd : 2≤d) (j l : ℕ) :
    powerLevel d (j+1) (l+1)=powerLevel d j l *
      ((((d-1:ℕ):ℝ)+2*j)*(j+1)) /
      (2*(((d-1:ℕ):ℝ)+j+l)*(((d-1:ℕ):ℝ)+j+l+1)) := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  induction l with
  | zero =>
    rw [level_succ,level_zero_step]
    simp only [Nat.sub_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    field_simp;ring
  | succ l ih =>
    rw [level_succ d (j+1) (l+1),ih,level_succ d j l]
    simp only [Nat.add_sub_add_right,Nat.cast_add,Nat.cast_one]
    field_simp;ring

theorem level_twice {d : ℕ} (hd : 2≤d) (j q : ℕ) (hle : q≤j) :
    powerLevel d j (q+2)=powerLevel d j q * ((j:ℝ)-q)*((j:ℝ)-q-1) /
      ((((d-1:ℕ):ℝ)+j+q)*(((d-1:ℕ):ℝ)+j+q+1)) := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  rw [level_succ d j (q+1),level_succ d j q,Nat.cast_sub hle]
  rcases eq_or_lt_of_le hle with rfl | h
  · simp
  · rw [Nat.cast_sub (by omega : q+1≤j)]
    push_cast
    field_simp;ring

theorem mass_zero_step {d : ℕ} (hd : 2≤d) (j : ℕ) :
    2*powerLevel d (j+1) 0=powerLevel d j 0 + powerLevel d j 1 := by
  have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  rw [level_zero_step,level_succ d j 0]
  simp only [Nat.sub_zero,Nat.cast_zero,add_zero]
  field_simp;ring

theorem mass_next_step {d : ℕ} (hd : 2≤d) (U : ℕ → ℝ)
    (hU : ∀ q : ℕ, U (q+1)*((q:ℝ)+1)=U q*(q+((d-1:ℕ):ℝ))) (j q : ℕ) :
    2*(U (q+1)+U q)*powerLevel d (j+1) (q+1) =
      (U (q+1)+U q)*powerLevel d j (q+1) +
      U q*powerLevel d j q + U (q+1)*powerLevel d j (q+2) := by
  by_cases hle : q≤j
  · have b : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
    have eqU : U (q+1)=U q*(q+((d-1:ℕ):ℝ))/((q:ℝ)+1) :=
      (eq_div_iff (by positivity)).mpr (hU q)
    rw [level_shift hd,level_twice hd _ _ hle,level_succ d j q,Nat.cast_sub hle,eqU]
    field_simp;ring
  · rw [level_vanishes d (j+1) (q+1) (by omega),level_vanishes d j (q+1) (by omega),
      level_vanishes d j q (by omega),level_vanishes d j (q+2) (by omega)]
    ring

theorem harmonic_mass (d : ℕ) (hd : 2≤d) (j : ℕ) :
    ∑ l∈range (j+1), (OMA.S_mo_391248.multiplicity d l:ℝ)*powerLevel d j l=1 := by
  let t := d-2
  have et : d=t+2 := by dsimp [t];omega
  let U (q : ℕ) : ℝ := ((t+q).choose q:ℕ)
  have u0 : U 0=1 := by simp [U]
  have d0 : (OMA.S_mo_391248.multiplicity d 0:ℝ)=1 := by simp [OMA.S_mo_391248.multiplicity]
  have ds (q : ℕ) : (OMA.S_mo_391248.multiplicity d (q+1):ℝ)=U (q+1)+U q := by
    simp only [OMA.S_mo_391248.multiplicity,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,
      Nat.cast_add,U,show d+(q+1)-2=t+(q+1) by omega,show d+(q+1)-3=t+q by omega]
  have urec (q : ℕ) : U (q+1)*((q:ℝ)+1)=U q*(q+((d-1:ℕ):ℝ)) := by
    have h:=Nat.add_one_mul_choose_eq (t+q) q
    dsimp [U]
    exact_mod_cast (show (t+(q+1)).choose (q+1)*(q+1)=(t+q).choose q*(q+(d-1)) by
      rw [show q+(d-1)=t+q+1 by omega,Nat.mul_comm ((t+q).choose q)];exact h.symm)
  induction j with
  | zero => simp [d0,powerLevel]
  | succ j ih =>
    let S (k l : ℕ) := powerLevel d k l
    let D (l : ℕ) : ℝ := OMA.S_mo_391248.multiplicity d l
    have z : S j (j+1)=0 := level_vanishes _ _ _ (by omega)
    have zz : S j (j+2)=0 := level_vanishes _ _ _ (by omega)
    have h0 : 2*(D 0*S (j+1) 0)=D 0*S j 0+U 0*S j 1 := by
      dsimp only [D,S];rw [d0,u0];simpa using mass_zero_step hd j
    have hnext (q : ℕ) : 2*(D (q+1)*S (j+1) (q+1)) = D (q+1)*S j (q+1) +
        U q*S j q + U (q+1)*S j (q+2) := by
      dsimp only [D,S];rw [ds,←mul_assoc];exact mass_next_step hd U urec j q
    have telesc (n : ℕ) :
        2*(∑ l∈range (n+1), D l*S (j+1) l) =
        2*(∑ l∈range (n+1), D l*S j l) +
          U n*(S j (n+1)-S j n) := by
      induction n with
      | zero =>
        simp only [Nat.zero_add,sum_range_one]
        dsimp only [D] at h0 ⊢
        rw [d0,u0] at h0 ⊢
        linarith only [h0]
      | succ q hq =>
        rw [sum_range_succ (n:=q+1),sum_range_succ (n:=q+1),mul_add,mul_add,hq,hnext]
        change _=2*(∑ l∈range (q+1), D l*S j l)+2*(D (q+1)*S j (q+1)) +
          U (q+1)*(S j (q+2)-S j (q+1))
        dsimp only [D]
        rw [ds]
        ring
    have total:=telesc (j+1)
    rw [zz,z,sub_zero,mul_zero,add_zero] at total
    have old : (∑ l∈range (j+1+1), D l*S j l)=1 := by
      rw [sum_range_succ,z,mul_zero,add_zero];exact ih
    rw [old] at total
    change (∑ l∈range (j+1+1), D l*S (j+1) l)=1
    linarith only [total]

/-- Completeness and dimension of the homogeneous spherical harmonics on the real sphere. -/
def H1 : Prop := ∀ (d : ℕ), 2 ≤ d →
  ∃ B : HilbertBasis (Index d) ℝ (Lp ℝ 2 (uniform d)), ∀ i,
    ∃ P, harmonic i.1 P ∧ ∀ᵐ x ∂uniform d, (B i) x = restrictPoly P x

/-- The polynomial Funk--Hecke moment. No exponential kernel or infinite series occurs. -/
def H2 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (l j : ℕ) (P : MvPolynomial (Fin d) ℝ),
  harmonic l P → ∀ x : Sphere d,
    (∫ y, halfKernel x y^j * restrictPoly P y ∂uniform d) = powerLevel d j l * restrictPoly P x

theorem main : H1 → H2 →  ∀ (d : ℕ), 2≤d → ∀ (c β : ℝ), 0<c → 1≤β →
    (∃ B : HilbertBasis (Index d) ℝ (Lp ℝ 2 (uniform d)), ∀ i,
      (∃ P, harmonic i.1 P ∧ ∀ᵐ x ∂uniform d, (B i) x = restrictPoly P x) ∧
      ∀ᵐ x ∂uniform d, (∫ y, kernel c β x y * (B i) y ∂uniform d) = eigen d c β i.1 * (B i) x) ∧
    HasSum (fun l => (OMA.S_mo_391248.multiplicity d l:ℝ) * eigen d c β l) 1 ∧
    Summable (fun l => (OMA.S_mo_391248.multiplicity d l:ℝ) * |eigen d c β l|) ∧
    (β≤2 → (∀ l, 0<eigen d c β l) ∧ StrictAnti (eigen d c β)) ∧
    (2<β → ∃ x : Fin 3 → Sphere d,
      (∑ i, ∑ j, signs i*signs j*kernel c β (x i) (x j))<0) := by
  intro hb hm d hd c β hc hβ
  have hp : 0<β := by linarith
  obtain ⟨B,hB⟩:= hb d hd
  have action (i : Index d) (j : ℕ) : ∀ᵐ x ∂uniform d,
      (∫ y, halfKernel x y^j*(B i) y ∂uniform d)=powerLevel d j i.1*(B i) x := by
    obtain ⟨P,hP,hPval⟩:=hB i
    filter_upwards [hPval] with x hx
    rw [hx,←hm d hd i.1 j P hP x]
    exact integral_congr_ae (hPval.mono fun y hy => congrArg (fun r : ℝ => halfKernel x y ^ j * r) hy)
  have transfer := spectral_transfer hc hp B action
  have tr := trace_transfer hd hc hp (harmonic_mass d hd)
  exact ⟨⟨B,fun i=>⟨hB i,transfer i⟩⟩,tr.1,tr.2,positive_levels hd hc hp,negative_three hd hc⟩

end SphereSpectrum
