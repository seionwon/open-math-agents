import OMAStatements.S_mo_261584
import Mathlib

/-!
# Probability that two independent complex lattice vectors are orthogonal

Credit: @seionwon. The statement is by @DanielSiwecki, after Turbo's
MathOverflow question 261584. The four integer coordinate widths are
fixed while the vector dimension tends to infinity.

We prove the needed one- and two-dimensional local central limit
estimates directly. Exact finite Fourier inversion identifies the zero
probability. The origin and unit steps give a uniform Gaussian envelope,
and the explicit second moments identify the rescaled limit.
-/

namespace OMA.P_mo_261584

open OMA.S_mo_261584 Filter MeasureTheory Real
open scoped Topology Interval

/-! ## First and second moments on the four coordinate boxes -/

noncomputable def mean {S : Type*} [Fintype S] (f : S → ℝ) : ℝ := (∑ x, f x) / Fintype.card S

lemma mean_add {S : Type*} [Fintype S] (f g : S → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

lemma mean_sub {S : Type*} [Fintype S] (f g : S → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

lemma mean_mul_left {S : Type*} [Fintype S] (r : ℝ) (f : S → ℝ) : mean (fun x => r*f x) = r * mean f := by
  unfold mean
  rw [← Finset.mul_sum,mul_div_assoc]

lemma mean_const {S : Type*} [Fintype S] [Nonempty S] (r : ℝ) : mean (fun _ : S => r) = r := by
  have h : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,h]

lemma mean_prod_type {S T : Type*} [Fintype S] [Fintype T] (f : S × T → ℝ) :
    mean f = mean (fun s => mean (fun t => f (s,t))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

lemma moment_indices (n : ℕ) : (∑ i ∈ Finset.range n, (i:ℝ)) = n*((n:ℝ)-1)/2 ∧
    (∑ i ∈ Finset.range n, (i:ℝ)^2) = n*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

lemma fin_moment_one (n : ℕ) : (∑ i : Fin n, (i.val:ℝ)) = n*((n:ℝ)-1)/2 :=
  (Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)) n).trans (moment_indices n).1

lemma fin_moment_two (n : ℕ) : (∑ i : Fin n, (i.val:ℝ)^2) = n*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 :=
  (Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)^2) n).trans (moment_indices n).2

lemma real_center (m : ℕ) (i : Fin (2*m+1)) : (centered m i : ℝ) = (i.val:ℝ) - (m:ℝ) := by simp [centered]

lemma center_mean (m : ℕ) : mean (fun i => (centered m i:ℝ)) = 0 := by
  unfold mean
  simp only [real_center,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,fin_moment_one,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  ring

lemma center_square_mean (m : ℕ) : mean (fun i => (centered m i:ℝ)^2) = variance m := by
  have eq (i : Fin (2*m+1)) : (centered m i:ℝ)^2 = (i.val:ℝ)^2 - (2*(m:ℝ))*(i.val:ℝ)+(m:ℝ)^2 := by
    rw [real_center]; ring
  unfold mean variance
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,
    fin_moment_one,fin_moment_two,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

lemma centered_pair (a b : ℕ) (t s : ℝ) :
    mean (fun i => mean (fun j => (t*(centered a i:ℝ)+s*(centered b j:ℝ))^2)) =
      variance a*t^2 + variance b*s^2 := by
  have expand (i j) : (t*(centered a i:ℝ)+s*(centered b j:ℝ))^2 =
      (t*(centered a i:ℝ))^2 + (2*t*(centered a i:ℝ)*s)*(centered b j:ℝ) + s^2*(centered b j:ℝ)^2 := by ring
  simp only [expand,mean_add,mean_const,mean_mul_left,center_mean,center_square_mean,mul_zero,add_zero,mul_pow]
  ring

noncomputable def frequency (a b c d : ℕ) (t s : ℝ) (x : Sample a b c d) : ℝ :=
  (reTerm a b c d x:ℝ)*t + (imTerm a b c d x:ℝ)*s

lemma frequency_moment (a b c d : ℕ) (t s : ℝ) : mean (fun x => (frequency a b c d t s x)^2) =
    (variance a*variance c+variance b*variance d)*t^2 + (variance a*variance d+variance b*variance c)*s^2 := by
  rw [mean_prod_type]
  simp_rw [mean_prod_type (T := Fin (2*c+1) × Fin (2*d+1)),mean_prod_type (S := Fin (2*c+1)) (T := Fin (2*d+1))]
  have eq (i j k l) : frequency a b c d t s (i,j,k,l) =
      (t*(centered a i:ℝ)-s*(centered b j:ℝ))*(centered c k:ℝ)+
      (s*(centered a i:ℝ)+t*(centered b j:ℝ))*(centered d l:ℝ) := by
    simp [frequency,reTerm,imTerm]; ring
  simp_rw [eq,centered_pair,mean_add,mean_mul_left,sub_eq_add_neg,← neg_mul,centered_pair]
  ring

/-! ## Exact Fourier inversion for the integer-valued pair -/

noncomputable def wave (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k : ℂ)*Complex.I*(t : ℂ))

lemma wave_continuous (k : ℤ) : Continuous (wave k) := by unfold wave; fun_prop

lemma wave_integral (k : ℤ) : (∫ t in -π..π, wave k t) = if k = 0 then ((2*π : ℝ):ℂ) else (0:ℂ) := by
  by_cases h : k = 0
  · subst k; simp [wave]; ring
  · rw [if_neg h]
    have nz : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    unfold wave
    rw [integral_exp_mul_complex nz,Complex.ofReal_neg]
    rw [show (k:ℂ)*Complex.I*(π:ℂ)=(k:ℂ)*(π*Complex.I) by ring,
      show (k:ℂ)*Complex.I*(-(π:ℂ))=(k:ℂ)*(-(π*Complex.I)) by ring,
      Complex.exp_int_mul,Complex.exp_int_mul,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]
    simp

lemma wave_sum {S : Type*} [Fintype S] (f : S → ℤ) (t : ℝ) :
    wave (∑ j, f j) t = ∏ j, wave (f j) t := by
  unfold wave
  rw [Int.cast_sum,Finset.sum_mul,Finset.sum_mul,Complex.exp_sum]

noncomputable def cf {S : Type*} [Fintype S] (r z : S → ℤ) (t s : ℝ) : ℂ :=
  (Fintype.card S:ℂ)⁻¹ * ∑ x, wave (r x) t * wave (z x) s

lemma cf_pow {S : Type*} [Fintype S] (r z : S → ℤ) (n : ℕ) (t s : ℝ) :
    (cf r z t s)^n = (Fintype.card (Fin n → S):ℂ)⁻¹ *
      ∑ x : Fin n → S, wave (∑ j, r (x j)) t * wave (∑ j, z (x j)) s := by
  classical
  simp only [cf,mul_pow,inv_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  congr 1
  rw [← Fin.prod_const n (∑ x, wave (r x) t * wave (z x) s),Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,wave_sum,wave_sum]

lemma center_rev (m : ℕ) (i : Fin (2*m+1)) : centered m i.rev = -centered m i := by
  simp only [centered,Fin.val_rev]
  omega

noncomputable def negateFirst (a b c d : ℕ) : Equiv.Perm (Sample a b c d) :=
  Fin.revPerm.prodCongr (Fin.revPerm.prodCongr (Equiv.refl _))

lemma frequency_neg (a b c d : ℕ) (t s : ℝ) (x : Sample a b c d) :
    frequency a b c d t s (negateFirst a b c d x) = -frequency a b c d t s x := by
  rcases x with ⟨i,j,k,l⟩
  change frequency a b c d t s (i.rev,j.rev,k,l) = _
  simp [frequency,reTerm,imTerm,center_rev]; ring

noncomputable def phi (a b c d : ℕ) (t s : ℝ) : ℝ := mean (fun x => Real.cos (frequency a b c d t s x))

lemma cf_eq_phi (a b c d : ℕ) (t s : ℝ) :
    cf (reTerm a b c d) (imTerm a b c d) t s = (phi a b c d t s : ℂ) := by
  let f (x : Sample a b c d) := frequency a b c d t s x
  have sins : ∑ x, Real.sin (f x) = 0 := by
    have eq := Equiv.sum_comp (negateFirst a b c d) (fun x => Real.sin (f x))
    simp only [f,frequency_neg,Real.sin_neg,Finset.sum_neg_distrib] at eq ⊢
    linarith
  have one (x : Sample a b c d) : wave (reTerm a b c d x) t * wave (imTerm a b c d x) s =
      (Real.cos (f x):ℂ) + (Real.sin (f x):ℂ)*Complex.I := by
    rw [wave,wave,← Complex.exp_add]
    convert Complex.exp_mul_I (f x : ℂ) using 2 <;> push_cast [f,frequency] <;> ring
  simp only [cf,one,Finset.sum_add_distrib,← Finset.sum_mul,← Complex.ofReal_sum,sins,
    Complex.ofReal_zero,zero_mul,add_zero,phi,mean,Complex.ofReal_div,Complex.ofReal_natCast]
  change _ = (∑ x, Real.cos (f x):ℝ) / (Fintype.card (Sample a b c d):ℂ)
  ring

lemma cf_integral_inner {S : Type*} [Fintype S] (r z : S → ℤ) (n : ℕ) (t : ℝ) :
    (∫ s in -π..π, (cf r z t s)^n) = (Fintype.card (Fin n → S):ℂ)⁻¹ *
      ∑ x : Fin n → S, wave (∑ j, r (x j)) t * (if ∑ j, z (x j) = 0 then ((2*π:ℝ):ℂ) else 0) := by
  classical
  simp_rw [cf_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [intervalIntegral.integral_const_mul,wave_integral]
  · intro x _
    exact (continuous_const.mul (wave_continuous _)).intervalIntegrable _ _

lemma cf_integral_outer {S : Type*} [Fintype S] (r z : S → ℤ) (n : ℕ) :
    (∫ t in -π..π, ∫ s in -π..π, (cf r z t s)^n) = (Fintype.card (Fin n → S):ℂ)⁻¹ *
      ∑ x : Fin n → S, (if ∑ j, r (x j) = 0 ∧ ∑ j, z (x j) = 0 then ((2*π:ℝ):ℂ)^2 else 0) := by
  classical
  simp_rw [cf_integral_inner]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [intervalIntegral.integral_mul_const,wave_integral]
    split_ifs <;> simp_all
    ring
  · intro x _
    exact ((wave_continuous _).mul continuous_const).intervalIntegrable _ _

lemma phi_integral (a b c d n : ℕ) :
    (∫ t in -π..π, ∫ s in -π..π, (phi a b c d t s)^n) = (2*π)^2 * probZero a b c d n := by
  classical
  apply Complex.ofReal_injective
  calc
    ((∫ t in -π..π, ∫ s in -π..π, (phi a b c d t s)^n : ℝ):ℂ) =
        ∫ t in -π..π, ∫ s in -π..π, (cf (reTerm a b c d) (imTerm a b c d) t s)^n := by
          simp only [cf_eq_phi,← Complex.ofReal_pow,intervalIntegral.integral_ofReal]
    _ = _ := by
      rw [cf_integral_outer]
      simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,probZero,
        Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast]
      push_cast
      ring

/-! ## Rescaled characteristic function and a Gaussian envelope on the torus -/

lemma centered_cos_limit (z : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)*(Real.cos (z/Real.sqrt n)-1)) atTop (𝓝 (-z^2/2)) := by
  let y (n : ℕ) := (z/2)/Real.sqrt n
  have small : Tendsto y atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (z/2)
  have sinc : Tendsto (fun n => Real.sinc (y n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.sinc_zero] using (Real.continuous_sinc.tendsto 0).comp small
  have lim := (tendsto_const_nhds (x := -z^2/2) (f := atTop (α := ℕ))).mul (sinc.pow 2)
  rw [one_pow,mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have root : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have angle : 2*y n = z/Real.sqrt n := by dsimp [y]; ring
  have trig := Real.sin_sq_eq_half_sub (y n)
  have cosrep : Real.cos (z/Real.sqrt n)-1 = -2*(Real.sin (y n))^2 := by rw [← angle]; linarith
  have sinrep : Real.sin (y n) = y n * Real.sinc (y n) := by
    by_cases zero : y n = 0
    · simp [zero]
    · rw [Real.sinc_of_ne_zero zero]; field_simp
  rw [cosrep,sinrep]
  have factor : (n:ℝ)*(y n)^2 = z^2/4 := by
    dsimp [y]
    field_simp [root]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  calc
    _ = -2*((n:ℝ)*(y n)^2)*(Real.sinc (y n))^2 := by rw [factor]; ring
    _ = _ := by ring

lemma mean_limit {S : Type*} [Fintype S] (f : ℕ → S → ℝ) (g : S → ℝ) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => mean (f n)) atTop (𝓝 (mean g)) := by
  exact (tendsto_finsetSum _ (fun x _ => h x)).div_const _

lemma phi_power_limit (a b c d : ℕ) (t s : ℝ) :
    Tendsto (fun n : ℕ => (phi a b c d (t/Real.sqrt n) (s/Real.sqrt n))^n) atTop
      (𝓝 (Real.exp (-((variance a*variance c+variance b*variance d)*t^2 + (variance a*variance d+variance b*variance c)*s^2)/2))) := by
  let freq := frequency a b c d t s
  have lim := mean_limit (fun n x => (n:ℝ)*(Real.cos (freq x / Real.sqrt n)-1))
    (fun x => -(freq x)^2/2) (fun x => centered_cos_limit (freq x))
  have eq (n : ℕ) : mean (fun x => (n:ℝ)*(Real.cos (freq x / Real.sqrt n)-1)) =
      (n:ℝ)*(phi a b c d (t/Real.sqrt n) (s/Real.sqrt n)-1) := by
    rw [mean_mul_left,mean_sub,mean_const]
    congr 2
    unfold phi
    congr 1
    funext x
    unfold freq frequency; congr 1; ring
  have mag : mean (fun x => -(freq x)^2/2) =
      -((variance a*variance c+variance b*variance d)*t^2 + (variance a*variance d+variance b*variance c)*s^2)/2 := by
    have rep (x) : -(freq x)^2/2 = (-1/2:ℝ)*(freq x)^2 := by ring
    simp_rw [rep]
    rw [mean_mul_left,frequency_moment]
    ring
  simp only [eq,mag] at lim
  simpa only [show ∀ x : ℝ, 1+(x-1)=x from fun x => by ring] using Real.tendsto_one_add_pow_exp_of_tendsto lim

noncomputable def originIndex (m : ℕ) : Fin (2*m+1) := ⟨m,by omega⟩
noncomputable def posIndex {m : ℕ} (h : 0 < m) : Fin (2*m+1) := ⟨m+1,by omega⟩
noncomputable def negIndex {m : ℕ} (h : 0 < m) : Fin (2*m+1) := ⟨m-1,by omega⟩

lemma center_origin (m : ℕ) : centered m (originIndex m) = 0 := by simp [centered,originIndex]
lemma center_posIndex {m : ℕ} (h : 0 < m) : centered m (posIndex h) = 1 := by simp [centered,posIndex]
lemma center_negIndex {m : ℕ} (h : 0 < m) : centered m (negIndex h) = -1 := by
  simp only [centered,negIndex,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]; ring

lemma active_factor {a b c d : ℕ} (h : 0 < variance a*variance c+variance b*variance d) :
    (0<a ∧ 0<c) ∨ (0<b ∧ 0<d) := by
  by_cases ac : 0<a ∧ 0<c
  · exact Or.inl ac
  · right
    have zero : variance a*variance c = 0 := by
      by_cases ha : a=0
      · simp [ha,variance]
      · have hc : c=0 := by omega
        simp [hc,variance]
    rw [zero,zero_add] at h
    constructor <;> by_contra! hz
    · have hb : b=0 := by omega
      simp [hb,variance] at h
    · have hd : d=0 := by omega
      simp [hd,variance] at h

lemma zero_atom (a b c d : ℕ) : ∃ x : Sample a b c d, reTerm a b c d x = 0 ∧ imTerm a b c d x = 0 :=
  ⟨(originIndex a,originIndex b,originIndex c,originIndex d),by simp [reTerm,center_origin],by simp [imTerm,center_origin]⟩

lemma real_atom {a b c d : ℕ} (h : 0 < variance a*variance c+variance b*variance d) :
    ∃ x : Sample a b c d, reTerm a b c d x = 1 ∧ imTerm a b c d x = 0 := by
  rcases active_factor h with ⟨ha,hc⟩|⟨hb,hd⟩
  · exact ⟨(posIndex ha,originIndex b,posIndex hc,originIndex d),by simp [reTerm,center_origin,center_posIndex],by simp [imTerm,center_origin,center_posIndex]⟩
  · exact ⟨(originIndex a,posIndex hb,originIndex c,posIndex hd),by simp [reTerm,center_origin,center_posIndex],by simp [imTerm,center_origin,center_posIndex]⟩

lemma imag_atom {a b c d : ℕ} (h : 0 < variance a*variance d+variance b*variance c) :
    ∃ x : Sample a b c d, reTerm a b c d x = 0 ∧ imTerm a b c d x = 1 := by
  rcases active_factor h with ⟨ha,hd⟩|⟨hb,hc⟩
  · exact ⟨(posIndex ha,originIndex b,originIndex c,posIndex hd),by simp [reTerm,center_origin,center_posIndex],by simp [imTerm,center_origin,center_posIndex]⟩
  · exact ⟨(originIndex a,posIndex hb,negIndex hc,originIndex d),by simp [reTerm,center_origin,center_negIndex,center_posIndex],by simp [imTerm,center_origin,center_negIndex,center_posIndex]⟩

lemma single_mean {S : Type*} [Fintype S] (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (i : S) :
    f i / Fintype.card S ≤ mean f := by
  classical
  exact div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (Nat.cast_nonneg _)

noncomputable def gaussianCoeff (a b c d : ℕ) : ℝ := (Fintype.card (Sample a b c d):ℝ)⁻¹ / π^2

lemma gaussianCoeff_pos (a b c d : ℕ) : 0 < gaussianCoeff a b c d := by
  unfold gaussianCoeff
  have h : (0:ℝ) < Fintype.card (Sample a b c d) := by exact_mod_cast Fintype.card_pos
  positivity

lemma phi_lower (a b c d : ℕ) (t s : ℝ) :
    2/(Fintype.card (Sample a b c d):ℝ) ≤ 1+phi a b c d t s := by
  obtain ⟨x,hx,hz⟩ := zero_atom a b c d
  have h := single_mean (fun x => 1+Real.cos (frequency a b c d t s x))
    (fun x => by linarith [Real.neg_one_le_cos (frequency a b c d t s x)]) x
  rw [mean_add,mean_const] at h
  norm_num [phi,frequency,hx,hz] at h ⊢
  exact h

lemma phi_deficit {a b c d : ℕ} {t s w : ℝ} (hw : |w| ≤ π) (x : Sample a b c d) (val : frequency a b c d t s x=w) :
    2*gaussianCoeff a b c d*w^2 ≤ 1-phi a b c d t s := by
  have h := single_mean (fun y => 1-Real.cos (frequency a b c d t s y)) (fun y => sub_nonneg.mpr (Real.cos_le_one _)) x
  rw [mean_sub,mean_const] at h
  have dx : 2/π^2*w^2 ≤ 1-Real.cos w := by linarith [Real.cos_le_one_sub_mul_cos_sq hw]
  calc
    _ = (2/π^2*w^2)/(Fintype.card (Sample a b c d):ℝ) := by unfold gaussianCoeff; ring
    _ ≤ (1-Real.cos w)/(Fintype.card (Sample a b c d):ℝ) := div_le_div_of_nonneg_right dx (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [val,phi] using h

lemma phi_gaussian_bound {a b c d : ℕ} (hu : 0 < variance a*variance c+variance b*variance d)
    {t s : ℝ} (ht : |t| ≤ π) (hs : |s| ≤ π) (hz : s = 0 ∨ 0 < variance a*variance d+variance b*variance c) :
    |phi a b c d t s| ≤ Real.exp (-gaussianCoeff a b c d*(t^2+s^2)) := by
  let c₀ := gaussianCoeff a b c d
  have pos : 0 < c₀ := gaussianCoeff_pos _ _ _ _
  obtain ⟨x,rx,zx⟩ := real_atom hu
  have dx : 2*c₀*t^2 ≤ 1-phi a b c d t s := phi_deficit ht x (by simp [frequency,rx,zx])
  have dy : 2*c₀*s^2 ≤ 1-phi a b c d t s := by
    rcases hz with rfl|hv
    · nlinarith [sq_nonneg t,mul_nonneg pos.le (sq_nonneg t)]
    · obtain ⟨y,ry,zy⟩ := imag_atom hv
      exact phi_deficit hs y (by simp [frequency,ry,zy])
  have low := phi_lower a b c d t s
  have tsq : t^2 ≤ π^2 := sq_le_sq.mpr (by simpa [abs_of_pos Real.pi_pos] using ht)
  have ssq : s^2 ≤ π^2 := sq_le_sq.mpr (by simpa [abs_of_pos Real.pi_pos] using hs)
  have cap : c₀*(t^2+s^2) ≤ 2/(Fintype.card (Sample a b c d):ℝ) := calc
    _ ≤ c₀*(π^2+π^2) := mul_le_mul_of_nonneg_left (add_le_add tsq ssq) pos.le
    _ = _ := by dsimp [c₀,gaussianCoeff]; field_simp [Real.pi_ne_zero]; norm_num
  apply le_trans (b := 1-c₀*(t^2+s^2))
  · apply abs_le.mpr
    constructor <;> nlinarith
  · linarith [Real.add_one_le_exp (-c₀*(t^2+s^2))]

/-! ## Gaussian integral in two nondegenerate directions -/

noncomputable abbrev varR (a b c d : ℕ) : ℝ := variance a*variance c+variance b*variance d
noncomputable abbrev varI (a b c d : ℕ) : ℝ := variance a*variance d+variance b*variance c

noncomputable def window (n : ℕ) : Set ℝ := Set.Ioc ((-π)*Real.sqrt n) (π*Real.sqrt n)
lemma window_measurable (n : ℕ) : MeasurableSet (window n) := measurableSet_Ioc

lemma eventually_window (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ window n := by
  have large := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop Real.pi_pos
  filter_upwards [large.eventually_gt_atTop |x|] with n hn
  change |x| < π*Real.sqrt n at hn
  exact ⟨by linarith [neg_abs_le x],(le_abs_self x).trans hn.le⟩

lemma window_principal {n : ℕ} (hn : 0<n) {x : ℝ} (hx : x ∈ window n) : |x/Real.sqrt n| ≤ π := by
  have pos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
  exact ⟨by simpa only [neg_mul] using hx.1.le,hx.2⟩

lemma phi_continuous (a b c d : ℕ) : Continuous (fun p : ℝ × ℝ => phi a b c d p.1 p.2) := by
  unfold phi mean frequency
  fun_prop

lemma rescaled_bound {a b c d n : ℕ} (hu : 0 < varR a b c d) (hn : 0<n)
    {x y : ℝ} (hx : x ∈ window n) (hy : y ∈ window n) (hz : y=0 ∨ 0 < varI a b c d) :
    |(phi a b c d (x/Real.sqrt n) (y/Real.sqrt n))^n| ≤ Real.exp (-gaussianCoeff a b c d*(x^2+y^2)) := by
  have pos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := phi_gaussian_bound hu (window_principal hn hx) (window_principal hn hy) (hz.imp (fun z => by simp [z]) id)
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) h n).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp [pos.ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

lemma window_substitution {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    (∫ x in window n, f (x/Real.sqrt n)) = Real.sqrt n * ∫ t in -π..π, f t := by
  have pos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have le : -π*Real.sqrt n ≤ π*Real.sqrt n := by nlinarith [mul_nonneg Real.pi_pos.le pos.le]
  rw [window,← intervalIntegral.integral_of_le le,intervalIntegral.integral_comp_div f pos.ne']
  have left : -π*Real.sqrt n/Real.sqrt n = -π := by field_simp
  have right : π*Real.sqrt n/Real.sqrt n = π := by field_simp
  rw [left,right,smul_eq_mul]

noncomputable def scaled2 (a b c d n : ℕ) (p : ℝ×ℝ) : ℝ :=
  (window n ×ˢ window n).indicator (fun q : ℝ×ℝ => (phi a b c d (q.1/Real.sqrt n) (q.2/Real.sqrt n))^n) p

lemma continuous_rescaled2 (a b c d n : ℕ) : Continuous (fun q : ℝ×ℝ => (phi a b c d (q.1/Real.sqrt n) (q.2/Real.sqrt n))^n) := by
  have h : Continuous (fun q : ℝ×ℝ => (q.1/Real.sqrt n,q.2/Real.sqrt n)) := by fun_prop
  exact ((phi_continuous a b c d).comp h).pow n

lemma scaled2_integral {a b c d n : ℕ} (hn : 0<n) :
    (∫ p : ℝ×ℝ, scaled2 a b c d n p ∂volume.prod volume) = (n:ℝ)*((2*π)^2*probZero a b c d n) := by
  let f (p : ℝ×ℝ) := (phi a b c d (p.1/Real.sqrt n) (p.2/Real.sqrt n))^n
  have integral : IntegrableOn f (window n ×ˢ window n) (volume.prod volume) :=
    ((continuous_rescaled2 a b c d n).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  calc
    _ = ∫ x in window n, ∫ y in window n, f (x,y) := by
          rw [← setIntegral_prod f integral]
          exact integral_indicator ((window_measurable n).prod (window_measurable n))
    _ = ∫ x in window n, Real.sqrt n * ∫ s in -π..π, (phi a b c d (x/Real.sqrt n) s)^n := by
          congr 1
          funext x
          exact window_substitution hn (fun s => (phi a b c d (x/Real.sqrt n) s)^n)
    _ = _ := by
          rw [MeasureTheory.integral_const_mul,window_substitution hn (fun t => ∫ s in -π..π, (phi a b c d t s)^n),
            phi_integral,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n)]

lemma double_gaussian_limit {a b c d : ℕ} (hu : 0<varR a b c d) (hv : 0<varI a b c d) :
    Tendsto (fun n : ℕ => (n:ℝ)*((2*π)^2*probZero a b c d n)) atTop
      (𝓝 (Real.sqrt (π/(varR a b c d/2))*Real.sqrt (π/(varI a b c d/2)))) := by
  let k := gaussianCoeff a b c d
  let g (r x : ℝ) := Real.exp (-r*x^2)
  have hk : 0<k := gaussianCoeff_pos _ _ _ _
  have posg (x : ℝ) : 0 ≤ g k x := (Real.exp_pos _).le
  have limit := tendsto_integral_filter_of_dominated_convergence (μ := volume.prod volume)
    (F := fun n => scaled2 a b c d n) (f := fun q : ℝ×ℝ => g (varR a b c d/2) q.1 * g (varI a b c d/2) q.2)
    (fun q : ℝ×ℝ => g k q.1*g k q.2)
    (Eventually.of_forall (fun n => (continuous_rescaled2 a b c d n).aestronglyMeasurable.indicator ((window_measurable n).prod (window_measurable n))))
    (show ∀ᶠ n : ℕ in atTop, ∀ᵐ p : ℝ×ℝ ∂volume.prod volume, ‖scaled2 a b c d n p‖ ≤ g k p.1*g k p.2 from by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      apply ae_of_all
      intro p
      by_cases hp : p ∈ window n ×ˢ window n
      · rw [scaled2,Set.indicator_of_mem hp,Real.norm_eq_abs]
        apply (rescaled_bound hu hn hp.1 hp.2 (Or.inr hv)).trans_eq
        rw [← Real.exp_add]; congr 1; dsimp [k]; ring
      · rw [scaled2,Set.indicator_of_notMem hp,norm_zero]
        exact mul_nonneg (posg _) (posg _))
    ((integrable_exp_neg_mul_sq hk).mul_prod (integrable_exp_neg_mul_sq hk))
    (ae_of_all _ (fun p => by
      have point := phi_power_limit a b c d p.1 p.2
      have eq : Real.exp (-(varR a b c d*p.1^2+varI a b c d*p.2^2)/2) = g (varR a b c d/2) p.1*g (varI a b c d/2) p.2 := by
        dsimp [g]; rw [← Real.exp_add]; congr 1; ring
      rw [←eq]
      apply point.congr'
      filter_upwards [eventually_window p.1,eventually_window p.2] with n h1 h2
      simp only [scaled2,Set.indicator_of_mem (show p ∈ window n ×ˢ window n from ⟨h1,h2⟩)]))
  rw [integral_prod_mul,show (∫ x, g (varR a b c d/2) x) = _ from integral_gaussian _,
    show (∫ x, g (varI a b c d/2) x) = _ from integral_gaussian _] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact scaled2_integral hn

/-! ## One-dimensional and deterministic cases; normalization of the limits -/

lemma zero_imaginary {a b c d : ℕ} (hv : varI a b c d = 0) (x : Sample a b c d) :
    imTerm a b c d x = 0 := by
  have moment := frequency_moment a b c d 0 1
  change mean (fun z => (frequency a b c d 0 1 z)^2) = varR a b c d*0^2 + varI a b c d*1^2 at moment
  simp only [frequency,hv,zero_pow (by decide : 2 ≠ 0),mul_zero,one_pow,mul_one,zero_add] at moment
  have atom := single_mean (fun z => (imTerm a b c d z : ℝ)^2) (fun _ => sq_nonneg _) x
  rw [moment] at atom
  have pos : 0 < (Fintype.card (Sample a b c d):ℝ) := by exact_mod_cast Fintype.card_pos
  have zero := (div_le_iff₀ pos).mp atom
  rw [zero_mul] at zero
  have val : (imTerm a b c d x:ℝ) = 0 := by nlinarith [sq_nonneg (imTerm a b c d x:ℝ)]
  exact_mod_cast val

lemma phi_real_axis {a b c d : ℕ} (hv : varI a b c d = 0) (t s : ℝ) :
    phi a b c d t s = phi a b c d t 0 := by simp [phi,frequency,zero_imaginary hv]

lemma real_axis_integral {a b c d : ℕ} (hv : varI a b c d = 0) (n : ℕ) :
    (∫ t in -π..π, (phi a b c d t 0)^n) = (2*π)*probZero a b c d n := by
  have eq := phi_integral a b c d n
  have inner (t : ℝ) : (∫ s in -π..π, (phi a b c d t s)^n) = (2*π)*(phi a b c d t 0)^n := by
    calc
      _ = ∫ _ in -π..π, (phi a b c d t 0)^n := by
        apply intervalIntegral.integral_congr
        intro s _
        exact congrArg (·^n) (phi_real_axis hv t s)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  simp_rw [inner] at eq
  rw [intervalIntegral.integral_const_mul] at eq
  apply (mul_left_cancel₀ (a := 2*π) (by positivity))
  convert eq using 1
  ring

noncomputable def scaled1 (a b c d n : ℕ) (x : ℝ) : ℝ :=
  (window n).indicator (fun q : ℝ => (phi a b c d (q/Real.sqrt n) 0)^n) x

lemma continuous_rescaled1 (a b c d n : ℕ) : Continuous (fun q : ℝ => (phi a b c d (q/Real.sqrt n) 0)^n) := by
  have h : Continuous (fun q : ℝ => (q/Real.sqrt n,(0:ℝ))) := by fun_prop
  exact ((phi_continuous a b c d).comp h).pow n

lemma scaled1_integral {a b c d n : ℕ} (hv : varI a b c d = 0) (hn : 0<n) :
    (∫ x : ℝ, scaled1 a b c d n x) = Real.sqrt n*((2*π)*probZero a b c d n) := by
  unfold scaled1
  rw [integral_indicator (window_measurable n),window_substitution hn (fun t => (phi a b c d t 0)^n),real_axis_integral hv]

lemma single_gaussian_limit {a b c d : ℕ} (hu : 0<varR a b c d) (hv : varI a b c d = 0) :
    Tendsto (fun n : ℕ => Real.sqrt n*((2*π)*probZero a b c d n)) atTop
      (𝓝 (Real.sqrt (π/(varR a b c d/2)))) := by
  let k := gaussianCoeff a b c d
  let g (r x : ℝ) := Real.exp (-r*x^2)
  have hk : 0<k := gaussianCoeff_pos _ _ _ _
  have limit := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun n => scaled1 a b c d n) (f := g (varR a b c d/2)) (g k)
    (Eventually.of_forall (fun n => (continuous_rescaled1 a b c d n).aestronglyMeasurable.indicator (window_measurable n)))
    (show ∀ᶠ n : ℕ in atTop, ∀ᵐ x : ℝ, ‖scaled1 a b c d n x‖ ≤ g k x from by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      apply ae_of_all
      intro x
      by_cases hx : x ∈ window n
      · rw [scaled1,Set.indicator_of_mem hx,Real.norm_eq_abs]
        have pos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
        have hz : (0:ℝ) ∈ window n := ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) pos,(mul_pos Real.pi_pos pos).le⟩
        simpa only [zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,g,k] using rescaled_bound hu hn hx hz (Or.inl rfl)
      · rw [scaled1,Set.indicator_of_notMem hx,norm_zero]
        exact (Real.exp_pos _).le)
    (integrable_exp_neg_mul_sq hk)
    (ae_of_all _ (fun x => by
      have point := phi_power_limit a b c d x 0
      simp only [zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at point
      have eq : Real.exp (-(varR a b c d*x^2)/2) = g (varR a b c d/2) x := by dsimp [g]; congr 1; ring
      rw [←eq]
      apply point.congr'
      filter_upwards [eventually_window x] with n hx
      simp only [scaled1,Set.indicator_of_mem hx]))
  rw [show (∫ x, g (varR a b c d/2) x) = _ from integral_gaussian _] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact scaled1_integral hv hn

lemma double_constant {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    Real.sqrt (π/(u/2))*Real.sqrt (π/(v/2))/(2*π)^2 = 1/(2*π*Real.sqrt (u*v)) := by
  let A := Real.sqrt (π/(u/2))
  let B := Real.sqrt (π/(v/2))
  let S := Real.sqrt (u*v)
  have hA : A^2 = π/(u/2) := Real.sq_sqrt (by positivity)
  have hB : B^2 = π/(v/2) := Real.sq_sqrt (by positivity)
  have hS : S^2 = u*v := Real.sq_sqrt (by positivity)
  have pos : 0<S := Real.sqrt_pos.2 (mul_pos hu hv)
  have nonneg : 0 ≤ A*B*S := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) pos.le
  have sq : (A*B*S)^2 = (2*π)^2 := by
    rw [mul_pow,mul_pow,hA,hB,hS]
    field_simp
  have root : A*B*S = 2*π := by nlinarith [Real.pi_pos]
  change A*B/(2*π)^2 = 1/(2*π*S)
  field_simp [Real.pi_ne_zero,pos.ne']
  linear_combination root

lemma single_constant {u : ℝ} (hu : 0<u) :
    Real.sqrt (π/(u/2))/(2*π) = 1/Real.sqrt (2*π*u) := by
  let A := Real.sqrt (π/(u/2))
  let S := Real.sqrt (2*π*u)
  have hA : A^2 = π/(u/2) := Real.sq_sqrt (by positivity)
  have hS : S^2 = 2*π*u := Real.sq_sqrt (by positivity)
  have pos : 0<S := Real.sqrt_pos.2 (by positivity)
  have nonneg : 0 ≤ A*S := mul_nonneg (Real.sqrt_nonneg _) pos.le
  have sq : (A*S)^2 = (2*π)^2 := by rw [mul_pow,hA,hS]; field_simp
  have root : A*S = 2*π := by nlinarith [Real.pi_pos]
  change A/(2*π) = 1/S
  field_simp [Real.pi_ne_zero,pos.ne']
  linear_combination root

lemma variance_nonnegative (j : ℕ) : 0 ≤ variance j := by unfold variance; positivity
lemma variance_positive {j : ℕ} (hj : 0<j) : 0 < variance j := by unfold variance; positivity

lemma zero_right_box {a b c d : ℕ} (hc : c≤a) (hd : d≤b) (h : varR a b c d = 0) : c=0 ∧ d=0 := by
  have first := mul_nonneg (variance_nonnegative a) (variance_nonnegative c)
  have second := mul_nonneg (variance_nonnegative b) (variance_nonnegative d)
  change variance a*variance c + variance b*variance d = 0 at h
  constructor <;> by_contra! hh
  · have hp : 0<c := Nat.pos_of_ne_zero hh
    linarith [mul_pos (variance_positive (hp.trans_le hc)) (variance_positive hp)]
  · have hp : 0<d := Nat.pos_of_ne_zero hh
    linarith [mul_pos (variance_positive (hp.trans_le hd)) (variance_positive hp)]

lemma all_zero_probability (a b n : ℕ) : probZero a b 0 0 n = 1 := by
  have center (i : Fin (2*0+1)) : centered 0 i = 0 := by simp [centered]
  have realzero (x : Sample a b 0 0) : reTerm a b 0 0 x = 0 := by simp [reTerm,center]
  have imagzero (x : Sample a b 0 0) : imTerm a b 0 0 x = 0 := by simp [imTerm,center]
  classical
  have pos : (Fintype.card (Fin n → Sample a b 0 0):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [probZero,realzero,imagzero,Finset.sum_const_zero,and_self,Finset.filter_true,Finset.card_univ]
  exact div_self pos

theorem full_orthogonality_limit : forall a b c d : Nat, c <= a -> d <= b ->
    let u := variance a * variance c + variance b * variance d
    let v := variance a * variance d + variance b * variance c
    (0 < u -> 0 < v -> Tendsto (fun n : Nat => (n : Real) * probZero a b c d n)
      atTop (nhds (1 / (2 * Real.pi * Real.sqrt (u*v))))) /\
    (0 < u -> v = 0 -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*u)))) /\
    (u = 0 -> 0 < v -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*v)))) /\
    (u = 0 -> v = 0 -> forall n : Nat, probZero a b c d n = 1) := by
  intro a b c d hca hdb
  change (0 < varR a b c d → 0 < varI a b c d → _) ∧ (0 < varR a b c d → varI a b c d = 0 → _) ∧
    (varR a b c d = 0 → 0 < varI a b c d → _) ∧ (varR a b c d = 0 → varI a b c d = 0 → _)
  refine ⟨?_,?_,?_,?_⟩
  · intro hu hv
    have lim := (double_gaussian_limit hu hv).div_const ((2*π)^2)
    rw [double_constant hu hv] at lim
    apply lim.congr
    intro n
    field_simp [Real.pi_ne_zero]
  · intro hu hv
    have lim := (single_gaussian_limit hu hv).div_const (2*π)
    rw [single_constant hu] at lim
    apply lim.congr
    intro n
    field_simp [Real.pi_ne_zero]
  · intro hu hv
    obtain ⟨rfl,rfl⟩ := zero_right_box hca hdb hu
    simp [varI,variance] at hv
  · intro hu _ n
    obtain ⟨rfl,rfl⟩ := zero_right_box hca hdb hu
    exact all_zero_probability _ _ _

end OMA.P_mo_261584

theorem OMA.solution : type_of% @OMA.S_mo_261584.main :=
  OMA.P_mo_261584.full_orthogonality_limit
