import Mathlib

/-! An exact conditional Gaussian CDF for the multi-mode delta integral.
Source: https://mathoverflow.net/questions/469101
Credit: @seionwon -/
namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ComplexConjugate

noncomputable section
abbrev normal : Measure ℝ := gaussianReal 0 1
def prefixLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => normal

def phase (k : ℝ) (j : ℕ) : ℂ := Complex.exp (Complex.I * (j+1:ℕ) * k)
def shift : ℂ := -Complex.I / 2
def mode (k : ℝ) (j : ℕ) (x : ℝ) : ℂ := phase k j / ((x:ℂ) + shift)

def score {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  let w := fun j : Fin (n+1) => mode k j.val (Fin.snoc (α := fun _ => ℝ) x t j)
  Complex.normSq ((∑ i, ∑ j, if i=j then 0 else w i*w j) / (∑ i, ∑ j, w i*w j))

def cdf (n : ℕ) (k s : ℝ) : ℝ :=
  ∫ z : (Fin n → ℝ) × ℝ, (if score k z.1 z.2 ≤ s then (1:ℝ) else 0)
    ∂((prefixLaw n).prod normal)

/-- Real squared modulus of a complex quadratic on the real axis. -/
def squaredQuadratic (a b c : ℂ) : ℝ[X] :=
    C (Complex.normSq c) + C (2*(b*conj c).re)*X
    + C (Complex.normSq b + 2*(a*conj c).re)*X^2
    + C (2*(a*conj b).re)*X^3 + C (Complex.normSq a)*X^4

def pencil (a b c : ℂ) (s : ℝ) : ℝ[X] :=
  let d := a^2-b
  let e := 2*a*c
  let h := a*shift+c
  squaredQuadratic d (2*d*shift+e) (d*shift^2+e*shift)
    - C s * squaredQuadratic (a^2) (2*a*h) (h^2)

def sectionPoly {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) : ℝ[X] :=
  pencil (∑ j : Fin n, mode k j.val (x j))
    (∑ j : Fin n, mode k j.val (x j)^2) (phase k n) s

def lower : Option ℝ → ℝ → Prop
  | none, _ => True
  | some a, t => a < t

def upper : Option ℝ → ℝ → Prop
  | none, _ => True
  | some b, t => t < b

def gap (l r : Option ℝ) : Set ℝ := {t | lower l t ∧ upper r t}

def representative : Option ℝ → Option ℝ → ℝ
  | none, none => 0
  | some a, none => a+1
  | none, some b => b-1
  | some a, some b => (a+b)/2

def lowerCDF : Option ℝ → ℝ
  | none => 0
  | some a => normal.real (Iic a)

def upperCDF : Option ℝ → ℝ
  | none => 1
  | some b => normal.real (Iic b)

/-- Split at each real root strictly inside the current interval. Root order
does not affect the result. Each surviving interval uses two normal CDF values. -/
def gapSum (p : ℝ[X]) : List ℝ → Option ℝ → Option ℝ → ℝ
  | [], l, r => if p.eval (representative l r) ≤ 0 then upperCDF r-lowerCDF l else 0
  | q::qs, l, r => by
    classical
    exact if q ∈ gap l r then gapSum p qs l (some q) + gapSum p qs (some q) r
      else gapSum p qs l r

def normalSection (p : ℝ[X]) : ℝ := by
  classical
  exact if p=0 then 1 else gapSum p p.roots.toList none none

end
end OMA.S_mo_469101

namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ComplexConjugate

theorem squaredQuadratic_eval (a b c : ℂ) (t : ℝ) :
    (squaredQuadratic a b c).eval t = Complex.normSq (a*(t:ℂ)^2+b*(t:ℂ)+c) := by
  simp [squaredQuadratic,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem section_degree {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) : (sectionPoly k s x).natDegree ≤ 4 := by
  have four (a b c : ℂ) : (squaredQuadratic a b c).natDegree ≤ 4 := by
    unfold squaredQuadratic
    compute_degree
  unfold sectionPoly pencil
  exact (natDegree_sub_le _ _).trans (max_le (four ..) ((natDegree_C_mul_le ..).trans (four ..)))

theorem pencil_eval (a b c : ℂ) (s t : ℝ) :
    (pencil a b c s).eval t =
      Complex.normSq (((t:ℂ)+shift)*((a^2-b)*((t:ℂ)+shift)+2*a*c)) -
        s * Complex.normSq ((a*((t:ℂ)+shift)+c)^2) := by
  simp only [pencil,eval_sub,eval_mul,eval_C,squaredQuadratic_eval]
  congr 2 <;> congr 1 <;> ring

theorem double_all {m : ℕ} (w : Fin m → ℂ) :
    (∑ i, ∑ j, w i*w j) = (∑ i,w i)^2 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

theorem double_off {m : ℕ} (w : Fin m → ℂ) :
    (∑ i, ∑ j, if i=j then 0 else w i*w j) = (∑ i,w i)^2 - ∑ i,w i^2 := by
  classical
  have row (i : Fin m) :
      (∑ j, if i=j then 0 else w i*w j) = (∑ j,w i*w j)-w i^2 := by
    apply eq_sub_of_add_eq
    calc
      _ = (∑ j, if i=j then 0 else w i*w j) + ∑ j : Fin m, if i=j then w i^2 else 0 := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i=j
        · subst j; simp [pow_two]
        · simp [h]
  simp_rw [row]
  rw [Finset.sum_sub_distrib,double_all]

theorem score_eq {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    score k x t =
      let a := ∑ j : Fin n, mode k j.val (x j)
      let b := ∑ j : Fin n, mode k j.val (x j)^2
      let u := mode k n t
      Complex.normSq (((a+u)^2-(b+u^2))/(a+u)^2) := by
  dsimp only [score]
  rw [double_off,double_all]
  simp [Fin.sum_univ_castSucc]

theorem shift_ne_zero (t : ℝ) : (t:ℂ)+shift ≠ 0 := by
  intro h
  have z := congrArg Complex.im h
  norm_num [shift,Complex.add_im,Complex.div_ofNat_im] at z

theorem ratio_clear (a b c z : ℂ) (hz : z ≠ 0) (hv : a*z+c ≠ 0) :
    ((a+c/z)^2-(b+(c/z)^2))/(a+c/z)^2 =
      (z*((a^2-b)*z+2*a*c))/(a*z+c)^2 := by
  have hu : a+c/z ≠ 0 := by
    intro h; apply hv
    field_simp [hz] at h
    linear_combination h
  field_simp [hz,hu,hv]
  ring

theorem score_section_at {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) (t : ℝ)
    (h : (∑ j : Fin n, mode k j.val (x j))*((t:ℂ)+shift)+phase k n ≠ 0) :
    score k x t ≤ s ↔ (sectionPoly k s x).eval t ≤ 0 := by
  rw [score_eq]
  dsimp only
  unfold sectionPoly
  rw [pencil_eval]
  unfold mode at *
  rw [ratio_clear _ _ _ _ (shift_ne_zero t) h,Complex.normSq_div,
    div_le_iff₀ (Complex.normSq_pos.mpr (pow_ne_zero 2 h))]
  constructor <;> intro H <;> linarith

theorem denom_ae (a c : ℂ) (hc : c ≠ 0) :
    ∀ᵐ t : ℝ ∂normal, a*((t:ℂ)+shift)+c ≠ 0 := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal (by norm_num)
  by_cases ha : a=0
  · simp [ha,hc]
  filter_upwards [normal.ae_ne ((-c/a-shift).re)] with t ht
  intro h
  apply ht
  have H : (t:ℂ) = -c/a-shift := by
    field_simp [ha]
    linear_combination h
  simpa using congrArg Complex.re H

theorem section_ae {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) :
    {t | score k x t ≤ s} =ᵐ[normal] {t | (sectionPoly k s x).eval t ≤ 0} := by
  filter_upwards [denom_ae (∑ j : Fin n, mode k j.val (x j))
    (phase k n) (Complex.exp_ne_zero _)] with t ht
  exact propext (score_section_at k s x t ht)

end OMA.S_mo_469101

/-! A polynomial approximation of closed sublevel indicators, including atoms. -/
namespace OMA.ScatteringMoments
open Filter Set MeasureTheory Polynomial
open scoped Topology

noncomputable section
def signStep (y : ℝ) := (3*y-y^3)/2

def signIter (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => signStep (signIter y n)

def signPoly : ℕ → ℝ[X]
  | 0 => X
  | n+1 => C (1/2:ℝ)*(C 3*signPoly n-(signPoly n)^3)

def indicatorPoly (n : ℕ) : ℝ[X] :=
  C (1/2:ℝ)*(1-signPoly n+(1-X^2)^(n+1))

theorem signPoly_eval (n : ℕ) (y : ℝ) : (signPoly n).eval y = signIter y n := by
  induction n with
  | zero => simp [signPoly,signIter]
  | succ n h => simp [signIter,signPoly,signStep,h]; ring

theorem indicatorPoly_eval (n : ℕ) (y : ℝ) :
    (indicatorPoly n).eval y = (1-signIter y n+(1-y^2)^(n+1))/2 := by
  simp [indicatorPoly,signPoly_eval]; ring

private theorem step_bounds {y : ℝ} (h0 : 0≤y) (h1 : y≤1) :
    y ≤ signStep y ∧ signStep y ≤ 1 := by
  unfold signStep
  have pos := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (show 0 ≤ 1+y by linarith)
  have top := mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2+y by linarith)
  constructor <;> nlinarith

private theorem iter_bounds {y : ℝ} (h0 : 0≤y) (h1 : y≤1) (n : ℕ) :
    y ≤ signIter y n ∧ signIter y n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl,h1⟩
  | succ n ih =>
    have H := step_bounds (h0.trans ih.1) ih.2
    exact ⟨ih.1.trans H.1,H.2⟩

theorem iter_neg (y : ℝ) (n : ℕ) : signIter (-y) n = -signIter y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signIter,signStep,ih]; ring

theorem iter_zero (n : ℕ) : signIter 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [signIter,signStep,h]

private theorem iter_pos_limit {y : ℝ} (hy : 0<y) (hb : y≤1) :
    Tendsto (signIter y) atTop (𝓝 1) := by
  have mono : Monotone (signIter y) := monotone_nat_of_le_succ fun n =>
    (step_bounds (hy.le.trans (iter_bounds hy.le hb n).1) (iter_bounds hy.le hb n).2).1
  have bd : BddAbove (range (signIter y)) := ⟨1,by rintro _ ⟨n,rfl⟩;exact (iter_bounds hy.le hb n).2⟩
  let L := ⨆ n, signIter y n
  have lim : Tendsto (signIter y) atTop (𝓝 L) := tendsto_atTop_ciSup mono bd
  have pos : 0<L := lt_of_lt_of_le hy (le_ciSup bd 0)
  have cont : Continuous signStep := by unfold signStep;fun_prop
  have shifted : Tendsto (fun n => signIter y (n+1)) atTop (𝓝 L) :=
    lim.comp (tendsto_add_atTop_nat 1)
  have fixed := tendsto_nhds_unique shifted (cont.continuousAt.tendsto.comp lim)
  change L = signStep L at fixed
  have f : L*(L-1)*(L+1)=0 := by unfold signStep at fixed; linarith only [fixed]
  have hL : L=1 := by
    rcases mul_eq_zero.mp f with h|h
    · rcases mul_eq_zero.mp h with h|h <;> linarith
    · linarith
  simpa [hL] using lim

theorem indicator_limit {y : ℝ} (hy : |y| ≤ 1) :
    Tendsto (fun n => (indicatorPoly n).eval y) atTop (𝓝 (if y≤0 then 1 else 0)) := by
  simp only [indicatorPoly_eval]
  rcases lt_trichotomy y 0 with hn|hz|hp
  · have B := abs_le.mp hy
    have v := iter_pos_limit (neg_pos.mpr hn) (by linarith : -y≤1)
    have v' : Tendsto (signIter y) atTop (𝓝 (-1)) := by
      simpa only [Function.comp_def,iter_neg,neg_neg] using v.neg
    have hpow : Tendsto (fun n : ℕ => (1-y^2)^(n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith [mul_nonneg (show 0≤1-y by linarith [B.2]) (show 0≤1+y by linarith [B.1])] : 0≤1-y^2)
        (by nlinarith [sq_pos_of_neg hn])).comp (tendsto_add_atTop_nat 1)
    simpa [hn.le] using (((tendsto_const_nhds (x:=(1:ℝ))).sub v').add hpow).div_const 2
  · subst y; simp [iter_zero]
  · have B := abs_le.mp hy
    have v := iter_pos_limit hp B.2
    have hpow : Tendsto (fun n : ℕ => (1-y^2)^(n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith [mul_nonneg (show 0≤1-y by linarith [B.2]) (show 0≤1+y by linarith [B.1])] : 0≤1-y^2)
        (by nlinarith [sq_pos_of_pos hp])).comp (tendsto_add_atTop_nat 1)
    simpa [not_le.mpr hp] using (((tendsto_const_nhds (x:=(1:ℝ))).sub v).add hpow).div_const 2

private theorem iter_unit {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) : |signIter y n| ≤ 1 := by
  rcases le_or_gt 0 y with h | h
  · have b := iter_bounds h (abs_le.mp hy).2 n
    rw [abs_of_nonneg (h.trans b.1)]
    exact b.2
  · have b := iter_bounds (show 0 ≤ -y by linarith) (show -y≤1 by linarith [(abs_le.mp hy).1]) n
    rw [iter_neg] at b
    rw [abs_of_nonpos (by linarith [b.1])]
    exact b.2

theorem polynomial_reconstruction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hb : ∀ᵐ x ∂μ, |Y x| ≤ 1) :
    Tendsto (fun n => ∫ x, (indicatorPoly n).eval (Y x) ∂μ) atTop
      (𝓝 (μ.real {x | Y x ≤ 0})) := by
  have measurableE : MeasurableSet {x | Y x ≤ 0} := measurableSet_le hY measurable_const
  have target : μ.real {x | Y x ≤ 0} =
      ∫ x, (if Y x ≤ 0 then (1:ℝ) else 0) ∂μ := by
    simpa [Set.indicator,Pi.one_apply] using (integral_indicator_one (μ:=μ) measurableE).symm
  rw [target]
  refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun n => ((indicatorPoly n).continuous.measurable.comp hY).aestronglyMeasurable)
    (integrable_const 2) ?_ ?_
  · intro n
    filter_upwards [hb] with x hx
    have hi := abs_le.mp (iter_unit hx n)
    have yb := abs_le.mp hx
    have low : 0 ≤ 1-(Y x)^2 := by
      nlinarith [mul_nonneg (show 0≤1-Y x by linarith [yb.2]) (show 0≤1+Y x by linarith [yb.1])]
    have up : 1-(Y x)^2 ≤ 1 := by nlinarith [sq_nonneg (Y x)]
    have power : (1-(Y x)^2)^(n+1) ≤ 1 := pow_le_one₀ low up
    rw [Real.norm_eq_abs,abs_le,indicatorPoly_eval]
    constructor <;> linarith [pow_nonneg low (n+1)]
  · filter_upwards [hb] with x hx
    exact indicator_limit hx

end
end OMA.ScatteringMoments

namespace OMA.ScatteringMoments
open OMA.S_mo_469101 MeasureTheory ProbabilityTheory Filter Polynomial Set
open scoped BigOperators Topology

private instance prefixProb (n : ℕ) : IsProbabilityMeasure (prefixLaw n) := by
  unfold prefixLaw; infer_instance

theorem norm_mode_le (k : ℝ) (j : ℕ) (t : ℝ) : ‖mode k j t‖ ≤ 2 := by
  have h := Complex.abs_im_le_norm ((t:ℂ)+shift)
  have hn : (1/2:ℝ) ≤ ‖(t:ℂ)+shift‖ := by
    norm_num [shift,Complex.add_im,Complex.div_ofNat_im] at h ⊢
    exact h
  rw [mode,norm_div]
  have ph : ‖phase k j‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  rw [ph]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

noncomputable def prefixG {n : ℕ} (k : ℝ) (x : Fin n→ℝ) (t : ℝ) :=
  (∑ j : Fin n, mode k j.val (x j))+mode k n t

noncomputable def prefixF {n : ℕ} (k : ℝ) (x : Fin n→ℝ) (t : ℝ) :=
  (∑ j : Fin n, mode k j.val (x j)^2)+mode k n t^2

noncomputable def residual {n : ℕ} (k s : ℝ) (z : (Fin n→ℝ)×ℝ) : ℝ :=
  let g:=prefixG k z.1 z.2
  (Complex.normSq (g^2-prefixF k z.1 z.2)-s*Complex.normSq (g^2))/
    (64*(n+1:ℝ)^4*(1+|s|))

private theorem sum_bound {n : ℕ} (f : Fin n→ℂ) (B : ℝ) (hf : ∀ j, ‖f j‖≤B) :
    ‖∑ j, f j‖ ≤ n*B := by
  calc
    _ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hf j
    _ = _ := by simp

theorem residual_bound {n : ℕ} (k s : ℝ) (z : (Fin n→ℝ)×ℝ) : |residual k s z| ≤ 1 := by
  let g:=prefixG k z.1 z.2
  let f:=prefixF k z.1 z.2
  have npos : (0:ℝ) < n+1 := by positivity
  have G : ‖g‖≤2*(n+1:ℝ) := by
    dsimp only [g,prefixG]
    refine (norm_add_le _ _).trans ?_
    have h := sum_bound (fun j : Fin n => mode k j.val (z.1 j)) 2 (fun j => norm_mode_le _ _ _)
    linarith [norm_mode_le k n z.2]
  have F : ‖f‖≤4*(n+1:ℝ) := by
    have one (j : ℕ) (t : ℝ) : ‖mode k j t^2‖≤4 := by
      rw [norm_pow]; nlinarith [norm_mode_le k j t,norm_nonneg (mode k j t),
        mul_nonneg (show 0 ≤ 2-‖mode k j t‖ by linarith [norm_mode_le k j t])
          (show 0 ≤ 2+‖mode k j t‖ by positivity)]
    dsimp only [f,prefixF]
    refine (norm_add_le _ _).trans ?_
    linarith [sum_bound (fun j : Fin n => mode k j.val (z.1 j)^2) 4 (fun j => one _ _),one n z.2]
  have Gn : ‖g^2‖≤4*(n+1:ℝ)^2 := by
    rw [norm_pow]
    nlinarith [sq_le_sq₀ (norm_nonneg g) (by positivity : 0≤2*(n+1:ℝ)) |>.mpr G]
  have Hn : ‖g^2-f‖≤8*(n+1:ℝ)^2 := by
    have nn : 0 ≤ (n:ℝ) := by positivity
    linarith [norm_sub_le (g^2) f,show 4*(n+1:ℝ) ≤ 4*(n+1:ℝ)^2 by nlinarith [sq_nonneg (n:ℝ)]]
  have squared (x : ℂ) (h : ‖x‖≤8*(n+1:ℝ)^2) : Complex.normSq x ≤ 64*(n+1:ℝ)^4 := by
    rw [← Complex.sq_norm]
    nlinarith [sq_le_sq₀ (norm_nonneg x) (by positivity : 0≤8*(n+1:ℝ)^2) |>.mpr h]
  have gs := squared (g^2) (by nlinarith [sq_nonneg (n+1:ℝ)])
  have hs := squared (g^2-f) Hn
  change |(Complex.normSq (g^2-f)-s*Complex.normSq (g^2))/(64*(n+1:ℝ)^4*(1+|s|))| ≤ 1
  rw [abs_div,abs_of_pos (by positivity : 0<64*(n+1:ℝ)^4*(1+|s|)),
    div_le_iff₀ (by positivity)]
  have b := abs_sub (Complex.normSq (g^2-f)) (s*Complex.normSq (g^2))
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),abs_of_nonneg (Complex.normSq_nonneg _)] at b
  nlinarith [mul_le_mul_of_nonneg_left gs (abs_nonneg s)]

theorem residual_sublevel {n : ℕ} (k s : ℝ) :
    (∀ᵐ z ∂(prefixLaw n).prod normal, residual k s z ≤ 0 ↔ score k z.1 z.2 ≤ s) := by
  have gz : Measurable (fun z : (Fin n→ℝ)×ℝ => prefixG k z.1 z.2) := by
    unfold prefixG mode; fun_prop
  have ae : ∀ᵐ z ∂(prefixLaw n).prod normal, prefixG k z.1 z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (gz (measurableSet_singleton (0:ℂ))).compl).mpr
    filter_upwards with x
    filter_upwards [denom_ae (∑ j : Fin n, mode k j.val (x j)) (phase k n) (Complex.exp_ne_zero _)]
      with t ht
    intro h; apply ht
    unfold prefixG at h
    change (∑ j : Fin n, mode k j.val (x j))+phase k n/((t:ℂ)+shift)=0 at h
    field_simp [shift_ne_zero t] at h
    linear_combination h
  filter_upwards [ae] with z hz
  rw [residual,div_le_iff₀ (by positivity),zero_mul,score_eq]
  change Complex.normSq ((prefixG k z.1 z.2)^2-prefixF k z.1 z.2) -
      s*Complex.normSq ((prefixG k z.1 z.2)^2) ≤ 0 ↔
    Complex.normSq (((prefixG k z.1 z.2)^2-prefixF k z.1 z.2)/(prefixG k z.1 z.2)^2) ≤ s
  rw [Complex.normSq_div,div_le_iff₀ (Complex.normSq_pos.mpr (pow_ne_zero 2 hz))]
  constructor <;> intro h <;> linarith

theorem scattering_moment_limit (n : ℕ) (k s : ℝ) :
    Tendsto (fun m => ∫ z, (indicatorPoly m).eval (residual (n:=n) k s z)
      ∂(prefixLaw n).prod normal) atTop (𝓝 (cdf n k s)) := by
  have measG : Measurable (fun z : (Fin n→ℝ)×ℝ => prefixG k z.1 z.2) := by
    unfold prefixG mode;fun_prop
  have measF : Measurable (fun z : (Fin n→ℝ)×ℝ => prefixF k z.1 z.2) := by
    unfold prefixF mode;fun_prop
  have measR : Measurable (residual (n:=n) k s) := by
    unfold residual
    exact ((Complex.continuous_normSq.measurable.comp ((measG.pow_const 2).sub measF)).sub
      (measurable_const.mul (Complex.continuous_normSq.measurable.comp (measG.pow_const 2)))).div_const _
  have h := polynomial_reconstruction ((prefixLaw n).prod normal) (residual k s) measR
    (Filter.Eventually.of_forall (residual_bound k s))
  convert h using 2
  let E := {z : (Fin n→ℝ)×ℝ | residual k s z ≤ 0}
  have eMeas : MeasurableSet E := measurableSet_le measR measurable_const
  rw [OMA.S_mo_469101.cdf,← integral_indicator_one (μ:=(prefixLaw n).prod normal) eMeas]
  apply integral_congr_ae
  filter_upwards [residual_sublevel (n:=n) k s] with z hz
  by_cases he : residual k s z ≤ 0
  · simp [E,Set.indicator,he,hz.mp he]
  · have hs : ¬ score k z.1 z.2 ≤ s := fun h => he (hz.mpr h)
    simp [E,Set.indicator,he,hs]

end OMA.ScatteringMoments
