import Mathlib

/-!
# The deterministic limit for proportional Gaussian Gram–Schmidt stages

The weights are the reciprocals of the positive integers. The diagonal
leave-one-row-out formula reduces the trace and the rank equation to
scalar sums. We identify the proportional-rank limit of those sums and
the unique positive solution of its implicit equation.

Yaroslav Bulatov's question: https://mathoverflow.net/questions/427468 .
Credit: @seionwon.
-/

namespace GramSchmidtDecay

open Finset Real Set Filter
open scoped Topology

noncomputable def traceProfile (t : ℝ) := log (t+1) - log t

noncomputable def rankProfile (t : ℝ) := t*log (t+1) - t*log t

lemma trace_formula {t : ℝ} (ht : 0<t) : traceProfile t = log (1+1/t) := by
  have hd : (t+1)/t=1+1/t := by field_simp
  rw [←hd,log_div (by positivity) ht.ne',traceProfile]

lemma rank_formula (t : ℝ) : rankProfile t = t*traceProfile t := by
  unfold rankProfile traceProfile; ring

/-- The logarithmic increment lies strictly between its endpoint derivatives. -/
lemma step_bounds {x : ℝ} (hx : 0<x) :
    1/(x+1) < log (x+1)-log x ∧ log (x+1)-log x < 1/x := by
  have hy : 0<x+1 := by linarith
  have h₁ := log_lt_sub_one_of_pos (div_pos hx hy) (show x/(x+1) ≠ 1 by
    intro h; rw [div_eq_iff hy.ne',one_mul] at h; linarith)
  have h₂ := log_lt_sub_one_of_pos (div_pos hy hx) (show (x+1)/x ≠ 1 by
    intro h; rw [div_eq_iff hx.ne',one_mul] at h; linarith)
  rw [log_div hx.ne' hy.ne'] at h₁
  rw [log_div hy.ne' hx.ne'] at h₂
  constructor
  · have eq : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
    linarith
  · have eq : (x+1)/x-1 = 1/x := by field_simp; ring
    linarith

lemma rank_continuous : ContinuousOn rankProfile (Ici 0) := by
  intro x hx
  have hx' : 0≤x := hx
  exact ((continuousAt_id.mul ((continuousAt_id.add_const 1).log (by dsimp; linarith))).sub
    (Real.continuous_mul_log.continuousAt)).continuousWithinAt

lemma rank_deriv {x : ℝ} (hx : 0<x) :
    HasDerivAt rankProfile (log (x+1)-log x-1/(x+1)) x := by
  have hy : 0<x+1 := by linarith
  have a := (hasDerivAt_id x).mul (((hasDerivAt_id x).add_const 1).log hy.ne')
  have b := (hasDerivAt_id x).mul ((hasDerivAt_id x).log hx.ne')
  convert a.sub b using 1
  all_goals first | rfl | (dsimp; field_simp; ring)

lemma rank_strict : StrictMonoOn rankProfile (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) rank_continuous
  intro x hx
  rw [interior_Ici] at hx
  rw [(rank_deriv hx).deriv]
  linarith [(step_bounds hx).1]

lemma rank_atTop : Tendsto rankProfile atTop (𝓝 1) := by
  apply (Real.tendsto_mul_log_one_add_div_atTop 1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [rank_formula,trace_formula hx]

/-- Every proportional stage has exactly one positive effective parameter. -/
theorem parameter_unique {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) :
    ∃! t : ℝ, 0<t ∧ rankProfile t=ρ := by
  obtain ⟨b,hb,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and (rank_atTop.eventually_const_lt hρ')).exists
  have h0 : rankProfile 0=0 := by simp [rankProfile]
  have h := intermediate_value_Ioo hb.le (rank_continuous.mono (show Icc 0 b ⊆ Ici 0 from fun _ hx => hx.1))
  obtain ⟨t,ht,he⟩ := h (show ρ∈Ioo (rankProfile 0) (rankProfile b) from ⟨by simpa only [h0] using hρ,hr⟩)
  refine ⟨t,⟨ht.1,he⟩,?_⟩
  rintro u ⟨hu,heu⟩
  exact rank_strict.injOn hu.le ht.1.le (heu.trans he.symm)

lemma exponential_equation {t : ℝ} (ht : 0<t) :
    0<traceProfile t ∧ rankProfile t = traceProfile t / (exp (traceProfile t)-1) := by
  have hp : 0<traceProfile t := (step_bounds ht).1.trans' (by positivity)
  refine ⟨hp,?_⟩
  rw [rank_formula,trace_formula ht,exp_log (by positivity)]
  field_simp; ring

noncomputable def traceSum (d : ℕ) (b : ℝ) := ∑ j ∈ range d, 1/(b+(j:ℝ)+1)

/-- Integral comparison with an explicit endpoint error, valid at every dimension. -/
theorem traceSum_bounds (d : ℕ) {b : ℝ} (hb : 0<b) :
    log (b+d)-log b - 1/b + 1/(b+d) ≤ traceSum d b ∧
    traceSum d b ≤ log (b+d)-log b := by
  induction d with
  | zero => simp [traceSum]
  | succ d ih =>
    have h := step_bounds (x:=b+d) (by positivity)
    simp only [traceSum,sum_range_succ] at *
    push_cast
    rw [show b+((d:ℝ)+1) = b+d+1 by ring]
    constructor <;> linarith [h.1,h.2,ih.1,ih.2]

lemma shifted_log {a : ℝ} {d : ℕ} (ha : 0<a) (hd : 0<d) :
    log ((d:ℝ)*a+d) - log ((d:ℝ)*a) = traceProfile a := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  rw [show (d:ℝ)*a+d=(d:ℝ)*(a+1) by ring,log_mul h.ne' (by positivity),
      log_mul h.ne' ha.ne',traceProfile]
  ring

lemma traceProfile_continuousAt {a : ℝ} (ha : 0<a) : ContinuousAt traceProfile a := by
  exact ((continuousAt_id.add_const 1).log (by dsimp; linarith)).sub (continuousAt_id.log ha.ne')

/-- Riemann-sum convergence also holds for a moving positive parameter. -/
theorem traceSum_limit {u : ℕ → ℝ} {a : ℝ} (ha : 0<a) (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun d : ℕ => traceSum d ((d:ℝ)*u d)) atTop (𝓝 (traceProfile a)) := by
  have top : Tendsto (fun d : ℕ => (d:ℝ)*u d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_pos ha hu
  have err : Tendsto (fun d : ℕ => 1/((d:ℝ)*u d)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp top
  have f := (traceProfile_continuousAt ha).tendsto.comp hu
  have lo := f.sub err
  simp only [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo f
  · filter_upwards [eventually_gt_atTop 0,hu.eventually_const_lt ha] with d hd hp
    have h : 0<(d:ℝ) := by exact_mod_cast hd
    obtain ⟨l,_⟩ := traceSum_bounds d (mul_pos h hp)
    rw [shifted_log hp hd] at l
    change traceProfile (u d) - 1/((d:ℝ)*u d) ≤ _
    linarith [show 0<1/((d:ℝ)*u d+d) by positivity]
  · filter_upwards [eventually_gt_atTop 0,hu.eventually_const_lt ha] with d hd hp
    have h : 0<(d:ℝ) := by exact_mod_cast hd
    simpa only [Function.comp_apply,shifted_log hp hd] using (traceSum_bounds d (mul_pos h hp)).2


/-- Rank per ambient coordinate at a constant leverage parameter. -/
noncomputable def fixedRank (d : ℕ) (s : ℝ) := s*traceSum d ((d:ℝ)*s)

lemma fixedRank_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun d => fixedRank d s) atTop (𝓝 (rankProfile s)) := by
  simpa only [fixedRank,rank_formula] using (traceSum_limit hs tendsto_const_nhds).const_mul s

/-- With parameter errors going to zero, the rank equation identifies their unique limit. -/
lemma identify_scale {t e r : ℕ → ℝ} {τ : ℝ} (hτ : 0<τ)
    (he : Tendsto e atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 (rankProfile τ)))
    (low : ∀ d s, 0 < s → t d+e d ≤ s → r d≤fixedRank d s)
    (high : ∀ d s, 0 < s → s ≤ t d-e d → fixedRank d s ≤ r d) :
    Tendsto t atTop (𝓝 τ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s,hs,hst⟩ := exists_between (max_lt hτ ha)
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hsa : a<s := lt_of_le_of_lt (le_max_right _ _) hs
    have hfix := (fixedRank_limit hs0).eventually_lt hr (rank_strict hs0.le hτ.le hst)
    filter_upwards [hfix, he.eventually_lt_const (sub_pos.mpr hsa)] with d hd hed
    by_contra! h
    exact hd.not_ge (low d s hs0 (by linarith))
  · intro a ha
    obtain ⟨s,hts,hsa⟩ := exists_between ha
    have hs0 := hτ.trans hts
    have hfix := hr.eventually_lt (fixedRank_limit hs0) (rank_strict hτ.le hs0.le hts)
    filter_upwards [hfix, he.eventually_lt_const (sub_pos.mpr hsa)] with d hd hed
    by_contra! h
    exact hd.not_ge (high d s hs0 (by linarith))

noncomputable def perturbedTrace (d : ℕ) (b : ℕ → ℝ) :=
  ∑ i ∈ range d, 1/((i:ℝ)+1+b i)

noncomputable def perturbedRank (d : ℕ) (b : ℕ → ℝ) :=
  (∑ i ∈ range d, b i/((i:ℝ)+1+b i))/(d:ℝ)

lemma trace_compare (d : ℕ) (b : ℕ → ℝ) {lo hi : ℝ}
    (hlo : 0<lo) (lower : ∀ i<d, lo≤b i) (upper : ∀ i<d, b i≤hi) :
    traceSum d hi ≤ perturbedTrace d b ∧ perturbedTrace d b ≤ traceSum d lo := by
  constructor <;> apply Finset.sum_le_sum <;> intro i h
  · have l := lower i (mem_range.mp h)
    have u := upper i (mem_range.mp h)
    have bpos : 0 < b i := hlo.trans_le l
    apply one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1+b i)
    linarith
  · have l := lower i (mem_range.mp h)
    apply one_div_le_one_div_of_le (by positivity : 0 < lo+(i:ℝ)+1)
    linarith

lemma fraction_mono {x a b : ℝ} (hx : 0<x) (ha : 0≤a) (hab : a≤b) :
    a/(x+a) ≤ b/(x+b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hab hx.le]

lemma fixedRank_eq (d : ℕ) (s : ℝ) :
    fixedRank d s = perturbedRank d (fun _ => (d:ℝ)*s) := by
  cases d with
  | zero => simp [fixedRank,traceSum,perturbedRank]
  | succ d =>
    have hd : (d.succ:ℝ)≠0 := by positivity
    unfold perturbedRank fixedRank traceSum
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ((i:ℝ)+1+(d.succ:ℝ)*s)= (d.succ:ℝ)*s+i+1 by ring]
    field_simp [hd]

lemma rank_compare (d : ℕ) {b c : ℕ → ℝ} (h0 : ∀ i<d, 0≤b i)
    (h : ∀ i<d, b i≤c i) : perturbedRank d b ≤ perturbedRank d c := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum; intro i hi
  exact fraction_mono (by positivity) (h0 i (mem_range.mp hi)) (h i (mem_range.mp hi))

/-- For any array of nonnegative leave-one-row-out quadratic forms b(d,i),
uniform closeness to d*t(d), to o(d), and the rank identity determine the
trace limit. No a priori positive lower bound on t(d) is necessary. -/
theorem leverage_limit {b : ℕ → ℕ → ℝ} {e t : ℕ → ℝ} {τ : ℝ} (hτ : 0<τ)
    (h0 : ∀ d i, i<d → 0≤b d i)
    (hl : ∀ (d i : ℕ), i<d → (d:ℝ)*(t d-e d)≤b d i)
    (hu : ∀ (d i : ℕ), i<d → b d i≤(d:ℝ)*(t d+e d))
    (he : Tendsto e atTop (𝓝 0))
    (rank : Tendsto (fun d => perturbedRank d (b d)) atTop (𝓝 (rankProfile τ))) :
    Tendsto t atTop (𝓝 τ) ∧ Tendsto (fun d => perturbedTrace d (b d)) atTop (𝓝 (traceProfile τ)) := by
  have ht := identify_scale hτ he rank (fun d s hs h => by
    rw [fixedRank_eq]
    apply rank_compare d (h0 d)
    exact fun i hi => (hu d i hi).trans (mul_le_mul_of_nonneg_left h (by positivity))) (fun d s hs h => by
    rw [fixedRank_eq]
    apply rank_compare d (fun _ _ => by positivity)
    exact fun i hi => (mul_le_mul_of_nonneg_left h (by positivity)).trans (hl d i hi))
  refine ⟨ht,?_⟩
  have plus := ht.add he
  have minus := ht.sub he
  simp only [add_zero] at plus
  simp only [sub_zero] at minus
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (traceSum_limit hτ plus) (traceSum_limit hτ minus)
  · filter_upwards [eventually_gt_atTop 0,minus.eventually_const_lt hτ] with d hd hminus
    have pos : 0<(d:ℝ) := by exact_mod_cast hd
    exact (trace_compare d (b d) (mul_pos pos hminus) (hl d) (hu d)).1
  · filter_upwards [eventually_gt_atTop 0,minus.eventually_const_lt hτ] with d hd hminus
    have pos : 0<(d:ℝ) := by exact_mod_cast hd
    exact (trace_compare d (b d) (mul_pos pos hminus) (hl d) (hu d)).2


section RowUpdate
open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Adding a weighted row gives the leverage numerator explicitly. -/
theorem inverse_row_update (A : Matrix κ κ ℝ) (g : κ → ℝ) (j : ℝ) (hj : 0<j) (hA : A.PosDef) :
    let s := g ⬝ᵥ (A⁻¹ *ᵥ g)
    let C := A + (1/j) • vecMulVec g g
    0 ≤ s ∧ 1 - (g ⬝ᵥ (C⁻¹ *ᵥ g))/j = j/(j+s) := by
  dsimp only
  let s := g ⬝ᵥ (A⁻¹ *ᵥ g)
  let C := A + (1/j) • vecMulVec g g
  have hs : 0 ≤ s := by simpa [s] using hA.inv.posSemidef.dotProduct_mulVec_nonneg g
  have outer : (vecMulVec g g).PosSemidef := by simpa using posSemidef_vecMulVec_self_star g
  have hC : C.PosDef := hA.add_posSemidef (outer.smul (by positivity : 0≤1/j))
  have hlin : C *ᵥ (A⁻¹ *ᵥ g) = (1+s/j) • g := by
    rw [show C=A+(1/j) • vecMulVec g g by rfl, add_mulVec, mulVec_mulVec,
      mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),one_mulVec,smul_mulVec,vecMulVec_mulVec]
    ext i
    change g i + (1/j)*(g i*s) = (1+s/j)*g i
    ring
  have inv := congrArg (fun v : κ → ℝ => C⁻¹ *ᵥ v) hlin
  change C⁻¹ *ᵥ (C *ᵥ (A⁻¹ *ᵥ g)) = C⁻¹ *ᵥ ((1+s/j) • g) at inv
  rw [mulVec_mulVec (A⁻¹ *ᵥ g) C⁻¹ C,nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),one_mulVec,
    mulVec_smul] at inv
  have dot := congrArg (fun v : κ → ℝ => g ⬝ᵥ v) inv
  change s = g ⬝ᵥ ((1+s/j) • (C⁻¹ *ᵥ g)) at dot
  rw [dotProduct_smul,smul_eq_mul] at dot
  refine ⟨hs,?_⟩
  change 1-(g ⬝ᵥ (C⁻¹ *ᵥ g))/j=j/(j+s)
  have pos : 0<j+s := by linarith
  field_simp [hj.ne'] at dot
  field_simp [hj.ne',pos.ne']
  nlinarith

noncomputable def weightedGram (g : Matrix ι κ ℝ) (w : ι → ℝ) := (gᵀ * diagonal w)*g

/-- This matrix is similar to the orthogonal projector for the weighted rows.
The similarity is diagonal, so the diagonal entries and trace coincide. -/
noncomputable def hatMatrix (g : Matrix ι κ ℝ) (w : ι → ℝ) :=
  g*((weightedGram g w)⁻¹*(gᵀ*diagonal w))

theorem hat_trace (g : Matrix ι κ ℝ) (w : ι → ℝ) (h : IsUnit (weightedGram g w).det) :
    (hatMatrix g w).trace = Fintype.card κ := by
  rw [hatMatrix,trace_mul_comm,Matrix.mul_assoc,←weightedGram,nonsing_inv_mul _ h,trace_one]

lemma hat_diag (g : Matrix ι κ ℝ) (w : ι → ℝ) (i : ι) :
    hatMatrix g w i i = w i * (g i ⬝ᵥ ((weightedGram g w)⁻¹ *ᵥ g i)) := by
  unfold hatMatrix
  rw [←Matrix.mul_assoc (weightedGram g w)⁻¹,←Matrix.mul_assoc,Matrix.mul_diagonal,mul_comm]
  change (w i)*((g*((weightedGram g w)⁻¹*gᵀ)) i i)=_
  congr 1

omit [Fintype κ] [DecidableEq κ] in
lemma weightedGram_sum (g : Matrix ι κ ℝ) (w : ι → ℝ) :
    weightedGram g w = ∑ i, w i • vecMulVec (g i) (g i) := by
  ext a b
  rw [weightedGram,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  apply sum_congr rfl
  intro i _; ring

/-- Diagonal residual and exact rank constraint for the reciprocal weights. -/
theorem row_identities {d : ℕ} (g : Matrix (Fin d) κ ℝ)
    (positive : ∀ i : Fin d, (∑ h ∈ univ.erase i, (1/((h.val:ℝ)+1)) • vecMulVec (g h) (g h)).PosDef)
    (hfull : (weightedGram g (fun i => 1/((i.val:ℝ)+1))).PosDef) :
    let w := fun i : Fin d => 1/((i.val:ℝ)+1)
    let b := fun i : Fin d => g i ⬝ᵥ ((∑ h ∈ univ.erase i, w h • vecMulVec (g h) (g h))⁻¹ *ᵥ g i)
    (∀ i, 0≤b i ∧ 1-hatMatrix g w i i = ((i.val:ℝ)+1)/((i.val:ℝ)+1+b i)) ∧
    ∑ i, b i/((i.val:ℝ)+1+b i) = (Fintype.card κ:ℝ) := by
  intro w b
  have each (i : Fin d) : 0≤b i ∧ 1-hatMatrix g w i i = ((i.val:ℝ)+1)/((i.val:ℝ)+1+b i) := by
    let A := ∑ h ∈ univ.erase i, w h • vecMulVec (g h) (g h)
    have eq : A + w i • vecMulVec (g i) (g i) = weightedGram g w :=
      (sum_erase_add _ _ (mem_univ i)).trans (weightedGram_sum g w).symm
    have a := inverse_row_update A (g i) ((i.val:ℝ)+1) (by positivity) (positive i)
    dsimp only at a
    change 0≤b i ∧ 1-(g i ⬝ᵥ ((A+w i • vecMulVec (g i) (g i))⁻¹ *ᵥ g i))/((i.val:ℝ)+1)=_ at a
    rw [eq] at a
    rw [hat_diag]
    simpa only [w,one_div,div_eq_inv_mul,mul_one] using a
  refine ⟨each,?_⟩
  rw [←hat_trace g w (isUnit_iff_ne_zero.mpr hfull.det_pos.ne')]
  apply sum_congr rfl
  intro i _
  have z := (each i).2
  have hs := (each i).1
  have h : 0 < (i.val:ℝ)+1+b i := by positivity
  change _=hatMatrix g w i i
  field_simp [h.ne'] at z ⊢
  linarith

end RowUpdate

end GramSchmidtDecay
