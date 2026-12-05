import Mathlib

/-! A first-order correction to the size-biased Fuss-Catalan moments and
the bulk root law for the spectrum of a deep product. -/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace ProductSpectra

def edgeLog (h : ℝ) := if h=0 then 1 else (1+h)*Real.log (1+h)/h

def relativeMoment (k : ℕ) (h : ℝ) :=
  (∏ j ∈ range k, (1 + (((j:ℝ)+2)/(k+1))*h)) *
    (Real.exp (1-edgeLog h))^k

def momentLimit (k : ℕ) := ((k:ℝ)+1)^k / ((k+1).factorial * Real.exp 1 ^ k)

theorem log_edge_deriv : HasDerivAt edgeLog (1/2:ℝ) 0 := by
  let R (h : ℝ) := (Real.log (1+h)-h+h^2/2)/h^2
  have rem (x : ℝ) (hx : |x|<1) :
      |Real.log (1+x)-x+x^2/2| ≤ |x|^3/(1-|x|) := by
    have H := Real.abs_log_sub_add_sum_range_le (x := -x) (by simpa) 2
    norm_num [sum_range_succ] at H
    convert H using 1 <;> congr 1 <;> ring
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => |x|/(1-|x|))
    · filter_upwards [(isOpen_lt (continuous_abs (G:=ℝ)) continuous_const).mem_nhds
          (show |(0:ℝ)|<1 by norm_num)] with x hx
      by_cases hzero : x=0
      · simp [hzero,R]
      · change |(Real.log (1+x)-x+x^2/2)/x^2| ≤ _
        rw [abs_div,abs_pow]
        have hp : 0 < |x| := abs_pos.mpr hzero
        apply (div_le_iff₀ (sq_pos_of_pos hp)).2
        calc
          _ ≤ |x|^3/(1-|x|) := rem x hx
          _ = _ := by ring
    · have h0 : Tendsto (fun x : ℝ => |x|/(1-|x|)) (𝓝 0) (𝓝 (|0|/(1-|(0:ℝ)|))) := by
        apply ContinuousAt.tendsto; fun_prop (disch:=norm_num)
      simpa using h0
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hab := (tendsto_const_nhds (x:=(1/2:ℝ))).sub
    ((tendsto_id (α:=ℝ) (x:=𝓝 0)).div_const 2) |>.add
      ((tendsto_const_nhds (x:=(1:ℝ))).add tendsto_id |>.mul hR)
  have hlim : Tendsto (fun h : ℝ => 1/2-h/2+(1+h)*R h) (𝓝 0) (𝓝 (1/2)) := by
    simpa using hab
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x≠0 := hx
  simp [slope,edgeLog,R,hn,div_eq_mul_inv]
  field_simp
  <;> ring

private theorem sum_offsets (k : ℕ) :
    (∑ i ∈ range k, ((i:ℝ)+2)) = (k:ℝ)*(k+3)/2 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem relative_deriv (k : ℕ) : HasDerivAt (relativeMoment k) ((k:ℝ)/(k+1)) 0 := by
  let v (j : ℕ) := ((j:ℝ)+2)/(k+1)
  have f (j : ℕ) : HasDerivAt (fun h : ℝ => 1+v j*h) (v j) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (v j)).const_add 1)
  have prodD : HasDerivAt (fun h : ℝ => ∏ j ∈ range k, (1+v j*h)) (∑ j ∈ range k, v j) 0 := by
    simpa using HasDerivAt.fun_finsetProd (u:=range k) (fun j _ => f j)
  have expD := (log_edge_deriv.const_sub 1).exp.pow k
  apply (prodD.mul expD).congr_deriv
  simp [v,edgeLog,← Finset.sum_div,sum_offsets]
  field_simp
  <;> ring

theorem relative_at_zero (k : ℕ) : relativeMoment k 0 = 1 := by simp [relativeMoment,edgeLog]

/-- Dividing the finite-depth moment by its limit exposes the 1/n correction. -/
theorem first_order (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(relativeMoment k (n:ℝ)⁻¹-1)) atTop (𝓝 ((k:ℝ)/(k+1))) := by
  have hz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa using (show (n:ℝ)≠0 by exact_mod_cast hn.ne')
  simpa [Function.comp_def,slope,relative_at_zero,smul_eq_mul] using
    (relative_deriv k).tendsto_slope.comp hz

/-- Derivative of the logarithm of the limiting angular location. -/
theorem angular_log_deriv (t : ℝ) (ht : 0<t) (hs : 0<Real.sin t) :
    HasDerivAt (fun y => Real.log (Real.sin y) - Real.log y +
      y*Real.cos y/Real.sin y - 1)
      (2*Real.cos t/Real.sin t - 1/t - t/(Real.sin t)^2) t := by
  have h := (((Real.hasDerivAt_sin t).log hs.ne').sub (Real.hasDerivAt_log ht.ne')).add
    ((((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).div (Real.hasDerivAt_sin t) hs.ne'))
  apply (h.sub_const 1).congr_deriv
  dsimp
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The binomial formula after cancelling its first rising-factorial factor. -/
theorem shifted_binomial (M k : ℕ) :
    (((M+(k+1)).choose (k+1):ℕ):ℝ)/((M:ℝ)+1) =
      (∏ i ∈ range k, ((M:ℝ)+2+i)) / (k+1).factorial := by
  have a := Nat.ascFactorial_eq_factorial_mul_choose M (k+1)
  rw [Nat.ascFactorial_eq_prod_range,Finset.prod_range_succ'] at a
  have b : ((M:ℝ)+1) * (∏ i ∈ range k, ((M:ℝ)+2+i)) =
      ((k+1).factorial:ℝ) * ((M+(k+1)).choose (k+1):ℕ) := by
    push_cast
    exact_mod_cast (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using a : (M+1)*(∏ i ∈ range k, (M+2+i)) = _ )
  field_simp
  linarith

/-- Mellin transform of the unscaled Fuss-Catalan law at s/n. -/
theorem bulk_root_mellin (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => Real.Gamma (s+1+s/(n:ℝ)) /
      (Real.Gamma (1+s/(n:ℝ))*Real.Gamma (s+2))) atTop (𝓝 (1/(s+1))) := by
  have ht : Tendsto (fun n : ℕ => s/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=s)).mul tendsto_inv_atTop_nhds_zero_nat
  have cont (u : ℝ) (hu : 0<u) : ContinuousAt Real.Gamma u := by
    apply DifferentiableAt.continuousAt (𝕜:=ℝ)
    apply Real.differentiableAt_Gamma
    intro m
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m)) hu)
  have h1 := (cont (s+1) (by linarith)).tendsto.comp
    (show Tendsto (fun n : ℕ => s+1+s/(n:ℝ)) atTop (𝓝 (s+1)) by simpa using (tendsto_const_nhds (x:=s+1)).add ht)
  have h2 := (cont 1 zero_lt_one).tendsto.comp
    (show Tendsto (fun n : ℕ => 1+s/(n:ℝ)) atTop (𝓝 1) by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ht)
  have hx : 0 < Real.Gamma (s+1) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.Gamma (s+2) = (s+1)*Real.Gamma (s+1) := by
    convert Real.Gamma_add_one (s:=s+1) (by linarith) using 1 <;> ring_nf
  have H := h1.div (h2.mul (tendsto_const_nhds (x:=Real.Gamma (s+2))))
    (by rw [Real.Gamma_one,one_mul,he]; positivity)
  change Tendsto (fun n : ℕ => Real.Gamma (s+1+s/(n:ℝ))/(Real.Gamma (1+s/(n:ℝ))*Real.Gamma (s+2))) _ (𝓝 (Real.Gamma (s+1)/(Real.Gamma 1*Real.Gamma (s+2)))) at H
  have value : Real.Gamma (s+1)/(Real.Gamma 1*Real.Gamma (s+2)) = 1/(s+1) := by
    rw [Real.Gamma_one,one_mul,he]
    field_simp
  rwa [value] at H

end ProductSpectra
