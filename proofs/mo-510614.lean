import OMAStatements.S_mo_510614

/-!
# The minimum first value of a longest increasing subsequence

Its expectation divided by the square root of the permutation size
converges to the integral of exp(-t)/(1+t) over the positive half-line.

The proof constructs reversible rank insertion and the two-strip pivot
decomposition, then proves the finite Bernoulli-grid Ulam law with
stationary boundaries. It joins these ingredients by the Monge inequality
for LIS increments, a short-secant estimate and dominated convergence.

The final integration follows davidNbreslauer's reduction
reductions/mo-510614.R1.lean. The discrete source-and-sink reference is
Basdevant, Enriquez, Gerin and Gouéré, arXiv:1503.00507. The first-row
growth result is also discussed by Marciniak, Maślanka and Śniady,
arXiv:2005.13824, Proposition 2.8.
-/

namespace OMA.LISBoundaryLaws

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Convergence in law, stated using the survival probability on positive levels. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t →
    Tendsto (fun n : ℕ =>
      (∑ π : Equiv.Perm (Fin n), (Ioo 0 ((S_mo_510614.firstMin π : ℝ) /
        Real.sqrt n)).indicator (fun _ => (1 : ℝ)) t) / (n.factorial : ℝ))
      atTop (𝓝 (Real.exp (-t) / (1+t)))

/-- An integrable common bound for the finite-size survival functions. -/
def H2 : Prop :=
  ∃ g : ℝ → ℝ, Integrable g ∧ ∀ (n : ℕ) (t : ℝ),
    (∑ π : Equiv.Perm (Fin n), (Ioo 0 ((S_mo_510614.firstMin π : ℝ) /
      Real.sqrt n)).indicator (fun _ => (1 : ℝ)) t) / (n.factorial : ℝ) ≤ g t
end OMA.LISBoundaryLaws

/-!
# From finite pivot probabilities to the first-row growth mean

We cut at the least terminal value of a longest prefix subsequence. The
two remaining strips grow from the same diagram. The finite pivot
identity uses their no-first-row-growth probabilities and the chance
that a permutation misses a rectangle. The second input is Okounkov's
one-step first-row mean, expressed entirely through the expected LIS of
ordinary uniform permutations (see Marciniak, Maślanka and Śniady,
arXiv:2005.13824, Proposition 2.8).

The proof uses finite Cauchy–Schwarz bounds, a telescoping estimate,
uniform control over a square-root window, and dominated convergence.
-/

namespace OMA.LISBoundaryAnalysis

open Real Filter Set MeasureTheory
open scoped Topology BigOperators

/-- The empty rectangle weight supplies exponential integrability, even
when the remaining diagram becomes small near the end of the sum. -/
private theorem gridSumLimit {a : ℕ→ℕ→ℕ→ℝ}
    (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/(Real.sqrt ((m+1:ℕ):ℝ))) {t : ℝ} (ht : 0<t)
    (hlocal : ∀ s : ℝ, 0 ≤ s → Tendsto
      (fun n : ℕ => (Real.sqrt ((n:ℕ):ℝ))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-(⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) (⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)) atTop (𝓝 (exp (-(t+s))))) :
    Tendsto (fun n : ℕ => ∑ h∈Finset.range n, (if (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)+h+1 ≤ n then (∏ i∈Finset.range (h+1), (1-((⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊):ℝ)/((n:ℝ)-i)))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-h-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) h else 0))
      atTop (𝓝 (exp (-t)/(1+t))) := by
  let scale (n : ℕ) := Real.sqrt n
  let cut (n : ℕ) (x : ℝ) := ⌊x*scale n⌋₊
  let gap (n k j : ℕ) : ℝ := ∏ i∈Finset.range j, (1-(k:ℝ)/((n:ℝ)-i))

  have scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
  have scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
  have scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
  have scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top

  have cut_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => (cut n x:ℝ)/scale n) atTop (𝓝 x) := by
    have lo : Tendsto (fun n => x-(scale n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x)).sub scale_inv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      have ht:=Nat.lt_floor_add_one (x*scale n)
      change x-(scale n)⁻¹ ≤ (⌊x*scale n⌋₊:ℝ)/scale n
      apply (le_div_iff₀ hs).mpr
      rw [sub_mul,inv_mul_cancel₀ hs.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hx hs.le))

  have next_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => ((cut n x+1:ℕ):ℝ)/scale n) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using (cut_limit hx).add scale_inv

  have cast_fraction {a : ℕ→ℕ} {z : ℝ}
      (ha : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 z)) :
      Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have he := ha.mul scale_inv
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←scale_sq n]
    ring

  have gap_nonneg {n k j : ℕ} (ha : k+j ≤ n) : 0 ≤ gap n k j := by
    apply Finset.prod_nonneg
    intro i hi
    have h := Finset.mem_range.mp hi
    have hh : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
    have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
    exact sub_nonneg.mpr ((div_le_one hp).mpr hh)

  have gap_upper {n k j : ℕ} (hn : 0<n) (ha : k+j ≤ n) :
      gap n k j ≤ exp (-(j:ℝ)*k/n) := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    calc
      _ ≤ ∏ _i∈Finset.range j, exp (-(k:ℝ)/n) := by
        apply Finset.prod_le_prod
        · intro i hi
          have h:=Finset.mem_range.mp hi
          have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
          have hk : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
          exact sub_nonneg.mpr ((div_le_one hp).mpr hk)
        · intro i hi
          have h:=Finset.mem_range.mp hi
          have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
          have hh:=div_le_div_of_nonneg_left (show (0:ℝ) ≤ k by positivity) hp
            (sub_le_self (n:ℝ) (Nat.cast_nonneg i))
          calc
            _ ≤ -((k:ℝ)/n)+1 := by linarith
            _ ≤ exp (-((k:ℝ)/n)) := Real.add_one_le_exp _
            _ = _ := by rw [neg_div]
      _ = _ := by
        rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
        congr 1
        ring

  have gap_lower {n k j : ℕ} (ha : k+j<n) :
      exp (-(j:ℝ)*k/((n:ℝ)-j-k)) ≤ gap n k j := by
    have hm : (0:ℝ)<(n:ℝ)-j-k := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-j-k by omega)
    calc
      _ = ∏ _i∈Finset.range j, exp (-(k:ℝ)/((n:ℝ)-j-k)) := by
        rw [Finset.prod_const,Finset.card_range,←Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
        intro i hi
        have h:=Finset.mem_range.mp hi
        have hle : (i:ℝ) ≤ j := by exact_mod_cast h.le
        have hp : (0:ℝ)<(n:ℝ)-i-k := by linarith
        have hk : (0:ℝ) ≤ k := by positivity
        have hd : (0:ℝ)<(n:ℝ)-i := by linarith
        have hz : 0<1-(k:ℝ)/((n:ℝ)-i) := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
        apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log hz)
        have hl:=Real.one_sub_inv_le_log_of_pos hz
        have hr : 1-(1-(k:ℝ)/((n:ℝ)-i))⁻¹ = -(k:ℝ)/((n:ℝ)-i-k) := by
          field_simp [hd.ne',hp.ne',hz.ne']
          ring
        rw [hr] at hl
        have hfrac:=div_le_div_of_nonneg_left hk hm (show (n:ℝ)-j-k ≤ (n:ℝ)-i-k by linarith)
        rw [neg_div] at hl ⊢
        exact (neg_le_neg hfrac).trans hl

  have gap_limit {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => gap n (cut n t) (cut n s+1)) atTop (𝓝 (exp (-s*t))) := by
    let k := fun n => cut n t
    let j := fun n => cut n s+1
    have kt : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 t) := cut_limit ht
    have jt : Tendsto (fun n => (j n:ℝ)/scale n) atTop (𝓝 s) := next_limit hs
    have k0:=cast_fraction kt
    have j0:=cast_fraction jt
    have den : Tendsto (fun n => 1-((j n:ℝ)/(n:ℝ)+(k n:ℝ)/(n:ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (j0.add k0)
    have live : ∀ᶠ n in atTop, k n+j n<n := by
      filter_upwards [eventually_ge_atTop 1,den.eventually_const_lt zero_lt_one] with n hn hden
      have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      change 0<1-((j n:ℝ)/n+(k n:ℝ)/n) at hden
      rw [←add_div] at hden
      have hsum := (div_lt_one hpos).mp (show ((j n:ℝ)+k n)/n<1 by linarith)
      exact_mod_cast (show (k n:ℝ)+j n<n by linarith)
    have up : Tendsto (fun n => -(j n:ℝ)*k n/n) atTop (𝓝 (-s*t)) := by
      apply (jt.neg.mul kt).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [←scale_sq n]
      ring
    have lo : Tendsto (fun n => -(j n:ℝ)*k n/((n:ℝ)-j n-k n)) atTop (𝓝 (-s*t)) := by
      have a := up.div den one_ne_zero
      rw [div_one] at a
      apply a.congr'
      filter_upwards [eventually_ge_atTop 1,live] with n hn ha
      have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      have dm : (n:ℝ)-j n-k n ≠0 := by exact_mod_cast (show (n:ℤ)-j n-k n≠0 by omega)
      change (-(j n:ℝ)*k n/n)/(1-((j n:ℝ)/n+(k n:ℝ)/n)) = _
      have hr : 1-((j n:ℝ)/n+(k n:ℝ)/n)=((n:ℝ)-j n-k n)/n := by
        field_simp [nz]
        ring
      rw [hr]
      field_simp [nz,dm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (Real.continuous_exp.continuousAt.tendsto.comp lo) (Real.continuous_exp.continuousAt.tendsto.comp up)
      (live.mono (fun _ h => gap_lower h)) (live.mono (fun _ h => gap_upper (by omega) h.le))

  let mass (a : ℕ→ℕ→ℕ→ℝ) (n k h : ℕ) :=
    if k+h+1 ≤ n then gap n k (h+1) * a (n-k-h-1) k h else 0

  have mass_rule (a) (n k h : ℕ) : mass a n k h =
      (if k+h+1 ≤ n then gap n k (h+1)*a (n-k-h-1) k h else 0) := rfl
  let cell (n h : ℕ) : Set ℝ := Ico ((h:ℝ)/scale n) (((h:ℝ)+1)/scale n)
  let strip (a : ℕ→ℕ→ℕ→ℝ) (n k : ℕ) (s : ℝ) :=
    ∑ h∈Finset.range n, (cell n h).indicator (fun _ => scale n*mass a n k h) s

  have step_meas (a) (n k) : Measurable (strip a n k) :=
    Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)

  have strip_neg (a) {n k} {s : ℝ} (hs : s<0) : strip a n k s=0 := by
    apply Finset.sum_eq_zero
    intro h _
    apply indicator_of_notMem
    intro hm
    exact (not_lt_of_ge hm.1 (hs.trans_le (div_nonneg (Nat.cast_nonneg h) (scale_nonneg n))))

  have cell_iff {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) (h : ℕ) :
      s∈cell n h ↔ cut n s=h := by
    have hn':=scale_pos hn
    change (h:ℝ)/scale n ≤ s ∧ s<((h:ℝ)+1)/scale n ↔ ⌊s*scale n⌋₊=h
    rw [Nat.floor_eq_iff (mul_nonneg hs hn'.le),div_le_iff₀ hn',lt_div_iff₀ hn']

  have strip_nonneg_arg (a) {n k} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) :
      strip a n k s=scale n*mass a n k (cut n s) := by
    classical
    by_cases ha : cut n s<n
    · unfold strip
      rw [Finset.sum_eq_single (cut n s)]
      · exact indicator_of_mem ((cell_iff hn hs _).mpr rfl) _
      · intro h hh hne
        exact indicator_of_notMem (fun hc => hne ((cell_iff hn hs _).mp hc).symm) _
      · simp [ha]
    · have hdead : ¬k+cut n s+1 ≤ n := by omega
      rw [mass_rule,if_neg hdead,mul_zero]
      apply Finset.sum_eq_zero
      intro h hh
      have hlt := Finset.mem_range.mp hh
      exact indicator_of_notMem (fun hc => ha ((cell_iff hn hs _).mp hc ▸ hlt)) _

  have integral_strip (a) {n : ℕ} (hn : 0<n) (k : ℕ) :
      (∫ s : ℝ, strip a n k s) = ∑ h∈Finset.range n, mass a n k h := by
    have hs:=scale_pos hn
    unfold strip
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro h _
      unfold cell
      rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,smul_eq_mul]
      have hdiff : ((h:ℝ)+1)/scale n-(h:ℝ)/scale n=1/scale n := by ring
      rw [hdiff,max_eq_left (by positivity)]
      field_simp
    · intro h _
      exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

  have eventually_live {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ∀ᶠ n : ℕ in atTop, cut n t+cut n s+1 ≤ n := by
    have a := (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    simp only [add_zero] at a
    filter_upwards [eventually_ge_atTop 1,a.eventually_lt_const zero_lt_one] with n hn hh
    change ((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)<1 at hh
    rw [←add_div] at hh
    have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he := (div_lt_one hpos).mp hh
    exact_mod_cast (show (cut n t:ℝ)+(cut n s:ℝ)+1 ≤ n by push_cast at he;linarith)

  have pointwise {a : ℕ→ℕ→ℕ→ℝ} {t s : ℝ} (ht : 0<t) (hs : 0 ≤ s)
      (ha : Tendsto (fun n => scale n*a (n-cut n t-cut n s-1) (cut n t) (cut n s))
        atTop (𝓝 (exp (-(t+s))))) :
      Tendsto (fun n => strip a n (cut n t) s) atTop (𝓝 (exp (-t)*exp (-(1+t)*s))) := by
    have z := (gap_limit ht.le hs).mul ha
    have e : exp (-s*t)*exp (-(t+s))=exp (-t)*exp (-(1+t)*s) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    rw [e] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 1,eventually_live ht.le hs] with n hn hlive
    rw [strip_nonneg_arg a (by omega) hs,mass_rule,if_pos hlive]
    ring

  have eventual_domination {a : ℕ→ℕ→ℕ→ℝ}
      (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/scale (m+1)) {t : ℝ} (ht : 0<t) :
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
        |strip a n (cut n t) s| ≤ 2*(1+s)*exp (-(t/2)*s) := by
    have kt:=cut_limit ht.le
    filter_upwards [eventually_ge_atTop 1,kt.eventually_const_lt (show t/2<t by linarith),
      (cast_fraction kt).eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n hn hlo hhi
    intro s hs
    let k := cut n t
    let h := cut n s
    let m := n-k-h-1
    have nn : 0<n := by omega
    have np : (0:ℝ)<n := by exact_mod_cast nn
    have sn := scale_pos nn
    have sn1 : 1 ≤ scale n := by
      have e:=scale_sq n
      have v : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have sm := scale_pos (Nat.zero_lt_succ m)
    have sm1 : 1 ≤ scale (m+1) := by
      have e:=scale_sq (m+1)
      push_cast at e
      have z : (0:ℝ) ≤ m := by positivity
      nlinarith
    have kl : (t/2)*scale n ≤ (k:ℝ) := (lt_div_iff₀ sn).mp hlo |>.le
    have kh : (k:ℝ)<(1/4)*(n:ℝ) := (div_lt_iff₀ np).mp hhi
    have below : (h:ℝ) ≤ s*scale n := Nat.floor_le (mul_nonneg hs sn.le)
    have above : s*scale n < (h:ℝ)+1 := Nat.lt_floor_add_one _
    rw [strip_nonneg_arg a nn hs]
    change |scale n * mass a n k h| ≤ _
    by_cases live : k+h+1 ≤ n
    · rw [mass_rule,if_pos live]
      have live' : k+(h+1) ≤ n := by omega
      have wa:=gap_nonneg live'
      have av:=ha m k h
      change |scale n*(gap n k (h+1)*a m k h)| ≤ _
      rw [abs_of_nonneg (mul_nonneg sn.le (mul_nonneg wa av.1))]
      have size : (m:ℝ)+(k:ℝ)+(h:ℝ)+1=(n:ℝ) := by
        exact_mod_cast (show m+k+h+1=n by dsimp [m];omega)
      have cp : scale n*a m k h ≤ 2*(1+s) := by
        by_cases jlow : (h:ℝ)+1 ≤ (n:ℝ)/2
        · have sml : scale n ≤ 2*scale (m+1) := by
            apply (sq_le_sq₀ sn.le (by positivity)).mp
            have hsq:=scale_sq (m+1)
            push_cast at hsq
            rw [scale_sq]
            nlinarith
          calc
            _ ≤ scale n*(1/scale (m+1)) := mul_le_mul_of_nonneg_left av.2 sn.le
            _ ≤ 2 := by rw [mul_one_div];exact (div_le_iff₀ sm).mpr sml
            _ ≤ _ := by linarith
        · have sml : scale n ≤ 2*(1+s) := by
            apply (le_of_mul_le_mul_right _ sn)
            calc
              scale n*scale n = (n:ℝ) := by simpa [pow_two] using scale_sq n
              _ ≤ 2*(1+s)*scale n := by nlinarith
          have al : a m k h ≤ 1 := av.2.trans ((div_le_one sm).mpr sm1)
          exact (mul_le_of_le_one_right sn.le al).trans sml
      have wp : gap n k (h+1) ≤ exp (-(t/2)*s) := by
        apply (gap_upper nn live').trans
        apply Real.exp_le_exp.mpr
        have hz := mul_le_mul above.le kl (mul_nonneg (by linarith) sn.le) (by positivity)
        have bound : (t/2)*s ≤ ((h:ℝ)+1)*k/n := by
          apply (le_div_iff₀ np).mpr
          calc
            _ = (s*scale n)*((t/2)*scale n) := by rw [←scale_sq n];ring
            _ ≤ _ := hz
        push_cast
        simp only [neg_mul,neg_div]
        exact neg_le_neg bound
      calc
        _ = (scale n*a m k h)*gap n k (h+1) := by ring
        _ ≤ _ := mul_le_mul cp wp wa (by positivity)
    · rw [mass_rule,if_neg live,mul_zero,abs_zero]
      positivity

  let f (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => exp (-t)*exp (-(1+t)*x)) s
  let bound (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => 2*(1+x)*exp (-(t/2)*x)) s
  have ai : IntegrableOn (fun x : ℝ => exp (-(t/2)*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) _
  have bi : IntegrableOn (fun x : ℝ => x*exp (-(t/2)*x)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=t/2)
      (by norm_num) (by norm_num) (by linarith))
  have Ib : Integrable bound := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply ((ai.add bi).const_mul (2:ℝ)).congr
    apply ae_of_all
    intro x
    simp only [Pi.add_apply]
    ring
  have dct : Tendsto (fun n => ∫ x : ℝ, strip a n (cut n t) x) atTop (𝓝 (∫ x : ℝ, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ Ib ?_
    · exact Eventually.of_forall (fun n => (step_meas a n _).aestronglyMeasurable)
    · filter_upwards [eventual_domination ha ht] with n hb
      apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [Real.norm_eq_abs,bound,indicator_of_mem (show s∈Ici 0 from hs)] using hb s hs
      · simp [bound,hs,strip_neg a (lt_of_not_ge hs)]
    · apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [f,indicator_of_mem (show s∈Ici 0 from hs)] using pointwise ht hs (hlocal s hs)
      · simp [f,hs,strip_neg a (lt_of_not_ge hs)]
  have fi : (∫ x : ℝ, f x)=exp (-t)/(1+t) := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_exp_mul_Ioi (by linarith) 0]
    rw [mul_zero,Real.exp_zero,neg_div_neg_eq,mul_one_div]
  rw [fi] at dct
  exact dct.congr' ((eventually_ge_atTop 1).mono (fun n hn => integral_strip a (by omega) _))

/-- A stochastic branching kernel with an injective distinguished edge.
Stationarity controls the ordinary steps. The exact square identity on
the distinguished edge controls the step forced at the pivot. -/
private theorem kernelLimit {C : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    (mu : {n : ℕ} → C n → ℝ) (kernel : {n : ℕ} → C n → C (n+1) → ℝ)
    (top : {n : ℕ} → C n → C (n+1)) (avoid : ℕ → {n : ℕ} → C n → ℝ)
    (mu_nonneg : ∀ {n} (z : C n), 0 ≤ mu z)
    (mu_sum : ∀ n, (∑ z : C n, mu z)=1)
    (kernel_nonneg : ∀ {n} (z : C n) v, 0 ≤ kernel z v)
    (kernel_sum : ∀ {n} (z : C n), (∑ v, kernel z v)=1)
    (transport : ∀ {n} (v : C (n+1)), (∑ z, mu z*kernel z v)=mu v)
    (top_inj : ∀ {n}, Function.Injective (@top n))
    (forced : ∀ {n} (z : C n), mu z*(Real.sqrt ((n+1:ℕ):ℝ)*kernel z (top z))^2=mu (top z))
    (q0 : ∀ {n} (z : C n), avoid 0 z=1)
    (qs : ∀ (h : ℕ) {n} (z : C n),
      avoid (h+1) z=∑ v, if v=top z then 0 else kernel z v*avoid h v)
    (growth : Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*
      ∑ z : C m, mu z*kernel z (top z)) atTop (𝓝 1)) :
    let a (m k h : ℕ) := ∑ z : C m, mu z * avoid k z * kernel z (top z) * avoid h (top z)
    (∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/(Real.sqrt ((m+1:ℕ):ℝ))) ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Tendsto
      (fun n : ℕ => (Real.sqrt ((n:ℕ):ℝ))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-(⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) (⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)) atTop (𝓝 (exp (-(t+s)))) := by
  let scale (n : ℕ) := Real.sqrt n
  let cut (n : ℕ) (x : ℝ) := ⌊x*scale n⌋₊

  have scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
  have scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
  have scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
  have scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top

  have cut_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => (cut n x:ℝ)/scale n) atTop (𝓝 x) := by
    have lo : Tendsto (fun n => x-(scale n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x)).sub scale_inv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      have ht:=Nat.lt_floor_add_one (x*scale n)
      change x-(scale n)⁻¹ ≤ (⌊x*scale n⌋₊:ℝ)/scale n
      apply (le_div_iff₀ hs).mpr
      rw [sub_mul,inv_mul_cancel₀ hs.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hx hs.le))

  have next_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => ((cut n x+1:ℕ):ℝ)/scale n) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using (cut_limit hx).add scale_inv

  have cast_fraction {a : ℕ→ℕ} {z : ℝ}
      (ha : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 z)) :
      Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have he := ha.mul scale_inv
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←scale_sq n]
    ring

  have eventually_live {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ∀ᶠ n : ℕ in atTop, cut n t+cut n s+1 ≤ n := by
    have a := (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    simp only [add_zero] at a
    filter_upwards [eventually_ge_atTop 1,a.eventually_lt_const zero_lt_one] with n hn hh
    change ((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)<1 at hh
    rw [←add_div] at hh
    have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he := (div_lt_one hpos).mp hh
    exact_mod_cast (show (cut n t:ℝ)+(cut n s:ℝ)+1 ≤ n by push_cast at he;linarith)

  let spike {n} (z : C n) := kernel z (top z)
  let fork (m k h : ℕ) := ∑ z : C m, mu z * avoid k z * spike z * avoid h (top z)

  let avg {n} (f : C n→ℝ) := ∑ s, mu s*f s

  have stationarity {n} (f : C (n+1)→ℝ) :
      avg (fun s : C n => ∑ t, kernel s t*f t)=avg f := by
    unfold avg
    simp only [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,transport]

  have spike_nonneg {n} (s : C n) : 0 ≤ spike s := kernel_nonneg _ _

  have avoid_bounds (h : ℕ) {n} (s : C n) : 0 ≤ avoid h s ∧ avoid h s ≤ 1 := by
    induction h generalizing n with
    | zero => simp [q0]
    | succ h ih =>
      rw [qs]
      constructor
      · apply Finset.sum_nonneg
        intro t _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (kernel_nonneg _ _) (ih t).1
      · rw [←kernel_sum s]
        apply Finset.sum_le_sum
        intro t _
        split_ifs
        · exact kernel_nonneg _ _
        · exact mul_le_of_le_one_right (kernel_nonneg _ _) (ih t).2

  have top_square_sum {n} (f : C (n+1)→ℝ) (hf : ∀ t, 0 ≤ f t) :
      (∑ s : C n, f (top s)) ≤ ∑ t : C (n+1), f t := by
    let e : C n ↪ C (n+1) := ⟨top,top_inj⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f:=f) (fun t _ _ => hf t)
    rw [Finset.sum_map] at h
    exact h

  have spike_sq_point {n} (s : C n) : mu s*(scale (n+1)*spike s)^2=mu (top s) := forced s
  have normalized_second (n : ℕ) :
      avg (fun s : C n => (scale (n+1)*spike s)^2) ≤ 1 := by
    unfold avg
    simp only [spike_sq_point]
    have h:=top_square_sum (fun t : C (n+1) => mu t) (fun _ => mu_nonneg _)
    rw [mu_sum] at h
    exact h

  have avg_nonneg {n} {f : C n→ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg f :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (mu_nonneg s) (h s))

  have avg_mono {n} {f g : C n→ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (mu_nonneg s))

  have avg_const {n} (a : ℝ) : avg (fun _ : C n => a)=a := by
    simp [avg,←Finset.sum_mul,mu_sum]

  have avg_const_mul {n} (a : ℝ) (f : C n→ℝ) : avg (fun s => a*f s)=a*avg f := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring

  have avg_cs {n} (f g : C n→ℝ) :
      avg (fun s => f s*g s)^2 ≤ avg (fun s => f s^2)*avg (fun s => g s^2) := by
    let F s := sqrt (mu s)*f s
    let G s := sqrt (mu s)*g s
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
    have p (s) : F s*G s=mu s*(f s*g s) := by
      dsimp [F,G]
      nlinarith only [show (sqrt (mu s))^2 * (f s*g s)=mu s*(f s*g s) by rw [Real.sq_sqrt (mu_nonneg s)]]
    have pf (s) : F s^2=mu s*f s^2 := by rw [show F s=sqrt (mu s)*f s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
    have pg (s) : G s^2=mu s*g s^2 := by rw [show G s=sqrt (mu s)*g s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
    simpa only [p,pf,pg,avg] using cs

  have avg_sq {n} (f : C n→ℝ) : avg f^2 ≤ avg (fun s => f s^2) := by
    simpa only [mul_one,one_pow,avg_const] using avg_cs f (fun _ => 1)

  have spike_cap (n : ℕ) : avg (@spike n) ≤ 1/scale (n+1) := by
    have hn:=scale_pos (Nat.zero_lt_succ n)
    have a:=(avg_sq (fun s : C n => scale (n+1)*spike s)).trans (normalized_second n)
    rw [avg_const_mul] at a
    apply (le_div_iff₀ hn).mpr
    nlinarith

  have fork_cap (m k h : ℕ) : 0 ≤ fork m k h ∧ fork m k h ≤ 1/scale (m+1) := by
    constructor
    · apply Finset.sum_nonneg
      intro s _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mu_nonneg _) (avoid_bounds k s).1) (spike_nonneg _))
        (avoid_bounds h (top s)).1
    · apply le_trans _ (spike_cap m)
      apply Finset.sum_le_sum
      intro s _
      have a0:=mu_nonneg s
      have a1:=avoid_bounds k s
      have a2:=spike_nonneg s
      have a3:=avoid_bounds h (top s)
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg a0 a1.1) a2) a3.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a0 a1.2) a2)

  let avoidKernel {n} (s : C n) (t : C (n+1)) :=
    if t=top s then 0 else kernel s t

  have omit_bounds {n} (s : C n) (t : C (n+1)) :
      0 ≤ avoidKernel s t ∧ avoidKernel s t ≤ kernel s t := by
    by_cases h : t=top s <;> simp [avoidKernel,h,kernel_nonneg]

  have omit_sum {n} (s : C n) : (∑ t, avoidKernel s t)=1-spike s := by
    have he (t : C (n+1)) : avoidKernel s t=kernel s t-(if t=top s then spike s else 0) := by
      by_cases ht : t=top s
      · subst t
        simp [avoidKernel,spike]
      · simp [avoidKernel,ht]
    simp only [he,Finset.sum_sub_distrib,kernel_sum]
    simp

  have avoid_next (h : ℕ) {n} (s : C n) :
      avoid (h+1) s=∑ t,avoidKernel s t*avoid h t := by
    rw [qs]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t=top s <;> simp [avoidKernel,ht]

  have avg_add {n} (f g : C n→ℝ) : avg (fun s => f s+g s)=avg f+avg g := by
    simp [avg,mul_add,Finset.sum_add_distrib]

  have avg_sub {n} (f g : C n→ℝ) : avg (fun s => f s-g s)=avg f-avg g := by
    simp [avg,mul_sub,Finset.sum_sub_distrib]

  have abs_avg {n} (f : C n→ℝ) : |avg f| ≤ avg (fun s => |f s|) := by
    simpa only [avg,abs_mul,abs_of_nonneg (mu_nonneg _)] using
      (Finset.abs_sum_le_sum_abs (fun s : C n => mu s*f s) Finset.univ)

  let dev (m h : ℕ) (d : ℝ) :=
    avg (fun s : C m => |avoid h s-(1-d)^h|)

  let err (m : ℕ) (d : ℝ) := avg (fun s : C m => |spike s-d|)

  have dev_nonneg (m h d) : 0 ≤ dev m h d := avg_nonneg (fun _ => abs_nonneg _)

  have dev_next {m h : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
      dev m (h+1) d ≤ dev (m+1) h d + err m d := by
    let c:=1-d
    have cp : 0 ≤ c := sub_nonneg.mpr hd'
    have c1 : c ≤ 1 := sub_le_self _ hd
    have ph : 0 ≤ c^h := pow_nonneg cp h
    have p1 : c^h ≤ 1 := pow_le_one₀ cp c1
    have one (s : C m) : |avoid (h+1) s-c^(h+1)| ≤
        (∑ t, kernel s t*|avoid h t-c^h|)+|spike s-d| := by
      have e : avoid (h+1) s-c^(h+1) =
          (∑ t,avoidKernel s t*(avoid h t-c^h))+(d-spike s)*c^h := by
        rw [avoid_next,pow_succ]
        simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,omit_sum]
        dsimp [c]
        ring
      rw [e]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul,abs_of_nonneg (omit_bounds s t).1]
        exact mul_le_mul_of_nonneg_right (omit_bounds s t).2 (abs_nonneg _)
      · rw [abs_mul,abs_sub_comm,abs_of_nonneg ph]
        exact mul_le_of_le_one_right (abs_nonneg _) p1
    have a:=avg_mono one
    rw [avg_add,stationarity] at a
    exact a

  have dev_bound {m h : ℕ} {d E : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
      (he : ∀ i : ℕ, i<h → err (m+i) d ≤ E) : dev m h d ≤ (h:ℝ)*E := by
    induction h generalizing m with
    | zero => simp [dev,q0,avg_const]
    | succ h ih =>
      have hy : dev (m+1) h d ≤ (h:ℝ)*E := ih (fun i hi => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using he (i+1) (by omega))
      have hz : err m d ≤ E := by simpa using he 0 (by omega)
      have he' := (dev_next (m:=m) (h:=h) hd hd').trans (add_le_add hy hz)
      push_cast
      linarith

  let spikeError (m : ℕ) := avg (fun s : C m => |scale (m+1)*spike s-1|)

  let FirstMean : Prop := Tendsto (fun m => scale (m+1)*avg (@spike m)) atTop (𝓝 1)

  have spikeError_sq (m : ℕ) :
      (spikeError m)^2 ≤ 2-2*(scale (m+1)*avg (@spike m)) := by
    have h:=avg_sq (fun s : C m => |scale (m+1)*spike s-1|)
    simp only [sq_abs] at h
    have id' (s : C m) : (scale (m+1)*spike s-1)^2 =
        (scale (m+1)*spike s)^2-2*(scale (m+1)*spike s)+1 := by ring
    simp only [id',avg_add,avg_sub,avg_const_mul,avg_const] at h
    have h2:=normalized_second m
    change spikeError m^2 ≤ _ at h
    linarith

  have spikeError_limit (hm : FirstMean) : Tendsto spikeError atTop (𝓝 0) := by
    have hh : Tendsto (fun m => 2-2*(scale (m+1)*avg (@spike m))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (hm.const_mul 2)
    have hs : Tendsto (fun m => (spikeError m)^2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => sq_nonneg _) spikeError_sq
    have hroot:=Real.continuous_sqrt.continuousAt.tendsto.comp hs
    have e (m : ℕ) : sqrt (spikeError m^2)=spikeError m := Real.sqrt_sq (avg_nonneg (fun _ => abs_nonneg _))
    simpa only [Function.comp_def,Real.sqrt_zero,e] using hroot

  have initial_cs {m : ℕ} (b : C m→ℝ) :
      (scale (m+1)*avg (fun s => spike s*b s))^2 ≤ avg (fun s => b s^2) := by
    have e (s : C m) : (scale (m+1)*spike s)*b s=scale (m+1)*(spike s*b s) := mul_assoc ..
    have h:=avg_cs (fun s : C m => scale (m+1)*spike s) b
    simp only [e,avg_const_mul] at h
    exact h.trans (mul_le_of_le_one_left (avg_nonneg (fun _ => sq_nonneg _)) (normalized_second m))

  have forced_cs {m : ℕ} (b : C (m+1)→ℝ) :
      (scale (m+1)*avg (fun s : C m => spike s*b (top s)))^2 ≤ avg (fun t => b t^2) := by
    let F (s : C m) := sqrt (mu s)
    let G (s : C m) := sqrt (mu (top s))*b (top s)
    have fac (s : C m) :
        sqrt (mu s)*sqrt (mu (top s))=mu s*(scale (m+1)*spike s) := by
      apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
        (mul_nonneg (mu_nonneg _) (mul_nonneg (scale_nonneg _) (spike_nonneg _)))).mp
      rw [mul_pow,Real.sq_sqrt (mu_nonneg _),Real.sq_sqrt (mu_nonneg _)]
      have e : mu s*(scale (m+1)*spike s)^2=mu (top s) := spike_sq_point s
      rw [←e,mul_pow]
      ring
    have hf (s : C m) : F s^2=mu s := Real.sq_sqrt (mu_nonneg _)
    have hg (s : C m) : G s^2=mu (top s)*b (top s)^2 := by
      dsimp [G]
      rw [mul_pow,Real.sq_sqrt (mu_nonneg _)]
    have hfg (s : C m) : F s*G s=scale (m+1)*(mu s*(spike s*b (top s))) := by
      dsimp [F,G]
      rw [←mul_assoc,fac]
      ring
    have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
    simp only [hf,hg,hfg,←Finset.mul_sum,mu_sum,one_mul] at h
    exact h.trans (top_square_sum (fun t : C (m+1) => mu t*b t^2)
      (fun t => mul_nonneg (mu_nonneg _) (sq_nonneg _)))

  let baseSize (n : ℕ) (t s : ℝ) := n-cut n t-cut n s-1

  have baseSize_le (n : ℕ) (t s : ℝ) : baseSize n t s ≤ n := by unfold baseSize;omega

  have base_fraction {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => (baseSize n t s:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have a:= (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    have b:=(tendsto_const_nhds (x:=(1:ℝ))).sub a
    simp only [add_zero,sub_zero] at b
    apply b.congr'
    filter_upwards [eventually_live ht hs,eventually_ge_atTop 1] with n hl hn
    have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have eqn : (baseSize n t s:ℝ)+(cut n t:ℝ)+((cut n s+1:ℕ):ℝ)=n := by
      exact_mod_cast (show baseSize n t s+cut n t+(cut n s+1)=n by unfold baseSize;omega)
    change 1-((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)=_
    field_simp [nz]
    linarith

  have window_size {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {g : ℕ→ℕ}
      (hlo : ∀ n, baseSize n t s ≤ g n) (hhi : ∀ n, g n ≤ n) :
      Tendsto g atTop atTop ∧ Tendsto (fun n => scale n/scale (g n+1)) atTop (𝓝 1) := by
    have frac : Tendsto (fun n => (g n:ℝ)/(n:ℝ)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (base_fraction ht hs) tendsto_const_nhds
        (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (by exact_mod_cast hlo n) (Nat.cast_nonneg n)))
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hhi n))
    have gt : Tendsto g atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
      apply (Tendsto.pos_mul_atTop zero_lt_one frac tendsto_natCast_atTop_atTop).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (by exact_mod_cast (show n≠0 by omega))
    have o : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have next : Tendsto (fun n => ((g n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using frac.add o
    have inv := (tendsto_const_nhds (x:=(1:ℝ))).div next one_ne_zero
    simp only [div_one] at inv
    have root:=Real.continuous_sqrt.continuousAt.tendsto.comp inv
    rw [Real.sqrt_one] at root
    refine ⟨gt,root.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    change sqrt (1/(((g n+1:ℕ):ℝ)/n))=sqrt n/sqrt ((g n+1:ℕ):ℝ)
    rw [one_div,inv_div,Real.sqrt_div (Nat.cast_nonneg _)]

  let scaledErr (n m : ℕ) :=
    (scale n/scale (m+1))*spikeError m+|scale n/scale (m+1)-1|

  have scaledErr_nonneg (n m : ℕ) : 0 ≤ scaledErr n m :=
    add_nonneg (mul_nonneg (div_nonneg (scale_nonneg _) (scale_nonneg _))
      (avg_nonneg (fun _ => abs_nonneg _))) (abs_nonneg _)

  have scaledErr_le {n : ℕ} (hn : 0<n) (m : ℕ) :
      scale n*err m (1/scale n) ≤ scaledErr n m := by
    let r:=scale n/scale (m+1)
    have hp:=scale_pos hn
    have hm:=scale_pos (Nat.zero_lt_succ m)
    have hr : 0 ≤ r := div_nonneg hp.le hm.le
    have eqr : r*scale (m+1)=scale n := div_mul_cancel₀ _ hm.ne'
    have one (s : C m) : scale n*|spike s-1/scale n| ≤
        r*|scale (m+1)*spike s-1|+|r-1| := by
      have e : scale n*(spike s-1/scale n)=r*(scale (m+1)*spike s-1)+(r-1) := by
        rw [mul_sub,mul_sub,←mul_assoc,eqr,mul_one_div,div_self hp.ne']
        ring
      rw [←show |scale n*(spike s-1/scale n)|=scale n*|spike s-1/scale n| by rw [abs_mul,abs_of_nonneg hp.le],e]
      simpa only [abs_mul,abs_of_nonneg hr] using (abs_add_le (r*(scale (m+1)*spike s-1)) (r-1))
    have a:=avg_mono one
    rw [avg_const_mul,avg_add,avg_const_mul,avg_const] at a
    exact a

  let worstIndex (n : ℕ) (t s : ℝ) : ℕ :=
    (Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
      (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose

  have worst_spec (n : ℕ) (t s : ℝ) :
      (baseSize n t s ≤ worstIndex n t s ∧ worstIndex n t s ≤ n) ∧
      ∀ m, baseSize n t s ≤ m → m ≤ n → scaledErr n m ≤ scaledErr n (worstIndex n t s) := by
    have h:=(Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
      (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose_spec
    exact ⟨Finset.mem_Icc.mp h.1,fun m lo hi => h.2 _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)⟩

  have worst_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => scaledErr n (worstIndex n t s)) atTop (𝓝 0) := by
    let g n:=worstIndex n t s
    have h:=window_size (g:=g) ht hs (fun n => (worst_spec n t s).1.1) (fun n => (worst_spec n t s).1.2)
    have er:=(spikeError_limit hm).comp h.1
    have b:=h.2.mul er
    have c:=(h.2.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
    simpa only [scaledErr,Function.comp_def,mul_zero,sub_self,abs_zero,add_zero] using b.add c

  have window_dev (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
      {g k : ℕ→ℕ} {x : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 x))
      (hwindow : ∀ᶠ n in atTop, baseSize n t s ≤ g n ∧ g n+k n ≤ n) :
      Tendsto (fun n => dev (g n) (k n) (1/scale n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => dev_nonneg ..)) _
      (by simpa only [mul_zero] using hk.mul (worst_limit hm ht hs))
    filter_upwards [hwindow,scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hwin hn
    have hp : 0<scale n := by linarith
    have nn : 0<n := by
      by_contra hh
      obtain rfl : n=0 := by omega
      norm_num [scale] at hn
    have a:=dev_bound (m:=g n) (h:=k n) (d:=1/scale n)
      (E:=scaledErr n (worstIndex n t s)/scale n) (by positivity) ((div_le_one hp).mpr hn) (by
        intro i hi
        apply (le_div_iff₀ hp).mpr
        rw [mul_comm]
        exact (scaledErr_le nn _).trans ((worst_spec n t s).2 _ (by omega) (by omega)))
    calc
      _ ≤ _ := a
      _ = _ := by ring

  have power_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => (1-1/scale n)^(cut n x)) atTop (𝓝 (exp (-x))) := by
    have base:=(Real.tendsto_one_add_div_rpow_exp (-1)).comp scale_top
    have h:=base.rpow (cut_limit hx) (Or.inl (exp_pos _).ne')
    rw [←Real.exp_mul] at h
    have goalEq : (-1:ℝ)*x= -x := by ring
    rw [goalEq] at h
    apply h.congr'
    filter_upwards [scale_top.eventually (eventually_gt_atTop (1:ℝ))] with n hn
    have hp : 0<scale n := by linarith
    have hc : 0 ≤ 1+(-1:ℝ)/scale n := by
      rw [neg_div]
      linarith [(div_le_one hp).mpr hn.le]
    change ((1+(-1:ℝ)/scale n)^scale n)^((cut n x:ℝ)/scale n)=_
    have e : scale n*((cut n x:ℝ)/scale n)=(cut n x:ℝ) := by field_simp
    rw [←Real.rpow_mul hc,e,Real.rpow_natCast,neg_div,←sub_eq_add_neg]

  have unit_diff {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      |a-b|^2 ≤ |a-b| := by
    have z : |a-b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    simpa only [sq] using mul_le_of_le_one_right (abs_nonneg (a-b)) z

  have product_error {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
      |a*b-c*d| ≤ |a-c|+|b-d| := by
    rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
      (mul_le_of_le_one_left (abs_nonneg _) hc.2)

  have fork_error (m k h : ℕ) {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) :
      |scale (m+1)*fork m k h-(scale (m+1)*avg (@spike m))*((1-d)^k*(1-d)^h)| ≤
        sqrt (dev m k d)+sqrt (dev (m+1) h d) := by
    let a (s : C m) := avoid k s
    let b (u : C (m+1)) := avoid h u
    let c := (1-d)^k
    let e := (1-d)^h
    have ci : 0 ≤ c ∧ c ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
    have ei : 0 ≤ e ∧ e ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
    have eqavg : fork m k h-avg (@spike m)*(c*e) =
        avg (fun s => spike s*(a s*b (top s)-c*e)) := by
      unfold fork avg
      rw [Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [a,b]
      ring
    have major (s : C m) : |spike s*(a s*b (top s)-c*e)| ≤
        spike s*|a s-c|+spike s*|b (top s)-e| := by
      rw [abs_mul,abs_of_nonneg (spike_nonneg s),←mul_add]
      exact mul_le_mul_of_nonneg_left (product_error (avoid_bounds h (top s)) ci) (spike_nonneg s)
    have diff:= (abs_avg (fun s : C m => spike s*(a s*b (top s)-c*e))).trans (avg_mono major)
    rw [←eqavg,avg_add] at diff
    have lhs:=initial_cs (fun s : C m => |a s-c|)
    have rhs:=forced_cs (fun u : C (m+1) => |b u-e|)
    have left : scale (m+1)*avg (fun s : C m => spike s*|a s-c|) ≤ sqrt (dev m k d) :=
      Real.le_sqrt_of_sq_le (lhs.trans (avg_mono (fun s => unit_diff (avoid_bounds k s) ci)))
    have right : scale (m+1)*avg (fun s : C m => spike s*|b (top s)-e|) ≤ sqrt (dev (m+1) h d) :=
      Real.le_sqrt_of_sq_le (rhs.trans (avg_mono (fun u => unit_diff (avoid_bounds h u) ei)))
    change |scale (m+1)*fork m k h-_*(c*e)| ≤ _
    rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (scale_nonneg _)]
    exact (mul_le_mul_of_nonneg_left diff (scale_nonneg _)).trans
      (by rw [mul_add];exact add_le_add left right)

  have fork_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => scale n*fork (n-cut n t-cut n s-1) (cut n t) (cut n s))
        atTop (𝓝 (exp (-(t+s)))) := by
    let m n := baseSize n t s
    let k n := cut n t
    let h n := cut n s
    let S n := scale (m n+1)
    let d n := 1/scale n
    let ref n := (S n*avg (@spike (m n)))*((1-d n)^(k n)*(1-d n)^(h n))
    let bound n := sqrt (dev (m n) (k n) (d n))+sqrt (dev (m n+1) (h n) (d n))
    have wr:=window_size (g:=m) ht hs (fun _ => le_rfl) (fun n => baseSize_le n t s)
    have mr := hm.comp wr.1
    have refLim : Tendsto ref atTop (𝓝 (exp (-(t+s)))) := by
      have z:=mr.mul ((power_limit ht).mul (power_limit hs))
      simpa only [ref,S,d,k,h,Function.comp_def,one_mul,←Real.exp_add,neg_add] using z
    have e1 :=window_dev (g:=m) (k:=k) hm ht hs (cut_limit ht) (by
      filter_upwards [eventually_live ht hs] with n hn
      dsimp [m,k,baseSize]
      omega)
    have e2 :=window_dev (g:=fun n => m n+1) (k:=h) hm ht hs (cut_limit hs) (by
      filter_upwards [eventually_live ht hs] with n hn
      dsimp [m,h,baseSize]
      omega)
    have bl : Tendsto bound atTop (𝓝 0) := by
      have z:=(Real.continuous_sqrt.continuousAt.tendsto.comp e1).add
        (Real.continuous_sqrt.continuousAt.tendsto.comp e2)
      simpa only [bound,d,Function.comp_def,Real.sqrt_zero,add_zero] using z
    have diff : ∀ᶠ n in atTop, |S n*fork (m n) (k n) (h n)-ref n| ≤ bound n := by
      filter_upwards [scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hn
      exact fork_error _ _ _ ⟨div_nonneg zero_le_one (scale_nonneg _),
        (div_le_one (show 0<scale n by linarith)).mpr hn⟩
    have z : Tendsto (fun n => S n*fork (m n) (k n) (h n)) atTop (𝓝 (exp (-(t+s)))) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using refLim.sub bl) (by simpa only [add_zero] using refLim.add bl)
      · filter_upwards [diff] with n hn
        have hlow:=(abs_sub_le_iff.mp hn).2
        linarith
      · filter_upwards [diff] with n hn
        have hhigh:=(abs_sub_le_iff.mp hn).1
        linarith
    have ret:=wr.2.mul z
    rw [one_mul] at ret
    apply ret.congr'
    apply Eventually.of_forall
    intro n
    change (scale n/S n)*(S n*fork (m n) (k n) (h n))=scale n*fork (m n) (k n) (h n)
    rw [←mul_assoc,div_mul_cancel₀ _ (scale_pos (Nat.zero_lt_succ _)).ne']
  exact ⟨fork_cap,fun t s ht hs => fork_limit growth ht hs⟩

end OMA.LISBoundaryAnalysis

namespace OMA.LISFiniteGrowthData
open Filter Set
open scoped Topology BigOperators

/-- Finite pivot decomposition through a coherent finite growth process.
The recording and insertion tableaux have a common shape. Its probability
is w, its transition is p, u adds to row one, and q counts runs avoiding
that row. The square identity is the dimension formula on the forced
edge. The final equality is the empty-rectangle pivot decomposition. -/
def H1 : Prop :=
  ∃ (c : ℕ→ℕ) (w : {m : ℕ}→Fin (c m)→ℝ) (p : {m : ℕ}→Fin (c m)→Fin (c (m+1))→ℝ)
    (u : {m : ℕ}→Fin (c m)→Fin (c (m+1))) (q : ℕ→{m : ℕ}→Fin (c m)→ℝ),
    let E (m : ℕ) := (∑ π : Equiv.Perm (Fin m), (S_mo_510614.lis π:ℝ))/(m.factorial:ℝ)
    let a (m k h : ℕ) := ∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z)
    (∀ {m} (z : Fin (c m)), 0 ≤ w z) ∧ (∀ m, (∑ z : Fin (c m), w z)=1) ∧
    (∀ {m} (z : Fin (c m)) v, 0 ≤ p z v) ∧ (∀ {m} (z : Fin (c m)), (∑ v, p z v)=1) ∧
    (∀ {m} (v : Fin (c (m+1))), (∑ z, w z*p z v)=w v) ∧
    (∀ {m}, Function.Injective (@u m)) ∧
    (∀ {m} (z : Fin (c m)), w z*(Real.sqrt ((m+1:ℕ):ℝ)*p z (u z))^2=w (u z)) ∧
    (∀ {m} (z : Fin (c m)), q 0 z=1) ∧
    (∀ h {m} (z : Fin (c m)), q (h+1) z=∑ v, if v=u z then 0 else p z v*q h v) ∧
    (∀ m, (∑ z : Fin (c m), w z*p z (u z))=E (m+1)-E m) ∧
    ∀ n k : ℕ, 0<n → k ≤ n →
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<S_mo_510614.firstMin π)).card:ℝ) /
        (n.factorial:ℝ) = ∑ h∈Finset.range n,
        if k+h+1 ≤ n then (∏ i∈Finset.range (h+1), (1-(k:ℝ)/((n:ℝ)-i)))*a (n-k-h-1) k h else 0

/-- Okounkov's one-step first-row mean, equivalently the increment in
expected LIS length of a uniform permutation. -/
def H2 : Prop :=
  let E (m : ℕ) := (∑ π : Equiv.Perm (Fin m), (S_mo_510614.lis π:ℝ))/(m.factorial:ℝ)
  Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*(E (m+1)-E m)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.LISBoundaryLaws.H1 := by
  classical
  intro decomposition growth t ht
  obtain ⟨c,w,p,u,q,hw,hw1,hp,hp1,stationary,injective,square,q0,qs,mean,finite⟩:=decomposition
  let a (m k h : ℕ) := ∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z)
  have g : Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*∑ z : Fin (c m), w z*p z (u z))
      atTop (𝓝 1) := by
    simp only [mean]
    exact growth
  obtain ⟨cap,localLaw⟩ := LISBoundaryAnalysis.kernelLimit (C:=fun m => Fin (c m))
    @w @p @u (fun h => @q h) @hw hw1 @hp @hp1 @stationary @injective @square @q0 @qs g
  have law:=LISBoundaryAnalysis.gridSumLimit (a:=a) cap ht (fun s hs => localLaw t s ht.le hs)
  apply law.congr'
  let cut n := ⌊t*Real.sqrt (n:ℝ)⌋₊
  have small : ∀ᶠ n : ℕ in atTop, cut n ≤ n := by
    have high:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [high.eventually (eventually_ge_atTop t)] with n hn
    change t ≤ Real.sqrt (n:ℝ) at hn
    have e:=mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (n:ℝ))
    rw [←sq,Real.sq_sqrt (Nat.cast_nonneg n)] at e
    exact_mod_cast (Nat.floor_le (mul_nonneg ht.le (Real.sqrt_nonneg (n:ℝ)))).trans e
  filter_upwards [small,eventually_ge_atTop 1] with n hl hn
  have nn : 0<n := by omega
  rw [←finite n (cut n) nn hl]
  congr 1
  have eqn (π : Equiv.Perm (Fin n)) :
      (Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n)).indicator (fun _ => (1:ℝ)) t =
        (if cut n<S_mo_510614.firstMin π then (1:ℝ) else 0) := by
    have hpos : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast nn)
    have iff' : t∈Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n) ↔ cut n<S_mo_510614.firstMin π := by
      rw [mem_Ioo,and_iff_right ht,lt_div_iff₀ hpos]
      exact (Nat.floor_lt (mul_nonneg ht.le hpos.le)).symm
    by_cases event : cut n<S_mo_510614.firstMin π
    · rw [indicator_of_mem (iff'.mpr event),if_pos event]
    · rw [indicator_of_notMem (mt iff'.mp event),if_neg event]
  simp only [eqn,←Finset.sum_filter,Finset.sum_const]
  simp

end OMA.LISFiniteGrowthData

/-!
# The finite pivot identity for longest increasing subsequences

Reflect the permutation in the antidiagonal. A unique pivot is the
smallest ending value of a longest subsequence in the prefix. It gives
an empty upper-right rectangle and two one-sided extensions of a central
permutation. Each admissible extension is encoded by its insertion ranks.

We prove the finite RSK correspondence by reversible rank insertion,
and prove its inversion symmetry from a local symmetric growth rule.
One extension avoids row one for its entire length. The other adds to
row one once and then avoids it. Conditional on the central shape, the
ordinary integer counts multiply. The Plancherel dimensions, the
factorial expression for the empty rectangle, and the averaged LIS
increment identify this count with the proposed finite stochastic model.
-/

namespace OMA.LISFinitePivot

/-!
# Rank insertion on pairs of lattice words

Lists are written in reverse growth order. Inserting a new ranked letter
puts a zero just above its smaller predecessors. A carried row number
increases exactly when it meets its own number in a larger position.
The two outgoing words record the rows by value and by time respectively.
-/

namespace RankWord

/-- A lattice word. On appending a row label, the preceding row must
have more cells, except for the first row. -/
def Ballot : List ℕ → Prop
  | [] => True
  | x::w => Ballot w ∧ (x=0 ∨ w.count x < w.count (x-1))

def Corner (w : List ℕ) (c : ℕ) := w.count (c+1) < w.count c

def Same (a b : List ℕ) := ∀ k : ℕ, a.count k = b.count k

/-- Insert at rank p, starting from the small end. Unmatched row labels
pass through. A match replaces both labels by their successor. -/
inductive Bump : List ℕ → List ℕ → ℕ → ℕ → Prop
  | start (a : List ℕ) : Bump a (0::a) a.length 0
  | pass {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) (x : ℕ) (hne : x ≠ c) :
      Bump (x::a) (x::b) p c
  | hit {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) : Bump (c::a) ((c+1)::b) p (c+1)

theorem partition {w : List ℕ} (h : Ballot w) (j : ℕ) : w.count (j+1) ≤ w.count j := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hold := ih h.1
    by_cases hx : x=j+1
    · subst x
      have hi := h.2.resolve_left (Nat.succ_ne_zero j)
      simpa [List.count_cons] using hi
    · simp [List.count_cons,hx]
      split <;> omega

theorem Bump.bounds {a b p c} (h : Bump a b p c) : p≤a.length ∧ b.length=a.length+1 := by
  induction h with
  | start => simp
  | pass h _ _ ih => simp only [List.length_cons];omega
  | hit h ih => simp only [List.length_cons];omega

theorem Bump.counts {a b p c} (h : Bump a b p c) (k : ℕ) :
    b.count k=a.count k+(if k=c then 1 else 0) := by
  induction h with
  | start a =>
    by_cases h : k=0 <;> simp_all [eq_comm]
  | pass h x hne ih =>
    simp only [List.count_cons]
    omega
  | @hit a b p c h ih =>
    by_cases h1 : k=c <;> by_cases h2 : k=c+1 <;> simp_all [eq_comm]

theorem Bump.ballot {a b p c} (h : Bump a b p c) (ha : Ballot a) : Ballot b := by
  induction h with
  | start a => exact ⟨ha,Or.inl rfl⟩
  | @pass a b p c h x hne ih =>
    refine ⟨ih ha.1,ha.2.imp_right fun hx => ?_⟩
    rw [h.counts x,h.counts (x-1)]
    simp only [if_neg hne,Nat.add_zero]
    split <;> omega
  | @hit a b p c h ih =>
    refine ⟨ih ha.1,Or.inr ?_⟩
    have hp := partition ha.1 c
    simp [h.counts]
    omega

/-- Deterministic forward pass on row labels. -/
def insert : List ℕ → ℕ → List ℕ × ℕ
  | [], _ => ([0],0)
  | x::a,p =>
    if p=a.length+1 then (0::x::a,0)
    else let (b,c) := insert a p
         if x=c then ((c+1)::b,c+1) else (x::b,c)

theorem insert_spec (a : List ℕ) (p : ℕ) (hp : p≤a.length) :
    Bump a (insert a p).1 p (insert a p).2 := by
  induction a with
  | nil =>
    obtain rfl : p=0 := by simpa using hp
    exact Bump.start []
  | cons x a ih =>
    by_cases top : p=a.length+1
    · subst p
      simpa [insert] using Bump.start (x::a)
    · have hp' : p≤a.length := by simp only [List.length_cons] at hp;omega
      have h := ih hp'
      rcases e : insert a p with ⟨b,c⟩
      rw [e] at h
      by_cases he : x=c
      · subst x
        simpa [insert,top,e] using Bump.hit h
      · simpa [insert,top,e,he] using Bump.pass h x he

theorem Bump.forward {a b p c} (h : Bump a b p c) : insert a p=(b,c) := by
  induction h with
  | start a => cases a <;> simp [insert]
  | pass h x hne ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih,hne]
  | hit h ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih]

/-- Reverse the last insertion, recovering the previous value word and
the rank of the removed letter. -/
def undo : List ℕ → ℕ → Option (List ℕ × ℕ)
  | [],_ => none
  | x::b,c =>
    if x=c then
      match c with
      | 0 => some (b,b.length)
      | d+1 => (undo b d).map (fun z => (d::z.1,z.2))
    else (undo b c).map (fun z => (x::z.1,z.2))

theorem Bump.backward {a b p c} (h : Bump a b p c) : undo b c=some (a,p) := by
  induction h with
  | start a => simp [undo]
  | pass h x hne ih => simp [undo,hne,ih]
  | hit h ih => simp [undo,ih]

theorem unbump (b : List ℕ) (c : ℕ) (hb : Ballot b) (hc : Corner b c) :
    ∃ a p, Ballot a ∧ Bump a b p c := by
  induction b generalizing c with
  | nil => simp [Corner] at hc
  | cons x b ih =>
    by_cases he : x=c
    · subst x
      cases c with
      | zero => exact ⟨b,b.length,hb.1,Bump.start _⟩
      | succ d =>
        have hd : Corner b d := by
          simpa [Corner] using hb.2.resolve_left (Nat.succ_ne_zero _)
        obtain ⟨a,p,ha,h⟩ := ih d hb.1 hd
        refine ⟨d::a,p,⟨ha,?_⟩,Bump.hit h⟩
        cases d with
        | zero => exact Or.inl rfl
        | succ j =>
          right
          have hi := partition hb.1 j
          rw [h.counts (j+1),h.counts j] at hi
          simpa using hi
    · have hc' : Corner b c := by
        unfold Corner at hc ⊢
        simp only [List.count_cons,beq_iff_eq,he,if_false,Nat.add_zero] at hc
        split at hc <;> omega
      obtain ⟨a,p,ha,h⟩ := ih c hb.1 hc'
      refine ⟨x::a,p,⟨ha,?_⟩,Bump.pass h x he⟩
      rcases hb.2 with hx|hx
      · exact Or.inl hx
      · right
        by_cases hx0 : x=0
        · simp [hx0] at hx
        by_cases hadj : x=c+1
        · subst x
          unfold Corner at hc
          simp [h.counts] at hc
          simpa using hc
        · have hpred : x-1≠c := by omega
          simpa [h.counts,he,hpred] using hx

theorem bound_of_mem {w : List ℕ} (h : Ballot w) {x : ℕ} (hx : x∈w) : x<w.length := by
  induction w generalizing x with
  | nil => simp at hx
  | cons y w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · cases x with
      | zero => simp
      | succ j =>
        have hj := h.2.resolve_left (Nat.succ_ne_zero j)
        have hp : 0<w.count j := by
          simp only [Nat.succ_sub_one] at hj
          omega
        have hi := ih h.1 (List.count_pos_iff.mp hp)
        simp only [List.length_cons]
        omega
    · exact (ih h.1 hx).trans (by simp)

theorem Bump.record_ballot {a b p c q} (h : Bump a b p c) (hb : Ballot b)
    (hq : Ballot q) (hs : Same a q) : Ballot (c::q) := by
  refine ⟨hq,?_⟩
  cases c with
  | zero => exact Or.inl rfl
  | succ d =>
    right
    have hi := partition hb d
    simp [h.counts] at hi
    simpa only [Nat.succ_sub_one,← hs (d+1),← hs d] using hi

theorem Bump.record_same {a b p c q} (h : Bump a b p c) (hs : Same a q) : Same b (c::q) := by
  intro k
  by_cases hk : c=k <;> simp_all [h.counts,Same,eq_comm]

theorem Bump.remove_same {a b p c q} (h : Bump a b p c) (hs : Same b (c::q)) :
    Same a q := by
  intro k
  have he := hs k
  rw [h.counts] at he
  by_cases hk : c=k <;> simpa [List.count_cons,hk,eq_comm] using he

abbrev BW (n : ℕ) := {w : List ℕ // w.length=n ∧ Ballot w}

private def bv {n} (w : BW n) (i : Fin n) : Fin n :=
  let k := w.val[i.val]'(w.property.1.symm ▸ i.isLt)
  ⟨k,w.property.1 ▸ bound_of_mem w.property.2 (List.getElem_mem _)⟩

noncomputable instance bwFintype (n : ℕ) : Fintype (BW n) :=
  Fintype.ofInjective (@bv n) (by
    intro w v he
    apply Subtype.ext
    apply List.ext_getElem (w.property.1.trans v.property.1.symm)
    intro i hi _
    let j : Fin n := ⟨i,w.property.1 ▸ hi⟩
    exact congrArg (fun f : Fin n→Fin n => (f j).val) he)

abbrev Table (n : ℕ) := {z : BW n × BW n // Same z.1.val z.2.val}

noncomputable instance tableFintype (n : ℕ) : Fintype (Table n) := by
  classical
  unfold Table
  infer_instance

def addTable {n} (z : Table n) (p : Fin (n+1)) : Table (n+1) :=
  let a := z.val.1.val
  let q := z.val.2.val
  have hp : p.val≤a.length := by rw [show a.length=n from z.val.1.property.1];exact Nat.le_of_lt_succ p.isLt
  let h := insert_spec a p.val hp
  let b := (insert a p.val).1
  let c := (insert a p.val).2
  have hb : Ballot b := h.ballot z.val.1.property.2
  ⟨(⟨b,h.bounds.2.trans (congrArg (·+1) z.val.1.property.1),hb⟩,
    ⟨c::q,congrArg (·+1) z.val.2.property.1,h.record_ballot hb z.val.2.property.2 z.property⟩),
    h.record_same z.property⟩

theorem addTable_inj {n} {u v : Table n} {p q : Fin (n+1)}
    (he : addTable u p=addTable v q) : u=v ∧ p=q := by
  have hA := congrArg (fun z : Table (n+1) => z.val.1.val) he
  have hR := congrArg (fun z : Table (n+1) => z.val.2.val) he
  change (insert u.val.1.val p.val).1 = (insert v.val.1.val q.val).1 at hA
  change (insert u.val.1.val p.val).2 :: u.val.2.val = (insert v.val.1.val q.val).2 :: v.val.2.val at hR
  obtain ⟨hC,hQ⟩ := List.cons.inj hR
  have hPu := (insert_spec u.val.1.val p.val (u.val.1.property.1.symm ▸ Nat.le_of_lt_succ p.isLt)).backward
  have hPv := (insert_spec v.val.1.val q.val (v.val.1.property.1.symm ▸ Nat.le_of_lt_succ q.isLt)).backward
  rw [hA,hC,hPv] at hPu
  obtain ⟨hP,hp⟩ := Prod.mk.inj (Option.some.inj hPu)
  exact ⟨Subtype.ext (Prod.ext (Subtype.ext hP.symm) (Subtype.ext hQ)),Fin.ext hp.symm⟩

theorem addTable_surj {n} (z : Table (n+1)) : ∃ a p, addTable a p=z := by
  obtain ⟨⟨⟨b,hb,bb⟩,⟨r,hr,br⟩⟩,hs⟩ := z
  cases r with
  | nil => simp at hr
  | cons c q =>
    have hq : q.length=n := by simpa using hr
    have hc : Corner b c := by
      change Same b (c::q) at hs
      unfold Corner
      rw [hs,hs]
      have hi := partition br.1 c
      simp
      omega
    obtain ⟨a,p,ba,h⟩ := unbump b c bb hc
    have la : a.length=n := by have hlen:=h.bounds.2;omega
    let old : Table n := ⟨(⟨a,la,ba⟩,⟨q,hq,br.1⟩),h.remove_same hs⟩
    let j : Fin (n+1) := ⟨p,by have hv:=h.bounds.1;omega⟩
    refine ⟨old,j,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change (insert a p).1=b
      rw [h.forward]
    · change (insert a p).2::q=c::q
      rw [h.forward]

theorem table_card (n : ℕ) : Fintype.card (Table n)=n.factorial := by
  induction n with
  | zero =>
    let t : Table 0 := ⟨(⟨[],rfl,trivial⟩,⟨[],rfl,trivial⟩),fun _ => rfl⟩
    have hu (x : Table 0) : x=t := Subtype.ext (Prod.ext
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.1.property.1))
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.2.property.1)))
    exact Fintype.card_eq_one_iff.mpr ⟨t,hu⟩
  | succ n ih =>
    let e : Table n × Fin (n+1) ≃ Table (n+1) :=
      Equiv.ofBijective (fun z => addTable z.1 z.2) ⟨by
        rintro ⟨u,p⟩ ⟨v,q⟩ h
        exact Prod.ext (addTable_inj h).1 (addTable_inj h).2,by
        intro z
        obtain ⟨a,p,he⟩ := addTable_surj z
        exact ⟨(a,p),he⟩⟩
    rw [←Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,ih,Nat.factorial_succ,Nat.mul_comm]

end RankWord

namespace RankWord

/-- Number of first-row labels among the k smallest ranks. -/
def low (w : List ℕ) (k : ℕ) := (w.drop (w.length-k)).count 0

@[simp] theorem low_full (w : List ℕ) : low w w.length=w.count 0 := by simp [low]

theorem low_le_all (w : List ℕ) (k : ℕ) : low w k≤w.count 0 := by
  have he:=congrArg (List.count 0) (List.take_append_drop (w.length-k) w)
  simp only [List.count_append] at he
  unfold low
  omega

theorem low_cons (x : ℕ) (w : List ℕ) {k : ℕ} (hk : k≤w.length) : low (x::w) k=low w k := by
  unfold low
  have he : (x::w).length-k=(w.length-k)+1 := by simp only [List.length_cons];omega
  rw [he]
  rfl

theorem Bump.zero_iff {a b p c} (h : Bump a b p c) : c=0 ↔ low a p=a.count 0 := by
  induction h with
  | start a => simp
  | @pass a b p c h x hne ih =>
    rw [low_cons _ _ h.bounds.1]
    by_cases hx : x=0
    · subst x
      have hc := Ne.symm hne
      have hl := low_le_all a p
      simp [hc]
      omega
    · simpa [List.count_cons,hx] using ih
  | @hit a b p c h ih =>
    rw [low_cons _ _ h.bounds.1]
    have hl:=low_le_all a p
    by_cases hc : c=0
    · subst c
      simp
      omega
    · have ne := mt ih.mpr hc
      simp [hc,ne]

theorem Bump.total_row {a b p c} (h : Bump a b p c) :
    b.count 0=max (a.count 0) (low a p+1) := by
  rw [h.counts]
  have hz:=h.zero_iff
  have hl:=low_le_all a p
  split <;> omega

private theorem profile_full {a b p c} (h : Bump a b p c) :
    low b b.length = if b.length≤p then low a b.length
                      else max (low a (b.length-1)) (low a p+1) := by
  have hp:=h.bounds.1
  rw [low_full,h.bounds.2,if_neg (by omega),Nat.add_sub_cancel,low_full,h.total_row]

private theorem profile_extend {a b p c x y d} (h : Bump a b p c)
    (hh : Bump (x::a) (y::b) p d)
    (ih : ∀ k, k≤b.length → low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1))
    (k : ℕ) (hk : k≤(y::b).length) :
    low (y::b) k=if k≤p then low (x::a) k else max (low (x::a) (k-1)) (low (x::a) p+1) := by
  by_cases htop : k=(y::b).length
  · exact htop ▸ profile_full hh
  have hsmall : k≤b.length := by simp only [List.length_cons] at hk htop;omega
  rw [low_cons _ _ hsmall,ih k hsmall]
  have hp:=h.bounds.1
  have hb:=h.bounds.2
  by_cases hkp : k≤p
  · simp only [if_pos hkp,low_cons x a (hkp.trans hp)]
  · simp only [if_neg hkp,low_cons x a hp,low_cons x a (show k-1≤a.length by omega)]

theorem Bump.profile {a b p c} (h : Bump a b p c) (k : ℕ) (hk : k≤b.length) :
    low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1) := by
  induction h generalizing k with
  | start a =>
    by_cases hp : k≤a.length
    · simp only [if_pos hp,low_cons _ _ hp]
    · have he : k=(0::a).length := by simp only [List.length_cons] at hk ⊢;omega
      exact he ▸ profile_full (Bump.start a)
  | pass h x he ih => exact profile_extend h (Bump.pass h x he) ih k hk
  | hit h ih => exact profile_extend h (Bump.hit h) ih k hk

/-- Number of letters strictly below a threshold. -/
def below (w : List ℕ) (t : ℕ) := (w.filter (fun x => decide (x<t))).length

theorem below_le (w : List ℕ) (t : ℕ) : below w t≤w.length := List.length_filter_le _ _

theorem below_mono (w : List ℕ) {x y : ℕ} (h : x≤y) : below w x≤below w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hx : a<x <;> by_cases hy : a<y <;> simp_all [below] <;> omega

theorem below_strict (w : List ℕ) {x y : ℕ} (hx : x ∈ w) (h : x<y) : below w x<below w y := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · have hle := below_mono w h.le
      simpa [below,h] using (Nat.lt_succ_of_le hle)
    · have hi:=ih hx
      by_cases hax : a<x <;> by_cases hay : a<y <;> simp_all [below] <;> omega

theorem below_perm {w v : List ℕ} (he : w.Perm v) (t : ℕ) : below w t=below v t :=
  (he.filter _).length_eq

/-- The pair of words associated to values arriving in reverse list order. -/
def raw : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | x::u =>
    let (p,q) := raw u
    let (b,c) := insert p (below u x)
    (b,c::q)

theorem raw_valid (w : List ℕ) :
    (raw w).1.length=w.length ∧ (raw w).2.length=w.length ∧
      Ballot (raw w).1 ∧ Ballot (raw w).2 ∧ Same (raw w).1 (raw w).2 := by
  induction w with
  | nil => exact ⟨rfl,rfl,trivial,trivial,fun _ => rfl⟩
  | cons x u ih =>
    obtain ⟨hp,hq,bp,bq,hs⟩:=ih
    have h := insert_spec (raw u).1 (below u x) (hp.symm ▸ below_le u x)
    have hb:=h.ballot bp
    exact ⟨h.bounds.2.trans (congrArg (·+1) hp),congrArg (·+1) hq,hb,h.record_ballot hb bq hs,h.record_same hs⟩

theorem raw_inj_perm {w v : List ℕ} (perm : w.Perm v) (he : raw w=raw v) : w=v := by
  induction w generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using perm.length_eq.symm)).symm
  | cons x u ih =>
    cases v with
    | nil => simp at perm
    | cons y v =>
      let xP := (raw u).1
      let yP := (raw v).1
      let xp := below u x
      let yp := below v y
      have hc : (insert xP xp).2 :: (raw u).2 = (insert yP yp).2 :: (raw v).2 := congrArg Prod.snd he
      obtain ⟨hk,hq⟩:=List.cons.inj hc
      have hp : (insert xP xp).1=(insert yP yp).1 := congrArg (fun z : List ℕ × List ℕ => z.1) he
      have hx := (insert_spec xP xp ((raw_valid u).1.symm ▸ below_le u x)).backward
      have hy := (insert_spec yP yp ((raw_valid v).1.symm ▸ below_le v y)).backward
      rw [hp,hk,hy] at hx
      obtain ⟨hP,hp'⟩:=Prod.mk.inj (Option.some.inj hx)
      have hr : below (x::u) x=below (x::u) y := by
        rw [below_perm perm y]
        simpa [xp,yp,below] using hp'.symm
      have hxy : x=y := by
        rcases lt_trichotomy x y with hh|hh|hh
        · exact ((below_strict _ (List.mem_cons_self) hh).ne hr).elim
        · exact hh
        · exact ((below_strict _ (perm.symm.subset List.mem_cons_self) hh).ne hr.symm).elim
      subst y
      rw [ih (List.Perm.cons_inv perm) (Prod.ext hP.symm hq)]

end RankWord

namespace RankWord

/-- A decreasing sublist of a time-reversed word using values below t. -/
def Sizes (w : List ℕ) (t : ℕ) : Set ℕ :=
  {k | ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ (∀ x ∈ s, x<t) ∧ s.length=k}

noncomputable def longest (w : List ℕ) (t : ℕ) := sSup (Sizes w t)

private theorem sizes_nonempty (w : List ℕ) (t : ℕ) : (Sizes w t).Nonempty :=
  ⟨0,[],List.nil_sublist _,List.Pairwise.nil,by simp,rfl⟩

private theorem sizes_bounded (w : List ℕ) (t : ℕ) : BddAbove (Sizes w t) := by
  refine ⟨w.length,?_⟩
  rintro _ ⟨s,hs,_,_,rfl⟩
  exact hs.length_le

theorem longest_attained (w : List ℕ) (t : ℕ) : longest w t ∈ Sizes w t :=
  Nat.sSup_mem (sizes_nonempty _ _) (sizes_bounded _ _)

theorem le_longest {w : List ℕ} {t k : ℕ} (h : k∈Sizes w t) : k≤longest w t :=
  le_csSup (sizes_bounded _ _) h

private theorem old_le_head (u : List ℕ) (x t : ℕ) : longest u t≤longest (x::u) t := by
  obtain ⟨s,hs,pw,hb,he⟩:=longest_attained u t
  exact le_longest ⟨s,hs.cons x,pw,hb,he⟩

theorem longest_step (u : List ℕ) (x t : ℕ) :
    longest (x::u) t = if x<t then max (longest u t) (longest u x+1) else longest u t := by
  apply le_antisymm
  · obtain ⟨s,hs,pw,hb,he⟩:=longest_attained (x::u) t
    rcases List.sublist_cons_iff.mp hs with h|⟨v,rfl,h⟩
    · have hL := le_longest (w:=u) (t:=t) ⟨s,h,pw,hb,he⟩
      split <;> omega
    · have hx := hb x List.mem_cons_self
      rw [if_pos hx]
      have hP := List.pairwise_cons.mp pw
      have hv := le_longest (w:=u) (t:=x) ⟨v,h,hP.2,hP.1,rfl⟩
      simp only [List.length_cons] at he
      omega
  · have hold:=old_le_head u x t
    split_ifs with hx
    · refine max_le hold ?_
      obtain ⟨v,hv,pw,hb,he⟩:=longest_attained u x
      refine le_longest ⟨x::v,hv.cons_cons x,List.pairwise_cons.mpr ⟨hb,pw⟩,?_,by simp [he]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hx
      · exact (hb _ ha).trans hx
    · exact hold

theorem longest_counts (w : List ℕ) (t : ℕ) :
    longest w t = low (raw w).1 (below w t) := by
  induction w generalizing t with
  | nil =>
    obtain ⟨s,hs,_,_,he⟩:=longest_attained [] t
    have hl:=hs.length_le
    simpa [raw,below,low] using (show longest [] t=0 by simp only [List.length_nil] at hl;omega)
  | cons x u ih =>
    have a := (raw_valid u).1
    have spec:=insert_spec (raw u).1 (below u x) (a.symm ▸ below_le u x)
    have hh : below (x::u) t≤(insert (raw u).1 (below u x)).1.length := by
      rw [spec.bounds.2,a]
      exact below_le _ _
    have profile:=spec.profile _ hh
    change longest (x::u) t=low (insert (raw u).1 (below u x)).1 (below (x::u) t)
    rw [profile,longest_step,ih t,ih x]
    by_cases h : x<t
    · have hle := below_mono u h.le
      have hv : below (x::u) t=below u t+1 := by simp [below,h]
      simp [h,hv,show ¬below u t+1≤below u x by omega]
    · have hle := below_mono u (le_of_not_gt h)
      have hv : below (x::u) t=below u t := by simp [below,h]
      simp [h,hv,hle]

theorem full_row {w : List ℕ} {t : ℕ} (hall : ∀ x ∈ w, x<t) :
    longest w t = (raw w).1.count 0 := by
  rw [longest_counts]
  have he : below w t=w.length := by
    unfold below
    rw [List.filter_eq_self.mpr (by intro x hx; exact decide_eq_true (hall x hx))]
  rw [he,← (raw_valid w).1,low_full]

end RankWord

namespace RankWord

/-- Only row counts arising from lattice words of the prescribed size. -/
def Shape (n : ℕ) := Set.range (fun w : BW n => fun k : ℕ => w.val.count k)

def shapeOf {n} (w : BW n) : Shape n := ⟨fun k => w.val.count k,⟨w,rfl⟩⟩

noncomputable instance shapesFinite (n : ℕ) : Fintype (Shape n) := by
  have hs : Function.Surjective (@shapeOf n) := by
    rintro ⟨_,w,rfl⟩
    exact ⟨w,rfl⟩
  letI : Finite (Shape n) := Finite.of_surjective _ hs
  exact Fintype.ofFinite _

abbrev Fiber {n : ℕ} (s : Shape n) := { w : BW n // shapeOf w=s }

noncomputable instance fiberFinite {n} (s : Shape n) : Fintype (Fiber s) := by
  classical
  unfold Fiber
  infer_instance

private def pairFibers (n : ℕ) : Table n ≃ Σ s : Shape n, Fiber s × Fiber s where
  toFun z := ⟨shapeOf z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,Subtype.ext (funext fun k => (z.property k).symm)⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),fun k =>
    congrArg (fun s : Shape n => s.val k) (z.2.1.property.trans z.2.2.property.symm)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,⟨u,hu⟩,⟨v,hv⟩⟩
    subst s
    rfl

theorem squared_dimensions (n : ℕ) :
    (∑ s : Shape n, (Fintype.card (Fiber s))^2)=n.factorial := by
  have h := Fintype.card_congr (pairFibers n)
  rw [table_card,Fintype.card_sigma] at h
  simpa only [Fintype.card_prod,pow_two] using h.symm


end RankWord

namespace RankWord
open scoped BigOperators

noncomputable instance shapeEq (n : ℕ) : DecidableEq (Shape n) := Classical.decEq _

noncomputable def seed {n} (s : Shape n) : BW n := s.property.choose

@[simp] theorem seed_shape {n} (s : Shape n) : shapeOf (seed s)=s :=
  Subtype.ext s.property.choose_spec

theorem seed_counts {n} (s : Shape n) (k : ℕ) : (seed s).val.count k=s.val k :=
  congrArg (fun u : Shape n => u.val k) (seed_shape s)

def Step {n} (s : Shape n) (t : Shape (n+1)) : Prop :=
  ∃ c : ℕ, ∀ k, t.val k=s.val k+(if k=c then 1 else 0)

noncomputable instance stepDecidable {n} (s : Shape n) (t : Shape (n+1)) :
    Decidable (Step s t) := Classical.propDecidable _

private lemma cardIncrement_unique {s t : ℕ→ℕ} {c d : ℕ}
    (hc : ∀ k, t k=s k+(if k=c then 1 else 0))
    (hd : ∀ k, t k=s k+(if k=d then 1 else 0)) : c=d := by
  by_contra hn
  have h1:=hc c
  have h2:=hd c
  simp [hn] at h1 h2
  omega

noncomputable def dim {n} (s : Shape n) := Fintype.card (Fiber s)

theorem dim_pos {n} (s : Shape n) : 0<dim s :=
  Fintype.card_pos_iff.mpr ⟨⟨seed s,seed_shape s⟩⟩

private theorem shape_partition {n} (s : Shape n) (k : ℕ) : s.val (k+1) ≤ s.val k := by
  rw [←seed_counts s,←seed_counts s]
  exact partition (seed s).property.2 k

private theorem add_label_valid {n} {s : Shape n} {t : Shape (n+1)} (w : BW n)
    (hw : shapeOf w=s) (c : ℕ) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) :
    Ballot (c::w.val) := by
  refine ⟨w.property.2,?_⟩
  cases c with
  | zero => exact Or.inl rfl
  | succ j =>
    right
    have h:=shape_partition t j
    rw [hc (j+1),hc j] at h
    have eqk (k : ℕ) : w.val.count k=s.val k := congrArg (fun u : Shape n => u.val k) hw
    simpa [eqk] using h

private def growWord {n} {s : Shape n} {t : Shape (n+1)} (w : BW n) (hw : shapeOf w=s)
    (c) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) : BW (n+1) :=
  ⟨c::w.val,congrArg (·+1) w.property.1,add_label_valid w hw c hc⟩

private lemma grown_shape {n} {s : Shape n} {t : Shape (n+1)} (w : BW n) (hw : shapeOf w=s)
    (c) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) :
    shapeOf (growWord w hw c hc)=t := by
  apply Subtype.ext
  funext k
  have he : w.val.count k=s.val k := congrArg (fun u : Shape n => u.val k) hw
  change (c::w.val).count k = _
  rw [hc k]
  by_cases h : c=k <;> simp_all [eq_comm]

abbrev Above {n} (s : Shape n) := Σ t : {t : Shape (n+1) // Step s t}, Fiber t.val

private lemma above_ext {n} {s : Shape n} {a b : Above s} (he : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨⟨u,hu⟩,⟨p,hp⟩⟩
  rcases b with ⟨⟨v,hv⟩,⟨q,hq⟩⟩
  change p=q at he
  subst q
  change shapeOf p=u at hp
  change shapeOf p=v at hq
  subst u
  subst v
  rfl

private noncomputable def pin {n} {s : Shape n} (p : Fiber s) : Table n :=
  ⟨(p.val,seed s),fun k => congrArg (fun z : Shape n => z.val k) (p.property.trans (seed_shape s).symm)⟩

private theorem inserted_increment {n} {s : Shape n} (p : Fiber s) (r : Fin (n+1)) (k : ℕ) :
    let c := (insert p.val.val r.val).2
    let w := (addTable (pin p) r).val.1
    (shapeOf w).val k=s.val k+(if k=c then 1 else 0) := by
  have he : p.val.val.count k = s.val k := congrArg (fun z : Shape n => z.val k) p.property
  have h := (insert_spec p.val.val r.val (p.val.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)).counts k
  exact he ▸ h

private noncomputable def advance {n} {s : Shape n} (x : Fiber s × Fin (n+1)) : Above s :=
  let w := (addTable (pin x.1) x.2).val.1
  ⟨⟨shapeOf w,⟨(insert x.1.val.val x.2.val).2,inserted_increment x.1 x.2⟩⟩,⟨w,rfl⟩⟩

private lemma advance_inj {n} (s : Shape n) : Function.Injective (@advance n s) := by
  rintro ⟨p,r⟩ ⟨q,u⟩ h
  have he : (addTable (pin p) r).val.1=(addTable (pin q) u).val.1 :=
    congrArg (fun z : Above s => z.2.val) h
  have he' := congrArg shapeOf he
  have hc := cardIncrement_unique (inserted_increment p r) (by rw [he'];exact inserted_increment q u)
  have hfull : addTable (pin p) r=addTable (pin q) u :=
    Subtype.ext (Prod.ext he (Subtype.ext (congrArg (fun c => c::(seed s).val) hc)))
  obtain ⟨hp,hr⟩:=addTable_inj hfull
  exact Prod.ext (Subtype.ext (congrArg (fun z : Table n => z.val.1) hp)) hr

private lemma advance_surj {n} (s : Shape n) : Function.Surjective (@advance n s) := by
  rintro ⟨⟨t,ht⟩,p⟩
  obtain ⟨c,hc⟩:=ht
  let qw := growWord (seed s) (seed_shape s) c hc
  have qe : shapeOf qw=t := grown_shape _ _ _ hc
  let z : Table (n+1) := ⟨(p.val,qw),fun k =>
    congrArg (fun g : Shape (n+1) => g.val k) (p.property.trans qe.symm)⟩
  obtain ⟨a,r,he⟩:=addTable_surj z
  have eqQ:=congrArg (fun v : Table (n+1) => v.val.2.val) he
  change _::a.val.2.val=c::(seed s).val at eqQ
  have qold : a.val.2=seed s := Subtype.ext (List.cons.inj eqQ).2
  have pold : shapeOf a.val.1=s := by
    rw [←seed_shape s,←qold]
    exact Subtype.ext (funext a.property)
  let old : Fiber s := ⟨a.val.1,pold⟩
  have same : pin old=a := Subtype.ext (Prod.ext rfl qold.symm)
  refine ⟨(old,r),above_ext ?_⟩
  change (addTable (pin old) r).val.1=p.val
  rw [same,he]

theorem up_dimensions {n} (s : Shape n) :
    (∑ t : {t : Shape (n+1) // Step s t}, dim t.val) = (n+1)*dim s := by
  classical
  let e := Equiv.ofBijective (@advance n s) ⟨advance_inj s,advance_surj s⟩
  have h:=Fintype.card_congr e
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] at h
  simpa only [dim,Nat.mul_comm] using h.symm

abbrev Below {n} (t : Shape (n+1)) := Σ s : {s : Shape n // Step s t}, Fiber s.val

private lemma below_ext {n} {t : Shape (n+1)} {a b : Below t} (he : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨⟨u,hu⟩,⟨p,hp⟩⟩
  rcases b with ⟨⟨v,hv⟩,⟨q,hq⟩⟩
  change p=q at he
  subst q
  change shapeOf p=u at hp
  change shapeOf p=v at hq
  subst u
  subst v
  rfl

private noncomputable def liftWord {n} {t : Shape (n+1)} (x : Below t) : Fiber t :=
  let step := x.1.property
  ⟨growWord x.2.val x.2.property step.choose step.choose_spec,
    grown_shape _ _ _ step.choose_spec⟩

private lemma lift_inj {n} {t : Shape (n+1)} : Function.Injective (@liftWord n t) := by
  intro x y he
  apply below_ext
  apply Subtype.ext
  exact congrArg (fun w : Fiber t => w.val.val.tail) he

private lemma lift_surj {n} (t : Shape (n+1)) : Function.Surjective (@liftWord n t) := by
  rintro ⟨⟨v,hv,bv⟩,hs⟩
  cases v with
  | nil => simp at hv
  | cons c u =>
    have hv' : u.length=n := by simpa using hv
    let w : BW n := ⟨u,hv',bv.1⟩
    let s := shapeOf w
    have hc (k : ℕ) : t.val k=s.val k+(if k=c then 1 else 0) := by
      have h : (c::u).count k=t.val k := congrArg (fun z : Shape (n+1) => z.val k) hs
      rw [←h]
      change _=u.count k+_
      by_cases hk : c=k <;> simp_all [eq_comm]
    let he : Step s t := ⟨c,hc⟩
    let src : Below t := ⟨⟨s,he⟩,⟨w,rfl⟩⟩
    refine ⟨src,Subtype.ext (Subtype.ext ?_)⟩
    change he.choose::u=c::u
    rw [cardIncrement_unique he.choose_spec hc]

theorem down_dimensions {n} (t : Shape (n+1)) :
    (∑ s : {s : Shape n // Step s t}, dim s.val)=dim t := by
  let e := Equiv.ofBijective (@liftWord n t) ⟨lift_inj,lift_surj t⟩
  simpa only [dim,Fintype.card_sigma] using Fintype.card_congr e

private def oneZero {n} (w : BW n) : BW (n+1) := ⟨0::w.val,congrArg (·+1) w.property.1,⟨w.property.2,Or.inl rfl⟩⟩

noncomputable def top {n} (s : Shape n) := shapeOf (oneZero (seed s))

theorem top_counts {n} (s : Shape n) (k : ℕ) :
    (top s).val k=s.val k+(if k=0 then 1 else 0) := by
  change (0::(seed s).val).count k=_
  rw [←seed_counts s]
  by_cases hk : k=0 <;> simp [hk,Ne.symm]

theorem step_top {n} (s : Shape n) : Step s (top s) := ⟨0,top_counts s⟩

theorem top_inj {n} : Function.Injective (@top n) := by
  intro s t h
  apply Subtype.ext
  funext k
  have hd:=congrArg (fun z : Shape (n+1) => z.val k) h
  rw [top_counts,top_counts] at hd
  omega

noncomputable def mu {n} (s : Shape n) : ℝ := (dim s:ℝ)^2/n.factorial
noncomputable def kernel {n} (s : Shape n) (t : Shape (n+1)) : ℝ :=
  if Step s t then (dim t:ℝ)/(((n:ℝ)+1)*dim s) else 0
noncomputable def spike {n} (s : Shape n) := kernel s (top s)

noncomputable def avoid : (h : ℕ) → {n : ℕ} → Shape n → ℝ
  | 0, _, _ => 1
  | h+1, _, s => ∑ t, if t=top s then 0 else kernel s t*avoid h t

noncomputable def fork (m k h : ℕ) : ℝ :=
  ∑ s : Shape m, mu s * avoid k s * spike s * avoid h (top s)


/-- Insert one finite rank into an insertion word. -/
def nextWord {n} (w : BW n) (r : Fin (n+1)) : BW (n+1) :=
  let h:=insert_spec w.val r.val (w.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)
  ⟨(insert w.val r.val).1,h.bounds.2.trans (congrArg (·+1) w.property.1),h.ballot w.property.2⟩

def rowLabel {n} (w : BW n) (r : Fin (n+1)) := (insert w.val r.val).2

noncomputable def advanceEquiv {n} (s : Shape n) : Fiber s × Fin (n+1) ≃ Above s :=
  Equiv.ofBijective _ ⟨advance_inj s,advance_surj s⟩

theorem advance_next {n} (s : Shape n) (p : Fiber s) (r : Fin (n+1)) :
    (advanceEquiv s (p,r)).2.val=nextWord p.val r := rfl

theorem label_top {n} (s : Shape n) (p : Fiber s) (r : Fin (n+1)) :
    rowLabel p.val r=0 ↔ (advanceEquiv s (p,r)).1.val=top s := by
  let t:=(advanceEquiv s (p,r)).1.val
  have hc (k : ℕ) : t.val k=s.val k+(if k=rowLabel p.val r then 1 else 0) := inserted_increment p r k
  constructor
  · intro h
    apply Subtype.ext
    funext k
    exact (hc k).trans (by rw [h,top_counts])
  · intro h
    have e:=hc 0
    change t=top s at h
    rw [h,top_counts] at e
    by_contra hn
    simp [Ne.symm hn] at e

end RankWord

namespace LISPivot
open Real
noncomputable def scale (n : ℕ) := Real.sqrt n
noncomputable def gap (n k j : ℕ) : ℝ := ∏ i∈Finset.range j, (1-(k:ℝ)/((n:ℝ)-i))
theorem scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
end LISPivot

namespace RankWord
open Real Filter Set LISPivot
open scoped BigOperators Topology

noncomputable def avg {n} (f : Shape n→ℝ) := ∑ s, mu s*f s

private lemma sum_if_subtype {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    [Fintype {i // p i}] (f : ι→ℝ) :
    (∑ i, if p i then f i else 0) = ∑ i : {i // p i}, f i.val := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by intro x; simp) _

theorem mu_nonneg {n} (s : Shape n) : 0 ≤ mu s := by unfold mu;positivity

theorem mu_sum (n : ℕ) : (∑ s : Shape n, mu s)=1 := by
  have he : (∑ s : Shape n, (dim s:ℝ)^2)=(n.factorial:ℝ) := by exact_mod_cast squared_dimensions n
  have hn : (n.factorial:ℝ) ≠0 := by exact_mod_cast n.factorial_ne_zero
  simp only [mu,← Finset.sum_div,he,div_self hn]

theorem kernel_nonneg {n} (s : Shape n) (t : Shape (n+1)) : 0 ≤ kernel s t := by
  unfold kernel
  split_ifs <;> positivity

theorem kernel_sum {n} (s : Shape n) : (∑ t, kernel s t)=1 := by
  let den := ((n:ℝ)+1)*(dim s:ℝ)
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  have hden : 0<den := by dsimp [den];positivity
  have id' (t : Shape (n+1)) : kernel s t=(if Step s t then (dim t:ℝ) else 0)/den := by
    unfold kernel
    by_cases h : Step s t <;> simp [h,den]
  simp only [id',← Finset.sum_div,sum_if_subtype]
  apply (div_eq_one_iff_eq hden.ne').mpr
  dsimp [den]
  exact_mod_cast up_dimensions s

theorem transport_point {n} (s : Shape n) (t : Shape (n+1)) :
    mu s*kernel s t =
      (if Step s t then (dim s:ℝ) else 0)*(dim t:ℝ)/((n+1).factorial:ℝ) := by
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  by_cases h : Step s t
  · simp only [mu,kernel,if_pos h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [hd.ne']
  · simp [kernel,h]

theorem transport {n} (t : Shape (n+1)) : (∑ s, mu s*kernel s t)=mu t := by
  simp only [transport_point,←Finset.sum_div,←Finset.sum_mul,sum_if_subtype]
  unfold mu
  have he : (∑ s : {s : Shape n // Step s t}, (dim s.val:ℝ))=dim t := by exact_mod_cast down_dimensions t
  rw [he,pow_two]

theorem stationarity {n} (f : Shape (n+1)→ℝ) :
    avg (fun s : Shape n => ∑ t, kernel s t*f t)=avg f := by
  unfold avg
  simp only [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,transport]

theorem spike_sq_point {n} (s : Shape n) :
    mu s*(scale (n+1)*spike s)^2=(dim (top s):ℝ)^2/((n+1).factorial:ℝ) := by
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  rw [spike,kernel,if_pos (step_top s),mu,mul_pow,scale_sq,Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hd.ne',hn]

end RankWord

namespace RankWord
theorem avg_add {n} (f g : Shape n→ℝ) : avg (fun s => f s+g s)=avg f+avg g := by
  simp [avg,mul_add,Finset.sum_add_distrib]
end RankWord

namespace LISPivot
noncomputable def mass (a : ℕ→ℕ→ℕ→ℝ) (n k h : ℕ) :=
  if k+h+1 ≤ n then gap n k (h+1) * a (n-k-h-1) k h else 0
end LISPivot

namespace RankWord
open LISPivot
open scoped BigOperators

/-- Integer count of an h-step shape path avoiding the top row, with a
standard tableau of its final shape. -/
noncomputable def pathCount : ℕ → {m : ℕ} → Shape m → ℕ
  | 0,_,s => dim s
  | h+1,_,s => ∑ t, if Step s t ∧ t≠top s then pathCount h t else 0

theorem avoid_exact (h : ℕ) {m : ℕ} (s : Shape m) :
    avoid h s=(pathCount h s:ℝ)*m.factorial / (((m+h).factorial:ℝ)*(dim s:ℝ)) := by
  induction h generalizing m with
  | zero =>
    simp only [avoid,pathCount,Nat.add_zero]
    have d : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
    have f : (m.factorial:ℝ)≠0 := by positivity
    field_simp
  | succ h ih =>
    let c:=(m.factorial:ℝ)/(((m+(h+1)).factorial:ℝ)*(dim s:ℝ))
    have term (t : Shape (m+1)) :
        (if t=top s then 0 else kernel s t*avoid h t) =
        (if Step s t ∧ t≠top s then (pathCount h t:ℝ) else 0)*c := by
      by_cases et : t=top s
      · simp [et]
      by_cases st : Step s t
      · have d : (dim t:ℝ)≠0 := by exact_mod_cast (dim_pos t).ne'
        have ds : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
        have nn : (m:ℝ)+1≠0 := by positivity
        have f : (((m+1)+h).factorial:ℝ)≠0 := by positivity
        simp only [if_pos (show Step s t ∧ t≠top s from ⟨st,et⟩),if_neg et,kernel,if_pos st,ih,c]
        rw [show m+(h+1)=(m+1)+h by omega,Nat.factorial_succ m]
        push_cast
        field_simp
      · simp [kernel,et,st]
    change (∑ t, if t=top s then 0 else kernel s t*avoid h t)=_
    simp only [term,← Finset.sum_mul,pathCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    dsimp [c]
    ring

noncomputable def pivotCount (m k h : ℕ) := ∑ s : Shape m, pathCount k s*pathCount h (top s)

theorem fork_exact (m k h : ℕ) :
    fork m k h=(pivotCount m k h:ℝ)*m.factorial /
      (((m+k).factorial:ℝ)*((m+1+h).factorial:ℝ)) := by
  let c:=(m.factorial:ℝ)/(((m+k).factorial:ℝ)*((m+1+h).factorial:ℝ))
  have eqn (s : Shape m) : mu s*avoid k s*spike s*avoid h (top s) =
      ((pathCount k s:ℝ)*(pathCount h (top s):ℝ))*c := by
    rw [mu,avoid_exact,avoid_exact,spike,kernel,if_pos (step_top s)]
    have d : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
    have d' : (dim (top s):ℝ)≠0 := by exact_mod_cast (dim_pos (top s)).ne'
    have nn : (m:ℝ)+1≠0 := by positivity
    have f : (m.factorial:ℝ)≠0 := by positivity
    have fk : ((m+k).factorial:ℝ)≠0 := by positivity
    have fh : ((m+1+h).factorial:ℝ)≠0 := by positivity
    rw [Nat.factorial_succ m]
    push_cast
    dsimp [c]
    field_simp
  unfold fork pivotCount
  simp only [eqn,←Finset.sum_mul,Nat.cast_sum,Nat.cast_mul]
  dsimp [c]
  ring

theorem gap_exact (m k j : ℕ) :
    gap (m+k+j) k j =
      ((m+k).factorial:ℝ)*(m+j).factorial/((m.factorial:ℝ)*(m+k+j).factorial) := by
  induction j generalizing m with
  | zero =>
    simp only [gap,Finset.prod_range_zero,Nat.add_zero]
    have f : (m.factorial:ℝ)≠0 := by positivity
    have g : ((m+k).factorial:ℝ)≠0 := by positivity
    field_simp
  | succ j ih =>
    rw [gap,Finset.prod_range_succ]
    change gap (m+k+(j+1)) k j*(1-(k:ℝ)/(((m+k+(j+1):ℕ):ℝ)-j))=_
    have n : m+k+(j+1)=(m+1)+k+j := by omega
    have e : (m+1)+k=(m+k)+1 := by omega
    have e' : (m+1)+j=(m+j)+1 := by omega
    have e'' : m+(j+1)=(m+j)+1 := by omega
    rw [n,ih (m+1),e',e'',e,Nat.factorial_succ (m+k),Nat.factorial_succ m]
    have den : (m:ℝ)+(k:ℝ)+1≠0 := by positivity
    have frac : ((((m+k+1+j:ℕ):ℝ)-(j:ℝ)))=(m:ℝ)+(k:ℝ)+1 := by push_cast;ring
    rw [frac]
    push_cast
    have a : (m.factorial:ℝ)≠0 := by positivity
    have b : ((m+k+1+j).factorial:ℝ)≠0 := by positivity
    field_simp
    ring

theorem mass_exact (n k h : ℕ) :
    mass fork n k h =
      (if k+h+1 ≤ n then (pivotCount (n-k-h-1) k h:ℝ) else 0)/(n.factorial:ℝ) := by
  unfold mass
  by_cases live : k+h+1 ≤ n
  · rw [if_pos live,if_pos live]
    let m:=n-k-h-1
    have nm : m+k+(h+1)=n := by dsimp [m];omega
    have a : m+(h+1)=m+1+h := by omega
    change gap n k (h+1)*fork m k h=_
    rw [←nm,gap_exact,a,fork_exact,nm]
    have f : (m.factorial:ℝ)≠0 := by positivity
    have g : ((m+k).factorial:ℝ)≠0 := by positivity
    have z : ((m+1+h).factorial:ℝ)≠0 := by positivity
    change _=(pivotCount m k h:ℝ)/_
    field_simp
  · simp [live]

end RankWord

namespace RankWord
open OMA.S_mo_510614
open scoped BigOperators

/-- Decreasing position order, as rank insertion consumes its input from the tail. -/
def permWord {n} (π : Equiv.Perm (Fin n)) :=
  (List.finRange n).reverse.map (fun i => (π i).val)

theorem permWord_perm {n} (π : Equiv.Perm (Fin n)) : (permWord π).Perm (List.range n) := by
  have inj : Function.Injective (fun i => (π i).val) := fun _ _ h => π.injective (Fin.ext h)
  have hn : (List.finRange n).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
  apply (List.perm_ext_iff_of_nodup (hn.map inj) List.nodup_range).mpr
  intro z
  simp only [List.mem_map,List.mem_reverse,List.mem_finRange,true_and,List.mem_range]
  exact ⟨fun ⟨i,h⟩ => h ▸ (π i).isLt, fun hz => ⟨π.symm ⟨z,hz⟩,by simp⟩⟩

theorem permWord_inj {n} : Function.Injective (@permWord n) := by
  intro π σ h
  apply Equiv.ext
  intro i
  exact Fin.ext (List.map_inj_left.mp h i (by simp))

theorem desc_chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· > ·)) : (l.map (fun i => (π i).val)).Pairwise (· > ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hab : b<a := by
      rcases lt_trichotomy b a with e|e|e
      · exact e
      · cases e
        exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) a b e)).elim
    exact List.pairwise_iff_get.mp h b a hab
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hab
    exact h b (List.mem_toFinset.mpr hb) a (List.mem_toFinset.mpr ha) hab

theorem permWord_row {n} (π : Equiv.Perm (Fin n)) : (raw (permWord π)).1.count 0=lis π := by
  classical
  let l := (List.finRange n).reverse
  have hl : l.Pairwise (· > ·) := List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)
  have hn : l.Nodup := hl.imp (fun h => ne_of_gt h)
  have hall (x : ℕ) (hx : x∈permWord π) : x<n := List.mem_range.mp ((permWord_perm π).subset hx)
  rw [←full_row hall]
  unfold lis
  apply le_antisymm
  · obtain ⟨v,hv,hi,_,he⟩:=longest_attained (permWord π) n
    apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨u,hu,rfl⟩:=List.sublist_map_iff.mp hv
    exact ⟨u.toFinset,(desc_chain_iff π u (hl.sublist hu)).mp hi,
      (List.toFinset_card_of_nodup (hu.nodup hn)).trans (by simpa using he)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],rfl⟩
    rintro _ ⟨T,hT,rfl⟩
    let u:=l.filter (fun i => decide (i∈T))
    have hu : u.Sublist l := List.filter_sublist
    have he : u.toFinset=T := by ext i;simp [u,l]
    have hv : (u.map (fun i => (π i).val)).Sublist (permWord π) := hu.map _
    exact le_longest ⟨_,hv,(desc_chain_iff π u (hl.sublist hu)).mpr (he.symm ▸ hT),
      fun x hx => hall x (hv.subset hx),by rw [List.length_map,←List.toFinset_card_of_nodup (hu.nodup hn),he]⟩

def permTable {n} (π : Equiv.Perm (Fin n)) : Table n :=
  let s:=raw (permWord π)
  let h:=raw_valid (permWord π)
  have hl : (permWord π).length=n := by simp [permWord]
  ⟨(⟨s.1,h.1.trans hl,h.2.2.1⟩,⟨s.2,h.2.1.trans hl,h.2.2.2.1⟩),h.2.2.2.2⟩

theorem permTable_inj {n} : Function.Injective (@permTable n) := by
  intro π σ he
  apply permWord_inj
  apply raw_inj_perm ((permWord_perm π).trans (permWord_perm σ).symm)
  exact Prod.ext (congrArg (fun z : Table n => z.val.1.val) he)
    (congrArg (fun z : Table n => z.val.2.val) he)

noncomputable def tableOfPerm (n : ℕ) : Equiv.Perm (Fin n) ≃ Table n :=
  Equiv.ofBijective permTable ((Fintype.bijective_iff_injective_and_card _).mpr ⟨permTable_inj,
    by rw [Fintype.card_perm,Fintype.card_fin,table_card]⟩)

private def byShape (n : ℕ) : Table n ≃ Σ s : Shape n, Fiber s × Fiber s where
  toFun z := ⟨shapeOf z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,Subtype.ext (funext fun k => (z.property k).symm)⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),fun k =>
    congrArg (fun s : Shape n => s.val k) (z.2.1.property.trans z.2.2.property.symm)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,⟨u,hu⟩,⟨v,hv⟩⟩
    subst s
    rfl

theorem shape_expectation (n : ℕ) (f : Shape n→ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (shapeOf (permTable π).val.1))/(n.factorial:ℝ)=avg f := by
  let e:=(tableOfPerm n).trans (byShape n)
  have hs:=e.sum_comp (fun z : Σ s : Shape n, Fiber s × Fiber s => f z.1)
  change (∑ π : Equiv.Perm (Fin n), f (shapeOf (permTable π).val.1)) = _ at hs
  rw [Fintype.sum_sigma] at hs
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  unfold avg mu
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold dim
  ring

noncomputable def meanWidth (n : ℕ) := (∑ π : Equiv.Perm (Fin n), (lis π:ℝ))/(n.factorial:ℝ)

theorem meanWidth_eq (n : ℕ) : meanWidth n=avg (fun s : Shape n => (s.val 0:ℝ)) := by
  rw [←shape_expectation]
  unfold meanWidth
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact_mod_cast (permWord_row π).symm

private theorem step_row {n} {s : Shape n} {t : Shape (n+1)} (h : Step s t) :
    t.val 0=s.val 0+(if t=top s then 1 else 0) := by
  obtain ⟨c,hc⟩:=h
  by_cases e : c=0
  · subst c
    have he : t=top s := Subtype.ext (funext fun k => (hc k).trans (top_counts s k).symm)
    simp [he,top_counts]
  · have he : t≠top s := by
      intro htop
      have h0:=hc 0
      rw [htop,top_counts] at h0
      simp [Ne.symm e] at h0
    simpa [he,Ne.symm e] using hc 0

theorem mean_increment (n : ℕ) : meanWidth (n+1)-meanWidth n=avg (@spike n) := by
  have one (s : Shape n) :
      (∑ t, kernel s t*(t.val 0:ℝ))=(s.val 0:ℝ)+spike s := by
    have term (t : Shape (n+1)) : kernel s t*(t.val 0:ℝ)=
        kernel s t*(s.val 0:ℝ)+(if t=top s then spike s else 0) := by
      by_cases h : Step s t
      · rw [step_row h]
        by_cases e : t=top s
        · subst t
          simp [spike,mul_add]
        · simp [e]
      · have ez : kernel s t=0 := by simp [kernel,h]
        have et : t≠top s := fun e => h (e ▸ step_top s)
        simp [ez,et]
    simp only [term,Finset.sum_add_distrib,←Finset.sum_mul,kernel_sum,one_mul]
    simp
  rw [meanWidth_eq,meanWidth_eq,←stationarity]
  simp only [one,avg_add,add_sub_cancel_left]


theorem pair_sum (n : ℕ) (f g : BW n→ℕ) :
    (∑ π : Equiv.Perm (Fin n), f (permTable π).val.1*g (permTable π).val.2)=
      ∑ s : Shape n, (∑ u : Fiber s, f u.val)*(∑ v : Fiber s, g v.val) := by
  let e:=(tableOfPerm n).trans (byShape n)
  have h:=e.sum_comp (fun z : Σ s : Shape n, Fiber s × Fiber s => f z.2.1.val*g z.2.2.val)
  apply h.trans
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,Finset.sum_mul_sum]

end RankWord

/-! Local symmetric growth rules for a partial permutation matrix.
Each edge is absent or carries the row of the added tableau cell.
A mark starts two first-row edges. Unmarked equal edges bump together. -/
namespace RankWord.Diagram

abbrev Board := ℕ → ℕ → Bool

def flip (A : Board) (i j : ℕ) := A j i

def cross (mark : Bool) (x y : Option ℕ) : Option ℕ × Option ℕ :=
  if mark then (some 0,some 0) else
    match x,y with
    | some a,some b => if a=b then (some (a+1),some (b+1)) else (x,y)
    | _,_ => (x,y)

theorem cross_swap (m : Bool) (a b : Option ℕ) : cross m b a=(cross m a b).swap := by
  cases m <;> cases a <;> cases b <;> simp [cross,eq_comm]
  split <;> rfl

theorem cross_none (m : Bool) (a b : Option ℕ) :
    (cross m a b).1=none ↔ m=false ∧ a=none := by
  cases m <;> cases a <;> cases b <;> simp [cross]
  split <;> simp

theorem cross_pass (a : Option ℕ) : cross false a none=(a,none) := by cases a <;> rfl

def edges (A : Board) : ℕ → ℕ → Option ℕ × Option ℕ
  | 0,_ => (none,none)
  | _+1,0 => (none,none)
  | i+1,j+1 => cross (A i j) (edges A i (j+1)).1 (edges A (i+1) j).2
termination_by i j => i+j

theorem edges_swap (A : Board) (i j : ℕ) : edges (flip A) j i=(edges A i j).swap := by
  cases i with
  | zero => cases j <;> simp [edges]
  | succ i =>
    cases j with
    | zero => simp [edges]
    | succ j =>
      rw [edges,edges,edges_swap A (i+1) j,edges_swap A i (j+1)]
      exact cross_swap _ _ _
termination_by i+j

theorem column_empty (A : Board) (i j : ℕ) :
    (edges A i (j+1)).1=none ↔ ∀ r, r < i → A r j=false := by
  induction i with
  | zero => simp [edges]
  | succ i ih =>
    rw [edges,cross_none,ih]
    constructor
    · rintro ⟨atI,before⟩ r hr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h|rfl
      · exact before _ h
      · exact atI
    · intro h
      exact ⟨h _ (by omega),fun r hr => h r (by omega)⟩

def cols (A : Board) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (edges A i (j+1)).1.toList ++ cols A i j

def rows (A : Board) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => (edges A (i+1) j).2.toList ++ rows A j i

theorem rows_swap (A : Board) (i j : ℕ) : cols (flip A) j i=rows A j i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cols,rows,edges_swap,ih];rfl

def Rooks (A : Board) : Prop :=
  (∀ i j k, A i j=true → A i k=true → j=k) ∧ (∀ i k j, A i j=true → A k j=true → i=k)

theorem clear_row (A : Board) (i j : ℕ) (h : ∀ x, x<j → A i x=false) :
    cols A (i+1) j=cols A i j ∧ (edges A (i+1) j).2=none := by
  induction j with
  | zero => exact ⟨rfl,by simp [edges]⟩
  | succ j ih =>
    have b:=ih (fun x hx => h x (by omega))
    have e : edges A (i+1) (j+1)=((edges A i (j+1)).1,none) := by
      rw [edges,h j (by omega),b.2,cross_pass]
    exact ⟨by rw [cols,cols,e,b.1],congrArg Prod.snd e⟩

theorem row_bump {A : Board} (rook : Rooks A) (i x j : ℕ) (hx : x<j) (hit : A i x=true) :
    ∃ c, Bump (cols A i j) (cols A (i+1) j) (cols A i x).length c ∧
      (edges A (i+1) j).2=some c := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hj|rfl
    · obtain ⟨c,bc,carry⟩:=ih hj
      have empty : A i j=false := by
        cases e:A i j
        · rfl
        · exact (hj.ne (rook.1 i x j hit e)).elim
      have cell : edges A (i+1) (j+1)=cross false (edges A i (j+1)).1 (some c) := by
        rw [edges,empty,carry]
      cases atCol : (edges A i (j+1)).1 with
      | none =>
        rw [atCol] at cell
        change edges A (i+1) (j+1)=(none,some c) at cell
        exact ⟨c,by simpa [cols,atCol,cell] using bc,congrArg Prod.snd cell⟩
      | some a =>
        rw [atCol] at cell
        by_cases ha : a=c
        · subst a
          simp only [cross,Bool.false_eq_true,if_false,if_true] at cell
          exact ⟨c+1,by simpa [cols,atCol,cell] using Bump.hit bc,congrArg Prod.snd cell⟩
        · simp only [cross,Bool.false_eq_true,if_false,if_neg ha] at cell
          exact ⟨c,by simpa [cols,atCol,cell] using Bump.pass bc a ha,congrArg Prod.snd cell⟩
    · have old : (edges A i (x+1)).1=none := (column_empty A i x).mpr (by
        intro r hr
        cases e:A r x
        · rfl
        · exact (hr.ne (rook.2 r i x e hit)).elim)
      have clear:=clear_row A i x (by
        intro y hy
        cases e:A i y
        · rfl
        · exact (hy.ne (rook.1 i y x e hit)).elim)
      have cell : edges A (i+1) (x+1)=(some 0,some 0) := by rw [edges,hit];rfl
      exact ⟨0,by simpa [cols,old,cell,clear.1] using Bump.start (cols A i x),congrArg Prod.snd cell⟩

end RankWord.Diagram

namespace RankWord.Diagram

def dots (f : ℕ→ℕ) : Board := fun i j => decide (f i=j)

theorem dots_rooks {f : ℕ→ℕ} (hf : Function.Injective f) : Rooks (dots f) := by
  constructor
  · intro i j k a b
    exact (of_decide_eq_true a).symm.trans (of_decide_eq_true b)
  · intro i k j a b
    exact hf ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)

/-- The points in a rectangle, read in reverse time order. Their actual
values need no standardization because the insertion ranks use comparisons. -/
def letters (f : ℕ→ℕ) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if f i<j then f i::letters f j i else letters f j i

theorem letters_below (f : ℕ→ℕ) (j a i : ℕ) (ha : a ≤ j) :
    below (letters f j i) a=(letters f a i).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hj : f i<j <;> by_cases hb : f i<a <;> simp [letters,hj,hb,below] at ih ⊢ <;> omega

theorem cols_empty (A : Board) (j : ℕ) : cols A 0 j=[] := by
  induction j with
  | zero => rfl
  | succ j ih => simp [cols,edges,ih]

theorem read_edges {f : ℕ→ℕ} (hf : Function.Injective f) (i j : ℕ) :
    cols (dots f) i j=(raw (letters f j i)).1 ∧
      rows (dots f) j i=(raw (letters f j i)).2 := by
  induction i generalizing j with
  | zero => exact ⟨cols_empty _ _,rfl⟩
  | succ i ih =>
    by_cases hx : f i<j
    · obtain ⟨c,bc,carry⟩:=row_bump (dots_rooks hf) i (f i) j hx (by simp [dots])
      have hl : (cols (dots f) i (f i)).length=below (letters f j i) (f i) := by
        rw [(ih (f i)).1,(raw_valid _).1,letters_below f j (f i) i hx.le]
      have e:=bc.forward
      rw [(ih j).1,hl] at e
      simp only [letters,if_pos hx,raw,e,rows,carry,Option.toList_some,List.cons_append,List.nil_append,(ih j).2]
      constructor <;> trivial
    · have cl:=clear_row (dots f) i j (by
        intro x h
        simp [dots,show f i≠x by omega])
      simp only [letters,if_neg hx,cl.1,rows,cl.2,Option.toList_none,List.nil_append]
      exact ih j

def extend {n} (π : Equiv.Perm (Fin n)) (i : ℕ) :=
  if h : i<n then (π ⟨i,h⟩).val else i

theorem extend_lt {n} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) : extend π i<n := by
  simp [extend,hi]

theorem extend_inverse {n} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    extend π.symm (extend π i)=i := by
  by_cases hi : i<n
  · simp only [extend,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
    simp [show (π ⟨i,hi⟩).val<n from (π ⟨i,hi⟩).isLt]
  · simp [extend,hi]

theorem extend_inj {n} (π : Equiv.Perm (Fin n)) : Function.Injective (extend π) :=
  Function.LeftInverse.injective (extend_inverse π)

theorem flip_dots {n} (π : Equiv.Perm (Fin n)) : flip (dots (extend π))=dots (extend π.symm) := by
  funext i j
  change decide (extend π j=i)=decide (extend π.symm i=j)
  congr 1
  apply propext
  constructor
  · intro h
    rw [←h,extend_inverse]
  · intro h
    rw [←h]
    exact extend_inverse π.symm i

theorem letters_full_aux {f : ℕ→ℕ} (i j : ℕ) (h : ∀ x, x < i → f x<j) :
    letters f j i=(List.range i).reverse.map f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [letters,h i (by omega),List.range_succ,ih (fun x hx => h x (by omega))]

theorem letters_perm {n} (π : Equiv.Perm (Fin n)) : letters (extend π) n n=permWord π := by
  rw [letters_full_aux _ _ (fun _ h => extend_lt π h)]
  change (List.range n).reverse.map (extend π)=(List.finRange n).reverse.map (fun i => (π i).val)
  rw [List.map_reverse,List.map_reverse]
  congr 1
  have hr : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem (by simp)
    intro x hx hy
    simp
  rw [←hr,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [extend,i.isLt]

/-- Transposing a permutation diagram exchanges the insertion and recording
words. The local crossing rule is symmetric in the two axes. -/
theorem inverse_table {n} (π : Equiv.Perm (Fin n)) :
    raw (permWord π.symm)=(raw (permWord π)).swap := by
  have a:=read_edges (extend_inj π) n n
  have b:=read_edges (extend_inj π.symm) n n
  rw [letters_perm] at a b
  have c:=rows_swap (dots (extend π)) n n
  have d:=rows_swap (dots (extend π.symm)) n n
  rw [flip_dots,b.1,a.2] at c
  rw [flip_dots,Equiv.symm_symm,a.1,b.2] at d
  exact Prod.ext c d.symm

end RankWord.Diagram

namespace RankWord

def raiseAt (r x : ℕ) := if x<r then x else x+1

theorem raiseAt_strict (r : ℕ) : StrictMono (raiseAt r) := by
  intro x y h
  dsimp [raiseAt]
  split_ifs <;> omega

theorem succAbove_val {n} (r : Fin (n+1)) (x : Fin n) : (r.succAbove x).val=raiseAt r.val x.val := by
  by_cases h : x.castSucc<r
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,raiseAt,if_pos (show x.val<r.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),raiseAt,if_neg (show ¬x.val<r.val from h)]
    rfl

theorem below_map_test (w : List ℕ) (f : ℕ→ℕ) (a b : ℕ) (he : ∀ z, f z<b ↔ z<a) :
    below (w.map f) b=below w a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x<a
    · simp [below,h,(he x).mpr h] at ih ⊢
      exact ih
    · simp [below,h,mt (he x).mp h] at ih ⊢
      exact ih

theorem raw_map_strict (w : List ℕ) {f : ℕ→ℕ} (inc : StrictMono f) : raw (w.map f)=raw w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons,raw,ih,below_map_test w f x (f x) (fun z => inc.lt_iff_lt)]

theorem below_range {r n : ℕ} (hr : r ≤ n) : below (List.range n) r=r := by
  induction n with
  | zero =>
    obtain rfl : r=0 := by omega
    rfl
  | succ n ih =>
    by_cases h : r ≤ n
    · have old:=ih h
      simp [below,List.range_succ,show ¬n<r by omega] at old ⊢
      exact old
    · have e : r=n+1 := by omega
      subst r
      unfold below
      rw [List.filter_eq_self.mpr (by intro z hz;exact decide_eq_true (List.mem_range.mp hz))]
      exact List.length_range

/-- Append a new position, with value r in the new total order. -/
noncomputable def appendRank {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1)→Fin (n+1) := Fin.lastCases r (fun i => r.succAbove (π i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [f,Fin.ne_succAbove]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [f,Fin.succAbove_ne]
      | cast j =>
        intro eqn
        have e : r.succAbove (π i)=r.succAbove (π j) := by simpa [f] using eqn
        rw [π.injective ((Fin.strictMono_succAbove r).injective e)]))

@[simp] theorem append_last {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    appendRank π r (Fin.last n)=r := by simp [appendRank]

@[simp] theorem append_cast {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    appendRank π r i.castSucc=r.succAbove (π i) := by simp [appendRank]

theorem append_inj {n} {π σ : Equiv.Perm (Fin n)} {r u : Fin (n+1)} (h : appendRank π r=appendRank σ u) :
    π=σ ∧ r=u := by
  have he:=DFunLike.congr_fun h (Fin.last n)
  simp only [append_last] at he
  subst u
  refine ⟨Equiv.ext fun i => (Fin.strictMono_succAbove r).injective ?_,rfl⟩
  simpa only [append_cast] using DFunLike.congr_fun h i.castSucc

noncomputable def appendEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n+1) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun z => appendRank z.1 z.2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Prod.ext (append_inj h).1 (append_inj h).2,by
      simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ]
      exact Nat.mul_comm _ _⟩)

theorem word_append {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    permWord (appendRank π r)=r.val::(permWord π).map (raiseAt r.val) := by
  simp only [permWord,List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.map_cons,append_last,List.map_reverse,List.map_map,Function.comp_def,
    append_cast,succAbove_val]

theorem table_append {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    permTable (appendRank π r)=addTable (permTable π) r := by
  have hlow : below ((permWord π).map (raiseAt r.val)) r.val=r.val := by
    rw [below_map_test (permWord π) (raiseAt r.val) r.val r.val (by
      intro x
      unfold raiseAt
      split_ifs <;> omega),below_perm (permWord_perm π),below_range (Nat.le_of_lt_succ r.isLt)]
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change (raw (permWord (appendRank π r))).1=_
    rw [word_append,raw,raw_map_strict _ (raiseAt_strict _),hlow]
    rfl
  · change (raw (permWord (appendRank π r))).2=_
    rw [word_append,raw,raw_map_strict _ (raiseAt_strict _),hlow]
    rfl

end RankWord

/-! The exact finite geometric cut. Its pivot is the smallest possible
ending value of a longest prefix subsequence. -/
namespace GeometricCut
open OMA.S_mo_510614

def InBox {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i∈S, i.val<a ∧ (π i).val<b

noncomputable def width {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  sSup {v : ℕ | ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=v}

private theorem bounded {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    BddAbove {v : ℕ | ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=v} :=
  ⟨n,by rintro _ ⟨S,_,_,rfl⟩;simpa using S.card_le_univ⟩

theorem attained {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=width π a b := by
  apply Nat.sSup_mem _ (bounded π a b)
  exact ⟨0,∅,by simp [IsInc],by simp [InBox],rfl⟩

theorem le_width {n} {π : Equiv.Perm (Fin n)} {a b : ℕ} {S : Finset (Fin n)}
    (inc : IsInc π S) (box : InBox π a b S) : S.card ≤ width π a b :=
  le_csSup (bounded _ _ _) ⟨S,inc,box,rfl⟩

theorem width_mono {n} (π : Equiv.Perm (Fin n)) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    width π a b ≤ width π c d := by
  obtain ⟨S,inc,box,hS⟩:=attained π a b
  rw [←hS]
  exact le_width inc (fun i hi => ⟨(box i hi).1.trans_le ha,(box i hi).2.trans_le hb⟩)

theorem width_full {n} (π : Equiv.Perm (Fin n)) : width π n n=lis π := by
  unfold width lis
  congr 1
  ext k
  exact ⟨fun ⟨S,inc,_,he⟩ => ⟨S,inc,he⟩,fun ⟨S,inc,he⟩ => ⟨S,inc,fun i _ => ⟨i.isLt,(π i).isLt⟩,he⟩⟩

theorem le_lis {n} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (inc : IsInc π S) :
    S.card ≤ lis π := (le_width inc (fun i _ => ⟨i.isLt,(π i).isLt⟩)).trans_eq (width_full π)

theorem lis_positive {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) : 0<lis π := by
  let i : Fin n:=⟨0,hn⟩
  have e:=le_lis (S:={i}) (π:=π) (by simp [IsInc])
  simp only [Finset.card_singleton] at e
  omega

theorem width_zero {n} (π : Equiv.Perm (Fin n)) (a : ℕ) : width π a 0=0 := by
  obtain ⟨S,inc,box,hS⟩:=attained π a 0
  have e:S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => Nat.not_lt_zero _ (box i hi).2)
  simpa [e] using hS.symm

theorem width_succ {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) (hb : b<n) :
    width π a (b+1) ≤ width π a b+1 := by
  let i := π.symm ⟨b,hb⟩
  obtain ⟨S,inc,box,he⟩:=attained π a (b+1)
  have part : (S.erase i).card ≤ width π a b := le_width
    (fun j hj k hk => inc j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk)) (by
      intro j hj
      obtain ⟨hne,hj'⟩:=Finset.mem_erase.mp hj
      have hval : (π j).val≠b := fun eq => hne (π.injective (by exact (Fin.ext eq).trans (π.apply_symm_apply ⟨b,hb⟩).symm))
      have h:=box j hj'
      exact ⟨h.1,by omega⟩)
  by_cases hi:i∈S
  · have eq:=Finset.card_erase_add_one hi
    omega
  · rw [Finset.erase_eq_of_notMem hi] at part
    omega

/-- Every position used by every maximum chain is in the prefix. -/
def EndsLeft {n} (π : Equiv.Perm (Fin n)) (a : ℕ) := ∀ S : Finset (Fin n),
  IsInc π S → S.card=lis π → ∀ i∈S, i.val<a

def EmptyCorner {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  ∀ i : Fin n, a ≤ i.val → (π i).val<b

def Pivot {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  EmptyCorner π a b ∧ width π a (b+1)=width π a b+1 ∧
    width π a n=width π a (b+1) ∧ width π n b=width π a b

theorem pivot_ends {n} {π : Equiv.Perm (Fin n)} {a b : ℕ} (ha : a ≤ n) (P : Pivot π a b) :
    EndsLeft π a := by
  rintro S inc hS i hi
  by_contra hn
  have suf : a ≤ i.val := Nat.le_of_not_gt hn
  have low : InBox π n b S := by
    intro j hj
    refine ⟨j.isLt,?_⟩
    by_cases lt : j < i
    · exact (show (π j).val<(π i).val from inc j hj i hi lt).trans (P.1 i suf)
    · exact P.1 j (suf.trans (by exact Fin.le_iff_val_le_val.mp (le_of_not_gt lt)))
  have small:=le_width inc low
  have major:=(width_mono π ha (le_refl n)).trans_eq (width_full π)
  have h₁:=P.2.1
  have h₂:=P.2.2.1
  have h₃:=P.2.2.2
  omega

theorem pivot_unique {n} {π : Equiv.Perm (Fin n)} {a b c : ℕ}
    (p : Pivot π a b) (q : Pivot π a c) : b=c := by
  rcases lt_trichotomy b c with h|h|h
  · have z:=width_mono π (le_refl a) (show b+1 ≤ c by omega)
    have p₁:=p.2.1
    have p₂:=p.2.2.1
    have q₁:=q.2.1
    have q₂:=q.2.2.1
    omega
  · exact h
  · have z:=width_mono π (le_refl a) (show c+1 ≤ b by omega)
    have p₁:=p.2.1
    have p₂:=p.2.2.1
    have q₁:=q.2.1
    have q₂:=q.2.2.1
    omega

theorem pivot_exists {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) {a : ℕ} (ha : a ≤ n)
    (ends : EndsLeft π a) : ∃ b<n, Pivot π a b := by
  have L:=lis_positive π hn
  have below (b : ℕ) : width π a b ≤ lis π := by
    obtain ⟨S,inc,_,he⟩:=attained π a b
    exact he ▸ le_lis inc
  have full : width π a n=lis π := by
    apply le_antisymm (below _)
    obtain ⟨S,inc,_,he⟩:=attained π n n
    rw [width_full] at he
    rw [←he]
    exact le_width inc (fun i hi => ⟨ends S inc he i hi,(π i).isLt⟩)
  let good (b : ℕ) := b<n ∧ width π a (b+1)=lis π
  have ex : ∃ b, good b := ⟨n-1,by
    dsimp [good]
    rw [show n-1+1=n by omega]
    exact ⟨by omega,full⟩⟩
  classical
  let b:=Nat.find ex
  have B : good b := Nat.find_spec ex
  have before : width π a b<lis π := by
    apply lt_of_le_of_ne (below _)
    intro he
    cases z:b with
    | zero => rw [z,width_zero] at he;omega
    | succ v =>
      have f : good v := ⟨by have h:=B.1;omega,by simpa [z] using he⟩
      have hnot:=Nat.find_min' ex f
      change b ≤ v at hnot
      omega
  have step:=width_succ π a b B.1
  have atB:=B.2
  have rise : width π a (b+1)=width π a b+1 := by omega
  obtain ⟨S,inc,box,he⟩:=attained π a (b+1)
  have heL : S.card=lis π := he.trans atB
  have corner : EmptyCorner π a b := by
    intro j hj
    by_contra hlow
    have bj : b ≤ (π j).val := le_of_not_gt hlow
    have jnot : j∉S := fun h => (not_lt_of_ge hj) (box j h).1
    have jsabove (i : Fin n) (hi : i∈S) : π i<π j := by
      have hv:=box i hi
      have neq : π i≠π j := fun eq => jnot (π.injective eq ▸ hi)
      apply lt_of_le_of_ne _ neq
      change (π i).val ≤ (π j).val
      omega
    have exi : IsInc π (insert j S) := by
      intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with ei|hi'
      · subst i
        rcases Finset.mem_insert.mp hk with ek|hk'
        · subst k
          exact (lt_irrefl _ hik).elim
        · have hpos:=(box k hk').1
          have v : j.val<k.val := hik
          omega
      · rcases Finset.mem_insert.mp hk with ek|hk'
        · subst k
          exact jsabove i hi'
        · exact inc i hi' k hk' hik
    have impossible:=le_lis exi
    rw [Finset.card_insert_of_notMem jnot,heL] at impossible
    omega
  have flat : width π n b=width π a b := by
    apply le_antisymm _ (width_mono π ha (le_refl b))
    obtain ⟨T,tinc,tbox,ht⟩:=attained π n b
    by_contra hgt
    have hle:=le_lis tinc
    have hT : T.card=lis π := by omega
    have old:=le_width tinc (a:=a) (b:=b) (fun i hi => ⟨ends T tinc hT i hi,(tbox i hi).2⟩)
    omega
  exact ⟨b,B.1,corner,rise,full.trans atB.symm,flat⟩

end GeometricCut

namespace GeometricCut
open OMA.S_mo_510614
open scoped BigOperators

/-- Reflection in the antidiagonal reverses the order of every chain and
changes the lower bound on starting value to an upper bound on position. -/
def anti {n} (π : Equiv.Perm (Fin n)) := Fin.revPerm.trans (π.symm.trans Fin.revPerm)

def mirror {n} (π : Equiv.Perm (Fin n)) := π.trans Fin.revPerm

@[simp] theorem mirror_apply {n} (π : Equiv.Perm (Fin n)) (i : Fin n) : mirror π i=(π i).rev := rfl

@[simp] theorem anti_mirror {n} (π : Equiv.Perm (Fin n)) (i : Fin n) : anti π (mirror π i)=i.rev := by
  change (π.symm (π i).rev.rev).rev=i.rev
  simp

@[simp] theorem anti_anti {n} (π : Equiv.Perm (Fin n)) : anti (anti π)=π := by
  apply Equiv.ext
  intro i
  change (π i.rev.rev).rev.rev=π i
  simp

@[simp] theorem mirror_twice {n} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    mirror (anti π) (mirror π i)=i := by rw [mirror_apply,anti_mirror,Fin.rev_rev]

def flipSet {n} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) := S.map (mirror π).toEmbedding

@[simp] theorem flip_card {n} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : (flipSet π S).card=S.card :=
  Finset.card_map _

theorem mirror_mem {n} (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} {i : Fin n} (hi : i∈S) :
    mirror π i∈flipSet π S := Finset.mem_map.mpr ⟨i,hi,rfl⟩

theorem flip_increasing {n} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (inc : IsInc π S) :
    IsInc (anti π) (flipSet π S) := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
  change (π i).rev < (π j).rev at hab
  have eji:=Fin.rev_lt_rev.mp hab
  change anti π (mirror π i)<anti π (mirror π j)
  rw [anti_mirror,anti_mirror,Fin.rev_lt_rev]
  rcases lt_trichotomy i j with h|h|h
  · exact (lt_asymm (inc i hi j hj h) eji).elim
  · subst j
    exact (lt_irrefl _ eji).elim
  · exact h

theorem lis_anti {n} (π : Equiv.Perm (Fin n)) : lis (anti π)=lis π := by
  have lower (σ : Equiv.Perm (Fin n)) : lis σ ≤ lis (anti σ) := by
    obtain ⟨S,inc,_,he⟩:=attained σ n n
    rw [width_full] at he
    have z:=le_lis (flip_increasing inc)
    rwa [flip_card,he] at z
  exact le_antisymm (by simpa using lower (anti π)) (lower π)

theorem first_all {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) (k : ℕ) :
    k<firstMin π ↔ ∀ S : Finset (Fin n), IsInc π S → S.card=lis π →
      ∀ i∈S, k ≤ (π i).val := by
  let V : Set ℕ := {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
    IsInc π S ∧ S.card=lis π ∧ v=(π (S.min' h):ℕ)+1}
  change k<sInf V ↔ _
  constructor
  · intro bound S inc size i hi
    have sn:S.Nonempty:=⟨i,hi⟩
    have start : (π (S.min' sn):ℕ)+1∈V := ⟨S,sn,inc,size,rfl⟩
    have l:=Nat.sInf_le start
    have v : π (S.min' sn) ≤ π i := by
      rcases lt_or_eq_of_le (Finset.min'_le _ _ hi) with h|h
      · exact (inc _ (Finset.min'_mem _ _) _ hi h).le
      · rw [h]
    change (π (S.min' sn)).val ≤ (π i).val at v
    omega
  · intro h
    obtain ⟨S,inc,_,he⟩:=attained π n n
    rw [width_full] at he
    have sn:S.Nonempty:=Finset.card_pos.mp (he.symm ▸ lis_positive π hn)
    have ne:V.Nonempty:=⟨_,S,sn,inc,he,rfl⟩
    obtain ⟨T,tn,ti,te,val⟩:=Nat.sInf_mem ne
    have start:=h T ti te (T.min' tn) (Finset.min'_mem T tn)
    rw [val]
    omega

theorem reflected_event {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) (k : ℕ) (hk : k ≤ n) :
    k<firstMin π ↔ EndsLeft (anti π) (n-k) := by
  rw [first_all π hn]
  constructor
  · intro h T inc he j hj
    have hi := flip_increasing inc
    rw [anti_anti] at hi
    have hc : (flipSet (anti π) T).card=lis π := by rw [flip_card,he,lis_anti]
    have v:=h _ hi hc _ (mirror_mem (anti π) hj)
    have e : π (mirror (anti π) j)=j.rev := by simpa only [anti_anti] using anti_mirror (anti π) j
    rw [e,Fin.val_rev] at v
    have jlt:=j.isLt
    omega
  · intro h S inc he i hi
    have hc : (flipSet π S).card=lis (anti π) := by rw [flip_card,he,lis_anti]
    have v:=h _ (flip_increasing inc) hc _ (mirror_mem π hi)
    rw [mirror_apply,Fin.val_rev] at v
    have ilt:=(π i).isLt
    omega

noncomputable def antiEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  ⟨anti,anti,anti_anti,anti_anti⟩

end GeometricCut

namespace RankWord
open OMA.S_mo_510614 LISPivot
open scoped BigOperators

/-- The integer form of the finite pivot formula. -/
def IntegerPivot : Prop := ∀ n k : ℕ, 0<n → k ≤ n →
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card =
    ∑ h∈Finset.range n, if k+h+1 ≤ n then pivotCount (n-k-h-1) k h else 0

theorem finite_witness (counted : IntegerPivot) : OMA.LISFiniteGrowthData.H1 := by
  classical
  let c (m : ℕ) := Fintype.card (Shape m)
  let e (m : ℕ) : Shape m ≃ Fin (c m) := Fintype.equivFin _
  let w {m} (z : Fin (c m)) := mu ((e m).symm z)
  let p {m} (z : Fin (c m)) (v : Fin (c (m+1))) := kernel ((e m).symm z) ((e (m+1)).symm v)
  let u {m} (z : Fin (c m)) := e (m+1) (top ((e m).symm z))
  let q (h : ℕ) {m} (z : Fin (c m)) := avoid h ((e m).symm z)
  have move {m} (z : Fin (c m)) : p z (u z)=spike ((e m).symm z) := by simp [p,u,spike]
  have upper {m} (z : Fin (c m)) : w (u z)=mu (top ((e m).symm z)) := by simp [w,u]
  have many {m} (h : ℕ) (z : Fin (c m)) : q h (u z)=avoid h (top ((e m).symm z)) := by simp [q,u]
  refine ⟨c,@w,@p,@u,(fun h => @q h),fun {_} _ => mu_nonneg _,?_,
    fun {_} _ _ => kernel_nonneg _ _,?_,?_,?_,?_,fun {_} _ => rfl,?_,?_,?_⟩
  · intro m
    exact ((e m).symm.sum_comp mu).trans (mu_sum m)
  · intro m z
    exact ((e (m+1)).symm.sum_comp (kernel ((e m).symm z))).trans (kernel_sum _)
  · intro m v
    exact ((e m).symm.sum_comp (fun s => mu s*kernel s ((e (m+1)).symm v))).trans (transport _)
  · intro m
    exact (e (m+1)).injective.comp (top_inj.comp (e m).symm.injective)
  · intro m z
    rw [move,upper]
    exact spike_sq_point _
  · intro h m z
    change avoid (h+1) ((e m).symm z)=∑ v, if v=u z then 0 else p z v*q h v
    rw [avoid]
    symm
    apply Fintype.sum_equiv (e (m+1)).symm
    intro v
    have eqt : v=u z ↔ (e (m+1)).symm v=top ((e m).symm z) := by
      rw [←(e (m+1)).symm.injective.eq_iff]
      simp [u]
    simp only [eqt]
    rfl
  · intro m
    change (∑ z : Fin (c m), w z*p z (u z))=meanWidth (m+1)-meanWidth m
    simp only [move,mean_increment]
    exact (e m).symm.sum_comp (fun s => mu s*spike s)
  · intro n k hn hk
    have eqf (m k h : ℕ) : (∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z))=fork m k h := by
      simp only [move,many]
      exact (e m).symm.sum_comp (fun s => mu s*avoid k s*spike s*avoid h (top s))
    have finite : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card:ℝ)=
        ∑ h∈Finset.range n, (if k+h+1 ≤ n then (pivotCount (n-k-h-1) k h:ℝ) else 0) := by
      exact_mod_cast counted n k hn hk
    simp only [eqf]
    rw [finite,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    exact (mass_exact n k h).symm

end RankWord

namespace GeometricCut
open OMA.S_mo_510614 RankWord
open scoped BigOperators

theorem corner_size {n k b : ℕ} (π : Equiv.Perm (Fin n)) (hk : k ≤ n)
    (corner : EmptyCorner π (n-k) b) : k ≤ b := by
  let index (t : Fin k) : Fin n := ⟨n-k+t.val,by have h:=t.isLt;omega⟩
  let f (t : Fin k) : Fin b := ⟨(π (index t)).val,corner _ (by change n-k ≤ n-k+t.val;omega)⟩
  have inj : Function.Injective f := by
    intro x y he
    have v : π (index x)=π (index y) := Fin.ext (congrArg (fun v : Fin b => v.val) he)
    have eqn:=congrArg Fin.val (π.injective v)
    change n-k+x.val=n-k+y.val at eqn
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f inj

private lemma count_ones {α : Type*} [Fintype α] (p : α→Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1:ℕ) else 0)=(Finset.univ.filter p).card := by
  rw [←Finset.sum_filter]
  simp

theorem disjoint_counts (n k : ℕ) (hn : 0<n) (hk : k ≤ n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card =
    ∑ b : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      @decide (Pivot π (n-k) b.val) (Classical.propDecidable _))).card := by
  classical
  let e:=antiEquiv n
  let f (π : Equiv.Perm (Fin n)) := if EndsLeft π (n-k) then (1:ℕ) else 0
  have one (π : Equiv.Perm (Fin n)) :
      (if k<firstMin π then (1:ℕ) else 0)=f (e π) := by
    simp only [f]
    change _=if EndsLeft (anti π) (n-k) then 1 else 0
    by_cases h:k<firstMin π
    · simp [h,(reflected_event π hn k hk).mp h]
    · simp [h,mt (reflected_event π hn k hk).mpr h]
  have cells (π : Equiv.Perm (Fin n)) :
      f π=∑ b : Fin n, if Pivot π (n-k) b.val then (1:ℕ) else 0 := by
    by_cases event:EndsLeft π (n-k)
    · obtain ⟨b,bn,p⟩:=pivot_exists π hn (a:=n-k) (by omega) event
      let z : Fin n:=⟨b,bn⟩
      rw [Finset.sum_eq_single z]
      · simp [f,event,z,p]
      · intro v _ vn
        exact if_neg (fun h => vn (Fin.ext (pivot_unique h p)))
      · simp
    · rw [show f π=0 by simp [f,event]]
      symm
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun h => event (pivot_ends (by omega) h))
  rw [←count_ones,Finset.sum_congr rfl (fun π _ => one π),e.sum_comp f]
  simp only [cells]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [decide_eq_true_eq]
  exact count_ones _

noncomputable def cellCount (n a b : ℕ) := (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
  @decide (Pivot π a b) (Classical.propDecidable _))).card

/-- Single-cell enumerator. All ambient rectangles here have nonnegative
side lengths and contain the compulsory pivot point. -/
def cellFormula : Prop := ∀ m k h : ℕ, cellCount (m+k+(h+1)) (m+h+1) (m+k)=pivotCount m k h

theorem integer_of_cells (hyp : cellFormula) : IntegerPivot := by
  classical
  intro n k hn hk
  rw [disjoint_counts n k hn hk]
  change (∑ b : Fin n, cellCount n (n-k) b.val)=_
  rw [←Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun b : Fin n => cellCount n (n-k) b.val)]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro z _
  change cellCount n (n-k) z.rev.val=(if k+z.val+1 ≤ n then pivotCount (n-k-z.val-1) k z.val else 0)
  rw [Fin.val_rev]
  by_cases live:k+z.val+1 ≤ n
  · rw [if_pos live]
    have general (N A B m h : ℕ) (e:N=m+k+(h+1)) (a:A=m+h+1) (b:B=m+k) :
        cellCount N A B=pivotCount m k h := by subst N;subst A;subst B;exact hyp _ _ _
    exact general _ _ _ _ _ (by omega) (by omega) (by omega)
  · rw [if_neg live]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro π he
    have v:=of_decide_eq_true (Finset.mem_filter.mp he).2
    have b:=corner_size π hk v.1
    omega

end GeometricCut

namespace RankWord
open scoped BigOperators

/-- Successive ranks of k points appended to m old positions. -/
def Ranks : ℕ → ℕ → Type
  | 0,_ => Unit
  | k+1,m => Fin (m+1) × Ranks k (m+1)

instance ranksFinite : (k m : ℕ) → Fintype (Ranks k m)
  | 0,_ => inferInstanceAs (Fintype Unit)
  | k+1,m => @instFintypeProd _ _ _ (ranksFinite k (m+1))

def clearPath : (k : ℕ) → {m : ℕ} → BW m → Ranks k m → Prop
  | 0,_,_,_ => True
  | k+1,_,w,z => rowLabel w z.1≠0 ∧ clearPath k (nextWord w z.1) z.2

def firstPath (h : ℕ) {m} (w : BW m) (z : Ranks (h+1) m) :=
  rowLabel w z.1=0 ∧ clearPath h (nextWord w z.1) z.2

noncomputable def pathsFrom (k : ℕ) {m} (w : BW m) :=
  ∑ z : Ranks k m, @ite ℕ (clearPath k w z) (Classical.propDecidable _) 1 0

noncomputable def firstFrom (h : ℕ) {m} (w : BW m) :=
  ∑ z : Ranks (h+1) m, @ite ℕ (firstPath h w z) (Classical.propDecidable _) 1 0

theorem pathsFrom_next (k : ℕ) {m} (w : BW m) : pathsFrom (k+1) w=
    ∑ r : Fin (m+1), if rowLabel w r=0 then 0 else pathsFrom k (nextWord w r) := by
  classical
  change (∑ z : Fin (m+1) × Ranks k (m+1), if clearPath (k+1) w z then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  by_cases e:rowLabel w r=0 <;> simp [clearPath,e,pathsFrom]

theorem firstFrom_next (h : ℕ) {m} (w : BW m) : firstFrom h w=
    ∑ r : Fin (m+1), if rowLabel w r=0 then pathsFrom h (nextWord w r) else 0 := by
  classical
  change (∑ z : Fin (m+1) × Ranks h (m+1), if firstPath h w z then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  by_cases e:rowLabel w r=0 <;> simp [firstPath,e,pathsFrom]

private lemma sum_step_subtype {m} (s : Shape m) (f : Shape (m+1)→ℕ) :
    (∑ t : {t : Shape (m+1) // Step s t}, f t.val) =
    ∑ t : Shape (m+1), if Step s t then f t else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype _ (by intro t;simp) _).symm

theorem pathsFrom_shape (k : ℕ) {m} (s : Shape m) :
    (∑ w : Fiber s, pathsFrom k w.val)=pathCount k s := by
  classical
  induction k generalizing m with
  | zero =>
    have e (w : BW m) : pathsFrom 0 w=1 := by
      change (∑ z : Unit, if clearPath 0 w z then 1 else 0)=1
      simp [clearPath]
    simp [e,pathCount,dim]
  | succ k ih =>
    let e:=advanceEquiv s
    let f (x : Above s) := if x.1.val=top s then 0 else pathsFrom k x.2.val
    have term (p : Fiber s) (r : Fin (m+1)) :
        (if rowLabel p.val r=0 then 0 else pathsFrom k (nextWord p.val r))=f (e (p,r)) := by
      dsimp only [e,f]
      simp only [label_top,advance_next]
    have sum:=e.sum_comp f
    rw [Fintype.sum_prod_type,Fintype.sum_sigma] at sum
    simp only [pathsFrom_next,term]
    apply sum.trans
    have inner (t : {t : Shape (m+1) // Step s t}) :
        (∑ p : Fiber t.val, f ⟨t,p⟩)=(if t.val=top s then 0 else pathCount k t.val) := by
      by_cases et:t.val=top s <;> simp [f,et,ih]
    simp only [inner,pathCount]
    rw [sum_step_subtype s (fun t => if t=top s then 0 else pathCount k t)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases st:Step s t <;> by_cases et:t=top s <;> simp [st,et]

theorem firstFrom_shape (h : ℕ) {m} (s : Shape m) :
    (∑ w : Fiber s, firstFrom h w.val)=pathCount h (top s) := by
  classical
  let e:=advanceEquiv s
  let f (x : Above s) := if x.1.val=top s then pathsFrom h x.2.val else 0
  have term (p : Fiber s) (r : Fin (m+1)) :
      (if rowLabel p.val r=0 then pathsFrom h (nextWord p.val r) else 0)=f (e (p,r)) := by
    dsimp only [e,f]
    simp only [label_top,advance_next]
  have sum:=e.sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_sigma] at sum
  simp only [firstFrom_next,term]
  apply sum.trans
  have inner (t : {t : Shape (m+1) // Step s t}) :
      (∑ p : Fiber t.val, f ⟨t,p⟩)=(if t.val=top s then pathCount h t.val else 0) := by
    by_cases et:t.val=top s <;> simp [f,et,pathsFrom_shape]
  simp only [inner]
  rw [sum_step_subtype s (fun t => if t=top s then pathCount h t else 0)]
  rw [Finset.sum_eq_single (top s)]
  · simp [step_top]
  · intro t _ ht
    simp [ht]
  · simp

end RankWord

namespace RankWord
open scoped BigOperators

/-- The two strips use independent insertion ranks. Inversion sends the
prefix-by-value strip to an ordinary prefix-by-position strip. -/
theorem sum_path_product (m k h : ℕ) :
    (∑ π : Equiv.Perm (Fin m), pathsFrom k (permTable π).val.1*
      firstFrom h (permTable π.symm).val.1)=pivotCount m k h := by
  have inv (π : Equiv.Perm (Fin m)) : (permTable π.symm).val.1=(permTable π).val.2 :=
    Subtype.ext (congrArg Prod.fst (Diagram.inverse_table π))
  simp only [inv,pair_sum,pathsFrom_shape,firstFrom_shape,pivotCount]

theorem rank_triples_count (m k h : ℕ) :
    (∑ π : Equiv.Perm (Fin m), ∑ l : Ranks k m, ∑ r : Ranks (h+1) m,
      @ite ℕ (clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r)
        (Classical.propDecidable _) 1 0) = pivotCount m k h := by
  classical
  rw [←sum_path_product]
  apply Finset.sum_congr rfl
  intro π _
  unfold pathsFrom firstFrom
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  by_cases a:clearPath k (permTable π).val.1 l <;>
    by_cases b:firstPath h (permTable π.symm).val.1 r <;> simp [a,b]

end RankWord

namespace GeometricCut
open OMA.S_mo_510614 RankWord

/-- An order-preserving relabeling of both axes, covering exactly the
points of the target rectangle, preserves its longest-chain length. -/
theorem width_iso {m n : ℕ} (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (a b A B : ℕ) (p v : Fin m → Fin n) (hp : StrictMono p) (hv : StrictMono v)
    (eqn : ∀ i, σ (p i)=v (π i))
    (fits : ∀ i, (i.val<a ∧ (π i).val<b) ↔ ((p i).val<A ∧ (σ (p i)).val<B))
    (cover : ∀ j : Fin n, j.val<A → (σ j).val<B → ∃ i, p i=j) :
    width π a b=width σ A B := by
  classical
  let e : Fin m ↪ Fin n:=⟨p,hp.injective⟩
  apply le_antisymm
  · obtain ⟨S,inc,box,sz⟩:=attained π a b
    have inc' : IsInc σ (S.map e) := by
      intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hj
      change σ (p x)<σ (p y)
      rw [eqn,eqn]
      exact hv (inc _ hx _ hy (hp.lt_iff_lt.mp hij))
    have box' : InBox σ A B (S.map e) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hi
      exact (fits x).mp (box x hx)
    have h:=le_width inc' box'
    rwa [Finset.card_map,sz] at h
  · obtain ⟨T,inc,box,sz⟩:=attained σ A B
    let S:=Finset.univ.filter (fun i : Fin m => p i∈T)
    have mem (i : Fin m) : i∈S ↔ p i∈T := by simp [S]
    have img : S.map e=T := by
      ext j
      constructor
      · rintro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hj
        exact (mem i).mp hi
      · intro hj
        obtain ⟨i,he⟩:=cover j (box j hj).1 (box j hj).2
        exact Finset.mem_map.mpr ⟨i,(mem i).mpr (he.symm ▸ hj),he⟩
    have inc' : IsInc π S := by
      intro i hi j hj hij
      have h:=inc _ ((mem i).mp hi) _ ((mem j).mp hj) (hp hij)
      rw [eqn,eqn] at h
      exact hv.lt_iff_lt.mp h
    have box' : InBox π a b S := fun i hi => (fits i).mpr (box _ ((mem i).mp hi))
    have size:=congrArg Finset.card img
    rw [Finset.card_map,sz] at size
    exact size ▸ le_width inc' box'

/-- The first m positions of σ have exactly the same order as π. -/
def PrefixPattern {m n} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)) :=
  ∃ h : m ≤ n, ∃ v : Fin m→Fin n, StrictMono v ∧ ∀ i, σ (Fin.castLE h i)=v (π i)

theorem prefix_self {n} (π : Equiv.Perm (Fin n)) : PrefixPattern π π :=
  ⟨le_rfl,id,strictMono_id,fun _ => rfl⟩

theorem prefix_width {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)} (pat : PrefixPattern σ π) :
    width σ m n=lis π := by
  obtain ⟨h,v,hv,he⟩:=pat
  rw [←width_full π]
  symm
  apply width_iso π σ m m m n (Fin.castLE h) v (fun _ _ hij => hij) hv he
  · intro i
    exact ⟨fun _ => ⟨i.isLt,(σ _).isLt⟩,fun _ => ⟨i.isLt,(π i).isLt⟩⟩
  · intro j hj _
    exact ⟨⟨j.val,hj⟩,rfl⟩

/-- Existing prefix patterns survive adding a new last position. -/
theorem prefix_append {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (r : Fin (n+1)) : PrefixPattern (appendRank σ r) π := by
  obtain ⟨h,v,hv,he⟩:=pat
  let h' : m ≤ n+1 := Nat.le_succ_of_le h
  refine ⟨h',r.succAbove ∘ v,(Fin.strictMono_succAbove r).comp hv,?_⟩
  intro i
  change appendRank σ r (Fin.castLE h i).castSucc=r.succAbove (v (π i))
  rw [append_cast,he]

/-- Insert a last value at position r. -/
noncomputable def appendCol {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :=
  (appendRank π.symm r).symm

@[simp] theorem appendCol_at {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    appendCol π r r=Fin.last n := by
  apply (appendRank π.symm r).injective
  rw [append_last]
  exact (appendRank π.symm r).apply_symm_apply _

@[simp] theorem appendCol_old {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    appendCol π r (r.succAbove i)=(π i).castSucc := by
  apply (appendRank π.symm r).injective
  rw [append_cast,π.symm_apply_apply]
  exact (appendRank π.symm r).apply_symm_apply _

theorem lift_rank {m n} (h : m ≤ n) (r : Fin (m+1)) (i : Fin m) :
    Fin.castLE (Nat.succ_le_succ h) (r.succAbove i)=
      (Fin.castLE (Nat.succ_le_succ h) r).succAbove (Fin.castLE h i) := by
  apply Fin.ext
  change (r.succAbove i).val=_
  rw [succAbove_val,succAbove_val]
  rfl

private def extendMap {m n} (v : Fin m→Fin n) : Fin (m+1)→Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (v i).castSucc)

private theorem extendMap_mono {m n} (v : Fin m→Fin n) (hv : StrictMono v) : StrictMono (extendMap v) := by
  intro i j
  induction i using Fin.lastCases with
  | last => intro h;exact (not_lt_of_ge (Fin.le_last j) h).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => intro _;simp [extendMap,Fin.castSucc_lt_last]
    | cast j =>
      intro h
      simp only [extendMap,Fin.lastCases_castSucc,Fin.castSucc_lt_castSucc_iff]
      exact hv h

theorem prefix_col {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (r : Fin (m+1)) (h : m ≤ n) :
    PrefixPattern (appendCol σ (Fin.castLE (Nat.succ_le_succ h) r)) (appendCol π r) := by
  obtain ⟨_,v,hv,he⟩:=pat
  let H:=Nat.succ_le_succ h
  refine ⟨H,extendMap v,extendMap_mono _ hv,?_⟩
  intro i
  induction i using Fin.succAboveCases r with
  | x => simp [appendCol_at,extendMap]
  | p i =>
    rw [lift_rank h r i,appendCol_old,appendCol_old,he]
    simp [extendMap]

theorem corner_col {n a b} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (hb : b ≤ n) :
    EmptyCorner (appendCol π r) (a+1) b ↔ r.val ≤ a ∧ EmptyCorner π a b := by
  constructor
  · intro h
    have ra : r.val ≤ a := by
      by_contra hbad
      have er:=h r (by omega)
      rw [appendCol_at] at er
      change n<b at er
      omega
    refine ⟨ra,?_⟩
    intro i hi
    have e:r.succAbove i=i.succ:=Fin.succAbove_of_le_castSucc _ _ (by change r.val ≤ i.val;omega)
    have l : a+1 ≤ (r.succAbove i).val := by rw [e];exact Nat.succ_le_succ hi
    simpa only [appendCol_old,Fin.val_castSucc] using h _ l
  · rintro ⟨ra,old⟩ i hi
    induction i using Fin.succAboveCases r with
    | x => omega
    | p i =>
      rw [appendCol_old,Fin.val_castSucc]
      apply old
      rw [succAbove_val] at hi
      dsimp [raiseAt] at hi
      split at hi <;> omega

theorem box_col {n a b} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (ra : r.val ≤ a) (hb : b ≤ n) :
    width (appendCol π r) (a+1) b=width π a b := by
  symm
  apply width_iso π (appendCol π r) a b (a+1) b r.succAbove Fin.castSucc
    (Fin.strictMono_succAbove _) (fun _ _ h => h) (appendCol_old π r)
  · intro i
    rw [appendCol_old,Fin.val_castSucc,succAbove_val]
    dsimp [raiseAt]
    split_ifs <;> omega
  · intro j hj hv
    induction j using Fin.succAboveCases r with
    | x => rw [appendCol_at] at hv;change n<b at hv;omega
    | p i => exact ⟨i,rfl⟩

end GeometricCut

namespace GeometricCut
open RankWord

/-- Number of positions after k consecutive insertions. The recursion
keeps the type of the remaining permutation unchanged at each step. -/
def total : ℕ → ℕ → ℕ
  | 0,m => m
  | k+1,m => total k (m+1)

theorem total_eq (k m : ℕ) : total k m=m+k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [total,ih];omega

theorem total_ge (k m : ℕ) : m ≤ total k m := by rw [total_eq];omega

noncomputable def rowsRun : (k : ℕ) → {m : ℕ} → Equiv.Perm (Fin m) → Ranks k m → Equiv.Perm (Fin (total k m))
  | 0,_,π,_ => π
  | k+1,_,π,z => rowsRun k (appendRank π z.1) z.2

noncomputable def colsRun : (j : ℕ) → {a n : ℕ} → a ≤ n → Equiv.Perm (Fin n) →
    Ranks j a → Equiv.Perm (Fin (total j n))
  | 0,_,_,_,π,_ => π
  | j+1,_,_,ha,π,z => colsRun j (Nat.succ_le_succ ha)
      (appendCol π (Fin.castLE (Nat.succ_le_succ ha) z.1)) z.2

theorem rows_inj (k m : ℕ) : Function.Injective
    (fun z : Equiv.Perm (Fin m) × Ranks k m => rowsRun k z.1 z.2) := by
  induction k generalizing m with
  | zero => rintro ⟨p,⟨⟩⟩ ⟨q,⟨⟩⟩ h;exact Prod.ext h rfl
  | succ k ih =>
    rintro ⟨p,⟨r,u⟩⟩ ⟨q,⟨s,v⟩⟩ h
    have e : (appendRank p r,u)=(appendRank q s,v) := ih (m+1) h
    obtain ⟨pq,rs⟩:=append_inj (congrArg Prod.fst e)
    have tail : u=v := (Prod.mk.inj e).2
    exact Prod.ext pq (Prod.ext rs tail)

theorem rows_surj (k m : ℕ) : Function.Surjective
    (fun z : Equiv.Perm (Fin m) × Ranks k m => rowsRun k z.1 z.2) := by
  induction k generalizing m with
  | zero => intro π;exact ⟨(π,()),rfl⟩
  | succ k ih =>
    intro π
    obtain ⟨⟨σ,v⟩,eqn⟩:=ih (m+1) π
    obtain ⟨⟨ρ,r⟩,he⟩:=(appendEquiv m).surjective σ
    refine ⟨(ρ,(r,v)),?_⟩
    change appendRank ρ r=σ at he
    change rowsRun k (appendRank ρ r) v=π
    rw [he]
    exact eqn

theorem col_inj {n} {π σ : Equiv.Perm (Fin n)} {r s : Fin (n+1)} (h : appendCol π r=appendCol σ s) :
    π=σ ∧ r=s := by
  have e : appendRank π.symm r=appendRank σ.symm s := congrArg Equiv.symm h
  obtain ⟨hp,hr⟩:=append_inj e
  exact ⟨congrArg Equiv.symm hp,hr⟩

theorem col_surj {n} (τ : Equiv.Perm (Fin (n+1))) :
    ∃ (π : Equiv.Perm (Fin n)) (r : Fin (n+1)), appendCol π r=τ := by
  obtain ⟨⟨p,r⟩,h⟩:=(appendEquiv n).surjective τ.symm
  exact ⟨p.symm,r,congrArg Equiv.symm h⟩

theorem cols_inj (j a n : ℕ) (ha : a ≤ n) : Function.Injective
    (fun z : Equiv.Perm (Fin n) × Ranks j a => colsRun j ha z.1 z.2) := by
  induction j generalizing a n with
  | zero => rintro ⟨p,⟨⟩⟩ ⟨q,⟨⟩⟩ h;exact Prod.ext h rfl
  | succ j ih =>
    rintro ⟨p,⟨r,u⟩⟩ ⟨q,⟨s,v⟩⟩ h
    let H:=Nat.succ_le_succ ha
    have e : (appendCol p (Fin.castLE H r),u)=(appendCol q (Fin.castLE H s),v) := ih _ _ H h
    obtain ⟨pq,rs⟩:=col_inj (congrArg Prod.fst e)
    have eqr : r=s := Fin.ext (congrArg (fun v : Fin (n+1) => v.val) rs)
    have tail : u=v := (Prod.mk.inj e).2
    exact Prod.ext pq (Prod.ext eqr tail)

theorem cols_corner (j : ℕ) {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) (π : Equiv.Perm (Fin n))
    (z : Ranks j a) (base : EmptyCorner π a b) :
    EmptyCorner (colsRun j ha π z) (total j a) b := by
  induction j generalizing a n with
  | zero => exact base
  | succ j ih =>
    apply ih (Nat.succ_le_succ ha) (Nat.le_succ_of_le hb)
    apply (corner_col _ _ hb).mpr
    exact ⟨Nat.le_of_lt_succ z.1.isLt,base⟩

theorem cols_decode (j : ℕ) {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (τ : Equiv.Perm (Fin (total j n))) (blank : EmptyCorner τ (total j a) b) :
    ∃ (π : Equiv.Perm (Fin n)) (z : Ranks j a), colsRun j ha π z=τ ∧ EmptyCorner π a b := by
  induction j generalizing a n with
  | zero => exact ⟨τ,(),rfl,blank⟩
  | succ j ih =>
    let H:=Nat.succ_le_succ ha
    obtain ⟨σ,u,he,c⟩:=ih H (Nat.le_succ_of_le hb) τ blank
    obtain ⟨π,r,eqn⟩:=col_surj σ
    rw [←eqn] at c he
    obtain ⟨hr,old⟩:=(corner_col π r hb).mp c
    let s : Fin (a+1):=⟨r.val,Nat.lt_succ_of_le hr⟩
    have same : Fin.castLE H s=r := Fin.ext rfl
    refine ⟨π,(s,u),?_,old⟩
    change colsRun j H (appendCol π (Fin.castLE H s)) u=τ
    rw [same]
    exact he

abbrev Triples (m k j : ℕ) := (Equiv.Perm (Fin m) × Ranks k m) × Ranks j m
abbrev Corners (n a b : ℕ) := {π : Equiv.Perm (Fin n) // EmptyCorner π a b}

noncomputable instance cornerFinite (n a b : ℕ) : Fintype (Corners n a b) := by
  classical
  unfold Corners
  infer_instance

noncomputable def assemble (m k j : ℕ) (z : Triples m k j) :
    Corners (total j (total k m)) (total j m) (total k m) :=
  let p:=rowsRun k z.1.1 z.1.2
  ⟨colsRun j (total_ge k m) p z.2,cols_corner j (total_ge k m) le_rfl p z.2 (fun i _ => (p i).isLt)⟩

noncomputable def assemblyEquiv (m k j : ℕ) :
    Triples m k j ≃ Corners (total j (total k m)) (total j m) (total k m) :=
  Equiv.ofBijective (assemble m k j) ⟨by
    rintro ⟨⟨p,l⟩,r⟩ ⟨⟨q,u⟩,v⟩ h
    have e : (rowsRun k p l,r)=(rowsRun k q u,v) :=
      cols_inj j m _ (total_ge k m) (congrArg Subtype.val h)
    have tail : r=v := (Prod.mk.inj e).2
    exact Prod.ext (rows_inj k m (congrArg Prod.fst e)) tail,by
    rintro ⟨τ,blank⟩
    obtain ⟨α,r,he,_⟩:=cols_decode j (total_ge k m) le_rfl τ blank
    obtain ⟨⟨π,l⟩,hl⟩:=rows_surj k m α
    refine ⟨((π,l),r),Subtype.ext ?_⟩
    change colsRun j (total_ge k m) (rowsRun k π l) r=τ
    change rowsRun k π l=α at hl
    rw [hl,he]⟩

end GeometricCut

namespace GeometricCut
open OMA.S_mo_510614 RankWord

theorem lis_inverse {n} (π : Equiv.Perm (Fin n)) : lis π.symm=lis π := by
  have eqn : (raw (permWord π.symm)).1=(raw (permWord π)).2 := congrArg Prod.fst (Diagram.inverse_table π)
  rw [←permWord_row π.symm,←permWord_row π,eqn]
  exact ((raw_valid (permWord π)).2.2.2.2 0).symm

theorem state_append {m} (π : Equiv.Perm (Fin m)) (r : Fin (m+1)) :
    (permTable (appendRank π r)).val.1=nextWord (permTable π).val.1 r := by
  rw [table_append]
  rfl

theorem lis_append {m} (π : Equiv.Perm (Fin m)) (r : Fin (m+1)) :
    lis (appendRank π r)=lis π+(if rowLabel (permTable π).val.1 r=0 then 1 else 0) := by
  let w:=(permTable π).val.1
  have e:=(insert_spec w.val r.val (w.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)).counts 0
  have old : w.val.count 0=lis π := permWord_row π
  have new : (permTable (appendRank π r)).val.1.val.count 0=lis (appendRank π r) := permWord_row _
  rw [state_append] at new
  change (RankWord.insert w.val r.val).1.count 0=_ at new
  rw [←new,e,old]
  change lis π+(if 0=rowLabel w r then 1 else 0)=lis π+(if rowLabel w r=0 then 1 else 0)
  by_cases h:rowLabel w r=0
  · simp [h]
  · simp [h,Ne.symm h]

theorem rows_mono (k : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks k m) :
    lis π ≤ lis (rowsRun k π z) := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans _ (ih (appendRank π z.1) z.2)
    rw [lis_append]
    omega

theorem clear_iff (k : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks k m) :
    clearPath k (permTable π).val.1 z ↔ lis (rowsRun k π z)=lis π := by
  induction k generalizing m with
  | zero => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | succ k ih =>
    let π':=appendRank π z.1
    have low:=rows_mono k π' z.2
    have base:=lis_append π z.1
    change lis π'= _ at base
    change (rowLabel (permTable π).val.1 z.1≠0 ∧ clearPath k _ z.2) ↔ lis (rowsRun k π' z.2)=lis π
    rw [←state_append π z.1,ih π' z.2]
    by_cases he:rowLabel (permTable π).val.1 z.1=0 <;> simp only [he,if_true,if_false] at base ⊢ <;> omega

theorem first_iff (h : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks (h+1) m) :
    firstPath h (permTable π).val.1 z ↔ lis (appendRank π z.1)=lis π+1 ∧
      lis (rowsRun (h+1) π z)=lis (appendRank π z.1) := by
  rw [firstPath,←state_append π z.1,clear_iff]
  have mid : rowLabel (permTable π).val.1 z.1=0 ↔ lis (appendRank π z.1)=lis π+1 := by
    rw [lis_append]
    by_cases he:rowLabel (permTable π).val.1 z.1=0 <;> simp [he]
  exact and_congr mid Iff.rfl

theorem prefix_rows (k : ℕ) {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (z : Ranks k n) : PrefixPattern (rowsRun k σ z) π := by
  induction k generalizing n with
  | zero => exact pat
  | succ k ih => exact ih (prefix_append pat z.1) z.2

theorem prefix_cols (j : ℕ) {m n} (ha : m ≤ n) {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (z : Ranks j m) :
    PrefixPattern (colsRun j ha σ z) (rowsRun j π.symm z).symm := by
  induction j generalizing m n with
  | zero => exact pat
  | succ j ih => exact ih (Nat.succ_le_succ ha) (prefix_col pat z.1 ha) z.2

theorem box_cols (j : ℕ) {a n x b} (ha : a ≤ n) (ax : a ≤ x) (hb : b ≤ n)
    (π : Equiv.Perm (Fin n)) (z : Ranks j a) :
    width (colsRun j ha π z) (total j x) b=width π x b := by
  induction j generalizing a n x with
  | zero => rfl
  | succ j ih =>
    let H:=Nat.succ_le_succ ha
    let r:=Fin.castLE H z.1
    change width (colsRun j H (appendCol π r) z.2) (total j (x+1)) b=_
    rw [ih H (Nat.succ_le_succ ax) (Nat.le_succ_of_le hb)]
    exact box_col π r ((Nat.le_of_lt_succ z.1.isLt).trans ax) hb

theorem assembled_pivot (m k h : ℕ) (π : Equiv.Perm (Fin m)) (l : Ranks k m) (r : Ranks (h+1) m) :
    Pivot (assemble m k (h+1) ((π,l),r)).val (total (h+1) m) (total k m) ↔
      clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r := by
  let B:=total k m
  let H:m ≤ B:=total_ge k m
  let α:=rowsRun k π l
  let τ:=colsRun (h+1) H α r
  let A:=total (h+1) m
  let N:=total (h+1) B
  have pat : PrefixPattern α π := prefix_rows k (prefix_self π) l
  have core : width τ A B=lis π := (box_cols (h+1) H (le_refl m) (le_refl B) α r).trans (prefix_width pat)
  have low : width τ N B=lis α := (box_cols (h+1) H H (le_refl B) α r).trans (width_full α)
  have full : width τ A N=lis (rowsRun (h+1) π.symm r) :=
    (prefix_width (prefix_cols (h+1) H pat r)).trans (lis_inverse _)
  let H':=Nat.succ_le_succ H
  let α':=appendCol α (Fin.castLE H' r.1)
  have mid : width τ A (B+1)=lis (appendRank π.symm r.1) := by
    change width (colsRun h H' α' r.2) (total h (m+1)) (B+1)=_
    rw [box_cols h H' (le_refl _) (le_refl (B+1))]
    exact (prefix_width (prefix_col pat r.1 H)).trans (lis_inverse _)
  have blank : EmptyCorner τ A B := (assemble m k (h+1) ((π,l),r)).property
  change (EmptyCorner τ A B ∧ width τ A (B+1)=width τ A B+1 ∧ width τ A N=width τ A (B+1) ∧
    width τ N B=width τ A B) ↔ _
  rw [core,low,full,mid,clear_iff,first_iff,lis_inverse π]
  change (_ ∧ _ ∧ _ ∧ lis α=lis π) ↔ (lis α=lis π ∧ _ ∧ _)
  tauto

end GeometricCut

namespace GeometricCut
open RankWord
open scoped BigOperators

private theorem sum_corners (n a b : ℕ) :
    cellCount n a b=∑ τ : Corners n a b,
      @ite ℕ (Pivot τ.val a b) (Classical.propDecidable _) 1 0 := by
  classical
  let I (π : Equiv.Perm (Fin n)) := if Pivot π a b then (1:ℕ) else 0
  have start : cellCount n a b=∑ π, I π := by simp [cellCount,I,Finset.sum_boole]
  rw [start]
  have term (π : Equiv.Perm (Fin n)) : I π=(if EmptyCorner π a b then I π else 0) := by
    by_cases h:EmptyCorner π a b
    · simp [h]
    · simp [h,I,show ¬Pivot π a b from fun p => h p.1]
  calc
    _ = ∑ π, if EmptyCorner π a b then I π else 0 := Finset.sum_congr rfl (fun π _ => term π)
    _ = _ := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro π;simp) I

theorem single_pivot_count : cellFormula := by
  classical
  intro m k h
  let j:=h+1
  let n:=total j (total k m)
  let a:=total j m
  let b:=total k m
  let f (τ : Corners n a b) := if Pivot τ.val a b then (1:ℕ) else 0
  let e:=assemblyEquiv m k j
  have term (π : Equiv.Perm (Fin m)) (l : Ranks k m) (r : Ranks (h+1) m) :
      f (e ((π,l),r))=
        if clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r then 1 else 0 := by
    let P:=Pivot (assemble m k j ((π,l),r)).val a b
    let Q:=clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r
    have eqn : P ↔ Q := assembled_pivot m k h π l r
    change (if P then 1 else 0)=(if Q then 1 else 0)
    by_cases hp:P
    · simp [hp,eqn.mp hp]
    · simp [hp,mt eqn.mpr hp]
  have equality : cellCount n a b=pivotCount m k h := by
    change cellCount n a b=pivotCount m k h
    rw [sum_corners]
    change (∑ τ : Corners n a b, f τ)=_
    rw [←e.sum_comp f]
    rw [←rank_triples_count m k h]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    by_cases Q:clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r <;>
      simpa only [Q,if_true,if_false] using term π l r
  simpa only [n,a,b,j,total_eq,Nat.add_assoc] using equality

end GeometricCut

end OMA.LISFinitePivot

theorem OMA.LISFinitePivot.finite_data : OMA.LISFiniteGrowthData.H1 :=
  OMA.LISFinitePivot.RankWord.finite_witness
    (OMA.LISFinitePivot.GeometricCut.integer_of_cells OMA.LISFinitePivot.GeometricCut.single_pivot_count)

/-!
# The smallest LIS start from the classical Ulam mean law

Monge's two-end inequality implies discrete concavity of the expected
longest increasing subsequence length. A forward secant over a short
relative window turns the Ulam mean law into the one-step growth law.
The finite pivot identity and its earlier analytic reduction then give
the complete pointwise law of the smallest first value.
-/
namespace OMA.LISFinitePivot

namespace LISPivot
open Real
theorem scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
end LISPivot

namespace RankWord
open Real Filter Set LISPivot
open scoped Topology BigOperators
theorem spike_nonneg {n} (s : Shape n) : 0 ≤ spike s := kernel_nonneg _ _

theorem top_square_sum {n} (f : Shape (n+1)→ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ s : Shape n, f (top s)) ≤ ∑ t : Shape (n+1), f t := by
  let e : Shape n ↪ Shape (n+1) := ⟨top,top_inj⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
    (f:=f) (fun t _ _ => hf t)
  rw [Finset.sum_map] at h
  exact h



theorem normalized_second (n : ℕ) :
    avg (fun s : Shape n => (scale (n+1)*spike s)^2) ≤ 1 := by
  unfold avg
  simp only [spike_sq_point]
  have h:=top_square_sum (fun t : Shape (n+1) => mu t) mu_nonneg
  rw [mu_sum] at h
  exact h

theorem avg_nonneg {n} {f : Shape n→ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg f :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (mu_nonneg s) (h s))

theorem avg_mono {n} {f g : Shape n→ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (mu_nonneg s))

theorem avg_const {n} (a : ℝ) : avg (fun _ : Shape n => a)=a := by
  simp [avg,←Finset.sum_mul,mu_sum]

theorem avg_const_mul {n} (a : ℝ) (f : Shape n→ℝ) : avg (fun s => a*f s)=a*avg f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem avg_cs {n} (f g : Shape n→ℝ) :
    avg (fun s => f s*g s)^2 ≤ avg (fun s => f s^2)*avg (fun s => g s^2) := by
  let F s := sqrt (mu s)*f s
  let G s := sqrt (mu s)*g s
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  have p (s) : F s*G s=mu s*(f s*g s) := by
    dsimp [F,G]
    nlinarith only [show (sqrt (mu s))^2 * (f s*g s)=mu s*(f s*g s) by rw [Real.sq_sqrt (mu_nonneg s)]]
  have pf (s) : F s^2=mu s*f s^2 := by rw [show F s=sqrt (mu s)*f s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
  have pg (s) : G s^2=mu s*g s^2 := by rw [show G s=sqrt (mu s)*g s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
  simpa only [p,pf,pg,avg] using cs

theorem avg_sq {n} (f : Shape n→ℝ) : avg f^2 ≤ avg (fun s => f s^2) := by
  simpa only [mul_one,one_pow,avg_const] using avg_cs f (fun _ => 1)

theorem spike_cap (n : ℕ) : avg (@spike n) ≤ 1/scale (n+1) := by
  have hn:=scale_pos (Nat.zero_lt_succ n)
  have a:=(avg_sq (fun s : Shape n => scale (n+1)*spike s)).trans (normalized_second n)
  rw [avg_const_mul] at a
  apply (le_div_iff₀ hn).mpr
  nlinarith
end RankWord

namespace RankWord

theorem longest_mono_threshold (w : List ℕ) : Monotone (longest w) := by
  intro s t hst
  obtain ⟨u,hu,hp,hb,he⟩ := longest_attained w s
  exact le_longest ⟨u,hu,hp,fun x hx => (hb x hx).trans_le hst,he⟩

/-- The change in the length profile caused by inserting the oldest letter. -/
noncomputable def oldGain (w : List ℕ) (a t : ℕ) : ℕ := longest (w++[a]) t - longest w t

theorem oldGain_spec (w : List ℕ) (a : ℕ) :
    (∀ t, longest (w++[a]) t=longest w t+oldGain w a t) ∧
    (∀ t, oldGain w a t≤1) ∧ Monotone (oldGain w a) := by
  induction w with
  | nil =>
    have emp (t : ℕ) : longest [] t=0 := by rw [longest_counts];rfl
    have single (t : ℕ) : oldGain [] a t=if a<t then 1 else 0 := by
      simp [oldGain,longest_step,emp]
    refine ⟨fun t => ?_,fun t => ?_,?_⟩
    · simp [single,longest_step,emp]
    · rw [single];split <;> omega
    · intro s t hst
      rw [single,single]
      split_ifs <;> omega
  | cons x w ih =>
    obtain ⟨he,hb,hm⟩ := ih
    let g:=oldGain w a
    have grew (t : ℕ) : longest (x::(w++[a])) t =
        longest (x::w) t + (if x<t ∧ longest w t≤longest w x then g x else g t) := by
      simp only [longest_step,he,show oldGain w a=g from rfl]
      by_cases ht:x<t
      · have hw:=longest_mono_threshold w ht.le
        have h1:=hb t
        have h2:=hb x
        have h3:=hm ht.le
        change g t≤1 at h1
        change g x≤1 at h2
        change g x≤g t at h3
        split_ifs <;> omega
      · simp [ht]
    have gain (t : ℕ) : oldGain (x::w) a t =
        if x<t ∧ longest w t≤longest w x then g x else g t := by
      unfold oldGain
      simp only [List.cons_append,grew,Nat.add_sub_cancel_left]
    refine ⟨fun t => ?_,fun t => ?_,?_⟩
    · rw [gain]
      exact grew t
    · rw [gain]
      split <;> apply hb
    · intro s t hst
      rw [gain,gain]
      have hw:=longest_mono_threshold w hst
      have hst':g s≤g t:=hm hst
      split_ifs with hs ht ht
      · exact le_rfl
      · exact hm (by omega : x≤t)
      · by_cases h:s≤x
        · exact hm h
        · exfalso
          exact hs ⟨by omega,hw.trans ht.2⟩
      · exact hst'

/-- The two-end Monge inequality for the longest increasing subsequence. -/
theorem longest_end_monge (w : List ℕ) (old newest t : ℕ) :
    longest (newest::(w++[old])) t + longest w t ≤
      longest (newest::w) t + longest (w++[old]) t := by
  obtain ⟨he,_,hm⟩:=oldGain_spec w old
  rw [longest_step,longest_step,he,he]
  by_cases h:newest<t
  · have hle:=hm h.le
    simp only [if_pos h]
    omega
  · simp only [if_neg h]
    omega

end RankWord

namespace RankWord
open OMA.S_mo_510614
open scoped BigOperators

/-- Insertion at the first time instead of the last one. -/
noncomputable def prependRank {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1) → Fin (n+1) := Fin.cons r (fun i => r.succAbove (π i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [f,Fin.ne_succAbove]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [f,Fin.succAbove_ne]
      | succ j =>
        intro he
        have h : r.succAbove (π i)=r.succAbove (π j) := he
        rw [π.injective ((Fin.strictMono_succAbove r).injective h)]))

@[simp] theorem prepend_zero {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    prependRank π r 0=r := rfl

@[simp] theorem prepend_succ {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    prependRank π r i.succ=r.succAbove (π i) := rfl

theorem prepend_inj {n} {π σ : Equiv.Perm (Fin n)} {r u : Fin (n+1)}
    (he : prependRank π r=prependRank σ u) : π=σ ∧ r=u := by
  have eqn:=DFunLike.congr_fun he 0
  simp only [prepend_zero] at eqn
  subst u
  refine ⟨Equiv.ext fun i => (Fin.strictMono_succAbove r).injective ?_,rfl⟩
  exact DFunLike.congr_fun he i.succ

noncomputable def prependEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n+1) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun z => prependRank z.1 z.2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Prod.ext (prepend_inj h).1 (prepend_inj h).2,by
      simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ]
      exact Nat.mul_comm _ _⟩)

theorem word_prepend {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    permWord (prependRank π r)=(permWord π).map (raiseAt r.val)++[r.val] := by
  simp [permWord,List.finRange_succ,List.map_reverse,List.map_map,Function.comp_def,succAbove_val]

noncomputable def wordScore (w : List ℕ) : ℝ := (raw w).1.count 0

def OrderInvariant (f : List ℕ→ℝ) := ∀ w (p : ℕ→ℕ), StrictMono p → f (w.map p)=f w

theorem invariant_score : OrderInvariant wordScore :=
  fun w _ hp => by simp only [wordScore,raw_map_strict w hp]

theorem invariant_drop {f : List ℕ→ℝ} (hf : OrderInvariant f) :
    OrderInvariant (fun w => f w.dropLast) :=
  fun w p hp => by simpa only [List.map_dropLast] using hf w.dropLast p hp

noncomputable def wordAvg (n : ℕ) (f : List ℕ→ℝ) :=
  (∑ π : Equiv.Perm (Fin n), f (permWord π))/(n.factorial:ℝ)

theorem wordAvg_unary (n : ℕ) {f g : List ℕ→ℝ}
    (e : Equiv.Perm (Fin n) × Fin (n+1) ≃ Equiv.Perm (Fin (n+1)))
    (he : ∀ π r, f (permWord (e (π,r)))=g (permWord π)) :
    wordAvg (n+1) f=wordAvg n g := by
  unfold wordAvg
  rw [←e.sum_comp (fun π => f (permWord π)),Fintype.sum_prod_type]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn:(n:ℝ)+1≠0:=by positivity
  field_simp

theorem wordAvg_tail (n : ℕ) {f : List ℕ→ℝ} (hf : OrderInvariant f) :
    wordAvg (n+1) (fun w => f w.tail)=wordAvg n f := by
  apply wordAvg_unary n (appendEquiv n)
  intro π r
  change f (permWord (appendRank π r)).tail=_
  rw [word_append,List.tail_cons,hf _ _ (raiseAt_strict _)]

theorem wordAvg_drop (n : ℕ) {f : List ℕ→ℝ} (hf : OrderInvariant f) :
    wordAvg (n+1) (fun w => f w.dropLast)=wordAvg n f := by
  apply wordAvg_unary n (prependEquiv n)
  intro π r
  change f (permWord (prependRank π r)).dropLast=_
  rw [word_prepend,List.dropLast_concat,hf _ _ (raiseAt_strict _)]

theorem wordAvg_add (n : ℕ) (f g : List ℕ→ℝ) :
    wordAvg n (fun w => f w+g w)=wordAvg n f+wordAvg n g := by
  simp only [wordAvg,Finset.sum_add_distrib,add_div]

theorem wordAvg_lis (n : ℕ) : wordAvg n wordScore=meanWidth n := by
  simp only [wordAvg,wordScore,meanWidth,permWord_row]

theorem score_ends {w : List ℕ} (h : 2≤w.length) :
    wordScore w + wordScore w.tail.dropLast ≤ wordScore w.tail + wordScore w.dropLast := by
  obtain _|⟨x,v⟩:=w
  · simp at h
  have hv:v≠[]:=by intro he;simp [he] at h
  let u:=v.dropLast
  let y:=v.getLast hv
  have decomp:u++[y]=v:=List.dropLast_append_getLast hv
  let t:=(x::v).sum+1
  have hall (z : ℕ) (hz:z∈x::v) : z<t := Nat.lt_succ_of_le (List.le_sum_of_mem hz)
  have hu : u.Sublist v := List.dropLast_sublist v
  have h1:=full_row (w:=x::v) (t:=t) hall
  have h2:=full_row (w:=u) (t:=t) (fun z hz => hall z (List.mem_cons_of_mem _ (hu.subset hz)))
  have h3:=full_row (w:=v) (t:=t) (fun z hz => hall z (List.mem_cons_of_mem _ hz))
  have h4:=full_row (w:=x::u) (t:=t) (fun z hz => hall z ((hu.cons_cons x).subset hz))
  have bound:=longest_end_monge u y x t
  rw [decomp,h1,h2,h3,h4] at bound
  simp only [List.tail_cons,List.dropLast_cons_of_ne_nil hv,wordScore]
  rw [Nat.add_comm (List.count 0 (raw (x::u)).1) _] at bound
  exact_mod_cast bound

/-- Monge's inequality plus exact uniformity under either endpoint deletion. -/
theorem mean_increment_decreasing (n : ℕ) :
    meanWidth (n+2)-meanWidth (n+1) ≤ meanWidth (n+1)-meanWidth n := by
  let f:=wordScore
  have M : wordAvg (n+2) (fun w => f w+f w.tail.dropLast) ≤
      wordAvg (n+2) (fun w => f w.tail+f w.dropLast) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro π _
    apply score_ends
    simp [permWord]
  rw [wordAvg_add (n+2) f (fun w => f w.tail.dropLast),
    wordAvg_add (n+2) (fun w => f w.tail) (fun w => f w.dropLast),
    wordAvg_tail (n+1) (invariant_drop invariant_score),wordAvg_drop n invariant_score,
    wordAvg_tail (n+1) invariant_score,wordAvg_drop (n+1) invariant_score] at M
  simpa only [f,wordAvg_lis] using (show wordAvg (n+2) f-wordAvg (n+1) f≤
    wordAvg (n+1) f-wordAvg n f by linarith)

end RankWord

namespace RankWord
open Real Filter LISPivot
open scoped Topology BigOperators

theorem mean_secant (n k : ℕ) :
    meanWidth (n+k)-meanWidth n ≤ (k:ℝ)*(meanWidth (n+1)-meanWidth n) := by
  have anti : Antitone (fun j => meanWidth (j+1)-meanWidth j) :=
    antitone_nat_of_succ_le mean_increment_decreasing
  induction k with
  | zero => simp
  | succ k ih =>
    have H:=anti (Nat.le_add_right n k)
    dsimp at H
    rw [Nat.cast_succ,add_mul,one_mul,Nat.add_succ]
    linarith

theorem floor_linear_ratio {e : ℝ} (he : 0≤e) :
    Tendsto (fun n : ℕ => (⌊e*((n+1:ℕ):ℝ)⌋₊:ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 e) := by
  have inv : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have low : Tendsto (fun n : ℕ => e-(((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 e) := by
    simpa using (tendsto_const_nhds (x:=e)).sub inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
  · intro n
    have hn:0<((n+1:ℕ):ℝ):=by positivity
    have hf:=Nat.lt_floor_add_one (e*((n+1:ℕ):ℝ))
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,inv_mul_cancel₀ hn.ne']
    linarith
  · intro n
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg he (by positivity)))

theorem secant_asymptotic {E : ℕ→ℝ}
    (law : Tendsto (fun n => E n/scale (n+1)) atTop (𝓝 2)) {e : ℝ} (he : 0<e) :
    let h (n : ℕ) := ⌊e*((n+1:ℕ):ℝ)⌋₊
    Tendsto (fun n => ((E (n+h n)-E n)/scale (n+1))/((h n:ℝ)/((n+1:ℕ):ℝ)))
      atTop (𝓝 (2/(Real.sqrt (1+e)+1))) := by
  intro h
  let u (n : ℕ):=n+h n
  have hup:Tendsto u atTop atTop:=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (h n)) tendsto_id
  have frac : Tendsto (fun n => (h n:ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 e) := floor_linear_ratio he.le
  have r : Tendsto (fun n => scale (u n+1)/scale (n+1)) atTop (𝓝 (Real.sqrt (1+e))) := by
    apply ((tendsto_const_nhds (x:=(1:ℝ))).add frac).sqrt.congr
    intro n
    rw [scale,scale,←Real.sqrt_div (by positivity)]
    congr 1
    have hn : ((n+1:ℕ):ℝ)≠0:=by positivity
    dsimp [u]
    push_cast at *
    field_simp
    <;> ring
  have upper : Tendsto (fun n => E (u n)/scale (n+1)) atTop (𝓝 (2*Real.sqrt (1+e))) := by
    apply ((law.comp hup).mul r).congr
    intro n
    have hs : scale (u n+1)≠0:=(scale_pos (Nat.succ_pos _)).ne'
    dsimp only [Function.comp_apply]
    field_simp
  have limit:=((upper.sub law).div frac he.ne')
  have hs : 0≤Real.sqrt (1+e):=Real.sqrt_nonneg _
  have hsq:=Real.sq_sqrt (show 0≤1+e by linarith)
  have reduced : (2*Real.sqrt (1+e)-2)/e=2/(Real.sqrt (1+e)+1) := by
    field_simp [he.ne',show Real.sqrt (1+e)+1≠0 by positivity]
    nlinarith
  rw [reduced] at limit
  apply limit.congr
  intro n
  change (E (u n)/scale (n+1)-E n/scale (n+1))/_ = ((E (u n)-E n)/scale (n+1))/_
  exact congrArg (fun z : ℝ => z/((h n:ℝ)/((n+1:ℕ):ℝ))) (sub_div (E (u n)) (E n) (scale (n+1))).symm

/-- A short secant converts Ulam's mean shape law into the first-row growth law. -/
theorem growth_of_mean_law
    (law : Tendsto (fun n => meanWidth n/scale (n+1)) atTop (𝓝 2)) :
    Tendsto (fun n => scale (n+1)*(meanWidth (n+1)-meanWidth n)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let e:=1-a
    have he:0<e:=sub_pos.mpr ha
    have hs : 0≤Real.sqrt (1+e):=Real.sqrt_nonneg _
    have hsq:=Real.sq_sqrt (show 0≤1+e by linarith)
    have leq : Real.sqrt (1+e)≤1+e:=by nlinarith [sq_nonneg (Real.sqrt (1+e)-1)]
    have above : a<2/(Real.sqrt (1+e)+1):=by
      apply (lt_div_iff₀ (by positivity)).mpr
      by_cases h:0≤a
      · have hprod:=mul_le_mul_of_nonneg_left (add_le_add_right leq 1) h
        dsimp [e] at *
        nlinarith [sq_nonneg (a-1)]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hs]
    let k (n : ℕ):=⌊e*((n+1:ℕ):ℝ)⌋₊
    have near:=(secant_asymptotic law he).eventually (lt_mem_nhds above)
    have pos:=(floor_linear_ratio he.le).eventually (lt_mem_nhds he)
    filter_upwards [near,pos] with n hn hk
    change a<((meanWidth (n+k n)-meanWidth n)/scale (n+1))/((k n:ℝ)/((n+1:ℕ):ℝ)) at hn
    change 0<(k n:ℝ)/((n+1:ℕ):ℝ) at hk
    apply hn.trans_le
    apply (div_le_iff₀ hk).mpr
    have hp:=scale_pos (Nat.succ_pos n)
    apply (div_le_iff₀ hp).mpr
    apply (mean_secant n (k n)).trans_eq
    rw [←scale_sq (n+1)]
    field_simp [hp.ne']
  · intro b hb
    apply Eventually.of_forall
    intro n
    apply lt_of_le_of_lt _ hb
    have H:=spike_cap n
    rw [←mean_increment] at H
    have hp:=scale_pos (Nat.succ_pos n)
    simpa only [mul_comm (scale (n+1))] using (le_div_iff₀ hp).mp H

end RankWord

namespace RankWord
open Real Filter LISPivot
open scoped Topology

theorem mean_mono : Monotone meanWidth := by
  apply monotone_nat_of_le_succ
  intro n
  have h:=avg_nonneg (n:=n) (fun s => spike_nonneg s)
  rw [←mean_increment] at h
  linarith

theorem mean_upper (n : ℕ) : meanWidth n ≤ 2*scale n := by
  induction n with
  | zero =>
    have hnil (σ : Equiv.Perm (Fin 0)) : OMA.S_mo_510614.lis σ=0 := by
      rw [←permWord_row]
      simp [permWord,raw]
    simp [meanWidth,hnil,scale]
  | succ n ih =>
    have h:=spike_cap n
    rw [←mean_increment] at h
    have hp:=scale_pos (Nat.succ_pos n)
    have hn:=scale_nonneg n
    have a:=scale_sq n
    have b:=scale_sq (n+1)
    push_cast at b
    have leq:scale n ≤ scale (n+1):=by nlinarith
    have diff:(scale (n+1)-scale n)*(scale (n+1)+scale n)=1:=by nlinarith
    have inc:1/scale (n+1)  ≤  2*(scale (n+1)-scale n):=by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr leq) (sub_nonneg.mpr leq)]
    linarith

theorem mean_overshoot (n m : ℕ) :
    meanWidth m  ≤  meanWidth n+max ((m:ℝ)-n) 0/scale (n+1) := by
  have hp:=scale_pos (Nat.succ_pos n)
  by_cases h:m ≤ n
  · have leq: (m:ℝ) ≤ n:=by exact_mod_cast h
    simpa [max_eq_right (sub_nonpos.mpr leq)] using mean_mono h
  · let k:=m-n
    have add:n+k=m:=by dsimp [k];omega
    have sec:=mean_secant n k
    rw [add] at sec
    have bound:=spike_cap n
    rw [←mean_increment] at bound
    have hreal:(n:ℝ) ≤ m:=by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
    have kreal:(k:ℝ)=(m:ℝ)-n:=by simp [k,Nat.cast_sub (Nat.le_of_lt (lt_of_not_ge h))]
    have e:=mul_le_mul_of_nonneg_left bound (show 0 ≤ (k:ℝ) by positivity)
    rw [max_eq_left (sub_nonneg.mpr hreal),←kreal]
    linarith [show (k:ℝ)*(1/scale (n+1))=k/scale (n+1) by ring]

theorem scale_consecutive :
    Tendsto (fun n => scale n/scale (n+1)) atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h:=((tendsto_const_nhds (x:=(1:ℝ))).sub inv).sqrt
  rw [sub_zero,Real.sqrt_one] at h
  apply h.congr
  intro n
  rw [scale,scale,←Real.sqrt_div (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

theorem growth_of_ulam
    (law : Tendsto (fun n => meanWidth n/scale n) atTop (𝓝 2)) :
    Tendsto (fun n => scale (n+1)*(meanWidth (n+1)-meanWidth n)) atTop (𝓝 1) := by
  apply growth_of_mean_law
  have h:=law.mul scale_consecutive
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos:scale n≠0:=(scale_pos (show 0<n by omega)).ne'
  change (meanWidth n/scale n)*(scale n/scale (n+1))=meanWidth n/scale (n+1)
  field_simp

end RankWord

theorem pointwise_from_ulam
    (law : Filter.Tendsto (fun n => RankWord.meanWidth n / Real.sqrt n)
      Filter.atTop (nhds 2)) : OMA.LISBoundaryLaws.H1 :=
  OMA.LISFiniteGrowthData.main OMA.LISFinitePivot.finite_data (RankWord.growth_of_ulam law)

end OMA.LISFinitePivot

/-!
# The normalized mean of the smallest LIS start from Ulam's mean law

The finite bound is shared with the submitted proof of mo-510614.R1.H2.
The concluding layer-cake argument adapts the proof in the upstream
reduction reductions/mo-510614.R1.lean (davidNbreslauer), making its
implicit limiting constant explicit as a Lebesgue integral.
-/

namespace OMA.LISFiniteBound
open OMA.S_mo_510614 MeasureTheory Real Set
open scoped BigOperators

/-- Sort a pair of ranks below the smallest possible starting value. The
resulting two-letter extension together with the order bit records that pair. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    (∑ perm : Equiv.Perm (Fin n), (firstMin perm)^2) ≤ 2*N

/-- Two consecutive first-row additions in Plancherel growth. By RSK the
event count is the inner product of the two standard-tableau dimension
vectors indexed by λ and by λ with two additional first-row cells. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    N^2 ≤ n.factorial*(n+2).factorial

theorem main : H1 → H2 → OMA.LISBoundaryLaws.H2 := by
  classical
  intro h₁ h₂
  refine ⟨fun t : ℝ => 7/(1+t^2),?_,?_⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (7:ℝ)
  intro n t
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.sqrt_zero,div_zero,Ioo_self,indicator_empty,
      Finset.sum_const_zero,zero_div]
    positivity
  let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
    IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
  let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
  have hsum : (∑ perm : Equiv.Perm (Fin n), ((firstMin perm : ℝ)^2)) ≤ 2*(N:ℝ) := by
    exact_mod_cast h₁ n
  have fac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have sz : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one sz
  have hcard : (N:ℝ)^2 ≤ (n.factorial:ℝ)*((n:ℝ)+2)*(n+1)*(n.factorial:ℝ) := by
    have h : N^2 ≤ n.factorial*(n+2).factorial := h₂ n
    rw [Nat.factorial_succ,Nat.factorial_succ] at h
    exact_mod_cast (show N^2≤n.factorial*(n+2)*(n+1)*n.factorial by simpa only [Nat.mul_assoc] using h)
  have inc : ((n:ℝ)+2)*(n+1)≤(3*n)^2 := by
    have t1 : (n:ℝ)+2≤3*n := by linarith
    have t2 : (n:ℝ)+1≤3*n := by linarith
    simpa only [pow_two] using mul_le_mul t1 t2 (by positivity) (by positivity)
  have nc : (N:ℝ)≤3*(n:ℝ)*n.factorial := by
    by_contra! bad
    have p := mul_self_lt_mul_self (show 0≤3*(n:ℝ)*n.factorial by positivity) bad
    have e := mul_le_mul_of_nonneg_right inc (sq_nonneg (n.factorial:ℝ))
    nlinarith only [p,hcard,e]
  let X := fun perm : Equiv.Perm (Fin n) => (firstMin perm : ℝ)/sqrt n
  let W := fun perm : Equiv.Perm (Fin n) => (Ioo 0 (X perm)).indicator (fun _ => (1:ℝ)) t
  have w_one (perm : Equiv.Perm (Fin n)) : W perm ≤ 1 := by
    by_cases h : t∈Ioo 0 (X perm) <;> simp [W,h]
  have w_two (perm : Equiv.Perm (Fin n)) : t^2*W perm ≤ (X perm)^2 := by
    by_cases h : t∈Ioo 0 (X perm)
    · simp only [W,indicator_of_mem h,mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (show 0≤X perm+t by linarith [h.1,h.2])]
    · simp only [W,indicator_of_notMem h,mul_zero];exact sq_nonneg _
  have total₁ : (∑ perm, W perm) ≤ (n.factorial:ℝ) := by
    simpa [Fintype.card_perm] using (Finset.sum_le_sum (fun perm (_ : perm∈Finset.univ) => w_one perm))
  have total₂ : t^2*(∑ perm, W perm) ≤ 6*(n.factorial:ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun perm _ => w_two perm)).trans ?_
    simp only [X,div_pow,Real.sq_sqrt hn'.le,←Finset.sum_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [hsum,nc]
  change (∑ perm, W perm)/(n.factorial:ℝ) ≤ 7/(1+t^2)
  apply (div_le_div_iff₀ fac (by positivity)).mpr
  linarith only [total₁,total₂]

end OMA.LISFiniteBound

/-! An injection recording the order of a pair of ranks and the two letters
they prepend to a permutation. Both new letters can precede an old LIS. -/

namespace OMA.LISPrefixes
open OMA.S_mo_510614
open scoped BigOperators

private noncomputable def prep {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1) → Fin (n+1) := Fin.cons p (fun i => p.succAbove (σ i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [f,Fin.ne_succAbove]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [f,Fin.succAbove_ne]
      | succ j =>
        intro h
        have h' : p.succAbove (σ i) = p.succAbove (σ j) := h
        rw [σ.injective ((Fin.strictMono_succAbove p).injective h')]))

@[simp] private lemma prep_zero {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    prep p σ 0 = p := rfl

@[simp] private lemma prep_succ {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    prep p σ i.succ = p.succAbove (σ i) := rfl

private lemma prep_recovers {n} {p q : Fin (n+1)} {σ τ : Equiv.Perm (Fin n)}
    (h : prep p σ = prep q τ) : p=q ∧ σ=τ := by
  have h0 := DFunLike.congr_fun h 0
  simp only [prep_zero] at h0
  subst q
  refine ⟨rfl,Equiv.ext fun i => (Fin.strictMono_succAbove p).injective ?_⟩
  exact DFunLike.congr_fun h i.succ

private lemma inc_sizes_bounded {n} (σ : Equiv.Perm (Fin n)) :
    BddAbove {k : ℕ | ∃ S, IsInc σ S ∧ S.card=k} := by
  refine ⟨n,?_⟩
  rintro _ ⟨S,_,rfl⟩
  simpa using S.card_le_univ

private lemma length_le {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : IsInc σ S) : S.card ≤ lis σ :=
  le_csSup (inc_sizes_bounded σ) ⟨S,h,rfl⟩

private lemma has_lis {n} (σ : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), IsInc σ S ∧ S.card=lis σ := by
  apply Nat.sSup_mem _ (inc_sizes_bounded σ)
  exact ⟨0,∅,by simp [IsInc],rfl⟩

private lemma has_start {n : ℕ} (σ : Equiv.Perm (Fin n)) (hM : 0 < firstMin σ) :
    ∃ S : Finset (Fin n), ∃ h : S.Nonempty, IsInc σ S ∧ S.card=lis σ ∧
      firstMin σ = (σ (S.min' h) : ℕ)+1 := by
  let V : Set ℕ := {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
    IsInc σ S ∧ S.card=lis σ ∧ v=(σ (S.min' h):ℕ)+1}
  change sInf V ∈ V
  apply Nat.sInf_mem
  by_contra h
  change 0 < sInf V at hM
  rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hM
  omega

private def shift {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
  S.map (Fin.succEmb n)

private def strip {n : ℕ} (T : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ T

@[simp] private lemma mem_shift {n} (S : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ shift S ↔ i ∈ S := by simp [shift,Finset.mem_map]

@[simp] private lemma zero_not_shift {n} (S : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ shift S := by simp [shift,Finset.mem_map]

@[simp] private lemma card_shift {n} (S : Finset (Fin n)) :
    (shift S).card=S.card := Finset.card_map _

@[simp] private lemma mem_strip {n} (T : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ strip T ↔ i.succ ∈ T := by simp [strip]

private lemma rebuild {n} (T : Finset (Fin (n+1))) (h0 : (0 : Fin (n+1)) ∉ T) :
    shift (strip T) = T := by
  ext x
  induction x using Fin.cases with
  | zero => simp [h0]
  | succ i => simp

private lemma card_strip_bound {n} (T : Finset (Fin (n+1))) : T.card ≤ (strip T).card+1 := by
  have h : T ⊆ insert 0 (shift (strip T)) := by
    intro x
    induction x using Fin.cases with
    | zero => simp
    | succ i => simp
  exact (Finset.card_le_card h).trans_eq (by simp)

private lemma inc_shift {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (p : Fin (n+1)) (h : IsInc σ S) : IsInc (prep p σ) (shift S) := by
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
  exact Fin.strictMono_succAbove _ (h a ha b hb (Fin.succ_lt_succ_iff.mp hij))

private lemma inc_strip {n} {σ : Equiv.Perm (Fin n)} {T : Finset (Fin (n+1))}
    {p : Fin (n+1)} (h : IsInc (prep p σ) T) : IsInc σ (strip T) := by
  intro i hi j hj hij
  exact (Fin.strictMono_succAbove p).lt_iff_lt.mp
    (h i.succ ((mem_strip _ _).mp hi) j.succ ((mem_strip _ _).mp hj) (Fin.succ_lt_succ_iff.mpr hij))

private lemma prep_length_le {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    lis (prep p σ) ≤ lis σ + 1 := by
  obtain ⟨T,hT,hc⟩ := has_lis (prep p σ)
  rw [← hc]
  exact (card_strip_bound T).trans (Nat.add_le_add_right (length_le (inc_strip hT)) 1)

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i ∈ T, 2 ≤ i.val) ∧ T.card=k}

private lemma afterTwo_prep {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2)) :
    afterTwo (prep q (prep p σ)) = lis σ := by
  let τ := prep q (prep p σ)
  let V : Set ℕ := {k | ∃ T : Finset (Fin (n+2)), IsInc τ T ∧ (∀ i : Fin (n+2), i ∈ T → (2 : ℕ) ≤ i.val) ∧ T.card=k}
  change sSup V = lis σ
  have hd : BddAbove V := by
    refine ⟨n+2,?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    simpa using T.card_le_univ
  have hx : V.Nonempty := ⟨0,∅,by simp [IsInc],by simp,rfl⟩
  apply le_antisymm
  · apply csSup_le hx
    rintro _ ⟨T,hT,hpos,rfl⟩
    have h0 : (0 : Fin (n+2)) ∉ T := by
      intro hm
      exact (by decide : ¬2 ≤ 0) (hpos 0 hm)
    have h1 : (0 : Fin (n+1)) ∉ strip T := by
      intro hm
      exact (by decide : ¬2 ≤ 1) (hpos _ ((mem_strip _ _).mp hm))
    have he : shift (shift (strip (strip T)))=T := by rw [rebuild _ h1,rebuild _ h0]
    have hc := congrArg Finset.card he
    simp only [card_shift] at hc
    rw [←hc]
    exact length_le (inc_strip (inc_strip hT))
  · apply le_csSup hd
    obtain ⟨S,hS,hc⟩ := has_lis σ
    refine ⟨shift (shift S),inc_shift q (inc_shift p hS),?_,by simp [hc]⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hj
    change 2 ≤ a.val+1+1
    omega

private lemma add_prefix {n} (p : Fin (n+1)) {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsInc σ S) (hp : ∀ i∈S, p.val ≤ (σ i).val) :
    IsInc (prep p σ) (insert 0 (shift S)) := by
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (lt_irrefl _ hij).elim
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
      change p < p.succAbove (σ b)
      have he := Fin.succAbove_of_le_castSucc p (σ b) (hp b hb)
      rw [he]
      change p.val < (σ b).val+1
      exact Nat.lt_succ_of_le (hp b hb)
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (not_lt_of_ge (Fin.zero_le i) hij).elim
    · exact inc_shift p hS i hi j hj hij

private lemma prep_event {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2))
    (hqp : q.val ≤ p.val) (hp : p.val < firstMin σ) :
    afterTwo (prep q (prep p σ))+2 = lis (prep q (prep p σ)) := by
  rw [afterTwo_prep]
  apply le_antisymm
  · obtain ⟨S,hs,hinc,hc,hstart⟩ := has_start σ (by omega)
    have hval (i) (hi : i∈S) : p.val ≤ (σ i).val := by
      have hm := S.min'_le i hi
      rcases hm.eq_or_lt with he|he
      · rw [←he]
        omega
      · have h := hinc _ (S.min'_mem hs) i hi he
        change (σ (S.min' hs)).val < (σ i).val at h
        omega
    have hval' (j) (hj : j ∈ insert 0 (shift S)) : q.val ≤ ((prep p σ) j).val := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hqp
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
        change q.val ≤ (p.succAbove (σ b)).val
        rw [Fin.succAbove_of_le_castSucc p (σ b) (hval b hb)]
        exact hqp.trans ((hval b hb).trans (Nat.le_succ _))
    have hlen := length_le (add_prefix q (add_prefix p hinc hval) hval')
    simp [hc] at hlen
    omega
  · have h1 := prep_length_le p σ
    have h2 := prep_length_le q (prep p σ)
    omega

private lemma rank_lt {n} {σ : Equiv.Perm (Fin n)} (u : Fin (firstMin σ)) : u.val < n := by
  obtain ⟨S,h,_,_,hs⟩ := has_start σ (Nat.zero_lt_of_lt u.isLt)
  have hi := (σ (S.min' h)).isLt
  have hu := u.isLt
  omega

private def outer {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+2) :=
  ⟨min u.val v.val,by have h:=rank_lt u;omega⟩

private def inner {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+1) :=
  ⟨max u.val v.val,by have h:=rank_lt u;have h':=rank_lt v;omega⟩

private abbrev Domain (n : ℕ) :=
  Σ σ : Equiv.Perm (Fin n), Fin (firstMin σ) × Fin (firstMin σ)

private abbrev Event (n : ℕ) :=
  {τ : Equiv.Perm (Fin (n+2)) // afterTwo τ+2=lis τ}

private noncomputable def encode {n} (x : Domain n) : Event n × Bool :=
  let σ := x.1
  let u := x.2.1
  let v := x.2.2
  (⟨prep (outer u v) (prep (inner u v) σ),
    prep_event _ _ _ ((min_le_left _ _).trans (le_max_left _ _)) (max_lt u.isLt v.isLt)⟩,
    decide (u.val ≤ v.val))

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  rintro ⟨σ,u,v⟩ ⟨τ,a,b⟩ h
  have hπ := congrArg (fun z : Event n × Bool => z.1.val) h
  obtain ⟨ho,hi⟩ := prep_recovers hπ
  obtain ⟨hi,hστ⟩ := prep_recovers hi
  change σ=τ at hστ
  subst τ
  have hmin : min u.val v.val = min a.val b.val := congrArg Fin.val ho
  have hmax : max u.val v.val = max a.val b.val := congrArg Fin.val hi
  have hbit : decide (u.val≤v.val) = decide (a.val≤b.val) := congrArg Prod.snd h
  have eqs : u.val=a.val ∧ v.val=b.val := by
    by_cases h₁ : u.val≤v.val <;> by_cases h₂ : a.val≤b.val <;>
      simp [h₁,h₂] at hbit <;> omega
  have hu : u=a := Fin.ext eqs.1
  have hv : v=b := Fin.ext eqs.2
  cases hu
  cases hv
  rfl

theorem pairs_bound : OMA.LISFiniteBound.H1 := by
  classical
  intro n
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  have he : Fintype.card (Event n) = (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)).card :=
    Fintype.card_of_subtype _ (by intro τ; simp)
  rw [Fintype.card_prod,he] at h
  let G := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)
  have hh : (∑ σ : Equiv.Perm (Fin n), (firstMin σ)^2) ≤ 2*G.card := by
    simpa [Domain,G,Fintype.card_sigma,Fintype.card_prod,pow_two,Nat.mul_comm] using h
  apply hh.trans_eq
  congr 2

end OMA.LISPrefixes

namespace OMA.LISFinitePivot.RankWord
def zeros {n} (w : BW n) : BW (n+2) :=
  ⟨0::0::w.val,by simp [w.property.1],⟨⟨w.property.2,Or.inl rfl⟩,Or.inl rfl⟩⟩

theorem zeros_count {n} (w : BW n) (k : ℕ) :
    (zeros w).val.count k=w.val.count k+(if k=0 then 2 else 0) := by
  by_cases hk : k=0
  · subst k
    simp [zeros]
  · simp [zeros,hk,Ne.symm hk]

def growShape {n} (s : Shape n) : Shape (n+2) :=
  ⟨fun k => s.val k + (if k=0 then 2 else 0),by
    obtain ⟨w,hw⟩ := s.property
    refine ⟨zeros w,funext fun k => ?_⟩
    have hval : w.val.count k=s.val k := congrFun hw k
    rw [← hval]
    exact zeros_count w k⟩

theorem growShape_inj {n} : Function.Injective (@growShape n) := by
  intro s t h
  apply Subtype.ext
  funext k
  exact Nat.add_right_cancel (congrArg (fun z : Shape (n+2) => z.val k) h)

@[simp] theorem shape_zeros {n} (w : BW n) : shapeOf (zeros w)=growShape (shapeOf w) := by
  apply Subtype.ext
  funext k
  exact zeros_count w k

abbrev GrowthPairs (n : ℕ) := Σ s : Shape n, Fiber s × Fiber (growShape s)

theorem growth_card_bound (n : ℕ) :
    (Fintype.card (GrowthPairs n))^2 ≤ n.factorial*(n+2).factorial := by
  classical
  let f := fun s : Shape n => Fintype.card (Fiber s)
  let g := fun s : Shape n => Fintype.card (Fiber (growShape s))
  have he : Fintype.card (GrowthPairs n)=∑ s : Shape n, f s*g s := by
    rw [Fintype.card_sigma]
    simp only [f,g,Fintype.card_prod]
  have hs : (∑ s : Shape n, g s^2)≤(n+2).factorial := by
    rw [←squared_dimensions (n+2)]
    let e : Shape n ↪ Shape (n+2) := ⟨growShape,growShape_inj⟩
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun s : Shape (n+2) => Fintype.card (Fiber s)^2) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_map] at hi
    exact hi
  rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
  change (∑ s : Shape n, Fintype.card (Fiber s)^2)*_≤_
  rw [squared_dimensions]
  exact Nat.mul_le_mul_left _ hs
end OMA.LISFinitePivot.RankWord

namespace OMA.LISRankGrowth
open OMA.S_mo_510614 OMA.LISFinitePivot.RankWord
open scoped BigOperators

private abbrev flipVal {n} (π : Equiv.Perm (Fin n)) (i : Fin n) := (π i).rev.val

private lemma chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) :
    (l.map (flipVal π)).Pairwise (· > ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hab : a<b := by
      rcases lt_trichotomy a b with h|h|h
      · exact h
      · cases h
        exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) b a h)).elim
    exact Fin.rev_lt_rev.mp (List.pairwise_iff_get.mp h a b hab)
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hab
    exact Fin.rev_lt_rev.mpr (h a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab)

private noncomputable def score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n)) :=
  sSup {k : ℕ | ∃ T : Finset (Fin n), IsInc π T ∧ (∀ i∈T, i∈l) ∧ T.card=k}

private lemma row_score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) : (raw (l.map (flipVal π))).1.count 0=score π l := by
  classical
  let w := l.map (flipVal π)
  have hall (x : ℕ) (hx : x∈w) : x<n := by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
    exact (π i).rev.isLt
  change (raw w).1.count 0=_
  rw [← full_row hall]
  have hn : l.Nodup := hl.imp (fun h => ne_of_lt h)
  unfold score
  apply le_antisymm
  · obtain ⟨s,hs,hinc,_,hlen⟩:=longest_attained w n
    apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t.toFinset,(chain_iff π t (hl.sublist ht)).mp hinc,
      fun i hi => ht.subset (List.mem_toFinset.mp hi),
      (List.toFinset_card_of_nodup (ht.nodup hn)).trans (by simpa using hlen)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],by simp,rfl⟩
    rintro _ ⟨T,hT,hsub,rfl⟩
    let t := l.filter (fun i => decide (i∈T))
    have ht : t.Sublist l := List.filter_sublist
    have he : t.toFinset=T := by
      ext i
      simp only [t,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨hsub i hi,hi⟩⟩
    have hmap : (t.map (flipVal π)).Sublist w := ht.map _
    apply le_longest (w:=w) (t:=n)
    exact ⟨_,hmap,(chain_iff π t (hl.sublist ht)).mpr (he.symm ▸ hT),
      fun x hx => hall x (hmap.subset hx),by
        rw [List.length_map,←List.toFinset_card_of_nodup (ht.nodup hn),he]⟩

private def tailPos (n : ℕ) := (List.finRange n).map (fun i => i.succ.succ)

private lemma all_eq (n : ℕ) :
    List.finRange (n+2) = 0::(0 : Fin (n+1)).succ::tailPos n := by
  unfold tailPos
  rw [@List.finRange_succ (n+1), @List.finRange_succ n]
  simp [List.map_map,Function.comp_def]

private lemma mem_tail {n} (i : Fin (n+2)) : i∈tailPos n ↔ 2 ≤ i.val := by
  induction i using Fin.cases with
  | zero => simp [tailPos]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [tailPos,List.mem_map,List.mem_finRange,true_and,
        Fin.val_succ,Fin.val_zero,Nat.zero_add,Nat.reduceLeDiff,iff_false,not_exists]
      intro x he
      have hv := congrArg Fin.val he
      simp at hv
    | succ j => simp [tailPos]

private def word {n} (π : Equiv.Perm (Fin (n+2))) := (List.finRange (n+2)).map (flipVal π)
private def small {n} (π : Equiv.Perm (Fin (n+2))) := (tailPos n).map (flipVal π)

private lemma word_split {n} (π : Equiv.Perm (Fin (n+2))) :
    word π = flipVal π 0::flipVal π (0 : Fin (n+1)).succ::small π := by
  simp [word,small,all_eq]

private lemma small_length {n} (π : Equiv.Perm (Fin (n+2))) : (small π).length=n := by
  simp [small,tailPos]

private lemma word_length {n} (π : Equiv.Perm (Fin (n+2))) : (word π).length=n+2 := by
  simp [word]

private lemma row_full {n} (π : Equiv.Perm (Fin (n+2))) : (raw (word π)).1.count 0=lis π := by
  rw [word,row_score _ _ (List.pairwise_lt_finRange _)]
  simp [score,lis]

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i∈T, 2 ≤ i.val) ∧ T.card=k}

private lemma row_small {n} (π : Equiv.Perm (Fin (n+2))) :
    (raw (small π)).1.count 0=afterTwo π := by
  have hmono : (tailPos n).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_lt_finRange n).imp (fun h =>
      Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
  rw [small,row_score _ _ hmono]
  simp only [score,afterTwo,mem_tail]

private lemma word_perm {n} (π : Equiv.Perm (Fin (n+2))) : (word π).Perm (List.range (n+2)) := by
  have hi : Function.Injective (flipVal π) := fun i j h =>
    π.injective (Fin.rev_involutive.injective (Fin.ext h))
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hi) List.nodup_range).mpr
  intro z
  simp only [List.mem_map,List.mem_finRange,true_and,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (π i).rev.isLt
  · intro hz
    let i : Fin (n+2) := ⟨z,hz⟩
    exact ⟨π.symm i.rev,by simp [flipVal,i]⟩

private lemma word_inj {n} : Function.Injective (@word n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  have h : flipVal π i=flipVal σ i := List.map_inj_left.mp he i (List.mem_finRange i)
  exact Fin.rev_involutive.injective (Fin.ext h)

private def label (x : ℕ) (u : List ℕ) := (insert (raw u).1 (below u x)).2

private lemma row_succ (x : ℕ) (u : List ℕ) :
    (raw (x::u)).1.count 0=(raw u).1.count 0+(if label x u=0 then 1 else 0) := by
  have h := (insert_spec (raw u).1 (below u x) ((raw_valid u).1.symm ▸ below_le u x)).counts 0
  change (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).1.count 0=
    (raw u).1.count 0+(if (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).2=0 then 1 else 0)
  by_cases hz : (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).2=0
  · rw [if_pos hz]
    rwa [if_pos hz.symm] at h
  · rw [if_neg hz]
    rwa [if_neg (Ne.symm hz)] at h

private lemma double_growth {a b : ℕ} {u : List ℕ}
    (h : (raw (a::b::u)).1.count 0=(raw u).1.count 0+2) :
    (raw (a::b::u)).2=0::0::(raw u).2 := by
  rw [row_succ,row_succ] at h
  change label a (b::u)::label b u::(raw u).2 = _
  by_cases h1 : label a (b::u)=0 <;> by_cases h2 : label b u=0 <;> simp_all

private abbrev Event (n : ℕ) := {π : Equiv.Perm (Fin (n+2)) // afterTwo π+2=lis π}

private lemma event_record {n} (x : Event n) :
    (raw (word x.val)).2=0::0::(raw (small x.val)).2 := by
  have he : (raw (word x.val)).1.count 0 = (raw (small x.val)).1.count 0+2 := by
    rw [row_full,row_small]
    exact x.property.symm
  rw [word_split] at he ⊢
  exact double_growth he

private def encode {n} (x : Event n) : GrowthPairs n :=
  let old := raw (small x.val)
  let full := raw (word x.val)
  let h₁ := raw_valid (small x.val)
  let h₂ := raw_valid (word x.val)
  let q : BW n := ⟨old.2,h₁.2.1.trans (small_length _),h₁.2.2.2.1⟩
  let p : BW (n+2) := ⟨full.1,h₂.1.trans (word_length _),h₂.2.2.1⟩
  have hs : shapeOf p = growShape (shapeOf q) := by
    rw [← shape_zeros]
    apply Subtype.ext
    funext k
    change full.1.count k=(0::0::old.2).count k
    rw [h₂.2.2.2.2 k,event_record x]
  ⟨shapeOf q,⟨q,rfl⟩,⟨p,hs⟩⟩

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  intro x y he
  have hq : (raw (small x.val)).2=(raw (small y.val)).2 :=
    congrArg (fun z : GrowthPairs n => z.2.1.val.val) he
  have hp : (raw (word x.val)).1=(raw (word y.val)).1 :=
    congrArg (fun z : GrowthPairs n => z.2.2.val.val) he
  have hq' : (raw (word x.val)).2=(raw (word y.val)).2 := by rw [event_record x,event_record y,hq]
  exact Subtype.ext (word_inj (raw_inj_perm ((word_perm x.val).trans (word_perm y.val).symm) (Prod.ext hp hq')))

theorem tableaux_bound : OMA.LISFiniteBound.H2 := by
  classical
  intro n
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin (n+2)) => afterTwo π+2=lis π)
  have he : Fintype.card (Event n)=G.card := Fintype.card_of_subtype G (by intro π; simp [G])
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  rw [he] at h
  have hd := (Nat.pow_le_pow_left h 2).trans (growth_card_bound n)
  apply le_trans _ hd
  apply Nat.le_of_eq
  congr 3

end OMA.LISRankGrowth

namespace OMA.LISFinitePivot
open Filter MeasureTheory Set
open scoped BigOperators Topology

theorem tail_domination : OMA.LISBoundaryLaws.H2 :=
  OMA.LISFiniteBound.main OMA.LISPrefixes.pairs_bound OMA.LISRankGrowth.tableaux_bound

theorem exact_mean_from_ulam
    (meanLaw : Tendsto (fun n => RankWord.meanWidth n / Real.sqrt n) atTop (𝓝 2)) :
    0 < (∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t)) ∧
      Tendsto (fun n : ℕ => S_mo_510614.expected n / Real.sqrt n) atTop
        (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t))) := by
  classical
  have law:=pointwise_from_ulam meanLaw
  have dom:=tail_domination

  obtain ⟨g, hg, bound⟩ := dom
  let X (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ := (S_mo_510614.firstMin π : ℝ) / Real.sqrt n
  let T (n : ℕ) (t : ℝ) : ℝ :=
    (∑ π : Equiv.Perm (Fin n), (Ioo 0 (X n π)).indicator (fun _ => (1:ℝ)) t) / (n.factorial:ℝ)
  let F : ℝ → ℝ := (Ioi 0).indicator (fun t : ℝ => Real.exp (-t) / (1+t))
  have hX (n : ℕ) (π : Equiv.Perm (Fin n)) : 0 ≤ X n π :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hI (x : ℝ) : Integrable ((Ioo 0 x).indicator (fun _ : ℝ => (1:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hT (n : ℕ) : Integrable (T n) :=
    (integrable_finsetSum Finset.univ (fun π _ => hI (X n π))).div_const _
  have hT0 (n : ℕ) (t : ℝ) : 0 ≤ T n t := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro π _
    by_cases ht : t ∈ Ioo 0 (X n π) <;> simp [ht]
  have hpoint (t : ℝ) : Tendsto (fun n => T n t) atTop (𝓝 (F t)) := by
    by_cases ht : 0 < t
    · simpa only [F,Set.indicator_of_mem (Set.mem_Ioi.mpr ht)] using law t ht
    · have hz (n : ℕ) : T n t = 0 := by
        have hn (π : Equiv.Perm (Fin n)) : t ∉ Ioo 0 (X n π) := fun mem => ht mem.1
        simp [T,hn]
      simpa only [hz,F,Set.indicator_of_notMem (show t ∉ Ioi 0 from ht)]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hnF (t : ℝ) : 0 ≤ F t :=
    ge_of_tendsto' (hpoint t) (fun n => hT0 n t)
  have hmeas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hT n).aestronglyMeasurable)
      (Eventually.of_forall hpoint)
  have fi : Integrable F := hg.mono' hmeas (Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hnF t)]
    exact le_of_tendsto' (hpoint t) (fun n => bound n t)))
  have hsupp : Function.support F = Ioi 0 := by
    ext t
    by_cases ht : 0<t
    · have hden : (1:ℝ)+t ≠ 0 := ne_of_gt (add_pos zero_lt_one ht)
      simp [F,Function.mem_support,ht,Real.exp_ne_zero,hden]
    · simp [F,Function.mem_support,ht]
  have pos : 0 < ∫ t, F t := by
    apply (integral_pos_iff_support_of_nonneg hnF fi).mpr
    rw [hsupp,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have htlim := tendsto_integral_of_dominated_convergence g (fun n => (hT n).aestronglyMeasurable)
    hg (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hT0 n t)]
      exact bound n t)) (Eventually.of_forall hpoint)
  have slice (x : ℝ) (hx : 0≤x) :
      (∫ t, (Ioo 0 x).indicator (fun _ => (1:ℝ)) t) = x := by
    change (∫ t, (Ioo 0 x).indicator (1 : ℝ → ℝ) t) = x
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo_of_le hx,sub_zero]
  have area (n : ℕ) : (∫ t, T n t) = S_mo_510614.expected n / Real.sqrt n := by
    simp only [T,integral_div]
    rw [integral_finsetSum Finset.univ (fun π _ => hI (X n π))]
    have hs (π : Equiv.Perm (Fin n)) := slice (X n π) (hX n π)
    simp only [hs,X,← Finset.sum_div,S_mo_510614.expected,div_div,mul_comm]

  have value : (∫ t, F t)=(∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t)) := by
    simp only [F,integral_indicator measurableSet_Ioi]
  rw [←value]
  exact ⟨pos,by simpa only [area] using htlim⟩
end OMA.LISFinitePivot

namespace OMA.LISFinitePivot
namespace LISPivot
open Real Filter
open scoped Topology
theorem scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
theorem scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top
end LISPivot

/-! Finite independent random choices for the discrete Hammersley model.
A draw is a finite binary probability tree. Equality of laws is equality
of the expectations of all real-valued functions. -/
namespace DiscreteHammersley
open scoped BigOperators

abbrev Prob := Set.Icc (0:ℝ) 1

inductive Draw (α : Type u) where
  | sure (value : α)
  | branch (p : Prob) (no yes : Draw α)

namespace Draw
variable {α : Type u} {β : Type v} {γ : Type w}

noncomputable def ex (D : Draw α) (f : α→ℝ) : ℝ :=
  match D with
  | .sure a => f a
  | .branch p a b => (1-p.val)*a.ex f+p.val*b.ex f

@[simp] theorem ex_sure (x : α) (f : α→ℝ) : (sure x).ex f=f x:=rfl
@[simp] theorem ex_branch (p : Prob) (d e : Draw α) (f : α→ℝ) :
    (branch p d e).ex f=(1-p.val)*d.ex f+p.val*e.ex f:=rfl

@[simp] theorem ex_const (d : Draw α) (c : ℝ) : d.ex (fun _ => c)=c := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => rw [ex_branch,ia,ib];ring

theorem ex_add (d : Draw α) (f g : α→ℝ) :
    d.ex (fun x => f x+g x)=d.ex f+d.ex g := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => simp only [ex_branch,ia,ib];ring

theorem ex_mul (d : Draw α) (c : ℝ) (f : α→ℝ) :
    d.ex (fun x => c*f x)=c*d.ex f := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => simp only [ex_branch,ia,ib];ring

theorem ex_sub (d : Draw α) (f g : α→ℝ) :
    d.ex (fun x => f x-g x)=d.ex f-d.ex g := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => simp only [ex_branch,ia,ib];ring

theorem ex_mono (d : Draw α) {f g : α→ℝ} (leq : ∀ x, f x≤g x) : d.ex f≤d.ex g := by
  induction d with
  | sure a => exact leq a
  | branch p a b ia ib =>
    exact add_le_add (mul_le_mul_of_nonneg_left ia (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left ib p.property.1)

theorem ex_nonneg (d : Draw α) {f : α→ℝ} (pos : ∀ x, 0≤f x) : 0≤d.ex f := by
  simpa only [ex_const] using d.ex_mono pos

theorem ex_sum {ι : Type*} (d : Draw α) (I : Finset ι) (f : ι→α→ℝ) :
    d.ex (fun x => ∑ i∈I, f i x)=∑ i∈I, d.ex (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp only [Finset.sum_insert hi,ex_add,ih]

def bind (D : Draw α) (f : α→Draw β) : Draw β :=
  match D with
  | .sure x => f x
  | .branch p d e => .branch p (d.bind f) (e.bind f)

@[simp] theorem ex_bind (d : Draw α) (f : α→Draw β) (g : β→ℝ) :
    (d.bind f).ex g=d.ex (fun x => (f x).ex g) := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => simp only [bind,ex_branch,ia,ib]

def map (d : Draw α) (f : α→β) : Draw β := d.bind fun x => .sure (f x)

@[simp] theorem ex_map (d : Draw α) (f : α→β) (g : β→ℝ) :
    (d.map f).ex g=d.ex (fun x => g (f x)) := by simp only [map,ex_bind,ex_sure]

def prod (d : Draw α) (e : Draw β) : Draw (α×β) := d.bind fun x => e.map (x,·)

@[simp] theorem ex_prod (d : Draw α) (e : Draw β) (f : α×β→ℝ) :
    (d.prod e).ex f=d.ex (fun x => e.ex (fun y => f (x,y))) := by simp only [prod,ex_bind,ex_map]

theorem ex_swap (d : Draw α) (e : Draw β) (f : α→β→ℝ) :
    d.ex (fun x => e.ex (f x))=e.ex (fun y => d.ex (fun x => f x y)) := by
  induction d with
  | sure => rfl
  | branch p a b ia ib => simp only [ex_branch,ia,ib,ex_add,ex_mul]

def Same (d e : Draw α) := ∀ f : α→ℝ, d.ex f=e.ex f

theorem Same.symm {d e : Draw α} (h : Same d e) : Same e d := fun f => (h f).symm

theorem Same.trans {d e g : Draw α} (h : Same d e) (h' : Same e g) : Same d g :=
  fun f => (h f).trans (h' f)

theorem Same.map {d e : Draw α} (h : Same d e) (f : α→β) : Same (d.map f) (e.map f) :=
  fun g => by simpa only [ex_map] using h (fun x => g (f x))

theorem Same.prod {d e : Draw α} {u v : Draw β} (h : Same d e) (k : Same u v) :
    Same (d.prod u) (e.prod v) := by
  intro f
  simp only [ex_prod]
  rw [h _]
  exact congrArg (ex e) (funext fun x => k (fun y => f (x,y)))

def iid (d : Draw α) : (n : ℕ) → Draw (Fin n→α)
  | 0 => .sure Fin.elim0
  | n+1 => (d.prod (iid d n)).map (fun z => Fin.cons z.1 z.2)

theorem ex_iid_cons (d : Draw α) (n : ℕ) (f : (Fin (n+1)→α)→ℝ) :
    (d.iid (n+1)).ex f=d.ex (fun x => (d.iid n).ex (fun v => f (Fin.cons x v))) := by
  simp only [iid,ex_map,ex_prod]

theorem Same.iid {d e : Draw α} (h : Same d e) (n : ℕ) : Same (d.iid n) (e.iid n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact (h.prod ih).map _

theorem iid_map (d : Draw α) (g : α→β) (n : ℕ) :
    Same ((d.iid n).map (fun v i => g (v i))) ((d.map g).iid n) := by
  induction n with
  | zero =>
    intro f
    simp only [ex_map,iid,ex_sure]
    congr 1
    funext x
    exact Fin.elim0 x
  | succ n ih =>
    intro f
    simp only [ex_map,ex_iid_cons]
    have eqn (x : α) (v : Fin n→α) :
        (fun i : Fin (n+1) => g (Fin.cons (α:=fun _ => α) x v i))=Fin.cons (g x) (fun i => g (v i)) := by
      funext i
      induction i using Fin.cases <;> rfl
    simp only [eqn]
    congr 1
    funext x
    simpa only [ex_map] using ih (fun u => f (Fin.cons (g x) u))

def bern (p : Prob) : Draw Bool := branch p (.sure false) (.sure true)

def bit : Bool → ℕ | false => 0 | true => 1

@[simp] theorem bit_false : bit false=0:=rfl
@[simp] theorem bit_true : bit true=1:=rfl

theorem ex_bern (p : Prob) (f : Bool→ℝ) : (bern p).ex f=(1-p.val)*f false+p.val*f true:=rfl

theorem bern_mean (p : Prob) : (bern p).ex (fun b => (bit b:ℝ))=p.val := by simp [ex_bern]

theorem ex_sq_center (d : Draw α) (f : α→ℝ) (c : ℝ) :
    d.ex (fun x => (f x-c)^2)=d.ex (fun x => (f x)^2)-2*c*d.ex f+c^2 := by
  have eqn (x : α) : (f x-c)^2=(f x)^2-(2*c)*(f x)+c^2:=by ring
  simp only [eqn,ex_add,ex_sub,ex_mul,ex_const]

theorem abs_expect_bound (d : Draw α) (f : α→ℝ) (c : ℝ) (hc : 0≤c)
    (h : d.ex (fun x => (f x)^2)≤c^2) : d.ex (fun x => |f x|)≤c := by
  let m:=d.ex (fun x => |f x|)
  have v:=d.ex_nonneg (f:=fun x => (|f x|-m)^2) (fun _ => sq_nonneg _)
  rw [ex_sq_center] at v
  simp only [sq_abs] at v
  change 0≤d.ex (fun x => f x^2)-2*m*m+m^2 at v
  nlinarith [sq_nonneg (m-c)]

end Draw
end DiscreteHammersley

/-! The discrete Hammersley update preserves a product law on frontier edges. -/
namespace DiscreteHammersley
open Draw
abbrev Bits (n : ℕ) := Fin n→Bool

/-- Horizontal and vertical outgoing height increments at one marked cell. -/
def cell : Bool→Bool→Bool→Bool×Bool
  | false,false,z => (z,z)
  | false,true,_ => (false,true)
  | true,false,_ => (true,false)
  | true,true,_ => (false,false)

theorem cell_height (h v z : Bool) :
    max (max (bit h) (bit v)) (bit z) = bit v+bit (cell h v z).1 ∧
    max (max (bit h) (bit v)) (bit z) = bit h+bit (cell h v z).2 := by
  cases h <;> cases v <;> cases z <;> decide

def Balance (a b p : Prob) := (1-a.val)*(1-b.val)*p.val=a.val*b.val

theorem local_balance {a b p : Prob} (bal : Balance a b p) (f : Bool→Bool→ℝ) :
    (bern a).ex (fun h => (bern b).ex (fun v => (bern p).ex
      (fun z => f (cell h v z).1 (cell h v z).2))) =
      (bern a).ex (fun h => (bern b).ex (f h)) := by
  simp only [ex_bern,cell]
  unfold Balance at bal
  linear_combination (f true true-f false false)*bal

/-- Sweep a line of cells, returning its top edge bits and last right bit. -/
def sweep : (n : ℕ) → Bits n → Bool → Bits n → Bits n×Bool
  | 0,_,v,_ => (Fin.elim0,v)
  | n+1,b,v,z =>
    let c:=cell (b 0) v (z 0)
    let tail:=sweep n (fun i => b i.succ) c.2 (fun i => z i.succ)
    (Fin.cons c.1 tail.1,tail.2)

theorem sweep_cons (n : ℕ) (h v z : Bool) (hs zs : Bits n) :
    sweep (n+1) (Fin.cons h hs) v (Fin.cons z zs)=
      let c:=cell h v z
      let tail:=sweep n hs c.2 zs
      (Fin.cons c.1 tail.1,tail.2) := by simp [sweep]

/-- Move one independent variable past a pair of independent draws. -/
theorem cross_two (D : Draw α) (A : Draw β) (B : Draw γ) (f : α→β→γ→ℝ) :
    D.ex (fun x => A.ex (fun y => B.ex (f x y)))=
      A.ex (fun y => B.ex (fun z => D.ex (fun x => f x y z))) := by
  rw [ex_swap D A]
  exact congrArg (ex A) (funext fun y => ex_swap D B (fun x => f x y))

theorem sweep_stationary {a b p : Prob} (bal : Balance a b p) (n : ℕ) (f : Bits n→Bool→ℝ) :
    ((bern a).iid n).ex (fun bot => (bern b).ex (fun left =>
      ((bern p).iid n).ex (fun z => f (sweep n bot left z).1 (sweep n bot left z).2)))=
    ((bern a).iid n).ex (fun top => (bern b).ex (f top)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let A:=(bern a).iid n
    let B:=bern b
    let P:=bern p
    let Z:=P.iid n
    let K (h v : Bool) := A.ex (fun hs => Z.ex (fun zs =>
      f (Fin.cons h (sweep n hs v zs).1) (sweep n hs v zs).2))
    simp only [ex_iid_cons,sweep_cons]
    calc
      _ = (bern a).ex (fun h => B.ex (fun v => P.ex (fun z =>
          K (cell h v z).1 (cell h v z).2))) := by
        apply congrArg (ex (bern a))
        funext h
        apply cross_two A B P
      _ = (bern a).ex (fun h => B.ex (K h)) := local_balance bal K
      _ = _ := by
        apply congrArg (ex (bern a))
        funext h
        rw [show B.ex (K h)=A.ex (fun hs => B.ex (fun v => Z.ex (fun zs =>
          f (Fin.cons h (sweep n hs v zs).1) (sweep n hs v zs).2))) from ex_swap B A _]
        exact ih (fun top v => f (Fin.cons h top) v)

/-- Carry out height rows of width w in increasing order of the row index. -/
def ceiling (w : ℕ) : (h : ℕ) → Bits w → Bits h → (Fin h→Bits w) → Bits w
  | 0,bot,_,_ => bot
  | h+1,bot,left,marks => ceiling w h (sweep w bot (left 0) (marks 0)).1
      (fun i => left i.succ) (fun i => marks i.succ)

theorem ceiling_cons {w h} (bot : Bits w) (l : Bool) (ls : Bits h)
    (m : Bits w) (ms : Fin h→Bits w) :
    ceiling w (h+1) bot (Fin.cons l ls) (Fin.cons m ms)=ceiling w h (sweep w bot l m).1 ls ms := by
  simp [ceiling]

theorem ceiling_stationary {a b p : Prob} (bal : Balance a b p) (w h : ℕ) (f : Bits w→ℝ) :
    ((bern a).iid w).ex (fun bot => ((bern b).iid h).ex (fun left =>
      (((bern p).iid w).iid h).ex (fun marks => f (ceiling w h bot left marks))))=
    ((bern a).iid w).ex f := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let A:=(bern a).iid w
    let B:=bern b
    let L:=B.iid h
    let P:=(bern p).iid w
    let M:=P.iid h
    let K (x : Bits w):=L.ex (fun l => M.ex (fun m => f (ceiling w h x l m)))
    simp only [ex_iid_cons,ceiling_cons]
    calc
      _ = A.ex (fun bot => B.ex (fun v => P.ex (fun z => K (sweep w bot v z).1))) := by
        apply congrArg (ex A)
        funext bot
        apply congrArg (ex B)
        funext v
        exact ex_swap L P _
      _ = A.ex K := by
        simpa only [ex_const] using sweep_stationary bal w (fun top _ => K top)
      _ = _ := ih

end DiscreteHammersley

namespace DiscreteHammersley
namespace Draw
open scoped BigOperators
variable {α : Type u} {β : Type v}

theorem iid_sum_mean (d : Draw α) (n : ℕ) (f : Fin n→α→ℝ) :
    (d.iid n).ex (fun v => ∑ i, f i (v i))=∑ i, d.ex (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ex_iid_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ex_add,ex_const]
    rw [ih (fun i => f i.succ)]

/-- Variances add for independent, centered observables. -/
theorem independent_sum_square (d : Draw α) (e : Draw β) (f : α→ℝ) (g : β→ℝ)
    (center : e.ex g=0) : d.ex (fun x => e.ex (fun y => (f x+g y)^2))=
      d.ex (fun x => f x^2)+e.ex (fun y => g y^2) := by
  have expand (x : α) (y : β) : (f x+g y)^2=f x^2+(2*f x)*g y+g y^2:=by ring
  simp only [expand,ex_add,ex_mul,ex_const,center,mul_zero,add_zero]

theorem iid_sum_var (d : Draw α) (n : ℕ) (f : Fin n→α→ℝ) :
    (d.iid n).ex (fun v => ((∑ i, f i (v i))-(∑ i, d.ex (f i)))^2)=
      ∑ i, d.ex (fun x => (f i x-d.ex (f i))^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ex_iid_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    let g (v : Fin n→α) := (∑ i : Fin n, f i.succ (v i))-(∑ i : Fin n, d.ex (f i.succ))
    have cent : (d.iid n).ex g=0:=by
      simp only [g,ex_sub,ex_const,iid_sum_mean,sub_self]
    have eqn (x : α) (v : Fin n→α) :
        (f 0 x+(∑ i : Fin n, f i.succ (v i)))-(d.ex (f 0)+(∑ i : Fin n, d.ex (f i.succ)))=
          (f 0 x-d.ex (f 0))+g v:=by dsimp [g];ring
    simp only [eqn]
    rw [independent_sum_square _ _ _ _ cent]
    exact congrArg (fun z : ℝ => d.ex (fun x => (f 0 x-d.ex (f 0))^2)+z) (ih (fun i => f i.succ))

theorem bern_variance (p : Prob) : (bern p).ex (fun b => ((bit b:ℝ)-p.val)^2)=p.val*(1-p.val) := by
  simp only [ex_bern,bit_false,bit_true,Nat.cast_zero,Nat.cast_one]
  ring

/-- All entries with index strictly less than k contribute. -/
def countBefore {n : ℕ} (v : Fin n→Bool) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val<k then bit (v i) else 0

theorem index_count (n k : ℕ) : (∑ i : Fin n, if i.val<k then (1:ℕ) else 0)=min n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.val_succ,Nat.succ_lt_succ_iff,ih]
      omega

theorem countBefore_cast {n : ℕ} (v : Fin n→Bool) (k : ℕ) :
    (countBefore v k:ℝ)=∑ i : Fin n, if i.val<k then (bit (v i):ℝ) else 0 := by
  unfold countBefore
  push_cast
  rfl

theorem binomial_moments (p : Prob) (n k : ℕ) :
    ((bern p).iid n).ex (fun v => (countBefore v k:ℝ))=(min n k:ℕ)*p.val ∧
    ((bern p).iid n).ex (fun v => ((countBefore v k:ℝ)-(min n k:ℕ)*p.val)^2)=
      (min n k:ℕ)*(p.val*(1-p.val)) := by
  let f (i : Fin n) (b : Bool) := if i.val<k then (bit b:ℝ) else 0
  have idx (c : ℝ) : (∑ i : Fin n, if i.val<k then c else 0)=(min n k:ℕ)*c := by
    have sum:=congrArg (fun t : ℕ => (t:ℝ)*c) (index_count n k)
    push_cast at sum
    rw [Finset.sum_mul] at sum
    simpa only [ite_mul,one_mul,zero_mul,Nat.cast_min] using sum
  have mean_i (i : Fin n) : (bern p).ex (f i)=if i.val<k then p.val else 0 := by
    by_cases h:i.val<k <;> simp [f,h,bern_mean]
  have var_i (i : Fin n) : (bern p).ex (fun b => (f i b-(bern p).ex (f i))^2)=
      if i.val<k then p.val*(1-p.val) else 0 := by
    by_cases h:i.val<k <;> simp [f,h,bern_mean,bern_variance]
  have m: (∑ i, (bern p).ex (f i))=(min n k:ℕ)*p.val:=by simp only [mean_i,idx]
  have v: (∑ i, (bern p).ex (fun b => (f i b-(bern p).ex (f i))^2))=
        (min n k:ℕ)*(p.val*(1-p.val)):=by simp only [var_i,idx]
  constructor
  · simpa only [countBefore_cast] using ((iid_sum_mean (bern p) n f).trans m)
  · rw [←m]
    simpa only [countBefore_cast] using ((iid_sum_var (bern p) n f).trans v)

end Draw
end DiscreteHammersley

namespace DiscreteHammersley
open Draw
open scoped BigOperators

def getBit {n : ℕ} (v : Bits n) (j : ℕ) := if h:j<n then v ⟨j,h⟩ else false

def getMark {w h : ℕ} (marks : Fin h→Bits w) (i j : ℕ) :=
  if hi:i<h then getBit (marks ⟨i,hi⟩) j else false

@[simp] theorem before_zero {n} (v : Bits n) : countBefore v 0=0 := by simp [countBefore]

@[simp] theorem before_cons {n} (b : Bool) (v : Bits n) (j : ℕ) :
    countBefore (Fin.cons b v) (j+1)=bit b+countBefore v j := by
  unfold countBefore
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.cons_zero,Fin.val_succ,
    Nat.succ_lt_succ_iff,Fin.cons_succ]

theorem bits_eta {n} (v : Bits (n+1)) : Fin.cons (v 0) (fun i => v i.succ)=v := by
  funext i
  induction i using Fin.cases <;> rfl

theorem rows_eta {α : Type*} {n} (v : Fin (n+1)→α) : Fin.cons (v 0) (fun i => v i.succ)=v := by
  funext i
  induction i using Fin.cases <;> rfl

/-- The heights above a swept row satisfy the strict-chain maximum recursion. -/
theorem sweep_height (w : ℕ) (bot : Bits w) (left : Bool) (marks : Bits w) (j : Fin w) :
    bit left+countBefore (sweep w bot left marks).1 (j.val+1)=
      max (max (bit left+countBefore (sweep w bot left marks).1 j.val) (countBefore bot (j.val+1)))
        (countBefore bot j.val+bit (marks j)) := by
  induction w generalizing left with
  | zero => exact j.elim0
  | succ w ih =>
    let b:=bot 0
    let oldBottom (i : Fin w):=bot i.succ
    let z:=marks 0
    let tailMarks (i : Fin w):=marks i.succ
    have eb : bot=Fin.cons b oldBottom:=(bits_eta bot).symm
    have ez : marks=Fin.cons z tailMarks:=(bits_eta marks).symm
    let c:=cell b left z
    have conservation :bit left+bit c.1=bit b+bit c.2:=(cell_height b left z).1.symm.trans (cell_height b left z).2
    rw [eb,ez,sweep_cons]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,before_cons,before_zero,Fin.cons_zero,Nat.add_zero,Nat.zero_add]
      rw [←(cell_height b left z).1]
      omega
    | succ j =>
      simp only [Fin.val_succ,before_cons,Fin.cons_succ]
      have h:=ih oldBottom c.2 tailMarks j
      change bit left+(bit c.1+countBefore (sweep w oldBottom c.2 tailMarks).1 (j.val+1))=_
      dsimp only [c] at h conservation ⊢
      omega

/-- Heights on a rectangle with given bottom and left boundary values. -/
def height (bottom left : ℕ→ℕ) (mark : ℕ→ℕ→Bool) : ℕ→ℕ→ℕ
  | 0,j => bottom j
  | i+1,0 => left (i+1)
  | i+1,j+1 =>
    max (max (height bottom left mark (i+1) j) (height bottom left mark i (j+1)))
      (height bottom left mark i j+bit (mark i j))

@[simp] theorem height_bottom (b l : ℕ→ℕ) (m : ℕ→ℕ→Bool) (j : ℕ) : height b l m 0 j=b j := by rw [height]
@[simp] theorem height_left (b l : ℕ→ℕ) (m : ℕ→ℕ→Bool) (i : ℕ) : height b l m (i+1) 0=l (i+1) := by rw [height]
theorem height_step (b l : ℕ→ℕ) (m : ℕ→ℕ→Bool) (i j : ℕ) : height b l m (i+1) (j+1)=
    max (max (height b l m (i+1) j) (height b l m i (j+1))) (height b l m i j+bit (m i j)) := by rw [height]

theorem height_congr {b c l s : ℕ→ℕ} {m z : ℕ→ℕ→Bool} (i j : ℕ)
    (hb : ∀ k, k ≤ j → b k=c k) (hl : ∀ k, k ≤ i → l k=s k)
    (hm : ∀ a d, a < i → d < j → m a d=z a d) :
    height b l m i j=height c s z i j := by
  induction i generalizing j with
  | zero => simpa only [height_bottom] using hb _ le_rfl
  | succ i ih =>
    induction j with
    | zero => simpa only [height_left] using hl _ le_rfl
    | succ j jh =>
      rw [height_step b l m i j,height_step c s z i j]
      rw [jh (fun k hk => hb k (by omega)) (fun a d ha hd => hm a d ha (by omega))]
      rw [ih (j+1) hb (fun k hk => hl k (by omega)) (fun a d ha hd => hm a d (by omega) hd)]
      rw [ih j (fun k hk => hb k (by omega)) (fun k hk => hl k (by omega))
        (fun a d ha hd => hm a d (by omega) (by omega))]
      rw [hm i j (by omega) (by omega)]

theorem height_shift (b l : ℕ→ℕ) (m : ℕ→ℕ→Bool) (i j : ℕ) :
    height b l m (i+1) j =
      height (height b l m 1) (fun a => l (a+1)) (fun a => m (a+1)) i j := by
  induction i generalizing j with
  | zero => rw [height_bottom]
  | succ i ih =>
    induction j with
    | zero => simp only [height_left]
    | succ j jh =>
      rw [height_step b l m (i+1) j,height_step (height b l m 1) _ _ i j,jh,ih (j+1),ih j]

theorem first_row {w h} (s : ℕ) (bot : Bits w) (left : Bits (h+1)) (m : Fin (h+1)→Bits w)
    (j : ℕ) (hj : j ≤ w) :
    height (fun k => s+countBefore bot k) (fun k => s+countBefore left k) (getMark m) 1 j =
      s+bit (left 0)+countBefore (sweep w bot (left 0) (m 0)).1 j := by
  induction j with
  | zero =>
    rw [height_left]
    conv_lhs => rw [←bits_eta left]
    simp
  | succ j ih =>
    have lt:j<w:=by omega
    have law:=sweep_height w bot (left 0) (m 0) ⟨j,lt⟩
    rw [height_step _ _ _ 0 j,ih (by omega),height_bottom,height_bottom]
    change max (max (s+bit (left 0)+countBefore (sweep w bot (left 0) (m 0)).1 j)
      (s+countBefore bot (j+1))) (s+countBefore bot j+bit (getMark m 0 j))=_
    have eqn:getMark m 0 j=m 0 ⟨j,lt⟩:=by simp [getMark,getBit,lt]
    rw [eqn]
    dsimp only at law
    omega

theorem height_ceiling {w} (h s : ℕ) (bot : Bits w) (left : Bits h) (marks : Fin h→Bits w)
    (j : ℕ) (hj : j ≤ w) :
    height (fun k => s+countBefore bot k) (fun k => s+countBefore left k)
      (getMark marks) h j = s+countBefore left h+countBefore (ceiling w h bot left marks) j := by
  induction h generalizing s bot with
  | zero => simp [ceiling]
  | succ h ih =>
    let v:=left 0
    let ls (i : Fin h):=left i.succ
    let z:=marks 0
    let zs (i : Fin h):=marks i.succ
    let top:=(sweep w bot v z).1
    rw [height_shift]
    have eqn := height_congr (b:=height (fun k => s+countBefore bot k) (fun k => s+countBefore left k)
          (getMark marks) 1) (c:=fun k => s+bit v+countBefore top k)
        (l:=fun a => s+countBefore left (a+1)) (s:=fun a => s+bit v+countBefore ls a)
        (m:=fun a => getMark marks (a+1)) (z:=getMark zs) h j
        (fun k hk => first_row s bot left marks k (hk.trans hj)) (by
          intro k _
          have r : left=Fin.cons v ls := (bits_eta left).symm
          rw [r,before_cons,Nat.add_assoc]) (by
          intro a d ha _
          simp only [getMark,ha,Nat.succ_lt_succ_iff,dif_pos]
          rfl)
    rw [eqn,ih (s+bit v) top ls zs]
    have r : countBefore left (h+1)=bit v+countBefore ls h:=by
      conv_lhs => rw [←bits_eta left,before_cons]
    change _=s+countBefore left (h+1)+countBefore (ceiling w h top ls zs) j
    rw [r]
    omega

end DiscreteHammersley

namespace DiscreteHammersley
open Draw
open scoped BigOperators

def Barrier (c d x p u v : ℕ) := x ≤ p+c ∨ x+d ≤ u ∨ x+d ≤ v

theorem extend_barrier {c d x p u v P U V : ℕ} (b : Barrier c d x p u v) (t : ℕ)
    (hp : p+t ≤ P) (hu : u+t ≤ U) (hv : v+t ≤ V) : Barrier c d (x+t) P U V := by
  unfold Barrier at *
  omega

theorem barrier_cell {c d x y z p q r u v w s t l a : ℕ}
    (h1 : Barrier c d x p u s) (h2 : Barrier c d y q v t) (h3 : Barrier c d z r w l) :
    Barrier c d (max (max x y) (z+a)) (max (max p q) (r+a))
      (max (max u v) (w+a)) (max (max s t) (l+a)) := by
  rcases le_total (max x y) (z+a) with h|h
  · rw [max_eq_right h]
    exact extend_barrier h3 a (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total x y with H|H
    · rw [max_eq_right H]
      simpa only [Nat.add_zero] using extend_barrier h2 0 (show q+0 ≤ max (max p q) (r+a) by omega)
        (show v+0 ≤ max (max u v) (w+a) by omega) (show t+0 ≤ max (max s t) (l+a) by omega)
    · rw [max_eq_left H]
      simpa only [Nat.add_zero] using extend_barrier h1 0 (show p+0 ≤ max (max p q) (r+a) by omega)
        (show u+0 ≤ max (max u v) (w+a) by omega) (show s+0 ≤ max (max s t) (l+a) by omega)

/-- A maximum of three translated heights dominates the base throughout
a rectangle whenever it does so on both incoming sides. -/
theorem barrier_height (c d : ℕ) (b B u v l L s t : ℕ→ℕ) (m : ℕ→ℕ→Bool)
    (hb : ∀ k, Barrier c d (b k) (B k) (u k) (v k))
    (hl : ∀ k, Barrier c d (l k) (L k) (s k) (t k)) (i j : ℕ) :
    Barrier c d (height b l m i j) (height B L m i j) (height u s m i j) (height v t m i j) := by
  induction i generalizing j with
  | zero => simpa using hb j
  | succ i ih =>
    induction j with
    | zero => simpa using hl (i+1)
    | succ j jh =>
      rw [height_step b l m i j,height_step B L m i j,height_step u s m i j,height_step v t m i j]
      exact barrier_cell jh (ih (j+1)) (ih j)

theorem before_mono {w} (v : Bits w) : Monotone (countBefore v) := by
  intro r k h
  unfold countBefore
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem before_difference {w} {a b : Bits w} (ord : ∀ i, bit (a i) ≤ bit (b i)) {r k : ℕ} (hr : r ≤ k) :
    countBefore b r+countBefore a k ≤ countBefore a r+countBefore b k := by
  unfold countBefore
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h:=ord i
  split_ifs <;> omega

/-- The ordinary strict-chain height with zero boundary conditions. -/
def plain {w h} (m : Fin h→Bits w) := height (fun _ => 0) (fun _ => 0) (getMark m) h w

def augmented {w h} (b : Bits w) (l : Bits h) (m : Fin h→Bits w) :=
  height (countBefore b) (countBefore l) (getMark m) h w

theorem augmented_eq {w h} (b : Bits w) (l : Bits h) (m : Fin h→Bits w) :
    augmented b l m=countBefore l h+countBefore (ceiling w h b l m) w := by
  simpa only [Nat.zero_add,augmented] using height_ceiling h 0 b l m w le_rfl

/-- A path with a long boundary segment is ruled out by one of two
tilts. Weak sides can be arbitrary. -/
theorem compare_plain {w h} (b bh bw : Bits w) (l lv lw : Bits h) (m : Fin h→Bits w)
    (r d c : ℕ) (bstrong : ∀ i, bit (b i) ≤ bit (bh i)) (lstrong : ∀ i, bit (l i) ≤ bit (lv i))
    (bshort : countBefore b r ≤ c) (lshort : countBefore l r ≤ c)
    (bgain : countBefore b r+d ≤ countBefore bh r)
    (lgain : countBefore l r+d ≤ countBefore lv r) :
    Barrier c d (augmented b l m) (plain m) (augmented bh lw m) (augmented bw lv m) := by
  apply barrier_height
  · intro k
    by_cases e:k ≤ r
    · exact Or.inl (by simpa using (before_mono b e).trans bshort)
    · have h:=before_difference bstrong (r:=r) (k:=k) (by omega)
      exact Or.inr (Or.inl (by omega))
  · intro k
    by_cases e:k ≤ r
    · exact Or.inl (by simpa using (before_mono l e).trans lshort)
    · have h:=before_difference lstrong (r:=r) (k:=k) (by omega)
      exact Or.inr (Or.inr (by omega))

end DiscreteHammersley

namespace DiscreteHammersley
open Draw
open scoped BigOperators

inductive Entry where | empty | extra | usual
def baseBit : Entry→Bool | .usual => true | _ => false
def extraBit : Entry→Bool | .extra => true | _ => false
def largerBit : Entry→Bool | .empty => false | _ => true

theorem bit_add (x : Entry) : bit (largerBit x)=bit (baseBit x)+bit (extraBit x) := by cases x <;> rfl

noncomputable def coupling (q a : Prob) (hq : q.val<1) (hqa : q.val ≤ a.val) : Draw Entry :=
  let fraction : Prob:=⟨(a.val-q.val)/(1-q.val),div_nonneg (sub_nonneg.mpr hqa) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [a.property.2])⟩
  .branch q (.branch fraction (.sure .empty) (.sure .extra)) (.sure .usual)

theorem coupling_ex (q a : Prob) (hq : q.val<1) (hqa : q.val ≤ a.val) (f : Entry→ℝ) :
    (coupling q a hq hqa).ex f=(1-a.val)*f .empty+(a.val-q.val)*f .extra+q.val*f .usual := by
  simp only [coupling,ex_branch,ex_sure]
  field_simp [show 1-q.val≠0 by linarith]
  ring

noncomputable def difference (q a : Prob) (hqa : q.val ≤ a.val) : Prob :=
  ⟨a.val-q.val,sub_nonneg.mpr hqa,by linarith [a.property.2,q.property.1]⟩

abbrev Edge := Entry×Bool

noncomputable def edges (q a b : Prob) (hq : q.val<1) (hqa : q.val ≤ a.val) : Draw Edge :=
  (coupling q a hq hqa).prod (bern b)

def baseEdge (x : Edge) := baseBit x.1
def plusEdge (x : Edge) := largerBit x.1
def gainEdge (x : Edge) := extraBit x.1
def weakEdge (x : Edge) := x.2

theorem edge_laws (q a b : Prob) (hq : q.val<1) (hqa : q.val ≤ a.val) :
    let d:=edges q a b hq hqa
    Same (d.map baseEdge) (bern q) ∧ Same (d.map plusEdge) (bern a) ∧
      Same (d.map gainEdge) (bern (difference q a hqa)) ∧ Same (d.map weakEdge) (bern b) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> intro f <;>
    simp only [edges,ex_map,ex_prod,ex_const,coupling_ex,ex_bern,baseEdge,baseBit,
      plusEdge,largerBit,gainEdge,extraBit,weakEdge,difference] <;> ring

theorem before_edge_gain {n} (x : Fin n→Edge) (r : ℕ) :
    countBefore (fun i => plusEdge (x i)) r=
      countBefore (fun i => baseEdge (x i)) r+countBefore (fun i => gainEdge (x i)) r := by
  unfold countBefore
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · exact bit_add _
  · simp

abbrev Field (α : Type*) (w h : ℕ) := (Fin w→α) × (Fin h→α) × (Fin h→Bits w)

def fieldDraw (A : Draw α) (p : Prob) (w h : ℕ) : Draw (Field α w h) :=
  (A.iid w).prod ((A.iid h).prod (((bern p).iid w).iid h))

theorem observe_iid (d : Draw α) (f : α→β) (b : Draw β) (hom : Same (d.map f) b)
    (n : ℕ) (g : (Fin n→β)→ℝ) : (d.iid n).ex (fun v => g (fun i => f (v i)))=(b.iid n).ex g := by
  simpa only [ex_map] using ((iid_map d f n).trans (hom.iid n)) g

theorem observe_field (d : Draw α) (p : Prob) (w h : ℕ) (horizontal vertical : α→Bool)
    (a b : Prob) (ha : Same (d.map horizontal) (bern a)) (hb : Same (d.map vertical) (bern b))
    (f : Bits w→Bits h→(Fin h→Bits w)→ℝ) :
    (fieldDraw d p w h).ex (fun x => f (fun i => horizontal (x.1 i)) (fun i => vertical (x.2.1 i)) x.2.2)=
      ((bern a).iid w).ex (fun B => ((bern b).iid h).ex (fun L => (((bern p).iid w).iid h).ex (f B L))) := by
  simp only [fieldDraw,ex_prod]
  rw [←observe_iid d horizontal _ ha w]
  apply congrArg (ex (d.iid w))
  funext B
  exact observe_iid d vertical _ hb h (fun L => (((bern p).iid w).iid h).ex (f (fun i => horizontal (B i)) L))

theorem binomial_abs (p : Prob) (n r : ℕ) :
    ((bern p).iid n).ex (fun v => |(countBefore v r:ℝ)-(min n r:ℕ)*p.val|) ≤
      Real.sqrt ((min n r:ℕ)*p.val) := by
  have h:= (binomial_moments p n r).2
  apply abs_expect_bound _ (fun v => (countBefore v r:ℝ)-(min n r:ℕ)*p.val) _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) p.property.1),h]
  have z:(0:ℝ)≤(min n r:ℕ):=by positivity
  nlinarith [mul_nonneg z (sq_nonneg p.val)]

theorem augmented_abs (d : Draw α) (p : Prob) (w h : ℕ) (horizontal vertical : α→Bool)
    (a b : Prob) (ha : Same (d.map horizontal) (bern a)) (hb : Same (d.map vertical) (bern b))
    (bal : Balance a b p) :
    (fieldDraw d p w h).ex (fun x => |(augmented (fun i => horizontal (x.1 i))
      (fun i => vertical (x.2.1 i)) x.2.2:ℝ)-((w:ℝ)*a.val+(h:ℝ)*b.val)|) ≤
        Real.sqrt ((w:ℝ)*a.val)+Real.sqrt ((h:ℝ)*b.val) := by
  let Z:=((bern p).iid w).iid h
  let A:=(bern a).iid w
  let B:=(bern b).iid h
  let X (x : Bits w) := (countBefore x w:ℝ)-(w:ℝ)*a.val
  let Y (y : Bits h) := (countBefore y h:ℝ)-(h:ℝ)*b.val
  rw [observe_field d p w h horizontal vertical a b ha hb (fun u v m =>
    |(augmented u v m:ℝ)-((w:ℝ)*a.val+(h:ℝ)*b.val)|)]
  have bound (u : Bits w) (v : Bits h) (m : Fin h→Bits w) :
      |(augmented u v m:ℝ)-((w:ℝ)*a.val+(h:ℝ)*b.val)| ≤ |X (ceiling w h u v m)|+|Y v| := by
    rw [augmented_eq,Nat.cast_add]
    have he : (countBefore v h:ℝ)+countBefore (ceiling w h u v m) w-((w:ℝ)*a.val+(h:ℝ)*b.val)=
        X (ceiling w h u v m)+Y v := by dsimp [X,Y];ring
    rw [he]
    exact abs_add_le _ _
  calc
    _ ≤ A.ex (fun u => B.ex (fun v => Z.ex (fun m => |X (ceiling w h u v m)|+|Y v|))) :=
      A.ex_mono (fun u => B.ex_mono (fun v => Z.ex_mono (bound u v)))
    _ = A.ex (fun u => |X u|)+B.ex (fun v => |Y v|) := by
      simp only [ex_add,ex_const]
      rw [ceiling_stationary bal w h (fun x => |X x|)]
    _ ≤ _ := add_le_add (by simpa only [X,min_self] using binomial_abs a w w)
      (by simpa only [Y,min_self] using binomial_abs b h h)

end DiscreteHammersley

namespace DiscreteHammersley
open Draw
open scoped BigOperators

theorem choose_tilt {q p : Prob} (bal : Balance q q p) (hq : 0 < q.val) (small : q.val  ≤  1/4)
    {η : ℝ} (hη : 0 < η) (tiny : η  ≤  1/16) :
    ∃ a b : Prob, a.val=(1+η)*q.val ∧ b.val  ≤  q.val ∧ q.val  ≤  a.val ∧
      Balance a b p ∧ a.val+b.val  ≤  2*q.val+η^2*q.val := by
  let A:=(1+η)*q.val
  have Aq : q.val  ≤  A:=by dsimp [A];nlinarith [mul_nonneg hη.le hq.le]
  have A1 : A  ≤  1:=by
    have e:=mul_le_mul_of_nonneg_right (show 1+η  ≤  2 by linarith) hq.le
    dsimp [A];linarith
  let a : Prob:=⟨A,hq.le.trans Aq,A1⟩
  let X:=p.val*(1-A)
  have X0:0  ≤  X:=mul_nonneg p.property.1 (sub_nonneg.mpr A1)
  let D:=A+X
  have Dq:q.val  ≤  D:=by dsimp [D];linarith
  have D0:0 < D:=hq.trans_le Dq
  let b : Prob:=⟨X/D,div_nonneg X0 D0.le,(div_le_one D0).mpr (by dsimp [D];linarith)⟩
  have mass : b.val*D=X:=(div_mul_cancel₀ X D0.ne')
  have balance : Balance a b p:=by
    change (1-A)*(1-b.val)*p.val=A*b.val
    dsimp [D,X] at mass
    nlinarith only [mass]
  have shift : (A+b.val-2*q.val)*D=(1-p.val)*(η*q.val)^2:=by
    unfold Balance at bal
    have identity : (A+b.val-2*q.val)*D=(1-p.val)*(A-q.val)^2 := by
      dsimp [D,X] at mass ⊢
      nlinarith only [mass,bal]
    rw [identity]
    dsimp [A]
    ring
  have err : A+b.val-2*q.val  ≤  η^2*q.val:=by
    apply (mul_le_mul_iff_left₀ D0).mp
    rw [shift]
    calc
      _  ≤  (η*q.val)^2:=mul_le_of_le_one_left (sq_nonneg _) (by linarith [p.property.1])
      _  ≤  η^2*q.val*D:=by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg η) hq.le) (sub_nonneg.mpr Dq)]
  have smallerr : η^2*q.val  ≤  η*q.val:=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hη.le (show 0 ≤ 1-η by linarith)]) hq.le
  refine ⟨a,b,rfl,?_,Aq,balance,?_⟩
  · dsimp [A] at err
    linarith
  · change A+b.val  ≤  _
    linarith

theorem balance_swap {a b p : Prob} (h : Balance a b p) : Balance b a p := by
  unfold Balance at *
  rw [mul_comm (1-b.val),h,mul_comm]

structure Readings where
  base : ℕ
  horizontal : ℕ
  vertical : ℕ
  bottom : ℕ
  left : ℕ
  gainBottom : ℕ
  gainLeft : ℕ
  ground : ℕ

def readings {n} (r : ℕ) (x : Field Edge n n) : Readings where
  base:=augmented (fun i => baseEdge (x.1 i)) (fun i => baseEdge (x.2.1 i)) x.2.2
  horizontal:=augmented (fun i => plusEdge (x.1 i)) (fun i => weakEdge (x.2.1 i)) x.2.2
  vertical:=augmented (fun i => weakEdge (x.1 i)) (fun i => plusEdge (x.2.1 i)) x.2.2
  bottom:=countBefore (fun i => baseEdge (x.1 i)) r
  left:=countBefore (fun i => baseEdge (x.2.1 i)) r
  gainBottom:=countBefore (fun i => gainEdge (x.1 i)) r
  gainLeft:=countBefore (fun i => gainEdge (x.2.1 i)) r
  ground:=plain x.2.2

def Readings.bound (z : Readings) :=
  Barrier (max z.bottom z.left) (min z.gainBottom z.gainLeft) z.base z.ground z.horizontal z.vertical

theorem readings_bound {n} (r : ℕ) (x : Field Edge n n) : (readings r x).bound := by
  apply compare_plain
  · intro i
    change bit (baseBit _)  ≤  bit (largerBit _)
    rw [bit_add]
    omega
  · intro i
    change bit (baseBit _)  ≤  bit (largerBit _)
    rw [bit_add]
    omega
  · exact le_max_left _ _
  · exact le_max_right _ _
  · rw [before_edge_gain]
    exact Nat.add_le_add_left (min_le_left _ _) _
  · rw [before_edge_gain]
    exact Nat.add_le_add_left (min_le_right _ _) _

def Readings.deviation (s : Readings) (t tilted short gain : ℝ) :=
  |(s.base:ℝ)-2*t|+|(s.horizontal:ℝ)-tilted|+|(s.vertical:ℝ)-tilted|+
  |(s.bottom:ℝ)-short|+|(s.left:ℝ)-short|+|(s.gainBottom:ℝ)-gain|+|(s.gainLeft:ℝ)-gain|

theorem Readings.dev_nonneg (s : Readings) (t m b g : ℝ) : 0 ≤ s.deviation t m b g:=by
  unfold deviation
  positivity

theorem Readings.good {s : Readings} (bound : s.bound) {t m b g K : ℝ}
    (close : s.deviation t m b g < K) (hm : m  ≤  2*t+K) (hg : 6*K  ≤  g) (hK : 0 < K) :
    2*t-b-2*K  ≤  (s.ground:ℝ) := by
  unfold deviation at close
  have A:=abs_nonneg ((s.base:ℝ)-2*t)
  have B:=abs_nonneg ((s.horizontal:ℝ)-m)
  have C:=abs_nonneg ((s.vertical:ℝ)-m)
  have D:=abs_nonneg ((s.bottom:ℝ)-b)
  have E:=abs_nonneg ((s.left:ℝ)-b)
  have F:=abs_nonneg ((s.gainBottom:ℝ)-g)
  have G:=abs_nonneg ((s.gainLeft:ℝ)-g)
  have low : 2*t-K  <  (s.base:ℝ):=by linarith [neg_le_abs ((s.base:ℝ)-2*t)]
  have hi : (s.horizontal:ℝ) < m+K:=by linarith [le_abs_self ((s.horizontal:ℝ)-m)]
  have vi : (s.vertical:ℝ) < m+K:=by linarith [le_abs_self ((s.vertical:ℝ)-m)]
  have sh : (max s.bottom s.left:ℕ) < b+K:=by
    rw [Nat.cast_max]
    exact max_lt (by linarith [le_abs_self ((s.bottom:ℝ)-b)]) (by linarith [le_abs_self ((s.left:ℝ)-b)])
  have gn : g-K < (min s.gainBottom s.gainLeft:ℕ):=by
    rw [Nat.cast_min]
    exact lt_min (by linarith [neg_le_abs ((s.gainBottom:ℝ)-g)]) (by linarith [neg_le_abs ((s.gainLeft:ℝ)-g)])
  rcases bound with h|h|h
  · have real : (s.base:ℝ)  ≤  (s.ground:ℝ)+(max s.bottom s.left:ℕ):=by exact_mod_cast h
    linarith
  · have real : (s.base:ℝ)+(min s.gainBottom s.gainLeft:ℕ)  ≤  (s.horizontal:ℝ):=by exact_mod_cast h
    linarith
  · have real : (s.base:ℝ)+(min s.gainBottom s.gainLeft:ℕ)  ≤  (s.vertical:ℝ):=by exact_mod_cast h
    linarith

/-- A nonnegative score that exceeds its target when total error is small. -/
theorem mean_of_good (d : Draw α) (f e : α→ℝ) {T K : ℝ} (hT : 0  ≤  T) (hK : 0 < K)
    (hf : ∀ x, 0  ≤  f x) (he : ∀ x, 0  ≤  e x) (good : ∀ x, e x < K → T  ≤  f x) :
    T-(T/K)*d.ex e  ≤  d.ex f := by
  have point (x : α) : T-(T/K)*e x  ≤  f x := by
    by_cases sx:e x < K
    · exact (sub_le_self _ (mul_nonneg (div_nonneg hT hK.le) (he x))).trans (good x sx)
    · have prod:=mul_le_mul_of_nonneg_left (le_of_not_gt sx) (div_nonneg hT hK.le)
      rw [div_mul_cancel₀ T hK.ne'] at prod
      linarith [hf x]
  simpa only [ex_sub,ex_const,ex_mul] using d.ex_mono point

end DiscreteHammersley

namespace DiscreteHammersley
open Draw Real
open scoped BigOperators

theorem prefix_abs_first (d : Draw α) (p a : Prob) (n r : ℕ) (f : α→Bool)
    (h : Same (d.map f) (bern a)) (hr : r ≤ n) :
    (fieldDraw d p n n).ex (fun x => |(countBefore (fun i => f (x.1 i)) r:ℝ)-(r:ℝ)*a.val|) ≤
      sqrt ((r:ℝ)*a.val) := by
  simp only [fieldDraw,ex_prod,ex_const]
  rw [observe_iid d f _ h n (fun v => |(countBefore v r:ℝ)-(r:ℝ)*a.val|)]
  simpa only [min_eq_right hr] using binomial_abs a n r

theorem prefix_abs_second (d : Draw α) (p a : Prob) (n r : ℕ) (f : α→Bool)
    (h : Same (d.map f) (bern a)) (hr : r ≤ n) :
    (fieldDraw d p n n).ex (fun x => |(countBefore (fun i => f (x.2.1 i)) r:ℝ)-(r:ℝ)*a.val|) ≤
      sqrt ((r:ℝ)*a.val) := by
  simp only [fieldDraw,ex_prod,ex_const]
  rw [observe_iid d f _ h n (fun v => |(countBefore v r:ℝ)-(r:ℝ)*a.val|)]
  simpa only [min_eq_right hr] using binomial_abs a n r

private theorem sqrt_le_double {x t : ℝ} (ht : 0 ≤ t) (h : x ≤ 2*t) : sqrt x ≤ 2*sqrt t := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith only [h,ht,Real.sq_sqrt ht]⟩

theorem deviation_bound {q p a b : Prob} (hq : q.val < 1) (hqa : q.val ≤ a.val)
    (ha : a.val ≤ 2*q.val) (hb : b.val ≤ q.val) (baseBal : Balance q q p)
    (tiltBal : Balance a b p) {n r : ℕ} (hr : r ≤ n) :
    let D:=fieldDraw (edges q a b hq hqa) p n n
    let t:=(n:ℝ)*q.val
    let m:=(n:ℝ)*a.val+n*b.val
    let s:=(r:ℝ)*q.val
    let g:=(r:ℝ)*(a.val-q.val)
    D.ex (fun x => (readings r x).deviation t m s g) ≤ 16*sqrt t := by
  intro F t m s g
  let d:=edges q a b hq hqa
  let e:=difference q a hqa
  obtain ⟨qLaw,aLaw,gLaw,bLaw⟩:=edge_laws q a b hq hqa
  have E0:=augmented_abs d p n n baseEdge baseEdge q q qLaw qLaw baseBal
  have E1:=augmented_abs d p n n plusEdge weakEdge a b aLaw bLaw tiltBal
  have E2:=augmented_abs d p n n weakEdge plusEdge b a bLaw aLaw (balance_swap tiltBal)
  have EB:=prefix_abs_first d p q n r baseEdge qLaw hr
  have EL:=prefix_abs_second d p q n r baseEdge qLaw hr
  have EG:=prefix_abs_first d p e n r gainEdge gLaw hr
  have EH:=prefix_abs_second d p e n r gainEdge gLaw hr
  have t0:0 ≤ t:=mul_nonneg (Nat.cast_nonneg _) q.property.1
  have na:sqrt ((n:ℝ)*a.val) ≤ 2*sqrt t:=
    sqrt_le_double t0 (by dsimp [t];nlinarith only [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (sub_nonneg.mpr ha)])
  have nb:sqrt ((n:ℝ)*b.val) ≤ sqrt t:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have rs:sqrt ((r:ℝ)*q.val) ≤ sqrt t:=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) q.property.1)
  have rg:sqrt ((r:ℝ)*e.val) ≤ sqrt t:=by
    apply Real.sqrt_le_sqrt
    have e1:e.val ≤ q.val:=by change a.val-q.val ≤ q.val;linarith
    exact mul_le_mul (by exact_mod_cast hr) e1 e.property.1 (Nat.cast_nonneg _)
  have double : 2*t=(n:ℝ)*q.val+n*q.val:=by dsimp [t];ring
  have revm:(n:ℝ)*b.val+n*a.val=m:=by dsimp [m];ring
  rw [revm] at E2
  change F.ex (fun x => |((readings r x).base:ℝ)-2*t|+
      |((readings r x).horizontal:ℝ)-m|+|((readings r x).vertical:ℝ)-m|+
      |((readings r x).bottom:ℝ)-s|+|((readings r x).left:ℝ)-s|+
      |((readings r x).gainBottom:ℝ)-g|+|((readings r x).gainLeft:ℝ)-g|) ≤ _
  simp only [double,ex_add]
  dsimp only [F,d,e,difference,t,m,s,g,readings] at *
  linarith only [E0,E1,E2,EB,EL,EG,EH,na,nb,rs,rg,Real.sqrt_nonneg ((n:ℝ)*q.val)]

/-- A finite lower bound for the unaugmented strict-chain height. -/
theorem plain_lower {p q : Prob} (bal : Balance q q p) (hq : 0 < q.val) (small : q.val ≤ 1/4)
    {η : ℝ} (hη : 0 < η) (tiny : η ≤ 1/16) {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (rlo : 6*η*(n:ℝ) ≤ r) (rhi : (r:ℝ) ≤ 8*η*n) :
    let t:=(n:ℝ)*q.val
    (2-8*η-2*η^2)*t-(32/η^2)*sqrt t ≤ (((bern p).iid n).iid n).ex (fun m => (plain m:ℝ)) := by
  intro t
  obtain ⟨a,b,ha,hb,hqa,bal',meanTilt⟩:=choose_tilt bal hq small hη tiny
  have lt1:q.val < 1:=by linarith
  let d:=edges q a b lt1 hqa
  let F:=fieldDraw d p n n
  let m:=(n:ℝ)*a.val+n*b.val
  let s:=(r:ℝ)*q.val
  let g:=(r:ℝ)*(a.val-q.val)
  let K:=η^2*t
  let T:=(2-8*η-2*η^2)*t
  have t0:0 < t:=mul_pos (by exact_mod_cast hn) hq
  have K0:0 < K:=mul_pos (sq_pos_of_pos hη) t0
  have sBound:s ≤ 8*η*t:=by
    dsimp [s,t]
    nlinarith only [mul_nonneg (sub_nonneg.mpr rhi) hq.le]
  have gBound:6*K ≤ g:=by
    dsimp [g,K,t]
    rw [ha]
    nlinarith only [mul_nonneg (mul_nonneg hη.le hq.le) (sub_nonneg.mpr rlo)]
  have mBound:m ≤ 2*t+K:=by
    dsimp [m,t,K]
    nlinarith only [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (sub_nonneg.mpr meanTilt)]
  have hT:0 ≤ T:=by
    apply mul_nonneg _ t0.le
    nlinarith [mul_nonneg hη.le (show 0 ≤ 1-η by linarith)]
  have T2:T ≤ 2*t:=by
    apply mul_le_mul_of_nonneg_right _ t0.le
    nlinarith [sq_nonneg η]
  have smalla:a.val ≤ 2*q.val:=by
    rw [ha]
    exact mul_le_mul_of_nonneg_right (by linarith) hq.le
  let err (x : Field Edge n n):=(readings r x).deviation t m s g
  have errBound : F.ex err ≤ 16*sqrt t:=deviation_bound lt1 hqa smalla hb bal bal' hr
  have main:=mean_of_good F (fun x => ((readings r x).ground:ℝ)) err hT K0
    (fun _ => Nat.cast_nonneg _) (fun x => (readings r x).dev_nonneg _ _ _ _) (by
      intro x hx
      have low:=Readings.good (readings_bound r x) hx mBound gBound K0
      dsimp [T,K] at *
      linarith only [low,sBound])
  have division : T/K ≤ 2/η^2:=by
    apply (div_le_div_iff₀ K0 (sq_pos_of_pos hη)).mpr
    dsimp [K]
    nlinarith only [mul_nonneg (sub_nonneg.mpr T2) (sq_nonneg η)]
  have discount:=mul_le_mul division errBound (F.ex_nonneg fun x => (readings r x).dev_nonneg _ _ _ _)
    (div_nonneg (by norm_num) (sq_nonneg η))
  have formula : (2/η^2)*(16*sqrt t)=(32/η^2)*sqrt t:=by ring
  rw [formula] at discount
  have equality : F.ex (fun x => ((readings r x).ground:ℝ))=(((bern p).iid n).iid n).ex (fun x => (plain x:ℝ)):=by
    simp only [F,fieldDraw,ex_prod,readings,ex_const]
  rw [equality] at main
  linarith only [discount,main]

end DiscreteHammersley

namespace DiscreteHammersley
open Draw Real
open scoped BigOperators

def atom (p : Prob) (b : Bool) : ℝ := if b then p.val else 1-p.val

theorem iid_atom (p : Prob) (n : ℕ) (f : Bits n→ℝ) :
    ((bern p).iid n).ex f=∑ v : Bits n, (∏ i, atom p (v i))*f v := by
  classical
  induction n with
  | zero =>
    simp [iid]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    let e:=Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [←e.sum_comp (fun v => (∏ i, atom p (v i))*f v),Fintype.sum_prod_type,ex_iid_cons,ex_bern]
    have term (b : Bool) (v : Bits n) :
        ((∏ i, atom p (e (b,v) i))*f (e (b,v)))=
          atom p b*((∏ i,atom p (v i))*f (Fin.cons b v)):=by
      change (∏ i, atom p (Fin.cons (α:=fun _ => Bool) b v i))*f (Fin.cons b v)=_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [term,←Finset.mul_sum]
    rw [Fintype.sum_bool]
    simp only [atom,Bool.false_eq_true,if_false,if_true]
    rw [ih,ih]
    unfold atom
    ring

def reorder {w} (σ : Equiv.Perm (Fin w)) (v : Bits w) : Bits w:=fun i => v (σ.symm i)

theorem iid_exchange (p : Prob) {w} (σ : Equiv.Perm (Fin w)) :
    Same (((bern p).iid w).map (reorder σ)) ((bern p).iid w) := by
  classical
  intro f
  rw [ex_map,iid_atom,iid_atom]
  let e:Bits w≃Bits w:=σ.arrowCongr (Equiv.refl Bool)
  have eqn (v : Bits w) : (∏ i,atom p (e v i))=∏ i, atom p (v i) :=
    σ.symm.prod_comp (fun i => atom p (v i))
  have re:=e.sum_comp (fun v => (∏ i,atom p (v i))*f v)
  simp only [eqn] at re
  exact re

theorem matrix_exchange (p : Prob) {w h} (σ : Equiv.Perm (Fin w))
    (f : (Fin h→Bits w)→ℝ) :
    ((((bern p).iid w).iid h).ex (fun z => f (fun i => reorder σ (z i))))=
      (((bern p).iid w).iid h).ex f :=
  observe_iid ((bern p).iid w) (reorder σ) _ (iid_exchange p σ) h f

theorem iid_coordinate (d : Draw α) (n : ℕ) (i : Fin n) :
    Same ((d.iid n).map (fun v => v i)) d := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      intro f
      simp only [ex_map,ex_iid_cons,Fin.cons_zero,ex_const]
    | succ i =>
      intro f
      simpa only [ex_map,ex_iid_cons,Fin.cons_succ,ex_const] using ih i f

def allMarks {w h} (m : Fin h→Bits w) : ℕ := ∑ i, countBefore (m i) w

def colMarks {w h} (m : Fin h→Bits w) (c : Fin w) : ℕ := countBefore (fun i => m i c) h

theorem all_moments (p : Prob) (w h : ℕ) :
    let d:=((bern p).iid w).iid h
    let μ:=(h:ℝ)*(w:ℝ)*p.val
    d.ex (fun z => (allMarks z:ℝ))=μ ∧
      d.ex (fun z => ((allMarks z:ℝ)-μ)^2)=μ*(1-p.val) := by
  intro d μ
  let A:=(bern p).iid w
  let f (_ : Fin h) (v : Bits w):=(countBefore v w:ℝ)
  have row:=binomial_moments p w w
  rw [min_self] at row
  have need (i : Fin h) : A.ex (f i)=(w:ℝ)*p.val:=row.1
  have vrow (i : Fin h) : A.ex (fun x => (f i x-A.ex (f i))^2)=(w:ℝ)*(p.val*(1-p.val)):=by
    rw [need i];exact row.2
  have m: (∑ i : Fin h, A.ex (f i))=μ:=by
    simp only [need,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,μ];ring
  have v:(∑ i : Fin h,A.ex (fun x => (f i x-A.ex (f i))^2))=μ*(1-p.val):=by
    simp only [vrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,μ];ring
  have cast (z : Fin h→Bits w) : (allMarks z:ℝ)=∑ i, f i (z i):=by simp [allMarks,f]
  constructor
  · simp only [cast]
    exact (iid_sum_mean A h f).trans m
  · simpa only [cast,m] using (iid_sum_var A h f).trans v

theorem original_grid_abs (p : Prob) (w h : ℕ) :
    let μ:=(h:ℝ)*(w:ℝ)*p.val
    (((bern p).iid w).iid h).ex (fun z => |(allMarks z:ℝ)-μ|) ≤ sqrt μ := by
  intro μ
  have mu0:0 ≤ μ:=mul_nonneg (by positivity) p.property.1
  apply abs_expect_bound _ (fun z => (allMarks z:ℝ)-μ) _ (sqrt_nonneg _)
  rw [sq_sqrt mu0,(all_moments p w h).2]
  exact mul_le_of_le_one_right mu0 (by linarith [p.property.1])

theorem col_factorial (p : Prob) (w h : ℕ) (c : Fin w) :
    (((bern p).iid w).iid h).ex (fun z => (colMarks z c:ℝ)*((colMarks z c:ℝ)-1)) ≤
      ((h:ℝ)*p.val)^2 := by
  let D:=(bern p).iid h
  let X (v : Bits h):=(countBefore v h:ℝ)
  let μ:=(h:ℝ)*p.val
  have M:=binomial_moments p h h
  rw [min_self] at M
  change D.ex X=μ ∧ D.ex (fun v => (X v-μ)^2)=(h:ℝ)*(p.val*(1-p.val)) at M
  obtain ⟨mean,var⟩:=M
  rw [ex_sq_center,mean] at var
  change _ ≤ μ^2
  rw [show (((bern p).iid w).iid h).ex (fun z => (colMarks z c:ℝ)*((colMarks z c:ℝ)-1))=
    D.ex (fun v => X v*(X v-1)) from
      observe_iid ((bern p).iid w) (fun u => u c) (bern p) (iid_coordinate (bern p) w c) h (fun v => X v*(X v-1))]
  have eqn (v : Bits h):X v*(X v-1)=X v^2-X v:=by ring
  simp only [eqn,ex_sub,mean]
  dsimp [μ] at *
  nlinarith only [var,mul_nonneg (Nat.cast_nonneg h (α:=ℝ)) (sq_nonneg p.val)]

end DiscreteHammersley

namespace DiscreteHammersley
open Draw RankWord
open scoped BigOperators

theorem longest_subword {u v : List ℕ} (h : u.Sublist v) (t : ℕ) : longest u t ≤ longest v t := by
  obtain ⟨s,hs,hp,hb,he⟩:=longest_attained u t
  exact le_longest ⟨s,hs.trans h,hp,hb,he⟩

theorem longest_loss {u v : List ℕ} (h : u.Sublist v) (t : ℕ) :
    longest v t+u.length ≤ longest u t+v.length := by
  induction h generalizing t with
  | slnil => simp
  | @cons u₀ v₀ x hv ih =>
    have base:=ih t
    rw [longest_step]
    simp only [List.length_cons]
    by_cases hx:x<t
    · have mono:=longest_mono_threshold v₀ hx.le
      simp only [if_pos hx]
      omega
    · simp only [if_neg hx]
      omega
  | cons_cons x hv ih =>
    have h0:=ih t
    have h1:=ih x
    simp only [longest_step,List.length_cons]
    split <;> omega

def rowLetters {w} (z : Bits w) := (List.finRange w).filter z

/-- The time-reversed list of all marked columns. Ties in one row can
be ordered arbitrarily for the upper bound by a subsequence length. -/
def prefixWord {w} (row : ℕ→Bits w) : ℕ→List (Fin w)
  | 0 => []
  | n+1 => rowLetters (row n)++prefixWord row n

def rowAt {w h} (z : Fin h→Bits w) (i : ℕ) : Bits w :=
  if e:i<h then z ⟨i,e⟩ else fun _ => false

def relabel {w h} (σ : Equiv.Perm (Fin w)) (z : Fin h→Bits w) : Fin h→Bits w :=
  fun i j => z i (σ.symm j)

def relMark {w} (row : ℕ→Bits w) (σ : Equiv.Perm (Fin w)) (i j : ℕ) : Bool :=
  if h:j<w then row i (σ.symm ⟨j,h⟩) else false

theorem relMark_eq {w h} (σ : Equiv.Perm (Fin w)) (z : Fin h→Bits w) (i j : ℕ) :
    relMark (rowAt z) σ i j=getMark (relabel σ z) i j := by
  by_cases hi:i<h <;> by_cases hj:j<w <;> simp [relMark,getMark,getBit,relabel,rowAt,hi,hj]

theorem prefix_length_bound {w} (row : ℕ→Bits w) (σ : Equiv.Perm (Fin w)) (i j : ℕ) (hj : j ≤ w) :
    height (fun _ => 0) (fun _ => 0) (relMark row σ) i j ≤
      longest ((prefixWord row i).map (fun c => (σ c).val)) j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    let f (c : Fin w):=(σ c).val
    let old:=(prefixWord row i).map f
    let more:=(rowLetters (row i)).map f
    have oldin:old.Sublist (more++old):=List.sublist_append_right _ _
    have newWord : (prefixWord row (i+1)).map f=more++old:=by simp [prefixWord,old,more]
    induction j with
    | zero => simp
    | succ j jh =>
      have hj':j<w:=by omega
      rw [height_step]
      change _ ≤ longest ((prefixWord row (i+1)).map f) (j+1)
      rw [newWord]
      apply max_le
      · apply max_le
        · have hold:=jh (by omega)
          change _ ≤ longest ((prefixWord row (i+1)).map f) j at hold
          rw [newWord] at hold
          exact hold.trans (longest_mono_threshold _ (Nat.le_succ _))
        · exact (ih _ hj).trans (longest_subword oldin _)
      · let c:Fin w:=σ.symm ⟨j,hj'⟩
        by_cases mark:row i c=true
        · have inrow:c∈rowLetters (row i):=by simp [rowLetters,mark]
          have value:f c=j:=by simp [f,c]
          have hmem:j∈more:=List.mem_map.mpr ⟨c,inrow,value⟩
          have keep:(j::old).Sublist (more++old):=by
            simpa only [List.singleton_append] using (List.singleton_sublist.mpr hmem).append_right old
          have gain:longest old j+1 ≤ longest (j::old) (j+1):=by
            rw [longest_step,if_pos (Nat.lt_succ_self _)]
            exact le_max_right _ _
          have added:bit (relMark row σ i j)=1:=by simpa [relMark,hj',c] using congrArg bit mark
          rw [added]
          exact (Nat.add_le_add_right (ih j (by omega)) 1).trans (gain.trans (longest_subword keep _))
        · have no:row i c=false:=Bool.eq_false_iff.mpr mark
          have none:bit (relMark row σ i j)=0:=by simpa [relMark,hj',c] using congrArg bit no
          rw [none,Nat.add_zero]
          exact (ih j (by omega)).trans ((longest_subword oldin _).trans (longest_mono_threshold _ (Nat.le_succ _)))

def boardWord {w h} (z : Fin h→Bits w) := prefixWord (rowAt z) h

theorem plain_relabel_le {w h} (σ : Equiv.Perm (Fin w)) (z : Fin h→Bits w) :
    (plain (relabel σ z):ℝ) ≤ wordScore (((boardWord z).dedup).map (fun c => (σ c).val))+
        (((boardWord z).length:ℝ)-((boardWord z).dedup.length:ℝ)) := by
  let l:=boardWord z
  let f (c : Fin w):=(σ c).val
  have pr:=prefix_length_bound (rowAt z) σ h w le_rfl
  have markeq:relMark (rowAt z) σ=getMark (relabel σ z):=funext fun i => funext fun j => relMark_eq σ z i j
  rw [markeq] at pr
  have loss:=longest_loss ((List.dedup_sublist l).map f) w
  simp only [List.length_map] at loss
  have full:=full_row (w:=l.dedup.map f) (t:=w) (by
    intro k hk
    obtain ⟨c,_,rfl⟩:=List.mem_map.mp hk
    exact (σ c).isLt)
  rw [full] at loss
  change plain (relabel σ z) ≤ longest (l.map f) w at pr
  have bound : plain (relabel σ z)+l.dedup.length ≤ (raw (l.dedup.map f)).1.count 0+l.length:=by omega
  have re : (plain (relabel σ z):ℝ)+(l.dedup.length:ℝ) ≤ (((raw (l.dedup.map f)).1.count 0:ℕ):ℝ)+l.length:=by exact_mod_cast bound
  change _ ≤ (((raw (l.dedup.map f)).1.count 0:ℕ):ℝ)+((l.length:ℝ)-l.dedup.length)
  linarith

end DiscreteHammersley

namespace DiscreteHammersley
open RankWord
open scoped BigOperators

theorem invariant_take (m : ℕ) : OrderInvariant (fun w => wordScore (w.take m)) := by
  intro w f h
  simpa only [List.map_take] using invariant_score (w.take m) f h

theorem prefix_uniform (n m : ℕ) (hm : m ≤ n) :
    wordAvg n (fun w => wordScore (w.take m))=meanWidth m := by
  induction n generalizing m with
  | zero =>
    obtain rfl:m=0:=by omega
    simpa [wordAvg,meanWidth,wordScore,permWord,raw] using wordAvg_lis 0
  | succ n ih =>
    by_cases whole:m=n+1
    · subst m
      rw [←wordAvg_lis]
      unfold wordAvg
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change wordScore ((permWord σ).take (n+1))=wordScore (permWord σ)
      rw [List.take_of_length_le (by simp [permWord])]
    · have small:m ≤ n:=by omega
      have drop:=wordAvg_drop n (invariant_take m)
      rw [←ih m small,←drop]
      unfold wordAvg
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change wordScore ((permWord σ).take m)=wordScore ((permWord σ).dropLast.take m)
      rw [List.dropLast_eq_take,List.take_take]
      simp only [permWord,List.length_map,List.length_reverse,List.length_finRange,Nat.add_sub_cancel]
      rw [min_eq_left small]

theorem complete_order {n} (l : List (Fin n)) (hl : l.Nodup) :
    ∃ τ : Equiv.Perm (Fin n), ((List.finRange n).reverse.map (fun i => τ i)).take l.length=l := by
  let tail:=(List.finRange n).filter (fun x => decide (x∉l))
  let v:=l++tail
  have nv:v.Nodup:=List.nodup_append.mpr ⟨hl,(List.nodup_finRange n).filter _,by
    intro a ha b hb eqn
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp hb).2 ha).elim⟩
  have pv:v.Perm (List.finRange n):=(List.perm_ext_iff_of_nodup nv (List.nodup_finRange n)).mpr (by
    intro z
    by_cases hz:z∈l <;> simp [v,tail,hz])
  have len:v.length=n:=pv.length_eq.trans List.length_finRange
  have back:v.reverse.length=n:=by simpa using len
  let f (i : Fin n):=v.reverse.get (Fin.cast back.symm i)
  have fi:Function.Injective f:=by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin v.reverse.length => x.val) ((List.nodup_reverse.mpr nv).get_inj_iff.mp h))
  let τ:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have enumerated:(List.finRange n).map (fun i => τ i)=v.reverse:=by
    apply List.ext_getElem (by simp [back])
    intro i hi hv
    simp only [List.getElem_map,List.getElem_finRange]
    rfl
  refine ⟨τ,?_⟩
  rw [List.map_reverse,enumerated,List.reverse_reverse]
  exact List.take_left

noncomputable def permAvg (n : ℕ) (f : Equiv.Perm (Fin n)→ℝ) := (∑ σ, f σ)/(n.factorial:ℝ)

theorem permAvg_const (n : ℕ) (c : ℝ) : permAvg n (fun _ => c)=c := by
  simp only [permAvg,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (n.factorial:ℝ)≠0 by positivity]

theorem permAvg_add (n : ℕ) (f g : Equiv.Perm (Fin n)→ℝ) :
    permAvg n (fun p => f p+g p)=permAvg n f+permAvg n g := by simp only [permAvg,Finset.sum_add_distrib,add_div]

theorem permAvg_le (n : ℕ) {f g : Equiv.Perm (Fin n)→ℝ} (h : ∀ σ, f σ ≤ g σ) : permAvg n f ≤ permAvg n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem distinct_pattern (n : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    permAvg n (fun σ => wordScore (l.map (fun c => (σ c).val)))=meanWidth l.length := by
  obtain ⟨τ,take⟩:=complete_order l hl
  have hm:l.length ≤ n:=by rw [←List.toFinset_card_of_nodup hl];simpa using l.toFinset.card_le_univ
  rw [←prefix_uniform n l.length hm]
  let val (σ : Equiv.Perm (Fin n)):=wordScore ((permWord σ).take l.length)
  have e (σ : Equiv.Perm (Fin n)) : l.map (fun c => (σ c).val)=(permWord (σ*τ)).take l.length := by
    calc
      _ = (((List.finRange n).reverse.map (fun i => τ i)).take l.length).map (fun c => (σ c).val) :=
        congrArg (List.map (fun c => (σ c).val)) take.symm
      _ = _ := by simp only [List.map_take,List.map_map,permWord,Equiv.Perm.mul_apply,Function.comp_def]
  let R : Equiv.Perm (Equiv.Perm (Fin n)):=
    ⟨fun x => x*τ,fun x => x*τ⁻¹,fun x => by simp,fun x => by simp⟩
  have eqn:=Equiv.sum_comp R val
  change (∑ x, val (x*τ))=∑ x, val x at eqn
  unfold permAvg wordAvg
  congr 1
  simpa only [e,val] using eqn

end DiscreteHammersley

namespace DiscreteHammersley
open Draw RankWord LISPivot
open scoped BigOperators

theorem sums_count {n} (l : List (Fin n)) : (∑ c : Fin n, l.count c)=l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,ih,List.length_cons]
    simp

theorem row_count {w} (z : Bits w) (c : Fin w) : (rowLetters z).count c=bit (z c) := by
  cases e:z c with
  | false =>
    rw [bit_false,List.count_eq_zero.mpr]
    simp [rowLetters,e]
  | true =>
    rw [bit_true]
    exact List.count_eq_one_of_mem ((List.nodup_finRange w).filter _) (by simp [rowLetters,e])

theorem prefix_count {w} (f : ℕ→Bits w) (h : ℕ) (c : Fin w) :
    (prefixWord f h).count c=∑ i∈Finset.range h, bit (f i c) := by
  induction h with
  | zero => simp [prefixWord]
  | succ h ih => simp only [prefixWord,List.count_append,row_count,ih,Finset.sum_range_succ];omega

theorem board_count {w h} (z : Fin h→Bits w) (c : Fin w) :
    (boardWord z).count c=colMarks z c := by
  rw [boardWord,prefix_count,←Fin.sum_univ_eq_sum_range (fun i => bit (rowAt z i c))]
  simp [colMarks,countBefore,rowAt]

theorem length_board {w h} (z : Fin h→Bits w) : (boardWord z).length=allMarks z := by
  rw [←sums_count,allMarks]
  simp only [board_count,colMarks,countBefore,Fin.isLt,if_true]
  exact Finset.sum_comm

theorem collision_bound {w h} (z : Fin h→Bits w) :
    ((boardWord z).length:ℝ)-((boardWord z).dedup.length:ℝ) ≤
      ∑ c, (colMarks z c:ℝ)*((colMarks z c:ℝ)-1) := by
  let l:=boardWord z
  have term (c : Fin w) : (l.count c:ℝ)-(l.dedup.count c:ℝ) ≤ (l.count c:ℝ)*((l.count c:ℝ)-1) := by
    by_cases e:c∈l
    · have hn:=List.count_pos_iff.mpr e
      simp only [List.count_dedup,e,if_true,Nat.cast_one]
      nlinarith [sq_nonneg ((l.count c:ℝ)-1)]
    · simp [List.count_dedup,e,List.count_eq_zero.mpr e]
  change (l.length:ℝ)-(l.dedup.length:ℝ) ≤ _
  rw [←sums_count l,←sums_count l.dedup,Nat.cast_sum,Nat.cast_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro c _
  simpa only [l,board_count] using term c

theorem relabel_average {w h} (z : Fin h→Bits w) :
    permAvg w (fun σ => (plain (relabel σ z):ℝ)) ≤
      meanWidth (boardWord z).length+
        ∑ c, (colMarks z c:ℝ)*((colMarks z c:ℝ)-1) := by
  let l:=boardWord z
  have bound:=permAvg_le w (fun σ => plain_relabel_le σ z)
  rw [permAvg_add,permAvg_const,distinct_pattern w l.dedup (List.nodup_dedup l)] at bound
  exact bound.trans (add_le_add (mean_mono (List.dedup_sublist l).length_le) (collision_bound z))

theorem ex_div_const (d : Draw α) (f : α→ℝ) (c : ℝ) : d.ex (fun x => f x/c)=d.ex f/c := by
  simp only [div_eq_inv_mul,ex_mul]

theorem ex_permAvg (d : Draw α) (n : ℕ) (f : α→Equiv.Perm (Fin n)→ℝ) :
    d.ex (fun x => permAvg n (f x))=permAvg n (fun σ => d.ex (fun x => f x σ)) := by
  simp only [permAvg,ex_div_const,ex_sum]

theorem sparse_upper (p : Prob) (w h target : ℕ) (density : (h:ℝ)*w*p.val=target) :
    (((bern p).iid w).iid h).ex (fun z => (plain z:ℝ)) ≤
      meanWidth target+1+(w:ℝ)*((h:ℝ)*p.val)^2 := by
  let D:=((bern p).iid w).iid h
  let X (z : Fin h→Bits w):=(plain z:ℝ)
  let N (z : Fin h→Bits w):=(allMarks z:ℝ)
  let A (z : Fin h→Bits w):=|N z-(target:ℝ)|/scale (target+1)
  let C (z : Fin h→Bits w):=∑ c, (colMarks z c:ℝ)*((colMarks z c:ℝ)-1)
  have eqn : D.ex (fun z => permAvg w (fun σ => X (relabel σ z)))=D.ex X:=by
    rw [ex_permAvg]
    have same (σ : Equiv.Perm (Fin w)) : D.ex (fun z => X (relabel σ z))=D.ex X:=
      matrix_exchange p σ X
    simp only [same,permAvg_const]
  have den:=scale_pos (Nat.succ_pos target)
  have bounds (z : Fin h→Bits w) :
      permAvg w (fun σ => X (relabel σ z)) ≤ meanWidth target+A z+C z:=by
    have first:=relabel_average z
    rw [length_board] at first
    have tail : max ((allMarks z:ℝ)-target) 0/scale (target+1) ≤ A z:=
      div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) den.le
    exact first.trans (add_le_add ((mean_overshoot target (allMarks z)).trans (add_le_add le_rfl tail)) le_rfl)
  have Nerr : D.ex A ≤ 1:=by
    have err:=original_grid_abs p w h
    rw [density] at err
    change D.ex (fun z => |N z-(target:ℝ)|/scale (target+1)) ≤ 1
    rw [ex_div_const]
    apply (div_le_one den).mpr
    apply err.trans
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ target)
  have Cerr : D.ex C ≤ (w:ℝ)*((h:ℝ)*p.val)^2:=by
    change D.ex (fun z => ∑ c, (colMarks z c:ℝ)*((colMarks z c:ℝ)-1)) ≤ _
    rw [ex_sum]
    apply (Finset.sum_le_sum (fun c _ => col_factorial p w h c)).trans_eq
    simp
  have all:=D.ex_mono bounds
  rw [eqn,ex_add,ex_add,ex_const] at all
  exact all.trans (add_le_add (add_le_add le_rfl Nerr) Cerr)

end DiscreteHammersley

/-! A binomial sparse grid approaches a Poisson cloud of fixed intensity.
The finite endpoint comparison costs at most one unit of expected width.
Letting the grid size tend to infinity first gives an explicit estimate
for every permutation size, then Ulam's limit follows. -/
namespace DiscreteHammersley
open Draw RankWord LISPivot Real Filter
open scoped Topology

theorem dilute_grid (n M : ℕ) (hn : 0 < n) {η : ℝ} (hη : 0 < η) (tiny : η ≤ 1/16)
    (large : 4*scale n ≤ (M:ℝ)) (room : 1 ≤ 2*η*M) :
    let x:=scale n
    let t:=x/(1+x/(M:ℝ))
    (2-8*η-2*η^2)*t-(32/η^2)*sqrt t ≤ meanWidth n+1+x^4/(M:ℝ) := by
  intro x t
  have x0:0 < x:=scale_pos hn
  have M0:0 < (M:ℝ):=by linarith
  have posM:0 < M:=by exact_mod_cast M0
  let u:=x/(M:ℝ)
  have u0:0 < u:=div_pos x0 M0
  have uSmall:u ≤ 1/4:=(div_le_iff₀ M0).mpr (by linarith)
  let p : Prob:=⟨u^2,sq_nonneg _,by nlinarith [mul_nonneg u0.le (show 0 ≤ 1-u by linarith)]⟩
  let q : Prob:=⟨u/(1+u),div_nonneg u0.le (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have q0:0 < q.val:=div_pos u0 (by linarith)
  have qs:q.val ≤ 1/4:= (div_le_iff₀ (by linarith : 0 < 1+u)).mpr (by linarith)
  have balanced:Balance q q p:=by
    change (1-u/(1+u))*(1-u/(1+u))*u^2=(u/(1+u))*(u/(1+u))
    field_simp [show 1+u≠0 by linarith]
    ring
  let r:=⌊8*η*(M:ℝ)⌋₊
  have floorle:(r:ℝ) ≤ 8*η*M:=Nat.floor_le (by positivity)
  have floorlt:=Nat.lt_floor_add_one (8*η*(M:ℝ))
  change 8*η*(M:ℝ)<(r:ℝ)+1 at floorlt
  have lo:6*η*(M:ℝ) ≤ r:=by linarith
  have hi:r ≤ M:=by
    have leq:8*η*(M:ℝ) ≤ M:=by nlinarith only [mul_nonneg (show 0 ≤ 1-8*η by linarith) M0.le]
    exact_mod_cast floorle.trans leq
  have stat:=plain_lower balanced q0 qs hη tiny posM hi lo floorle
  have density : (M:ℝ)*M*p.val=(n:ℝ):=by
    change (M:ℝ)*M*(x/(M:ℝ))^2=(n:ℝ)
    rw [←scale_sq n]
    change _ = x^2
    field_simp [M0.ne']
  have sparse:=sparse_upper p M M n density
  have xt : (M:ℝ)*q.val=t:=by
    change (M:ℝ)*(u/(1+u))=x/(1+u)
    rw [←mul_div_assoc]
    rw [show (M:ℝ)*u=x by dsimp [u];field_simp [M0.ne']]
  have error : (M:ℝ)*((M:ℝ)*p.val)^2=x^4/(M:ℝ):=by
    change (M:ℝ)*((M:ℝ)*(x/(M:ℝ))^2)^2=_
    field_simp [M0.ne']
  rw [xt] at stat
  rw [error] at sparse
  exact stat.trans sparse

theorem finite_ulam_lower (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : 0 < η) (tiny : η ≤ 1/16) :
    (2-8*η-2*η^2)*scale n-(32/η^2)*sqrt (scale n) ≤ meanWidth n+1 := by
  let x:=scale n
  have inv : Tendsto (fun M : ℕ => ((M:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have z : Tendsto (fun M : ℕ => x/(M:ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=x)).mul inv
  have t : Tendsto (fun M : ℕ => x/(1+x/(M:ℝ))) atTop (𝓝 x):=by
    have H:=(tendsto_const_nhds (x:=x)).div ((tendsto_const_nhds (x:=(1:ℝ))).add z) (by norm_num)
    rw [add_zero,div_one] at H
    exact H.congr (fun _ => rfl)
  have low:=((tendsto_const_nhds (x:=2-8*η-2*η^2)).mul t).sub ((tendsto_const_nhds (x:=32/η^2)).mul t.sqrt)
  have high : Tendsto (fun M : ℕ => meanWidth n+1+x^4/(M:ℝ)) atTop (𝓝 (meanWidth n+1)):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=meanWidth n+1)).add
      ((tendsto_const_nhds (x:=x^4)).mul inv)
  apply le_of_tendsto_of_tendsto low high
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*x),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/(2*η))] with M large room
  have prod:1 ≤ (2*η)*(M:ℝ):=by
    have h:0 < 2*η:=by linarith
    have a:=(div_le_iff₀ h).mp room
    linarith
  exact dilute_grid n M hn hη tiny large prod

/-- Ulam's classical mean law, proved from finite Bernoulli arrays. -/
theorem ulam_mean : Tendsto (fun n => meanWidth n/scale n) atTop (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let η:=min (1/16:ℝ) ((2-a)/32)
    have hη:0 < η:=lt_min (by norm_num) (by linarith)
    have tiny:η ≤ 1/16:=min_le_left _ _
    have slack:η ≤ (2-a)/32:=min_le_right _ _
    let C:=2-8*η-2*η^2
    have larger:a < C:=by
      dsimp [C]
      nlinarith [mul_nonneg hη.le (show 0 ≤ 1-η by linarith)]
    have v : Tendsto (fun n => (sqrt (scale n))⁻¹) atTop (𝓝 0):=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp scale_top)
    have low : Tendsto (fun n => C-(32/η^2)*(sqrt (scale n))⁻¹-(scale n)⁻¹) atTop (𝓝 C):=by
      simpa using ((tendsto_const_nhds (x:=C)).sub ((tendsto_const_nhds (x:=32/η^2)).mul v)).sub scale_inv
    filter_upwards [low.eventually (lt_mem_nhds larger),eventually_ge_atTop 1] with n near hn
    have hpos:0 < n:=by omega
    have x:=scale_pos hpos
    have y:=Real.sqrt_pos.mpr x
    have finite:=finite_ulam_lower n hpos hη tiny
    change C*scale n-(32/η^2)*sqrt (scale n) ≤ _ at finite
    apply near.trans_le
    apply (le_div_iff₀ x).mpr
    rw [sub_mul,sub_mul,inv_mul_cancel₀ x.ne']
    have cancel : (sqrt (scale n))⁻¹*scale n=sqrt (scale n):=by
      calc
        _ = (sqrt (scale n))⁻¹*(sqrt (scale n))^2 := congrArg ((sqrt (scale n))⁻¹*·) (Real.sq_sqrt x.le).symm
        _ = _ := by field_simp
    rw [mul_assoc (32/η^2),cancel]
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p:=scale_pos (show 0 < n by omega)
    exact ((div_le_iff₀ p).mpr (mean_upper n)).trans_lt hb

end DiscreteHammersley

open MeasureTheory

/-- The normalized mean has the explicitly identified Euler–Gompertz limit. -/
theorem exact_mean :
    0 < (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(1+t)) ∧
      Filter.Tendsto (fun n : ℕ => OMA.S_mo_510614.expected n / Real.sqrt n) Filter.atTop
        (nhds (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(1+t))) :=
  exact_mean_from_ulam DiscreteHammersley.ulam_mean

end OMA.LISFinitePivot

theorem OMA.solution : type_of% @OMA.S_mo_510614.main :=
  ⟨_,OMA.LISFinitePivot.exact_mean⟩
