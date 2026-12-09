import Mathlib

/-!
# Probability interpretations of the Hasse–Weil interval
Source: https://mathoverflow.net/questions/165127
Credit: @seionwon

A fixed curve has a deterministic point count. Given its normalized Frobenius
phases, vary the extension degree uniformly through 0,…,N−1. The normalized
trace has an exact limiting mean and variance determined by phase multiplicity.

For a different ensemble take the uniform monic squarefree model of degree
2g+1 over a finite field of odd characteristic. Its smooth hyperelliptic
completion has one point at infinity. The identities below compute the exact
mean and finite-genus second moment of the error about q+1. The Weil norm
input for a fixed curve is the unit-norm hypothesis in the first assertion.
-/
open Finset Filter Polynomial
open scoped Topology Polynomial

namespace OMA.S_mo_165127

noncomputable def phaseTrace {m : ℕ} (z : Fin m → ℂ) (n : ℕ) := ∑ i,(z i)^n
noncomputable def fixedPhases {m : ℕ} (z : Fin m → ℂ) : ℕ := by
  classical
  exact (univ.filter (fun i => z i=1)).card
noncomputable def repetitions {m : ℕ} (z : Fin m → ℂ) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin m × Fin m => z p.1=z p.2 ∧ z p.1 ≠ 1)).card

abbrev Model (K : Type) [Field K] (n : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree=n}

noncomputable def modelEquiv (K : Type) [Field K] (n : ℕ) : Model K n ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

noncomputable instance modelFinite (K : Type) [Field K] [Fintype K] (n : ℕ) : Fintype (Model K n) :=
  Fintype.ofEquiv (Fin n → K) (modelEquiv K n).symm

noncomputable def smooth (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Model K n) := by
  classical
  exact univ.filter (fun f => Squarefree f.val)

noncomputable def countPoints {K : Type} [Field K] [Fintype K] (f : K[X]) : ℕ := by
  classical
  exact 1+∑ x : K,(univ.filter (fun y : K => y^2=f.eval x)).card

noncomputable def deviation {K : Type} [Field K] [Fintype K] (f : K[X]) : ℤ := by
  classical
  exact ∑ x : K,quadraticChar K (f.eval x)

end OMA.S_mo_165127
open OMA.S_mo_165127 Finset Filter Polynomial UniqueFactorizationMonoid
open scoped Topology Polynomial ComplexConjugate
namespace WeilMoments

noncomputable def cesaro (f : ℕ → ℂ) (N : ℕ) := (∑ n ∈ range N,f n)/(N:ℂ)

theorem cesaro_pow (w : ℂ) (hw : ‖w‖=1) :
    Tendsto (cesaro (fun n => w^n)) atTop (𝓝 (if w=1 then 1 else 0)) := by
  by_cases e : w=1
  · subst w
    simp only [ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [cesaro,Nat.ne_of_gt hn]
  · rw [if_neg e]
    have hpos : 0 < ‖w-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    apply squeeze_zero_norm (a := fun n : ℕ => (2/‖w-1‖)/(n:ℝ))
    · intro n
      rw [cesaro,geom_sum_eq e,norm_div,norm_div,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ hpos.le
      calc ‖w^n-1‖ ≤ ‖w^n‖+‖(1:ℂ)‖ := norm_sub_le _ _
           _ = 2 := by simp [hw];norm_num
    · exact tendsto_const_div_atTop_nhds_zero_nat _

theorem cesaro_sum {I : Type} [Fintype I] (f : I → ℕ → ℂ) (N : ℕ) :
    cesaro (fun n => ∑ i,f i n) N=∑ i,cesaro (f i) N := by simp only [cesaro,←sum_div];rw [sum_comm]

theorem trace_bound {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i,‖z i‖=1) (n : ℕ) :
    ‖phaseTrace z n‖ ≤ (m:ℝ) := by
  calc _ ≤ ∑ i : Fin m,‖z i^n‖ := norm_sum_le _ _
       _ = (m:ℝ) := by simp [hz]

theorem trace_mean {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i,‖z i‖=1) :
    Tendsto (cesaro (phaseTrace z)) atTop (𝓝 (fixedPhases z:ℂ)) := by
  classical
  have h := tendsto_finsetSum (univ : Finset (Fin m)) (fun i _ => cesaro_pow (z i) (hz i))
  have c : (∑ i, if z i=1 then (1:ℂ) else 0)=(fixedPhases z:ℂ) := by
    simp only [fixedPhases,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [←c]
  apply h.congr'
  filter_upwards with N
  exact (cesaro_sum (fun i n => z i^n) N).symm

noncomputable def centered {m : ℕ} (z : Fin m → ℂ) (i : Fin m) (n : ℕ) : ℂ :=
  if z i=1 then 0 else z i^n

theorem center_sum {m : ℕ} (z : Fin m → ℂ) (n : ℕ) :
    (∑ i,centered z i n)=phaseTrace z n-(fixedPhases z:ℂ) := by
  classical
  simp only [phaseTrace,fixedPhases,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : z i=1 <;> simp [centered,h]

theorem times_conj_eq {x y : ℂ} (hy : ‖y‖=1) : x*conj y=1 ↔ x=y := by
  have h : y*conj y=1 := by rw [Complex.mul_conj',hy];norm_num
  constructor
  · intro e
    calc x = x*(conj y*y) := by rw [mul_comm (conj y),h,mul_one]
         _ = y := by rw [←mul_assoc,e,one_mul]
  · rintro rfl;exact h

theorem pair_mean {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i,‖z i‖=1) (i j : Fin m) :
    Tendsto (cesaro (fun n => centered z i n*conj (centered z j n))) atTop
      (𝓝 (if z i=z j ∧ z i ≠ 1 then 1 else 0)) := by
  classical
  have zeroLim : Tendsto (cesaro (fun _ => 0)) atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => (∑ _n ∈ range N,(0:ℂ))/(N:ℂ)) atTop (𝓝 0)
    simp
  by_cases a : z i=1
  · simpa [centered,a] using zeroLim
  by_cases b : z j=1
  · simpa [centered,b,a] using zeroLim
  have hw : ‖z i*conj (z j)‖=1 := by simp [hz]
  simpa [centered,a,b,mul_pow,times_conj_eq (hz j)] using cesaro_pow (z i*conj (z j)) hw

theorem centered_square {m : ℕ} (z : Fin m → ℂ) (n : ℕ) :
    ((‖phaseTrace z n-(fixedPhases z:ℂ)‖^2 : ℝ):ℂ)=
      ∑ p : Fin m × Fin m,centered z p.1 n*conj (centered z p.2 n) := by
  rw [←center_sum,Complex.ofReal_pow,←Complex.mul_conj',map_sum,Fintype.sum_prod_type,sum_mul_sum]

theorem trace_variance {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i,‖z i‖=1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,‖phaseTrace z n-(fixedPhases z:ℂ)‖^2)/(N:ℝ))
      atTop (𝓝 (repetitions z:ℝ)) := by
  classical
  have h := tendsto_finsetSum (univ : Finset (Fin m × Fin m)) (fun p _ => pair_mean z hz p.1 p.2)
  have cast : Tendsto (cesaro (fun n => ((‖phaseTrace z n-(fixedPhases z:ℂ)‖^2:ℝ):ℂ))) atTop
      (𝓝 (repetitions z:ℂ)) := by
    have c : (∑ p : Fin m × Fin m, if z p.1=z p.2 ∧ z p.1 ≠ 1 then (1:ℂ) else 0)=(repetitions z:ℂ) := by
      simp only [repetitions,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [←c]
    apply h.congr'
    filter_upwards with N
    rw [← cesaro_sum (fun (p : Fin m × Fin m) n => centered z p.1 n*conj (centered z p.2 n))]
    congr 1
    funext n
    exact (centered_square z n).symm
  have hc := Complex.continuous_re.continuousAt.tendsto.comp cast
  apply hc.congr'
  filter_upwards with N
  change ((∑ n ∈ range N, ((‖phaseTrace z n-(fixedPhases z:ℂ)‖^2:ℝ):ℂ))/(N:ℂ)).re=_
  rw [←Complex.ofReal_sum]
  let A : ℝ := ∑ n ∈ range N,‖phaseTrace z n-(fixedPhases z:ℂ)‖^2
  have e : (A:ℂ)/(N:ℂ)=((A/(N:ℝ):ℝ):ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_div A (N:ℝ)).symm
  exact (congrArg Complex.re e).trans (Complex.ofReal_re _)

section Polynomials
variable {K : Type} [Field K]

theorem square_factorization (p : K[X]) (hp : p.Monic) :
    ∃ s t : K[X], s.Monic ∧ t.Monic ∧ Squarefree s ∧ p=s*t^2 := by
  classical
  generalize hdeg : p.natDegree=n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases free : Squarefree p
    · exact ⟨p,1,hp,monic_one,free,by ring⟩
    unfold Squarefree at free
    push Not at free
    obtain ⟨b,hd,hunit⟩ := free
    have hb : b ≠ 0 := by rintro rfl;simp at hd;exact hp.ne_zero hd
    let t := normalize b
    have ht : t.Monic := monic_normalize hb
    have ht1 : t ≠ 1 := by
      intro h
      apply hunit
      have eq := normalize_associated b
      rw [show normalize b=1 from h] at eq
      exact eq.isUnit_iff.mp isUnit_one
    have div : t^2 ∣ p := (Associated.pow_pow (normalize_associated b) (n := 2)).dvd_iff_dvd_left.mpr (by simpa [pow_two] using hd)
    obtain ⟨c,hc⟩ := div
    have cmon : c.Monic := (ht.pow 2).of_mul_monic_left (hc ▸ hp)
    have deg := (ht.pow 2).natDegree_mul cmon
    rw [ht.natDegree_pow,←hc,hdeg] at deg
    have pos := ht.natDegree_pos.mpr ht1
    obtain ⟨s,u,hs,hu,hf,hh⟩ := ih c.natDegree (by omega) c cmon rfl
    exact ⟨s,t*u,hs,ht.mul hu,hf,by rw [hc,hh];ring⟩

theorem square_factorization_unique {s t v w : K[X]} (hs : s.Monic) (ht : t.Monic)
    (hv : v.Monic) (hw : w.Monic) (sf : Squarefree s) (vf : Squarefree v)
    (eq : s*t^2=v*w^2) : s=v ∧ t=w := by
  classical
  have fac := congrArg normalizedFactors eq
  rw [normalizedFactors_mul hs.ne_zero (pow_ne_zero _ ht.ne_zero),
    normalizedFactors_mul hv.ne_zero (pow_ne_zero _ hw.ne_zero),normalizedFactors_pow,normalizedFactors_pow] at fac
  have sn := Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp sf)
  have vn := Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hv.ne_zero).mp vf)
  have h (p : K[X]) : (normalizedFactors s).count p=(normalizedFactors v).count p ∧
      (normalizedFactors t).count p=(normalizedFactors w).count p := by
    have q := congrArg (Multiset.count p) fac
    simp only [Multiset.count_add,Multiset.count_nsmul] at q
    specialize sn p;specialize vn p;omega
  have recover {x y : K[X]} (hx : x.Monic) (hy : y.Monic) (eq : normalizedFactors x=normalizedFactors y) : x=y := by
    have he := congrArg Multiset.prod eq
    rwa [prod_normalizedFactors_eq hx.ne_zero,prod_normalizedFactors_eq hy.ne_zero,hx.normalize_eq_self,hy.normalize_eq_self] at he
  exact ⟨recover hs hv (Multiset.ext.mpr (fun p => (h p).1)),
    recover ht hw (Multiset.ext.mpr (fun p => (h p).2))⟩

end Polynomials

section Generating
variable {K : Type} [Field K] [Fintype K]

abbrev Pieces (K : Type) [Field K] [Fintype K] (n : ℕ) :=
  (j : Fin (n/2+1)) × (↥(smooth K (n-2*j.val)) × Model K j.val)

noncomputable def joinPieces {n : ℕ} (p : Pieces K n) : Model K n := by
  let s := p.2.1.val
  let t := p.2.2
  refine ⟨s.val*t.val^2,s.property.1.mul (t.property.1.pow 2),?_⟩
  rw [s.property.1.natDegree_mul (t.property.1.pow 2),t.property.1.natDegree_pow,s.property.2,t.property.2]
  have hj := p.1.isLt
  omega

theorem join_bijective (n : ℕ) : Function.Bijective (@joinPieces K _ _ n) := by
  classical
  constructor
  · rintro ⟨j,s,t⟩ ⟨l,v,w⟩ e
    have sf : Squarefree s.val.val := (mem_filter.mp s.property).2
    have vf : Squarefree v.val.val := (mem_filter.mp v.property).2
    have eq : s.val.val*t.val^2=v.val.val*w.val^2 := congrArg Subtype.val e
    obtain ⟨sv,tw⟩ := square_factorization_unique s.val.property.1 t.property.1 v.val.property.1 w.property.1 sf vf eq
    obtain rfl : j=l := Fin.ext (t.property.2.symm.trans ((congrArg natDegree tw).trans w.property.2))
    obtain rfl : s=v := Subtype.ext (Subtype.ext sv)
    obtain rfl : t=w := Subtype.ext tw
    rfl
  · intro p
    obtain ⟨s,t,hs,ht,hfree,he⟩ := square_factorization p.val p.property.1
    have hd : n=s.natDegree+2*t.natDegree := by
      rw [←p.property.2,he,hs.natDegree_mul (ht.pow 2),ht.natDegree_pow]
    let j : Fin (n/2+1) := ⟨t.natDegree,by omega⟩
    let s' : Model K (n-2*j.val) := ⟨s,hs,by dsimp [j];omega⟩
    have mem : s' ∈ smooth K (n-2*j.val) := by
      apply mem_filter.mpr;exact ⟨mem_univ _,hfree⟩
    exact ⟨⟨j,⟨s',mem⟩,⟨t,ht,rfl⟩⟩,Subtype.ext he.symm⟩

noncomputable def allCoeff (w : K[X] → ℤ) (n : ℕ) := ∑ p : Model K n,w p.val
noncomputable def sfCoeff (w : K[X] → ℤ) (n : ℕ) := ∑ p ∈ smooth K n,w p.val
noncomputable def allGen (w : K[X] → ℤ) : PowerSeries ℤ := PowerSeries.mk (allCoeff w)
noncomputable def sfGen (w : K[X] → ℤ) : PowerSeries ℤ := PowerSeries.mk (sfCoeff w)
noncomputable abbrev stretch := PowerSeries.expand (R := ℤ) 2 (by decide)

theorem split_sum (w : K[X] → ℤ) (hw : ∀ s t,w (s*t^2)=w s*(w t)^2) (n : ℕ) :
    allCoeff w n=∑ j : Fin (n/2+1),sfCoeff w (n-2*j.val)*allCoeff (fun p => (w p)^2) j.val := by
  classical
  let e := Equiv.ofBijective (@joinPieces K _ _ n) (join_bijective n)
  calc
    _ = ∑ p : Pieces K n,w (joinPieces p).val := (Equiv.sum_comp e (fun p => w p.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type]
      change (∑ s : ↥(smooth K (n-2*j.val)), ∑ t : Model K j.val,w (s.val.val*t.val^2))=_
      simp only [hw,←mul_sum,←sum_mul]
      rw [sfCoeff,Finset.sum_subtype (smooth K (n-2*j.val)) (fun _ => Iff.rfl)]
      rfl

theorem even_diagonal_sum (f g : ℕ → ℤ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, f p.1*(if 2 ∣ p.2 then g (p.2/2) else 0))=
      ∑ j : Fin (n/2+1),f (n-2*j.val)*g j.val := by
  classical
  simp only [mul_ite,mul_zero,←sum_filter]
  symm
  let liftIndex (p : ℕ × ℕ) (hp : p ∈ (antidiagonal n).filter (fun t : ℕ × ℕ => 2 ∣ t.2)) : Fin (n/2+1) :=
    ⟨p.2/2,by
      have h : p.1+p.2=n := by simpa using (mem_filter.mp hp).1
      omega⟩
  refine Finset.sum_bij' (fun (j : Fin (n/2+1)) _ => (n-2*j.val,2*j.val)) liftIndex ?_ ?_ ?_ ?_ ?_
  · intro j _
    have hj := j.isLt
    apply mem_filter.mpr
    exact ⟨by simpa using (show n-2*j.val+2*j.val=n by omega),dvd_mul_right _ _⟩
  · intros;exact mem_univ _
  · intro j _;apply Fin.ext;simp [liftIndex]
  · intro p hp
    obtain ⟨ha,hd⟩ := mem_filter.mp hp
    have h : p.1+p.2=n := by simpa using ha
    apply Prod.ext <;> dsimp [liftIndex] <;> omega
  · intro j _;simp

theorem sieve (w : K[X] → ℤ) (hw : ∀ s t,w (s*t^2)=w s*(w t)^2) :
    allGen w=sfGen w*stretch (allGen (fun p => (w p)^2)) := by
  apply PowerSeries.ext
  intro n
  simp only [allGen,sfGen,PowerSeries.coeff_mk,PowerSeries.coeff_mul,stretch,PowerSeries.coeff_expand]
  exact (split_sum w hw n).trans (even_diagonal_sum _ _ n).symm

end Generating

section FiniteField
variable {K : Type} [Field K] [Fintype K]

theorem card_models (n : ℕ) : Fintype.card (Model K n)=(Fintype.card K)^n := by
  rw [Fintype.card_congr (modelEquiv K n),Fintype.card_fun,Fintype.card_fin]

noncomputable def extend (a : K) {n : ℕ} (u : K × Model K n) : Model K (n+1) := by
  let p := (X-C a)*u.2.val
  have hm : p.Monic := (monic_X_sub_C a).mul u.2.property.1
  have hd : p.natDegree=n+1 := by
    rw [show p=(X-C a)*u.2.val from rfl,(monic_X_sub_C a).natDegree_mul u.2.property.1,natDegree_X_sub_C,u.2.property.2,Nat.add_comm]
  have less : (C u.1).degree < p.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact (degree_C_le).trans_lt (by exact_mod_cast (Nat.zero_lt_succ n))
  exact ⟨p+C u.1,hm.add_of_left less,(natDegree_add_eq_left_of_degree_lt less).trans hd⟩

omit [Fintype K] in
theorem extend_eval (a b : K) {n : ℕ} (u : K × Model K n) :
    (extend a u).val.eval b=(b-a)*u.2.val.eval b+u.1 := by
  change ((X-C a)*u.2.val+C u.1).eval b=_;simp

theorem extend_bijective (a : K) (n : ℕ) : Function.Bijective (@extend K _ a n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨u,p⟩ ⟨v,q⟩ h
    have e := congrArg (fun s : Model K (n+1) => s.val.eval a) h
    simp only [extend_eval,sub_self,zero_mul,zero_add] at e
    obtain rfl : u=v := e
    have e : (X-C a)*p.val+C u=(X-C a)*q.val+C u := congrArg Subtype.val h
    have eq : p=q := Subtype.ext (mul_left_cancel₀ (monic_X_sub_C a).ne_zero (add_right_cancel e))
    cases eq;rfl
  · simp [Fintype.card_prod,card_models,pow_succ,mul_comm]

theorem all_extend (a : K) (w : K[X] → ℤ) (n : ℕ) :
    allCoeff w (n+1)=∑ u : K, ∑ p : Model K n,w ((X-C a)*p.val+C u) := by
  let e := Equiv.ofBijective (@extend K _ a n) (extend_bijective a n)
  calc _ = ∑ y : K × Model K n,w (extend a y).val := (Equiv.sum_comp e (fun s => w s.val)).symm
       _ = _ := Fintype.sum_prod_type _

theorem all_zero_degree (w : K[X] → ℤ) : allCoeff w 0=w 1 := by
  have h (p : Model K 0) : p.val=1 := p.property.1.natDegree_eq_zero.mp p.property.2
  simp [allCoeff,h,card_models]

theorem one_eval (a : K) (f : K → ℤ) (n : ℕ) :
    allCoeff (fun p => f (p.eval a)) (n+1)=(Fintype.card K:ℤ)^n*∑ x,f x := by
  rw [all_extend a]
  simp [card_models,mul_sum]

noncomputable def affineReindex (a b : K) (ha : a ≠ 0) : K ≃ K :=
  (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)

theorem two_eval (a b : K) (hab : a ≠ b) (f : K → K → ℤ) (n : ℕ) :
    allCoeff (fun p => f (p.eval a) (p.eval b)) (n+2)=
      (Fintype.card K:ℤ)^n * ∑ x, ∑ y,f x y := by
  rw [all_extend a]
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change allCoeff (fun p => f x ((b-a)*p.eval b+x)) (n+1)=_
  rw [one_eval b (fun y => f x ((b-a)*y+x)) n]
  exact congrArg ((Fintype.card K:ℤ)^n*·) (Equiv.sum_comp (affineReindex (b-a) x (sub_ne_zero.mpr hab.symm)) (f x))

noncomputable def chi (u : K) : ℤ := by classical exact quadraticChar K u

theorem chi_mul (x y : K) : chi (x*y)=chi x*chi y := by classical exact map_mul (quadraticChar K) _ _
theorem chi_at_zero : chi (0:K)=0 := by classical simp [chi,quadraticChar_apply,quadraticCharFun]
theorem chi_at_one : chi (1:K)=1 := by classical exact map_one (quadraticChar K)
open scoped Classical in
theorem chi_squared (x : K) : chi x^2=(if x=0 then 0 else 1) := by
  classical
  by_cases h : x=0
  · simp [h,chi_at_zero]
  · rw [if_neg h];unfold chi;exact quadraticChar_sq_one h
theorem chi_sum (h : ringChar K ≠ 2) : (∑ x : K,chi x)=0 := by classical exact quadraticChar_sum_zero h

theorem point_formula (h : ringChar K ≠ 2) (p : K[X]) :
    (countPoints p:ℤ)=(Fintype.card K:ℤ)+1+deviation p := by
  classical
  have roots (x : K) : ((univ.filter (fun y : K => y^2=p.eval x)).card:ℤ)=chi (p.eval x)+1 := by
    simpa [chi,Set.toFinset_ofPred] using quadraticChar_card_sqrts h (p.eval x)
  simp only [countPoints,Nat.cast_add,Nat.cast_one,Nat.cast_sum,roots,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,deviation,chi]
  ring



theorem chi_pow2 (x : K) : chi (x^2)=chi x^2 := by simp only [pow_two,chi_mul]
theorem sum_squares : (∑ x : K,(chi x)^2)=(Fintype.card K:ℤ)-1 := by
  classical
  have e (x : K) : (chi x)^2=1-(if x=0 then 1 else 0) := by by_cases h : x=0 <;> simp [chi_squared,h]
  simp [e,sum_sub_distrib]

theorem linear_corr (a b : K) (hab : a ≠ b) (ho : ringChar K ≠ 2) :
    (∑ t : K,chi (t+a)*chi (t+b)) = -1 := by
  classical
  let d := a-b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let e : K ≃ K := (Equiv.inv K).trans (affineReindex d 1 hd)
  have eval (u : K) : chi ((u+d)*u)=chi (e u)-(if u=0 then 1 else 0) := by
    by_cases hu : u=0
    · subst u;change chi ((0+d)*0)=chi (d*0⁻¹+1)-_
      simp [chi_at_zero,chi_at_one]
    · rw [if_neg hu,sub_zero]
      change chi ((u+d)*u)=chi (d*u⁻¹+1)
      have alg : (u+d)*u=(d*u⁻¹+1)*u^2 := by field_simp;ring
      rw [alg,chi_mul,chi_pow2,chi_squared,if_neg hu,mul_one]
  have total : (∑ u : K,chi ((u+d)*u)) = -1 := by
    simp only [eval,sum_sub_distrib,e.sum_comp,chi_sum ho,Finset.sum_ite_eq',mem_univ,if_true,zero_sub]
  calc
    _ = ∑ t : K,chi (((t+b)+d)*(t+b)) := sum_congr rfl (fun t _ => by dsimp [d];rw [←chi_mul];congr 2;ring)
    _ = _ := (Equiv.sum_comp (Equiv.addRight b) (fun u : K => chi ((u+d)*u))).trans total

theorem linear_nonzero (a b : K) (hab : a ≠ b) :
    (∑ t : K,(chi (t+a))^2*(chi (t+b))^2)=(Fintype.card K:ℤ)-2 := by
  classical
  have point (t : K) : (chi (t+a))^2*(chi (t+b))^2=
      1-(if t= -a then 1 else 0)-(if t= -b then 1 else 0) := by
    have e (c : K) : t+c=0 ↔ t= -c := add_eq_zero_iff_eq_neg
    by_cases x : t= -a
    · simp [chi_squared,x,hab]
    · by_cases y : t= -b <;> simp [chi_squared,e,x,y,Ne.symm hab]
  simp [point,sum_sub_distrib];ring

theorem all_linear (w : K[X] → ℤ) : allCoeff w 1=∑ t : K,w (X+C t) := by
  rw [show 1=0+1 by decide,all_extend (0:K)]
  apply sum_congr rfl
  intro t _
  have h : ∀ p : Model K 0,p.val=1 := fun p => p.property.1.natDegree_eq_zero.mp p.property.2
  simp [h,card_models]

end FiniteField

section Series
variable {K : Type} [Field K] [Fintype K]

noncomputable def geo (q : ℤ) : PowerSeries ℤ := PowerSeries.mk (fun n => q^n)
noncomputable def diff (s : PowerSeries ℤ) := s*(1-(PowerSeries.X (R := ℤ)))

@[simp] theorem geo_coeff (q : ℤ) (n : ℕ) : (geo q).coeff n=q^n := PowerSeries.coeff_mk _ _
@[simp] theorem diff_zero (s : PowerSeries ℤ) : (diff s).coeff 0=s.coeff 0 := by simp [diff,mul_sub]
@[simp] theorem diff_succ (s : PowerSeries ℤ) (n : ℕ) :
    (diff s).coeff (n+1)=s.coeff (n+1)-s.coeff n := by simp [diff,mul_sub,PowerSeries.coeff_succ_mul_X]

theorem inverse_geo (q : ℤ) : geo q*(1-PowerSeries.C q*(PowerSeries.X (R := ℤ)))=1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [mul_sub,mul_one,←mul_assoc,map_sub,PowerSeries.coeff_zero_mul_X,geo_coeff,pow_zero,PowerSeries.coeff_one,ite_true,sub_zero]
  | succ n => simp only [mul_sub,mul_one,←mul_assoc,map_sub,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,geo_coeff,PowerSeries.coeff_one,Nat.succ_ne_zero,if_false,pow_succ,sub_self]

def unitWeight (K : Type) [Field K] (_ : K[X]) : ℤ := 1
noncomputable def singleW (a : K) (p : K[X]) := chi (p.eval a)
noncomputable def pairW (a b : K) (p : K[X]) := singleW a p*singleW b p
def sqW {T : Type} (w : T → ℤ) (p : T) := (w p)^2

theorem all_unit : allGen (unitWeight K)=geo (Fintype.card K:ℤ) := by
  apply PowerSeries.ext;intro n;simp [allGen,allCoeff,unitWeight,card_models]

theorem all_single (ho : ringChar K ≠ 2) (a : K) : allGen (singleW a)=1 := by
  apply PowerSeries.ext;intro n
  rw [allGen,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  cases n with
  | zero => simp [all_zero_degree,singleW,chi_at_one]
  | succ n =>
    change allCoeff (fun p => chi (p.eval a)) (n+1)=_
    rw [one_eval a chi n,chi_sum ho];simp

theorem all_diag (a : K) : allGen (sqW (singleW a))=diff (geo (Fintype.card K:ℤ)) := by
  apply PowerSeries.ext;intro n
  rw [allGen,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [all_zero_degree,sqW,singleW,chi_at_one]
  | succ n =>
    rw [diff_succ,geo_coeff,geo_coeff,pow_succ]
    change allCoeff (fun p => (chi (p.eval a))^2) (n+1)=_
    rw [one_eval a (fun x => (chi x)^2),sum_squares];ring

theorem all_pair (ho : ringChar K ≠ 2) (a b : K) (hab : a ≠ b) : allGen (pairW a b)=1-(PowerSeries.X (R := ℤ)) := by
  apply PowerSeries.ext;intro n
  rw [allGen,PowerSeries.coeff_mk,map_sub,PowerSeries.coeff_one,PowerSeries.coeff_X]
  rcases n with _|(_|n)
  · simp [all_zero_degree,pairW,singleW,chi_at_one]
  · simpa [all_linear,pairW,singleW,add_comm] using linear_corr a b hab ho
  · change allCoeff (fun p => chi (p.eval a)*chi (p.eval b)) (n+2)=_
    rw [two_eval a b hab (fun x y => chi x*chi y)]
    simp [←mul_sum,chi_sum ho]

theorem all_pair_sq (a b : K) (hab : a ≠ b) :
    allGen (sqW (pairW a b))=diff (diff (geo (Fintype.card K:ℤ))) := by
  apply PowerSeries.ext;intro n
  rw [allGen,PowerSeries.coeff_mk]
  rcases n with _|(_|n)
  · simp [all_zero_degree,sqW,pairW,singleW,chi_at_one]
  · simp only [diff_succ,diff_zero,geo_coeff,pow_zero]
    rw [all_linear]
    have h := linear_nonzero a b hab
    simp only [sqW,pairW,singleW,eval_add,eval_X,eval_C,mul_pow,add_comm a,add_comm b]
    rw [h];ring
  · simp only [diff_succ,geo_coeff]
    change allCoeff (fun p => (chi (p.eval a)*chi (p.eval b))^2) (n+2)=_
    rw [two_eval a b hab (fun x y => (chi x*chi y)^2)]
    simp only [mul_pow]
    rw [←sum_mul_sum,sum_squares]
    simp only [pow_succ];ring

theorem char_sieve (a : K) (s t : K[X]) :
    singleW a (s*t^2)=singleW a s*(singleW a t)^2 := by simp [singleW,chi_pow2,chi_mul]
theorem pair_sieve (a b : K) (s t : K[X]) :
    pairW a b (s*t^2)=pairW a b s*(pairW a b t)^2 := by simp only [pairW,char_sieve];ring

theorem quad_idem (a : K) : sqW (sqW (singleW a))=sqW (singleW a) := by
  classical
  funext p;dsimp [sqW,singleW];rw [chi_squared];split <;> norm_num

theorem sf_identity (w : K[X] → ℤ) (hw : ∀ s t,w (s*t^2)=w s*(w t)^2)
    (r : PowerSeries ℤ) (h : allGen (sqW w)=geo (Fintype.card K:ℤ)*r) :
    sfGen w*stretch r=allGen w*(1-PowerSeries.C (Fintype.card K:ℤ)*(PowerSeries.X (R := ℤ))^2) := by
  have inv := congrArg stretch (inverse_geo (Fintype.card K:ℤ))
  have cx (q : ℤ) : stretch (PowerSeries.C q)=PowerSeries.C q := PowerSeries.expand_C _ _ _
  simp only [map_mul,map_sub,map_one,cx,stretch,PowerSeries.expand_X] at inv
  have a := sieve w hw
  change allGen w=sfGen w*stretch (allGen (sqW w)) at a
  rw [h,map_mul] at a
  rw [a]
  calc
    _ = sfGen w*(stretch r*(stretch (geo (Fintype.card K:ℤ))*
        (1-PowerSeries.C (Fintype.card K:ℤ)*(PowerSeries.X (R := ℤ))^2))) := by rw [inv,mul_one]
    _ = _ := by ring

end Series

section Coefficients
variable {K : Type} [Field K] [Fintype K]

theorem sf_coeff (w : K[X] → ℤ) (n : ℕ) : (sfGen w).coeff n=sfCoeff w n := PowerSeries.coeff_mk _ _

noncomputable def zfactor (q : ℤ) : PowerSeries ℤ := 1-PowerSeries.C q*(PowerSeries.X (R := ℤ))^2

theorem coef_z_high (s : PowerSeries ℤ) (q : ℤ) (n : ℕ) :
    (s*zfactor q).coeff (n+2)=s.coeff (n+2)-s.coeff n*q := by
  simp only [zfactor,mul_sub,mul_one,←mul_assoc,map_sub,PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_mul_C]

theorem coef_z_low (s : PowerSeries ℤ) (q : ℤ) (n : ℕ) (hn : n < 2) :
    (s*zfactor q).coeff n=s.coeff n := by
  simp only [zfactor,mul_sub,mul_one,←mul_assoc,map_sub,PowerSeries.coeff_mul_X_pow',
    if_neg (Nat.not_le.mpr hn),sub_zero]

theorem sf_unit_series : sfGen (unitWeight K)=geo (Fintype.card K : ℤ)*zfactor (Fintype.card K : ℤ) := by
  have eq : sqW (unitWeight K)=unitWeight K := by funext p;simp [sqW,unitWeight]
  have h := sf_identity (unitWeight K) (by intros;simp [unitWeight]) 1 (by rw [eq,all_unit,mul_one])
  simpa only [map_one,mul_one,all_unit,zfactor] using h

theorem sf_single_series (ho : ringChar K ≠ 2) (a : K) :
    sfGen (singleW a)*zfactor 1=zfactor (Fintype.card K : ℤ) := by
  have h := sf_identity (singleW a) (char_sieve a) (1-(PowerSeries.X (R := ℤ))) (all_diag a)
  simpa [zfactor,stretch,PowerSeries.expand_X,all_single ho a] using h

theorem sf_diag_series (a : K) :
    sfGen (sqW (singleW a))*(1+(PowerSeries.X (R := ℤ)))=sfGen (unitWeight K) := by
  have h := sf_identity (sqW (singleW a)) (by intros;dsimp only [sqW];rw [char_sieve];ring)
    (1-(PowerSeries.X (R := ℤ))) (by rw [quad_idem,all_diag];rfl)
  simp only [map_sub,map_one,stretch,PowerSeries.expand_X,all_diag] at h
  have nz : 1-(PowerSeries.X (R := ℤ)) ≠ 0 := by
    intro he
    have z := congrArg (PowerSeries.coeff 0) he
    simp at z
  apply mul_right_cancel₀ nz
  calc
    _ = sfGen (sqW (singleW a))*(1-(PowerSeries.X (R := ℤ))^2) := by ring
    _ = _ := h
    _ = _ := by rw [sf_unit_series];dsimp only [diff,zfactor];ring

theorem sf_pair_series (ho : ringChar K ≠ 2) (a b : K) (hab : a ≠ b) :
    (sfGen (pairW a b)*zfactor 1)*zfactor 1=(1-(PowerSeries.X (R := ℤ)))*zfactor (Fintype.card K : ℤ) := by
  have h := sf_identity (pairW a b) (pair_sieve a b) ((1-(PowerSeries.X (R := ℤ)))^2) (by rw [all_pair_sq a b hab];dsimp only [diff];ring)
  simpa [zfactor,stretch,PowerSeries.expand_X,all_pair ho a b hab,pow_two (1-(PowerSeries.X (R := ℤ))^2),mul_assoc] using h

theorem unit_coeff0 : sfCoeff (unitWeight K) 0=1 := by
  have h := congrArg (PowerSeries.coeff 0) (sf_unit_series (K := K))
  simpa only [sfGen,PowerSeries.coeff_mk,coef_z_low _ _ _ (by decide : 0 < 2),geo_coeff,pow_zero] using h
theorem unit_coeff1 : sfCoeff (unitWeight K) 1=(Fintype.card K : ℤ) := by
  have h := congrArg (PowerSeries.coeff 1) (sf_unit_series (K := K))
  simpa only [sfGen,PowerSeries.coeff_mk,coef_z_low _ _ _ (by decide : 1 < 2),geo_coeff,pow_one] using h
theorem unit_coeff_high (n : ℕ) : sfCoeff (unitWeight K) (n+2)=(Fintype.card K : ℤ)^(n+2)-(Fintype.card K : ℤ)^(n+1) := by
  have h := congrArg (PowerSeries.coeff (n+2)) (sf_unit_series (K := K))
  simpa only [sfGen,PowerSeries.coeff_mk,coef_z_high,geo_coeff,pow_succ (Fintype.card K : ℤ) n] using h

theorem diag_coeff (a : K) (n : ℕ) :
    ((Fintype.card K : ℤ)+1)*sfCoeff (sqW (singleW a)) (n+1)=((Fintype.card K : ℤ)-1)*((Fintype.card K : ℤ)^(n+1)-(-1:ℤ)^(n+1)) := by
  let D := sfGen (sqW (singleW a))
  have dz : D.coeff 0=1 := by
    have h := congrArg (PowerSeries.coeff 0) (sf_diag_series a)
    rw [sf_coeff (unitWeight K),unit_coeff0] at h
    simpa only [mul_add,mul_one,map_add,PowerSeries.coeff_zero_mul_X,add_zero] using h
  have stepEq (j : ℕ) : D.coeff (j+1)+D.coeff j=sfCoeff (unitWeight K) (j+1) := by
    have h := congrArg (PowerSeries.coeff (j+1)) (sf_diag_series a)
    rw [sf_coeff (unitWeight K)] at h
    simpa only [mul_add,mul_one,map_add,PowerSeries.coeff_succ_mul_X] using h
  rw [←sf_coeff]
  change ((Fintype.card K : ℤ)+1)*D.coeff (n+1)=_
  induction n with
  | zero =>
    have h := stepEq 0
    rw [dz,unit_coeff1] at h
    simp only [Nat.zero_add,pow_one]
    linear_combination ((Fintype.card K : ℤ)+1)*h
  | succ n ih =>
    have h := stepEq (n+1)
    rw [unit_coeff_high n] at h
    simp only [pow_succ]
    simp only [pow_succ] at h ih
    linear_combination ((Fintype.card K : ℤ)+1)*h-ih

theorem single_odd (ho : ringChar K ≠ 2) (a : K) (g : ℕ) : sfCoeff (singleW a) (2*g+1)=0 := by
  let S := sfGen (singleW a)
  have id : S*zfactor 1=(1:PowerSeries ℤ)*zfactor (Fintype.card K : ℤ) := by simpa [S] using sf_single_series ho a
  rw [←sf_coeff]
  change S.coeff (2*g+1)=0
  induction g with
  | zero =>
    have h := congrArg (PowerSeries.coeff 1) id
    simpa only [Nat.mul_zero,Nat.zero_add,coef_z_low _ _ _ (by decide : 1 < 2),PowerSeries.coeff_one,if_neg one_ne_zero] using h
  | succ g ih =>
    rw [show 2*(g+1)+1=(2*g+1)+2 by omega]
    have h := congrArg (PowerSeries.coeff ((2*g+1)+2)) id
    simp only [coef_z_high,ih,mul_one,sub_zero,PowerSeries.coeff_one,if_neg (by omega : 2*g+1+2 ≠ 0),
      if_neg (by omega : 2*g+1 ≠ 0),zero_mul] at h
    exact h

theorem pair_odd (ho : ringChar K ≠ 2) (a b : K) (hab : a ≠ b) (g : ℕ) :
    sfCoeff (pairW a b) (2*g+1)=((Fintype.card K : ℤ)-1)*(g:ℤ)-1 := by
  let S := sfGen (pairW a b)
  let R := S*zfactor 1
  have id : R*zfactor 1=(1-(PowerSeries.X (R := ℤ)))*zfactor (Fintype.card K : ℤ) := sf_pair_series ho a b hab
  have at1 : (1-(PowerSeries.X (R := ℤ))).coeff 1 = -1 := by simp [PowerSeries.coeff_one,PowerSeries.coeff_X]
  have after (k : ℕ) (hk : 2 ≤ k) : (1-(PowerSeries.X (R := ℤ))).coeff k=0 := by
    simp [PowerSeries.coeff_one,PowerSeries.coeff_X,show k ≠ 1 by omega,show k ≠ 0 by omega]
  have r1 : R.coeff 1 = -1 := by
    have h := congrArg (PowerSeries.coeff 1) id
    simpa only [coef_z_low _ _ _ (by decide : 1 < 2),at1] using h
  have r3 (j : ℕ) : R.coeff (2*j+3)=(Fintype.card K : ℤ)-1 := by
    induction j with
    | zero =>
      have h := congrArg (PowerSeries.coeff (1+2)) id
      simp only [coef_z_high,r1,after _ (by decide : 2 ≤ 1+2),at1,mul_one,neg_one_mul] at h
      change R.coeff 3=_;linarith
    | succ j ih =>
      rw [show 2*(j+1)+3=(2*j+3)+2 by omega]
      have h := congrArg (PowerSeries.coeff ((2*j+3)+2)) id
      simp only [coef_z_high,ih,after _ (by omega : 2 ≤ 2*j+3+2),after _ (by omega : 2 ≤ 2*j+3),mul_one,zero_mul,sub_zero] at h
      linarith
  rw [←sf_coeff]
  change S.coeff (2*g+1)=_
  induction g with
  | zero =>
    change (S*zfactor 1).coeff 1 = -1 at r1
    rw [coef_z_low _ _ _ (by decide)] at r1;simpa using r1
  | succ g ih =>
    have h := r3 g
    change (S*zfactor 1).coeff ((2*g+1)+2)=_ at h
    rw [coef_z_high,ih,mul_one] at h
    rw [show 2*(g+1)+1=(2*g+1)+2 by omega,Nat.cast_succ]
    linarith

end Coefficients

section Moments
variable {K : Type} [Field K] [Fintype K]

theorem count_smooth (g : ℕ) (hg : 1 ≤ g) :
    (smooth K (2*g+1)).card=(Fintype.card K)^(2*g+1)-(Fintype.card K)^(2*g+1-1) := by
  let n := 2*g-1
  have hn : 2*g+1=n+2 := by dsimp [n];omega
  rw [hn]
  have h := unit_coeff_high (K := K) n
  simp only [sfCoeff,unitWeight,sum_const,nsmul_eq_mul,mul_one] at h
  have qpos := Fintype.card_pos (α := K)
  have le : (Fintype.card K)^(n+1) ≤ (Fintype.card K)^(n+2) := Nat.pow_le_pow_right qpos (by omega)
  replace h : ((smooth K (n+2)).card:ℤ)=(((Fintype.card K)^(n+2)-(Fintype.card K)^(n+1):ℕ):ℤ) := by
    simpa only [Nat.cast_sub le,Nat.cast_pow] using h
  exact_mod_cast h

theorem mean_zero (ho : ringChar K ≠ 2) (g : ℕ) :
    (∑ f ∈ smooth K (2*g+1),deviation f.val)=0 := by
  change (∑ f ∈ smooth K (2*g+1),∑ x : K,singleW x f.val)=0
  rw [sum_comm]
  change (∑ x : K,sfCoeff (singleW x) (2*g+1))=0
  simp only [single_odd ho,sum_const_zero]

theorem trace_second (ho : ringChar K ≠ 2) (g : ℕ) :
    ((Fintype.card K : ℤ)+1)*(∑ f ∈ smooth K (2*g+1),(deviation f.val)^2)=
      (Fintype.card K : ℤ)*((Fintype.card K : ℤ)-1)*((Fintype.card K : ℤ)^(2*g+1)+1)+(Fintype.card K : ℤ)*((Fintype.card K : ℤ)-1)*((Fintype.card K : ℤ)+1)*(((Fintype.card K : ℤ)-1)*(g:ℤ)-1) := by
  classical
  let d := 2*g+1
  let A := ((Fintype.card K : ℤ)-1)*((Fintype.card K : ℤ)^d+1)
  let B := ((Fintype.card K : ℤ)+1)*(((Fintype.card K : ℤ)-1)*(g:ℤ)-1)
  have entry (i j : K) : ((Fintype.card K : ℤ)+1)*sfCoeff (pairW i j) d=if i=j then A else B := by
    by_cases e : i=j
    · subst j
      have h := diag_coeff i (2*g)
      have neg : (-1:ℤ)^(2*g+1) = -1 := (show Odd (2*g+1) from ⟨g,rfl⟩).neg_one_pow
      have same : pairW i i=sqW (singleW i) := funext (fun p => by simp [pairW,sqW,pow_two])
      simpa [same,A,d,neg] using h
    · simp only [if_neg e,B,d,pair_odd ho i j e g]
  have expandCount : (∑ f ∈ smooth K d,(deviation f.val)^2) = ∑ i : K,∑ j : K,sfCoeff (pairW i j) d := by
    calc
      _ = ∑ f ∈ smooth K d,∑ i : K,∑ j : K,singleW i f.val*singleW j f.val := by
        apply sum_congr rfl
        intro f _
        change (∑ i : K,singleW i f.val)^2=_
        rw [pow_two,sum_mul_sum]
      _ = ∑ i : K,∑ f ∈ smooth K d,∑ j : K,singleW i f.val*singleW j f.val := sum_comm
      _ = _ := sum_congr rfl (fun i _ => sum_comm)
  have diagSum (i : K) : (∑ j : K,if i=j then A else B)=A+((Fintype.card K : ℤ)-1)*B := by
    calc _ = ∑ j : K,((if i=j then A-B else 0)+B) := sum_congr rfl (fun j _ => by by_cases h : i=j <;> simp [h])
         _ = _ := by simp [sum_add_distrib];ring
  change ((Fintype.card K : ℤ)+1)*(∑ f ∈ smooth K d,(deviation f.val)^2)=_
  rw [expandCount]
  simp only [mul_sum,entry,diagSum,sum_const,card_univ,nsmul_eq_mul]
  dsimp only [A,B,d];ring

end Moments

end WeilMoments

theorem OMA.solution :
    (∀ m (z : Fin m → ℂ), (∀ i, ‖z i‖=1) →
      (∀ n, ‖phaseTrace z n‖ ≤ (m:ℝ)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N,phaseTrace z n)/(N:ℂ)) atTop (𝓝 (fixedPhases z:ℂ)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N,‖phaseTrace z n-(fixedPhases z:ℂ)‖^2)/(N:ℝ))
        atTop (𝓝 (repetitions z:ℝ))) ∧
    (∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 → ∀ g : ℕ, 1 ≤ g →
      let q := Fintype.card K
      let d := 2*g+1
      (smooth K d).card=q^d-q^(d-1) ∧
      (∀ f ∈ smooth K d,(countPoints f.val:ℤ)=(q:ℤ)+1+deviation f.val) ∧
      (∑ f ∈ smooth K d,deviation f.val)=0 ∧
      ((q:ℤ)+1)*(∑ f ∈ smooth K d,(deviation f.val)^2)=
        (q:ℤ)*((q:ℤ)-1)*((q:ℤ)^d+1)+
        (q:ℤ)*((q:ℤ)-1)*((q:ℤ)+1)*(((q:ℤ)-1)*(g:ℤ)-1)) := by
  constructor
  · intro m z hz
    exact ⟨WeilMoments.trace_bound z hz,WeilMoments.trace_mean z hz,WeilMoments.trace_variance z hz⟩
  · intro K _ _ ho g hg
    exact ⟨WeilMoments.count_smooth g hg,fun f _ => WeilMoments.point_formula ho f.val,
      WeilMoments.mean_zero ho g,WeilMoments.trace_second ho g⟩
