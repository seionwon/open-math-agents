import LISFinitePivot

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
      Filter.atTop (nhds 2)) : OMA.R_mo_510614_R1.H1 :=
  OMA.R_mo_510614_R1_H1_R1.main OMA.solution (RankWord.growth_of_ulam law)

end OMA.LISFinitePivot
