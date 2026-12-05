import OMAStatements.S_mo_132786
import Mathlib

-- Credit: @seionwon
open Finset Set MeasureTheory ProbabilityTheory OMA.S_mo_132786
open scoped ENNReal BigOperators
noncomputable section
namespace OMA.P_mo_132786


private theorem sample_order (c : Finset ℝ) (b : ℝ) :
    ∃ t ∈ samples c, ∀ q ∈ c, (q < b ↔ q < t) ∧ (b < q ↔ t < q) := by
  classical
  by_cases hb : b ∈ c
  · exact ⟨b,by simp [samples,hb],fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  let L := c.filter (· < b)
  let U := c.filter (b < ·)
  have splitq {q : ℝ} (hq : q ∈ c) : q ∈ L ∨ q ∈ U := by
    have hne : q ≠ b := fun h => hb (h ▸ hq)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (mem_filter.mpr ⟨hq,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hq,h⟩)
  have compare {t : ℝ} (ht : t ∈ samples c) (hl : ∀ q ∈ L, q < t) (hu : ∀ q ∈ U, t < q) :
      ∃ t ∈ samples c, ∀ q ∈ c, (q < b ↔ q < t) ∧ (b < q ↔ t < q) := by
    refine ⟨t,ht,fun q hq => ?_⟩
    rcases splitq hq with h | h
    · have a := (mem_filter.mp h).2
      have d := hl q h
      exact ⟨iff_of_true a d,iff_of_false (not_lt.mpr a.le) (not_lt.mpr d.le)⟩
    · have a := (mem_filter.mp h).2
      have d := hu q h
      exact ⟨iff_of_false (not_lt.mpr a.le) (not_lt.mpr d.le),iff_of_true a d⟩
  by_cases hL : L.Nonempty
  · let l := L.max' hL
    have hl : l ∈ L := L.max'_mem hL
    have hlc := (mem_filter.mp hl).1
    by_cases hU : U.Nonempty
    · let u := U.min' hU
      have hu : u ∈ U := U.min'_mem hU
      have huc := (mem_filter.mp hu).1
      have hlt : l<u := lt_trans (mem_filter.mp hl).2 (mem_filter.mp hu).2
      apply compare (t:=(l+u)/2)
      · unfold samples
        apply Finset.mem_union_right
        exact mem_image.mpr ⟨(l,u),mem_product.mpr ⟨hlc,huc⟩,rfl⟩
      · intro q hq
        have : q≤l := L.le_max' _ hq
        linarith
      · intro q hq
        have : u≤q := U.min'_le _ hq
        linarith
    · apply compare (t:=l+1)
      · simp only [samples,Finset.mem_union]
        exact Or.inl (Or.inr (mem_image.mpr ⟨l,hlc,rfl⟩))
      · intro q hq
        have : q≤l := L.le_max' _ hq
        linarith
      · exact fun q hq => (hU ⟨q,hq⟩).elim
  · by_cases hU : U.Nonempty
    · let u := U.min' hU
      have hu := (mem_filter.mp (U.min'_mem hU)).1
      apply compare (t:=u-1)
      · simp only [samples,Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨u,hu,rfl⟩)))
      · exact fun q hq => (hL ⟨q,hq⟩).elim
      · intro q hq
        have : u≤q := U.min'_le _ hq
        linarith
    · exact compare (by simp [samples] : (0:ℝ) ∈ _) (fun q hq => (hL ⟨q,hq⟩).elim)
        (fun q hq => (hU ⟨q,hq⟩).elim)

private theorem same_order {n : ℕ} (x y : Data n) {b t : ℝ}
    (h : ∀ q ∈ crossingSlopes x y, (q < b ↔ q < t) ∧ (b < q ↔ t < q)) (i j : Fin n) :
    OMA.S_mo_132786.residual x y b i < OMA.S_mo_132786.residual x y b j ↔ OMA.S_mo_132786.residual x y t i < OMA.S_mo_132786.residual x y t j := by
  let d := x i-x j
  let z := y i-y j
  have hi : z/d ∈ crossingSlopes x y := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  have pos (w : ℝ) : OMA.S_mo_132786.residual x y w i < OMA.S_mo_132786.residual x y w j ↔ z < w*d := by
    unfold OMA.S_mo_132786.residual z d
    constructor <;> intro hw <;> linarith only [hw]
  rw [pos,pos]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [← lt_div_iff_of_neg hd,← lt_div_iff_of_neg hd]
    exact (h _ hi).2
  · simp [hd]
  · rw [← div_lt_iff₀ hd,← div_lt_iff₀ hd]
    exact (h _ hi).1

private theorem snapped {n : ℕ} (x y : Data n) (b h : ℝ) :
    (Finset.univ.filter fun i => OMA.S_mo_132786.residual x y b i ≤ h) ∈ candidates x y := by
  classical
  let s := Finset.univ.filter fun i => OMA.S_mo_132786.residual x y b i ≤ h
  change s ∈ _
  by_cases hne : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := s.exists_max_image (OMA.S_mo_132786.residual x y b) hne
    obtain ⟨t,ht,ho⟩ := sample_order (crossingSlopes x y) b
    apply Finset.mem_union_right
    refine mem_image.mpr ⟨(t,j),mem_product.mpr ⟨ht,mem_univ _⟩,?_⟩
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    have ha := not_congr (same_order x y ho j i)
    simp only [not_lt] at ha
    constructor
    · exact fun hi => (ha.mpr hi).trans (mem_filter.mp hj).2
    · exact fun hi => ha.mp (hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [candidates]

private theorem scalar_fit (v a d : ℝ) (h : a ≤ d) :
    (v - (if v ≤ (a+d)/2 then a else d))^2 ≤ (v-a)^2 ∧
    (v - (if v ≤ (a+d)/2 then a else d))^2 ≤ (v-d)^2 := by
  split_ifs with hv
  · exact ⟨le_rfl,by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+d-2*v by linarith)]⟩
  · exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*v-a-d by linarith)],le_rfl⟩

private theorem best_label {n : ℕ} (x y : Data n) (s : Finset (Fin n)) (a d b : ℝ) :
    ∃ t ∈ candidates x y, loss x y t (min a d) (max a d) b ≤ loss x y s a d b := by
  let lo := min a d
  let hi := max a d
  let t := Finset.univ.filter fun i => OMA.S_mo_132786.residual x y b i ≤ (lo+hi)/2
  refine ⟨t,snapped x y b _, Finset.sum_le_sum fun i _ => ?_⟩
  have hv := scalar_fit (OMA.S_mo_132786.residual x y b i) lo hi (min_le_max)
  simp only [t,mem_filter]
  rcases le_total a d with had | hda <;> by_cases his : i ∈ s
  · simpa [lo,hi,min_eq_left had,max_eq_right had,his] using hv.1
  · simpa [lo,hi,min_eq_left had,max_eq_right had,his] using hv.2
  · simpa [lo,hi,min_eq_right hda,max_eq_left hda,his] using hv.2
  · simpa [lo,hi,min_eq_right hda,max_eq_left hda,his] using hv.1

theorem polynomial_count {n : ℕ} (x y : Data n) :
    (candidates x y).card ≤ 1 + (1+3*n^2+n^4)*n := by
  classical
  let c := crossingSlopes x y
  have hc : c.card ≤ n^2 := by
    have h := (Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => (y p.1-y p.2)/(x p.1-x p.2)))
    simpa [c,crossingSlopes,pow_two] using h
  have h1 : (samples c).card ≤ 1+c.card+c.card+c.card+c.card*c.card := by
    unfold samples
    have hA := @Finset.card_union_le ℝ _ ({0} : Finset ℝ) c
    grw [Finset.card_union_le,Finset.card_union_le,Finset.card_union_le,hA,
      card_image_le,card_image_le,card_image_le,card_product]
    simp
  have hs : (samples c).card ≤ 1+3*n^2+n^4 := by
    apply h1.trans
    have hh := Nat.mul_le_mul hc hc
    nlinarith
  unfold candidates
  grw [Finset.card_union_le,card_image_le,card_product]
  simpa [c] using Nat.add_le_add_left (Nat.mul_le_mul_right n hs) 1

theorem scan_exact {n : ℕ} (x y : Data n) : scanFit x y = allFit x y := by
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun a => le_iInf fun d => le_iInf fun b => ?_
    obtain ⟨t,ht,h⟩ := best_label x y s a d b
    exact iInf_le_of_le (⟨t,ht⟩ : ↥(candidates x y)) <|
      iInf_le_of_le (min a d) <| iInf_le_of_le (max a d) <| iInf_le_of_le b <| ENNReal.ofReal_le_ofReal h
  · refine le_iInf fun s => le_iInf fun a => le_iInf fun d => le_iInf fun b => ?_
    exact iInf_le_of_le s.val <| iInf_le_of_le a <| iInf_le_of_le d <| iInf_le (fun b => _) b

private theorem sum_centered {n : ℕ} (s : Finset (Fin n)) (z : Data n) :
    ∑ i ∈ s, centered s z i = 0 := by
  classical
  by_cases h : s = ∅
  · simp [h]
  · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    simp only [centered,groupMean,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
    ring

private theorem group_decompose {n : ℕ} (s : Finset (Fin n)) (x y : Data n) (a b : ℝ) :
    (∑ i ∈ s, (OMA.S_mo_132786.residual x y b i-a)^2) =
      groupCross s y y - 2*b*groupCross s x y + b^2*groupCross s x x +
      s.card*(groupMean s y-b*groupMean s x-a)^2 := by
  let d := groupMean s y-b*groupMean s x-a
  have expd (i : Fin n) : (OMA.S_mo_132786.residual x y b i-a)^2 =
      centered s y i*centered s y i - (2*b)*(centered s x i*centered s y i)
      + b^2*(centered s x i*centered s x i) + (2*d)*centered s y i
      - (2*d*b)*centered s x i + d^2 := by unfold centered OMA.S_mo_132786.residual d; ring
  simp_rw [expd]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_centered,
    mul_zero,add_zero,sub_zero,sum_const,nsmul_eq_mul,groupCross,d]

private theorem decompose {n : ℕ} (s : Finset (Fin n)) (x y : Data n) (a d b : ℝ) :
    loss x y s a d b =
      withinCross s y y - 2*b*withinCross s x y + b^2*withinCross s x x +
      s.card*(groupMean s y-b*groupMean s x-a)^2 +
      sᶜ.card*(groupMean sᶜ y-b*groupMean sᶜ x-d)^2 := by
  classical
  unfold loss
  rw [← Finset.sum_add_sum_compl s]
  have h1 : (∑ i ∈ s, (OMA.S_mo_132786.residual x y b i - if i ∈ s then a else d)^2) =
      ∑ i ∈ s, (OMA.S_mo_132786.residual x y b i-a)^2 := Finset.sum_congr rfl fun i hi => by simp [hi]
  have h2 : (∑ i ∈ sᶜ, (OMA.S_mo_132786.residual x y b i - if i ∈ s then a else d)^2) =
      ∑ i ∈ sᶜ, (OMA.S_mo_132786.residual x y b i-d)^2 := Finset.sum_congr rfl fun i hi => by
        simp [Finset.mem_compl.mp hi]
  rw [h1,h2,group_decompose,group_decompose]
  unfold withinCross
  ring

private theorem self_nonneg {n : ℕ} (s : Finset (Fin n)) (x : Data n) :
    0 ≤ groupCross s x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem cross_zero {n : ℕ} (s : Finset (Fin n)) (x y : Data n)
    (h : groupCross s x x = 0) : groupCross s x y = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ s) => mul_self_nonneg (centered s x i))).mp h
  apply Finset.sum_eq_zero
  intro i hi
  have hz' := hz i hi
  have hx := (mul_self_eq_zero.mp hz')
  rw [hx,zero_mul]

private theorem fitted_le {n : ℕ} (s : Finset (Fin n)) (x y : Data n) (a d b : ℝ) :
    fittedLoss s x y ≤ loss x y s a d b := by
  let xx := withinCross s x x
  let xy := withinCross s x y
  let t := xy/xx
  have hn : 0 ≤ xx := add_nonneg (self_nonneg _ _) (self_nonneg _ _)
  have hnormal : t*xx = xy := by
    by_cases hxx : xx = 0
    · have hz : groupCross s x x + groupCross sᶜ x x = 0 := hxx
      have h0 : groupCross s x x = 0 := by linarith [self_nonneg s x,self_nonneg sᶜ x]
      have h1 : groupCross sᶜ x x = 0 := by linarith [self_nonneg s x,self_nonneg sᶜ x]
      have hxy : xy = 0 := by simp [xy,withinCross,cross_zero s x y h0,cross_zero sᶜ x y h1]
      rw [hxx,hxy,mul_zero]
    · exact div_mul_cancel₀ _ hxx
  have h0 : 0 ≤ (s.card : ℝ)*(groupMean s y-b*groupMean s x-a)^2 := by positivity
  have h1 : 0 ≤ (sᶜ.card : ℝ)*(groupMean sᶜ y-b*groupMean sᶜ x-d)^2 := by positivity
  change loss x y s (groupMean s y-t*groupMean s x) (groupMean sᶜ y-t*groupMean sᶜ x) t ≤ _
  rw [decompose,decompose]
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  change withinCross s y y - 2*t*xy + t^2*xx ≤ withinCross s y y - 2*b*xy + b^2*xx + _ + _
  rw [← hnormal]
  nlinarith [mul_nonneg (sq_nonneg (b-t)) hn]

theorem finite_exact {n : ℕ} (x y : Data n) : finiteScan x y = allFit x y := by
  rw [← scan_exact]
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun a => le_iInf fun d => le_iInf fun b => ?_
    exact iInf_le_of_le s (ENNReal.ofReal_le_ofReal (fitted_le s.val x y a d b))
  · refine le_iInf fun s => ?_
    unfold fittedLoss
    exact iInf_le_of_le s <| iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le (fun b => _) _

theorem nuisance_pivot {n : ℕ} (x y : E n) (a b σ : ℝ) (hσ : 0 < σ) :
    standardized x (a • ones n + b • x + σ • y) = standardized x y := by
  let H := nuisance x
  have h1 : ones n ∈ H := Submodule.subset_span (by simp)
  have hx : x ∈ H := Submodule.subset_span (by simp)
  have ha : a • ones n + b • x ∈ H := H.add_mem (H.smul_mem a h1) (H.smul_mem b hx)
  have hm := H.starProjection_eq_self_iff.mpr ha
  unfold standardized
  change ‖_ - H.starProjection _‖⁻¹ • (_ - H.starProjection _) = _
  rw [map_add,map_smul,hm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos hσ,mul_inv_rev,smul_smul]
  rw [mul_assoc,inv_mul_cancel₀ hσ.ne',mul_one]

theorem measurable_score {n : ℕ} (x : E n) : Measurable (discrepancy x) := by
  have hall : UpperSemicontinuous (allFit (WithLp.ofLp x)) := by
    apply upperSemicontinuous_iInf
    intro s
    apply upperSemicontinuous_iInf
    intro a
    apply upperSemicontinuous_iInf
    intro d
    apply upperSemicontinuous_iInf
    intro b
    apply Continuous.upperSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    unfold loss OMA.S_mo_132786.residual
    fun_prop
  have he : Measurable (fun y : E n => WithLp.ofLp (standardized x y)) := by
    unfold standardized
    fun_prop
  exact hall.measurable.comp he

private theorem count_ranks {m : ℕ} (v : Fin m → ℝ≥0∞) (r : ℕ) :
    (Finset.univ.filter fun j => lowerRank v j ≤ r).card ≤ r := by
  classical
  let good := Finset.univ.filter fun j => lowerRank v j ≤ r
  change good.card ≤ r
  by_cases h : good.Nonempty
  · obtain ⟨j,hj,hmax⟩ := good.exists_max_image v h
    exact (Finset.card_le_card (show good ⊆ Finset.univ.filter fun i => v i ≤ v j from
      fun i hi => mem_filter.mpr ⟨mem_univ _,hmax i hi⟩)).trans (mem_filter.mp hj).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem iid_rank_bound {m : ℕ} {F : Type*} [MeasurableSpace F] (μ : Measure F)
    [IsProbabilityMeasure μ] (f : F → ℝ≥0∞) (hf : Measurable f) (k : Fin m) (r : ℕ) :
    (m : ℝ≥0∞) * (Measure.pi (fun _ : Fin m => μ))
      {z | lowerRank (fun i => f (z i)) k ≤ r} ≤ r := by
  classical
  let ν := Measure.pi (fun _ : Fin m => μ)
  let G (j : Fin m) : Set (Fin m → F) := {z | lowerRank (fun i => f (z i)) j ≤ r}
  change (m : ℝ≥0∞) * ν (G k) ≤ r
  have hG (j : Fin m) : MeasurableSet (G j) := by
    have hterm (i : Fin m) : Measurable (fun z : Fin m → F =>
        if f (z i) ≤ f (z j) then (1 : ℕ) else 0) :=
      Measurable.ite (measurableSet_le (hf.comp (measurable_pi_apply i))
        (hf.comp (measurable_pi_apply j))) measurable_const measurable_const
    apply measurableSet_le _ measurable_const
    simpa only [lowerRank,Finset.card_filter] using Finset.measurable_fun_sum Finset.univ (fun i _ => hterm i)
  have heq (j : Fin m) : ν (G k) = ν (G j) := by
    let e := Equiv.swap k j
    let T := MeasurableEquiv.piCongrLeft (fun _ : Fin m => F) e
    have he (z : Fin m → F) (i : Fin m) : T z (e i) = z i :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => F) e z i
    have hj : e k = j := Equiv.swap_apply_left _ _
    have hpre : T ⁻¹' G j = G k := by
      ext z
      change lowerRank (fun i => f (T z i)) j ≤ r ↔ lowerRank (fun i => f (z i)) k ≤ r
      rw [← hj]
      suffices h : lowerRank (fun i => f (T z i)) (e k) = lowerRank (fun i => f (z i)) k by rw [h]
      simp only [lowerRank,Finset.card_filter]
      rw [← Equiv.sum_comp e (fun i => if f (T z i) ≤ f (T z (e k)) then (1:ℕ) else 0)]
      simp only [he]
    rw [← hpre]
    exact (measurePreserving_piCongrLeft (fun _ : Fin m => μ) e).measure_preimage_equiv (G j)
  calc
    (m : ℝ≥0∞) * ν (G k) = ∑ _j : Fin m, ν (G k) := by simp [nsmul_eq_mul]
    _ = ∑ j : Fin m, ν (G j) := Finset.sum_congr rfl fun j _ => heq j
    _ = ∫⁻ z, ∑ j : Fin m, (G j).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν := by
      rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hG j))]
      exact Finset.sum_congr rfl fun j _ => (lintegral_indicator_one (hG j)).symm
    _ ≤ ∫⁻ _, (r : ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro z
      simp only [Set.indicator_apply, G, Set.mem_ofPred_eq]
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast count_ranks (fun i => f (z i)) r
    _ = r := by simp [ν]

theorem calibrated_scan : ∀ (n B : ℕ) (x y : E n) (a b σ : ℝ) (r : ℕ), 0 < σ →
    (candidates (WithLp.ofLp x) (WithLp.ofLp y)).card ≤ 1+(1+3*n^2+n^4)*n ∧
    finiteScan (WithLp.ofLp x) (WithLp.ofLp y) = allFit (WithLp.ofLp x) (WithLp.ofLp y) ∧
    ((B+1 : ℕ) : ℝ≥0∞) * (nullDraws n B)
      {z | lowerRank (testScores x a b σ z) 0 ≤ r} ≤ r := by
  intro n B x y a b σ r hσ
  refine ⟨polynomial_count _ _,finite_exact _ _,?_⟩
  have hpiv (z : Fin (B+1) → E n) : testScores x a b σ z = fun i => discrepancy x (z i) := by
    funext i
    by_cases h : i=0
    · simp [testScores,h,discrepancy,nuisance_pivot x _ a b σ hσ]
    · simp [testScores,h]
  simp only [hpiv]
  exact iid_rank_bound (stdGaussian (E n)) (discrepancy x) (measurable_score x) 0 r

end OMA.P_mo_132786

theorem OMA.solution : type_of% @OMA.S_mo_132786.main := OMA.P_mo_132786.calibrated_scan
