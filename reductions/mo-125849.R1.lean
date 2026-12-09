import OMAStatements.S_mo_125849

/-! Reduction of MO 125849. Credit: @seionwon. The large-noise conductance is evaluated exactly by a product-coupling argument. The remaining obligations concern the stationary law, one-dimensional comparisons and a specified test set. -/

open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
open OMA.S_mo_125849
namespace OMA.R_mo_125849_R1

theorem translated_proposal {α : Type*} (original : α) (replace : ℝ → α) (A : Set α)
    {a ε : ℝ} (ha : a ∈ Icc 0 1) (he : 1 ≤ ε) :
    noise ε ((fun t => if a+t ∈ Icc (0:ℝ) 1 then replace (a+t) else original) ⁻¹' A) =
    (2 * ENNReal.ofReal ε)⁻¹ * (volume (Icc (0:ℝ) 1 ∩ replace ⁻¹' A) +
      if original ∈ A then 2 * ENNReal.ofReal ε - 1 else 0) := by
  let J := Icc (-ε) ε
  let I := (fun t : ℝ => a+t) ⁻¹' Icc 0 1
  let B := (fun t : ℝ => a+t) ⁻¹' (Icc 0 1 ∩ replace ⁻¹' A)
  have hIJ : I ⊆ J := by
    intro t h
    change 0 ≤ a+t ∧ a+t ≤ 1 at h
    change -ε ≤ t ∧ t ≤ ε
    obtain ⟨ha0,ha1⟩ := ha
    constructor <;> linarith [h.1,h.2]
  have hBI : B ⊆ I := fun _ h => h.1
  have hI : MeasurableSet I := measurableSet_Icc.preimage (measurable_const.add measurable_id)
  have hJ : MeasurableSet J := measurableSet_Icc
  have vI : volume I = 1 := by
    dsimp only [I]
    rw [measure_preimage_add, Real.volume_Icc]
    norm_num
  have vJ : volume J = 2 * ENNReal.ofReal ε := by
    change volume (Icc (-ε) ε) = _
    rw [Real.volume_Icc, show ε - -ε = 2*ε by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have vB : volume B = volume (Icc 0 1 ∩ replace ⁻¹' A) := measure_preimage_add _ _ _
  rw [noise, ProbabilityTheory.cond_apply measurableSet_Icc]
  change (volume J)⁻¹ * volume (J ∩ _) = _
  rw [vJ]
  by_cases hor : original ∈ A
  · rw [if_pos hor]
    have hs : J ∩ (fun t => if a+t ∈ Icc (0:ℝ) 1 then replace (a+t) else original) ⁻¹' A =
        B ∪ (J \ I) := by
      ext t
      change (t ∈ J ∧ (if a+t ∈ Icc 0 1 then replace (a+t) else original) ∈ A) ↔
        (a+t ∈ Icc 0 1 ∧ replace (a+t) ∈ A) ∨ (t ∈ J ∧ a+t ∉ Icc 0 1)
      by_cases ht : a+t ∈ Icc (0:ℝ) 1
      · rw [if_pos ht]
        have hj := hIJ (show t ∈ I from ht)
        tauto
      · rw [if_neg ht]
        tauto
    rw [hs, measure_union (Set.disjoint_left.mpr (fun t ht hs => hs.2 (hBI ht))) (hJ.diff hI),
      measure_sdiff hIJ hI.nullMeasurableSet (by simp [vI]), vB, vI, vJ]
  · rw [if_neg hor, add_zero]
    have hs : J ∩ (fun t => if a+t ∈ Icc (0:ℝ) 1 then replace (a+t) else original) ⁻¹' A = B := by
      ext t
      change (t ∈ J ∧ (if a+t ∈ Icc 0 1 then replace (a+t) else original) ∈ A) ↔
        a+t ∈ Icc 0 1 ∧ replace (a+t) ∈ A
      by_cases ht : a+t ∈ Icc (0:ℝ) 1
      · rw [if_pos ht]
        have hj := hIJ (show t ∈ I from ht)
        tauto
      · rw [if_neg ht]
        tauto
    rw [hs, vB]

theorem center_mem {n : ℕ} (hn : 2 ≤ n) {x : State n} (hx : x ∈ cube n) (i : Fin n) :
    x i / ((n:ℝ)-1) ∈ Icc 0 1 := by
  have hi : x i ∈ Icc (0:ℝ) 1 := hx i (Set.mem_univ i)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · exact div_nonneg hi.1 (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith [hi.2])

theorem high_noise_step {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 1 ≤ ε)
    {x : State n} (hx : x ∈ cube n) (i : Fin n) (A : Set (State n)) :
    noise ε ((update x i) ⁻¹' A) =
      (2 * ENNReal.ofReal ε)⁻¹ * (volume (Icc (0:ℝ) 1 ∩ (Function.update x i) ⁻¹' A) +
      if x ∈ A then 2 * ENNReal.ofReal ε - 1 else 0) :=
  translated_proposal x (Function.update x i) A (center_mem hn hx i) he



/-- A path between two independent samples exits every separating cut on
    one of its coordinate replacements. -/
theorem coordinate_cut_bound {n : ℕ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (A : Set (State n)) (hA : MeasurableSet A) :
    let μ := Measure.pi fun _ : Fin n => ρ
    μ A * μ Aᶜ ≤ ∑ i : Fin n, ∫⁻ x in A, ρ ((Function.update x i) ⁻¹' Aᶜ) ∂μ := by
  let μ := Measure.pi fun _ : Fin n => ρ
  let ν := Measure.pi fun _ : Fin n => ρ.prod ρ
  let X := fun z : Fin n → ℝ × ℝ => fun i => (z i).1
  let Y := fun z : Fin n → ℝ × ℝ => fun i => (z i).2
  let flip := fun (k : ℕ) (z : Fin n → ℝ × ℝ) (i : Fin n) =>
    if i.val < k then (z i).swap else z i
  let path := fun (k : ℕ) (z : Fin n → ℝ × ℝ) => X (flip k z)
  let cross := fun (i : Fin n) => {z : Fin n → ℝ × ℝ |
    X z ∈ A ∧ Function.update (X z) i ((z i).2) ∉ A}
  have hflip (k : ℕ) : MeasurePreserving (flip k) ν ν := by
    apply measurePreserving_pi (fun _ : Fin n => ρ.prod ρ) (fun _ : Fin n => ρ.prod ρ)
      (f := fun i (v : ℝ × ℝ) => if i.val < k then v.swap else v)
    intro i
    by_cases h : i.val < k
    · simp only [if_pos h]
      exact Measure.measurePreserving_swap
    · simp only [if_neg h]
      exact MeasurePreserving.id _
  have start (z) : path 0 z = X z := by funext i; simp [path, X, flip]
  have finish (z) : path n z = Y z := by funext i; simp [path, X, Y, flip, i.isLt]
  have next (z) (i : Fin n) :
      path (i.val+1) z = Function.update (path i.val z) i ((flip i.val z i).2) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [path, flip, X]
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [path, X, flip, Function.update_of_ne he, hiff]
  have cover : {z : Fin n → ℝ × ℝ | X z ∈ A ∧ Y z ∉ A} ⊆
      ⋃ i : Fin n, (flip i.val) ⁻¹' cross i := by
    rintro z ⟨hx,hy⟩
    by_contra hn
    have never (i : Fin n) : flip i.val z ∉ cross i :=
      fun h => hn (Set.mem_iUnion.mpr ⟨i,h⟩)
    have stay (k : ℕ) (hk : k ≤ n) : path k z ∈ A := by
      induction k with
      | zero => simpa [start] using hx
      | succ k ih =>
        let i : Fin n := ⟨k, by omega⟩
        have h0 := ih (by omega)
        rw [show k+1 = i.val+1 from rfl, next]
        by_contra hh
        exact never i ⟨h0, hh⟩
    exact hy (by simpa [finish] using stay n le_rfl)
  have decomp : MeasurePreserving (fun z : Fin n → ℝ × ℝ => (X z, Y z)) ν (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => ρ) (fun _ => ρ)
  have endpoints : ν {z : Fin n → ℝ × ℝ | X z ∈ A ∧ Y z ∉ A} = μ A * μ Aᶜ := by
    change ν ((fun z : Fin n → ℝ × ℝ => (X z, Y z)) ⁻¹' (A ×ˢ Aᶜ)) = _
    rw [decomp.measure_preimage (hA.prod hA.compl).nullMeasurableSet, Measure.prod_prod]
  have sliced (i : Fin n) : ν ((flip i.val) ⁻¹' cross i) =
      ∫⁻ x in A, ρ ((Function.update x i) ⁻¹' Aᶜ) ∂μ := by
    let B := {p : State n × ℝ | p.1 ∈ A ∧ Function.update p.1 i p.2 ∉ A}
    have hB : MeasurableSet B :=
      (hA.preimage measurable_fst).inter (hA.compl.preimage measurable_update')
    have hproj : MeasurePreserving (fun z : Fin n → ℝ × ℝ => (X z, (z i).2)) ν (μ.prod ρ) :=
      ((MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n => ρ) i)).comp decomp
    have hcross : MeasurableSet (cross i) := hB.preimage hproj.measurable
    rw [(hflip i.val).measure_preimage hcross.nullMeasurableSet]
    change ν ((fun z : Fin n → ℝ × ℝ => (X z, (z i).2)) ⁻¹' B) = _
    rw [hproj.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB,
      ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      congr 1
      ext t
      exact and_iff_right hx
    · simp only [Set.indicator_of_notMem hx]
      have empty : (Prod.mk x) ⁻¹' B = ∅ := by ext t; simp [B, hx]
      simp [empty]
  change μ A * μ Aᶜ ≤ _
  calc μ A * μ Aᶜ = _ := endpoints.symm
       _ ≤ _ := measure_mono cover
       _ ≤ ∑' i : Fin n, ν ((flip i.val) ⁻¹' cross i) := measure_iUnion_le _
       _ = _ := by rw [tsum_fintype]; exact Finset.sum_congr rfl (fun i _ => sliced i)



theorem interval_probability : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

theorem cube_probability (n : ℕ) : IsProbabilityMeasure (cubeVolume n) := by
  have :=  interval_probability
  unfold cubeVolume
  infer_instance

theorem cube_full (n : ℕ) : cubeVolume n (cube n) = 1 := by
  have :=  interval_probability
  rw [cubeVolume, cube, Measure.pi_pi]
  simp [Measure.restrict_apply measurableSet_Icc, Real.volume_Icc]

theorem cube_meas (n : ℕ) : MeasurableSet (cube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem high_flow {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 1 ≤ ε)
    (A : Set (State n)) (hA : MeasurableSet A) :
    (∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n) =
      ((n : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal ε)⁻¹) *
        ∑ i : Fin n, ∫⁻ x in A, ((volume : Measure ℝ).restrict (Icc 0 1))
          ((Function.update x i) ⁻¹' Aᶜ) ∂cubeVolume n := by
  let ρ := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsProbabilityMeasure ρ := interval_probability
  have :=  cube_probability n
  let f := fun (i : Fin n) (x : State n) => ρ ((Function.update x i) ⁻¹' Aᶜ)
  have hf (i : Fin n) : Measurable (f i) :=
    measurable_measure_prodMk_left (hA.compl.preimage
      (measurable_update' (a := i) : Measurable (fun p : State n × ℝ => Function.update p.1 i p.2)))
  have cae : ∀ᵐ x ∂cubeVolume n, x ∈ cube n :=
    (mem_ae_iff_prob_eq_one (cube_meas n)).mpr (cube_full n)
  calc (∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n) =
      ∫⁻ x in A, ((n : ℝ≥0∞)⁻¹ * (2*ENNReal.ofReal ε)⁻¹) * ∑ i, f i x ∂cubeVolume n := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hA, ae_restrict_le cae] with x hx hc
        unfold transition
        rw [mul_assoc]
        apply congrArg ((n : ℝ≥0∞)⁻¹ * ·)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [high_noise_step hn he hc, if_neg (show x ∉ Aᶜ from not_not.mpr hx), add_zero]
        change _ * volume (Icc (0:ℝ) 1 ∩ (Function.update x i) ⁻¹' Aᶜ) =
          _ * ((volume : Measure ℝ).restrict (Icc 0 1)) ((Function.update x i) ⁻¹' Aᶜ)
        rw [Measure.restrict_apply (hA.compl.preimage (measurable_update x)), Set.inter_comm]
       _ = _ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hf i)),
          lintegral_finsetSum _ (fun i _ => hf i)]

theorem high_flow_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 1 ≤ ε)
    (A : Set (State n)) (hA : MeasurableSet A) :
    ((n : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal ε)⁻¹) * (cubeVolume n A * cubeVolume n Aᶜ) ≤
       ∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n := by
  have :=  interval_probability
  rw [high_flow hn he A hA]
  gcongr
  exact coordinate_cut_bound ((volume : Measure ℝ).restrict (Icc 0 1)) A hA



theorem normalized_cut_bound {n : ℕ} {π reference : Measure (State n)} [IsProbabilityMeasure π]
    (ε : ℝ) (a : ℝ≥0∞) (h : ∀ A, MeasurableSet A → 0 < π A → π A < 1 / 2 →
      a * (π A * π Aᶜ) ≤ ∫⁻ x in A, transition ε x Aᶜ ∂reference) :
    a * (1 / 2) ≤ conductance ε π reference := by
  apply le_iInf
  intro A
  apply le_iInf
  rintro ⟨hA,hpos,hhalf⟩
  have hc : (1 / 2 : ℝ≥0∞) ≤ π Aᶜ := by
    rw [prob_compl_eq_one_sub hA]
    have ht := tsub_le_tsub_left hhalf.le (1 : ℝ≥0∞)
    simpa only [ENNReal.sub_half (by simp : (1:ℝ≥0∞) ≠ ∞)] using ht
  have hm := h A hA hpos hhalf
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl (measure_ne_top π A))).mpr
  calc a * (1 / 2) * π A ≤ a * π Aᶜ * π A := by gcongr
       _ = a * (π A * π Aᶜ) := by ac_rfl
       _ ≤ _ := hm

theorem cylinder_refresh {n : ℕ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (i : Fin n) (D : Set ℝ) (hD : MeasurableSet D) :
    let μ := Measure.pi fun _ : Fin n => ρ
    let A : Set (State n) := (fun x => x i) ⁻¹' D
    μ A = ρ D ∧ (∑ j : Fin n, ∫⁻ x in A, ρ ((Function.update x j) ⁻¹' Aᶜ) ∂μ) =
      ρ D * ρ Dᶜ := by
  let μ := Measure.pi fun _ : Fin n => ρ
  let A : Set (State n) := (fun x => x i) ⁻¹' D
  have hA : MeasurableSet A := hD.preimage (measurable_pi_apply i)
  have heval : μ A = ρ D :=
    (measurePreserving_eval (fun _ : Fin n => ρ) i).measure_preimage hD.nullMeasurableSet
  refine ⟨heval, ?_⟩
  change (∑ j : Fin n, ∫⁻ x in A, ρ ((Function.update x j) ⁻¹' Aᶜ) ∂μ) = _
  rw [Finset.sum_eq_single i]
  · have hpre (x : State n) : (Function.update x i) ⁻¹' Aᶜ = Dᶜ := by
      ext t
      change (Function.update x i t i ∉ D) ↔ (t ∉ D)
      rw [Function.update_self]
    simp_rw [hpre]
    simp [heval, mul_comm]
  · intro j _ hji
    calc (∫⁻ x in A, ρ ((Function.update x j) ⁻¹' Aᶜ) ∂μ) = ∫⁻ _x in A, 0 ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hem : (Function.update x j) ⁻¹' Aᶜ = ∅ := by
            ext t
            change (Function.update x j t i ∉ D) ↔ False
            rw [Function.update_of_ne (Ne.symm hji)]
            exact iff_false_intro (not_not.mpr (show x i ∈ D from hx))
          simp [hem]
         _ = 0 := by simp
  · simp

theorem high_cylinder {n : ℕ} (hn : 2 ≤ n) {ε t : ℝ} (he : 1 ≤ ε)
    (ht : 0 < t) (hhalf : t < 1/2) :
    conductance ε (cubeVolume n) (cubeVolume n) ≤
      ((n : ℝ≥0∞)⁻¹ * (2*ENNReal.ofReal ε)⁻¹) * ENNReal.ofReal (1-t) := by
  let ρ := (volume : Measure ℝ).restrict (Icc 0 1)
  haveI : IsProbabilityMeasure ρ := interval_probability
  let i : Fin n := ⟨0, by omega⟩
  let D := Icc 0 t
  let A : Set (State n) := (fun x => x i) ⁻¹' D
  have hD : MeasurableSet D := measurableSet_Icc
  have hA : MeasurableSet A := hD.preimage (measurable_pi_apply i)
  have hDsub : D ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have volD : ρ D = ENNReal.ofReal t := by
    change ((volume : Measure ℝ).restrict (Icc 0 1)) D = _
    rw [Measure.restrict_apply hD, inter_eq_left.mpr hDsub, Real.volume_Icc, sub_zero]
  have volC : ρ Dᶜ = ENNReal.ofReal (1-t) := by
    rw [prob_compl_eq_one_sub hD, volD, ENNReal.ofReal_sub _ (le_of_lt ht), ENNReal.ofReal_one]
  have hc := cylinder_refresh ρ i D hD
  have mass : cubeVolume n A = ENNReal.ofReal t := hc.1.trans volD
  have cut : MeasurableSet A ∧ 0 < cubeVolume n A ∧ cubeVolume n A < 1/2 := by
    rw [mass]
    refine ⟨hA, ENNReal.ofReal_pos.mpr ht, ?_⟩
    have half : ENNReal.ofReal (1/2) = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [← half]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hhalf
  calc conductance ε (cubeVolume n) (cubeVolume n) ≤
      (∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n) / cubeVolume n A := by
        unfold conductance
        apply iInf_le_of_le A
        exact iInf_le _ cut
    _ = _ := by
      have hsum : (∑ j : Fin n, ∫⁻ x in A, ((volume : Measure ℝ).restrict (Icc 0 1))
          ((Function.update x j) ⁻¹' Aᶜ) ∂cubeVolume n) = ρ D * ρ Dᶜ := hc.2
      rw [high_flow hn he A hA, hsum, volD, volC, mass, mul_comm (ENNReal.ofReal t) (ENNReal.ofReal (1-t))]
      rw [← mul_assoc, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

theorem large_conductance {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 1 ≤ ε) :
    conductance ε (cubeVolume n) (cubeVolume n) = 1 / (4 * n * ENNReal.ofReal ε) := by
  let γ := (n : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal ε)⁻¹
  have npos : (0:ℝ≥0∞) < n := by exact_mod_cast (show 0<n by omega)
  have epos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr (by linarith)
  have gfin : γ ≠ ∞ := by
    dsimp [γ]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr npos.ne')
      (ENNReal.inv_ne_top.mpr (by positivity))
  have invprod (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
      (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  have norm : γ * (1/2) = 1 / (4 * n * ENNReal.ofReal ε) := by
    dsimp only [γ]
    rw [show (4:ℝ≥0∞) = 2*2 by norm_num]
    simp (disch := finiteness) only [one_div, invprod]
    ac_rfl
  have :=  cube_probability n
  apply le_antisymm
  · have hcont : Continuous (fun t : ℝ => γ * ENNReal.ofReal (1-t)) :=
      (ENNReal.continuous_const_mul gfin).comp
        (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))
    have hp : ∀ᶠ t in 𝓝[<] (1/2:ℝ), 0 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/2))
    have hc : ∀ᶠ t in 𝓝[<] (1/2:ℝ),
        conductance ε (cubeVolume n) (cubeVolume n) ≤ γ * ENNReal.ofReal (1-t) := by
      filter_upwards [hp, self_mem_nhdsWithin] with t h0 hlt
      exact high_cylinder hn he h0 hlt
    have htend : Tendsto (fun t : ℝ => γ * ENNReal.ofReal (1-t)) (𝓝[<] (1/2:ℝ))
        (𝓝 (γ * ENNReal.ofReal (1-(1/2:ℝ)))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have lim := le_of_tendsto_of_tendsto tendsto_const_nhds htend hc
    have half : ENNReal.ofReal (1-(1/2:ℝ)) = 1/2 := by
      rw [show (1-(1/2:ℝ))=1/2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    change _ ≤ γ * ENNReal.ofReal (1-(1/2:ℝ)) at lim
    rwa [half,norm] at lim
  · rw [← norm]
    apply normalized_cut_bound
    exact fun A hA _ _ => high_flow_lower hn he A hA


/-- Existence and uniqueness for the rejected random-scan kernel. Identify the
    invariant law in the symmetric interval and uniform-refresh cases. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
  (∃! π : Measure (State n), stationary ε π) ∧
  ∀ π : Measure (State n), stationary ε π → (n = 2 ∨ 1 ≤ ε) → π = cubeVolume n

/-- Compare the cut flow coordinate by coordinate with an independent draw
    from a stationary marginal, and compare its stationary and volume flows.
    This is a one-dimensional minorization or local interval comparison. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∀ π : Measure (State n), stationary ε π →
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ π = Measure.pi (fun _ : Fin n => ρ) ∧
      ∀ A : Set (State n), MeasurableSet A →
        (if n = 2 then ENNReal.ofReal ε / 256 else 1 / (4 * n : ℝ≥0∞)) *
          (∑ i : Fin n, ∫⁻ x in A, ρ ((Function.update x i) ⁻¹' Aᶜ) ∂π) ≤
          (∫⁻ x in A, transition ε x Aᶜ ∂π) ∧
        (ENNReal.ofReal ε)^n * (∫⁻ x in A, transition ε x Aᶜ ∂π) ≤
          ∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n

/-- A concrete cut inside the invariant support supplies the upper bounds.
    It restricts the first coordinate and includes the full stationary range
    in each of the others. -/
def H3 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ), 0 < ε → ε ≤ 1 →
  ∀ π : Measure (State n), stationary ε π →
    let length := if n = 2 then 1 else min 1 (ε / (1 - ((n:ℝ)-1)⁻¹))
    let t := if n = 2 then 1/4 else ε/4
    let i : Fin n := ⟨0, by omega⟩
    ∃ A : Set (State n), A = (Set.univ.pi fun _ => Set.Icc 0 length) ∩ {x | x i ≤ t} ∧
      MeasurableSet A ∧ 0 < π A ∧ π A < 1/2 ∧
      (∫⁻ x in A, transition ε x Aᶜ ∂π) ≤ (if n = 2 then ENNReal.ofReal ε else 1/n) * π A ∧
      (∫⁻ x in A, transition ε x Aᶜ ∂cubeVolume n) ≤
        (if n = 2 then ENNReal.ofReal ε else 8*(ENNReal.ofReal ε)^n/n) * π A

private theorem witness_upper {n : ℕ} {π reference : Measure (State n)} [IsProbabilityMeasure π]
    {ε : ℝ} {a : ℝ≥0∞} {A : Set (State n)} (hA : MeasurableSet A) (hp : 0 < π A)
    (hhalf : π A < 1/2) (hq : (∫⁻ x in A, transition ε x Aᶜ ∂reference) ≤ a * π A) :
    conductance ε π reference ≤ a := by
  calc conductance ε π reference ≤ (∫⁻ x in A, transition ε x Aᶜ ∂reference) / π A := by
         unfold conductance
         apply iInf_le_of_le A
         exact iInf_le _ ⟨hA,hp,hhalf⟩
       _ ≤ a * π A / π A := ENNReal.div_le_div_right hq _
       _ = a := ENNReal.mul_div_cancel_right hp.ne' (measure_ne_top _ _)

private theorem half_scale (n : ℕ) : (1 / (4*n:ℝ≥0∞)) * (1/2) = 1 / (8*n:ℝ≥0∞) := by
  have invprod (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
      (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  rw [show (8:ℝ≥0∞) = 4*2 by norm_num]
  simp (disch := finiteness) only [one_div, invprod]
  exact mul_right_comm _ _ _

private theorem half_scale_two (e : ℝ≥0∞) : (e / 256) * (1/2) = e / 512 := by
  rw [show (512:ℝ≥0∞)=256*2 by norm_num]
  simp only [div_eq_mul_inv, one_mul, ENNReal.mul_inv (a := 256) (b := 2) (by norm_num) (by norm_num)]
  ac_rfl

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_125849.main := by
  intro h1 h2 h3 n hn ε he
  obtain ⟨heq, hid⟩ := h1 n hn ε he
  refine ⟨heq, ?_⟩
  intro π hπ
  dsimp only
  haveI : IsProbabilityMeasure π := hπ.1
  let e := ENNReal.ofReal ε
  let a : ℝ≥0∞ := if n=2 then e/256 else 1/(4*n)
  have low (hs : ε ≤ 1) :
      a*(1/2) ≤ conductance ε π π ∧
      e^n * (a*(1/2)) ≤ conductance ε π (cubeVolume n) ∧
      conductance ε π π ≤ (if n=2 then e else 1/n) ∧
      conductance ε π (cubeVolume n) ≤ (if n=2 then e else 8*e^n/n) := by
    obtain ⟨ρ,hρ,hm,hcomp⟩ := h2 n hn ε he hs π hπ
    haveI : IsProbabilityMeasure ρ := hρ
    have flux (A : Set (State n)) (hA : MeasurableSet A) :
        a * (π A * π Aᶜ) ≤ ∫⁻ x in A, transition ε x Aᶜ ∂π := by
      apply le_trans _ (hcomp A hA).1
      change a * (π A * π Aᶜ) ≤ a * _
      gcongr
      rw [hm]
      exact coordinate_cut_bound ρ A hA
    have hπlow := normalized_cut_bound (π := π) (reference := π) ε a (fun A hA _ _ => flux A hA)
    have hdxlow := normalized_cut_bound (π := π) (reference := cubeVolume n) ε (e^n*a)
      (fun A hA _ _ => by
        rw [mul_assoc]
        apply le_trans _ (hcomp A hA).2
        gcongr
        exact flux A hA)
    obtain ⟨A,_,hA,hp,hhalf,upper,upperdx⟩ := h3 n hn ε he hs π hπ
    exact ⟨hπlow, mul_assoc (e^n) a (1/2) ▸ hdxlow, witness_upper hA hp hhalf upper,
      witness_upper hA hp hhalf upperdx⟩
  constructor
  · intro hbig
    have hh := hid π hπ (Or.inr hbig)
    exact ⟨hh, by simpa only [hh] using large_conductance hn hbig, by rw [hh]⟩
  constructor
  · intro hs hn3
    have hne : n ≠ 2 := by omega
    have h := low hs
    simp only [a, if_neg hne, half_scale] at h
    refine ⟨h.1, h.2.2.1, ?_, h.2.2.2⟩
    simpa only [e, one_div, div_eq_mul_inv, one_mul] using h.2.1
  · intro hs hn2
    have hh := hid π hπ (Or.inl hn2)
    have h := low hs
    refine ⟨hh, ?_, ?_, by rw [hh]⟩
    · simpa only [a, if_pos hn2, half_scale_two, e] using h.1
    · simpa only [if_pos hn2, e] using h.2.2.1

end OMA.R_mo_125849_R1
