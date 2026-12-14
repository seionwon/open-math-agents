import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1_H2_R2

/-!
Step `Erdos99.erdos_99.R3.H2.R1.H2.R2.H2`:
Quantitative linear radial-slack stability of Fejes Toth truncated Voronoi cells.
-/

-- Step Erdos99.erdos_99.R3.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos99.erdos_99.R3.H2.R1.H2.R2
-- Credit: @seionwon

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

section Erdos99H2Helpers

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) := fun t _ =>
    (hf t).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Ici 0), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hf t).deriv]
    exact hnn t (le_of_lt ht)
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  have hle := hmono (le_refl (0 : ℝ)) hx hx
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (f' := fun u => u - Real.sin u)
      (fun u => by
        have hd1 := Real.hasDerivAt_cos u
        have hd2 := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const (2 : ℝ))
        have h := hd1.sub hd2
        have heq : -Real.sin u - (0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) = u - Real.sin u := by
          norm_num; ring
        rwa [heq] at h)
      (by simp)
      (fun u hu => sub_nonneg.mpr (Real.sin_le hu))
      ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun u => Real.sin u - (u - u ^ 3 / 6))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (fun u => by
        have hd1 := Real.hasDerivAt_sin u
        have hd2 := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const (6 : ℝ))
        have h := hd1.sub hd2
        have heq : Real.cos u - (1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) =
            Real.cos u - (1 - u ^ 2 / 2) := by norm_num; ring
        rwa [heq] at h)
      (by simp)
      h1
      ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
      (fun u => by
        have hd1 := ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 4 u).div_const (24 : ℝ))
        have hd2 := Real.hasDerivAt_cos u
        have h := hd1.sub hd2
        have heq : 0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24 -
            -Real.sin u = Real.sin u - (u - u ^ 3 / 6) := by norm_num; ring
        rwa [heq] at h)
      (by simp)
      h2
      ht
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (fun u => by
        have hd1 := ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 u).div_const (120 : ℝ))
        have hd2 := Real.hasDerivAt_sin u
        have h := hd1.sub hd2
        have heq : 1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * u ^ (5 - 1) / 120 -
            Real.cos u = (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := by norm_num; ring
        rwa [heq] at h)
      (by simp)
      h3
      ht
  have h5 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (fun u => by
        have hd1 := Real.hasDerivAt_cos u
        have hd2 := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 4 u).div_const (24 : ℝ))).sub
          ((hasDerivAt_pow 6 u).div_const (720 : ℝ))
        have h := hd1.sub hd2
        have heq : -Real.sin u -
            (0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24 -
              ((6 : ℕ) : ℝ) * u ^ (6 - 1) / 720) =
            (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := by norm_num; ring
        rwa [heq] at h)
      (by simp)
      h4
      hx
  linarith

private lemma sqrt3_bounds : (1732 : ℝ) / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · have : ((1732 : ℝ) / 1000) ^ 2 < 3 := by norm_num
    nlinarith
  · have : (3 : ℝ) < (1733 / 1000) ^ 2 := by norm_num
    nlinarith

private lemma canonical_cap_box_le {h : ℝ} (hh : (11 : ℝ) / 20 ≤ h) :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1} ≤
      ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5)) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let box : Set (ℝ × ℝ) := Icc ((11 : ℝ) / 20) (1 / Real.sqrt 3) ×ˢ Icc (-(1 / 5 : ℝ)) (1 / 5)
  have hsub : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1} ⊆ box := by
    intro w ⟨hw_sq, hw_h⟩
    refine ⟨⟨by linarith, ?_⟩, ?_, ?_⟩
    · have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      have hw1_sq : w.1 ^ 2 < (1 / Real.sqrt 3) ^ 2 := by nlinarith [sq_nonneg w.2]
      nlinarith [div_pos zero_lt_one hs3_pos]
    · have hw2_sq : w.2 ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith
      nlinarith
    · have hw2_sq : w.2 ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith
      nlinarith
  have hlen1 : 0 ≤ 1 / Real.sqrt 3 - 11 / 20 := by
    have hlt := sqrt3_bounds.2
    have h1 : (11 : ℝ) / 20 * Real.sqrt 3 < 1 := by linarith
    have h2 : (11 : ℝ) / 20 < 1 / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr h1
    linarith
  calc volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1}
      ≤ volume box := measure_mono hsub
    _ = volume (Icc ((11 : ℝ) / 20) (1 / Real.sqrt 3)) * volume (Icc (-(1 / 5 : ℝ)) (1 / 5)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (1 / Real.sqrt 3 - 11 / 20) * ENNReal.ofReal ((1 / 5 : ℝ) - -(1 / 5)) := by
        rw [Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5)) := by
        rw [← ENNReal.ofReal_mul hlen1]
        congr 1; ring

private lemma canonical_cap_slack_le {h : ℝ} (hlo : (1 : ℝ) / 2 ≤ h) (hhi : h < 1 / Real.sqrt 3) :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1} +
        ENNReal.ofReal ((1 / 6 : ℝ) * (h - 1 / 2)) ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hsmall : h ≤ 11 / 20
  · let V0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1}
    let Vh : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1}
    let Rin : Set (ℝ × ℝ) := Ico ((1 : ℝ) / 2) h ×ˢ Ioo (-(1 / 12 : ℝ)) (1 / 12)
    have hRin_meas : MeasurableSet Rin := measurableSet_Ico.prod measurableSet_Ioo
    have hRin_sub : Rin ⊆ V0 := by
      intro w ⟨⟨hw1_lo, hw1_hi⟩, hw2_lo, hw2_hi⟩
      refine ⟨?_, hw1_lo⟩
      have h1 : w.1 ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by nlinarith
      have h2 : w.2 ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by nlinarith
      linarith [show (11 / 20 : ℝ) ^ 2 + (1 / 12 : ℝ) ^ 2 < 1 / 3 by norm_num]
    have hVh_sub : Vh ⊆ V0 := fun w ⟨h1, h2⟩ => ⟨h1, le_trans hlo h2⟩
    have hdisj : Disjoint Vh Rin := by
      rw [Set.disjoint_left]
      intro w hwV hwR
      linarith [hwV.2, hwR.1.2]
    have hRin_vol : volume Rin = ENNReal.ofReal ((1 / 6 : ℝ) * (h - 1 / 2)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hlo)]
      congr 1; ring
    calc volume Vh + ENNReal.ofReal ((1 / 6 : ℝ) * (h - 1 / 2))
        = volume Vh + volume Rin := by rw [hRin_vol]
      _ = volume (Vh ∪ Rin) := (measure_union hdisj hRin_meas).symm
      _ ≤ volume V0 := measure_mono (Set.union_subset hVh_sub hRin_sub)
      _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) :=
          OMA.R_Erdos99_erdos_99_R3_H2_R1.canonical_cap_volume_le
  · push Not at hsmall
    have hbox := canonical_cap_box_le hsmall.le
    have hlen1 : 0 ≤ (1 / Real.sqrt 3 - 11 / 20) * (2 / 5) := by
      have hlt := sqrt3_bounds.2
      have h1 : (11 : ℝ) / 20 < 1 / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr (by linarith)
      nlinarith
    have hlen2 : 0 ≤ (1 / 6 : ℝ) * (h - 1 / 2) := by linarith
    have hnum : (1 / Real.sqrt 3 - 11 / 20) * (2 / 5) + (1 / 6 : ℝ) * (h - 1 / 2) ≤
        Real.pi / 18 - Real.sqrt 3 / 12 := by
      have hpi := Real.pi_gt_d2
      obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
      have hinv_le : 1 / Real.sqrt 3 ≤ 1000 / 1732 := by
        rw [div_le_div_iff₀ hs3_pos (by norm_num : (0 : ℝ) < 1732)]
        linarith
      linarith
    calc volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ h ≤ w.1} +
            ENNReal.ofReal ((1 / 6 : ℝ) * (h - 1 / 2))
        ≤ ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5)) +
            ENNReal.ofReal ((1 / 6 : ℝ) * (h - 1 / 2)) := add_le_add hbox le_rfl
      _ = ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) + (1 / 6 : ℝ) * (h - 1 / 2)) :=
            (ENNReal.ofReal_add hlen1 hlen2).symm
      _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := ENNReal.ofReal_le_ofReal hnum

private lemma single_neighbor_cap_volume_le_V {p q : ℝ²} (hd : 1 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ dist p q / 2 ≤ w.1} := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let Vd : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ d / 2 ≤ w.1}
  have hVd_meas : MeasurableSet Vd :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' Vd := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ Vd
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_ge : d / 2 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    exact ⟨hw_sq, hw1_ge⟩
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' Vd) := measure_mono hsub
    _ = volume Vd := hmp.measure_preimage hVd_meas.nullMeasurableSet

private lemma quad_lt_of_corners {b1 b2 c d1 d2 : ℝ}
    (hb1 : 1 < b1) (hb2 : 1 < b2)
    (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ b1)
    (hd2_lo : 1 ≤ d2) (hd2_hi : d2 ≤ b2)
    (h11 : 1 + 1 - 1 - 2 * c * 1 * 1 < 0)
    (h12 : 1 + b2 ^ 2 - 1 - 2 * c * 1 * b2 < 0)
    (h21 : b1 ^ 2 + 1 - 1 - 2 * c * b1 * 1 < 0)
    (h22 : b1 ^ 2 + b2 ^ 2 - 1 - 2 * c * b1 * b2 < 0) :
    d1 ^ 2 + d2 ^ 2 - 1 < 2 * c * d1 * d2 := by
  have hd1_sq : d1 ^ 2 ≤ (1 + b1) * d1 - b1 := by nlinarith
  have hd2_sq : d2 ^ 2 ≤ (1 + b2) * d2 - b2 := by nlinarith
  let L : ℝ := ((1 + b1) * d1 - b1) + ((1 + b2) * d2 - b2) - 1 - 2 * c * d1 * d2
  let M : ℝ := max (max (1 + 1 - 1 - 2 * c * 1 * 1) (1 + b2 ^ 2 - 1 - 2 * c * 1 * b2))
    (max (b1 ^ 2 + 1 - 1 - 2 * c * b1 * 1) (b1 ^ 2 + b2 ^ 2 - 1 - 2 * c * b1 * b2))
  have hM_neg : M < 0 := max_lt (max_lt h11 h12) (max_lt h21 h22)
  have h11M : 1 + 1 - 1 - 2 * c * 1 * 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h12M : 1 + b2 ^ 2 - 1 - 2 * c * 1 * b2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h21M : b1 ^ 2 + 1 - 1 - 2 * c * b1 * 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h22M : b1 ^ 2 + b2 ^ 2 - 1 - 2 * c * b1 * b2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hid : (b1 - 1) * (b2 - 1) * L =
      (b1 - d1) * (b2 - d2) * (1 + 1 - 1 - 2 * c * 1 * 1) +
      (b1 - d1) * (d2 - 1) * (1 + b2 ^ 2 - 1 - 2 * c * 1 * b2) +
      (d1 - 1) * (b2 - d2) * (b1 ^ 2 + 1 - 1 - 2 * c * b1 * 1) +
      (d1 - 1) * (d2 - 1) * (b1 ^ 2 + b2 ^ 2 - 1 - 2 * c * b1 * b2) := by
    dsimp only [L]; ring
  have hwsum : (b1 - d1) * (b2 - d2) + (b1 - d1) * (d2 - 1) +
      (d1 - 1) * (b2 - d2) + (d1 - 1) * (d2 - 1) = (b1 - 1) * (b2 - 1) := by ring
  have hw1 : 0 ≤ (b1 - d1) * (b2 - d2) := mul_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ (b1 - d1) * (d2 - 1) := mul_nonneg (by linarith) (by linarith)
  have hw3 : 0 ≤ (d1 - 1) * (b2 - d2) := mul_nonneg (by linarith) (by linarith)
  have hw4 : 0 ≤ (d1 - 1) * (d2 - 1) := mul_nonneg (by linarith) (by linarith)
  have hprod_le : (b1 - 1) * (b2 - 1) * L ≤ (b1 - 1) * (b2 - 1) * M := by
    calc (b1 - 1) * (b2 - 1) * L
        ≤ (b1 - d1) * (b2 - d2) * M + (b1 - d1) * (d2 - 1) * M +
          (d1 - 1) * (b2 - d2) * M + (d1 - 1) * (d2 - 1) * M := by
            rw [hid]
            gcongr
      _ = (b1 - 1) * (b2 - 1) * M := by linear_combination M * hwsum
  have hden_pos : 0 < (b1 - 1) * (b2 - 1) := mul_pos (by linarith) (by linarith)
  have hL_neg : L < 0 := by nlinarith
  dsimp only [L] at hL_neg
  linarith

private lemma angle_gap_of_inner_lt {u v : ℝ²} {c α : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hinner : ⟪u, v⟫_ℝ < c) (hαpi : α ≤ Real.pi) (hc : c ≤ Real.cos α) :
    let au := (⟨u 0, u 1⟩ : ℂ).arg
    let av := (⟨v 0, v 1⟩ : ℂ).arg
    α < |au - av| ∧ α < |au - av - 2 * Real.pi| ∧ α < |av - au - 2 * Real.pi| := by
  intro au av
  have hcos : ⟪u, v⟫_ℝ = Real.cos (au - av) :=
    OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff hu hv rfl rfl
  have hlt : Real.cos (au - av) < Real.cos α := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hle
    have hge : Real.cos α ≤ Real.cos (au - av) := by
      rw [← Real.cos_abs (au - av)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαpi hle
    linarith
  · by_contra! hle
    have hge : Real.cos α ≤ Real.cos (au - av) := by
      rw [← Real.cos_sub_two_pi (au - av), ← Real.cos_abs (au - av - 2 * Real.pi)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαpi hle
    linarith
  · by_contra! hle
    have hge : Real.cos α ≤ Real.cos (au - av) := by
      have heq : Real.cos (au - av) = Real.cos (av - au - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi, ← Real.cos_neg]; congr 1; ring
      rw [heq, ← Real.cos_abs (av - au - 2 * Real.pi)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαpi hle
    linarith

private lemma near_neighbors_card_le_seven_and_min_dist (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    let Nlt := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
    Nlt.card ≤ 7 ∧ (Nlt.card = 7 → ∀ q ∈ Nlt, (11 : ℝ) / 10 ≤ dist p q) := by
  classical
  intro Nlt
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2s3_lt : 2 / Real.sqrt 3 < (500 : ℝ) / 433 := by
    have hs3_lo := sqrt3_bounds.1
    rw [div_lt_div_iff₀ hs3_pos (by norm_num : (0 : ℝ) < 433)]
    linarith
  let uvec : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(uvec q) 0, (uvec q) 1⟩ : ℂ).arg
  have hd_ge1 : ∀ q ∈ Nlt, 1 ≤ dist p q := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    exact hsep p hp q hqA hq_ne.symm
  have hd_le_b2 : ∀ q ∈ Nlt, dist p q ≤ 500 / 433 := fun q hq =>
    le_trans (Finset.mem_filter.mp hq).2.le h2s3_lt.le
  have hu_norm : ∀ q ∈ Nlt, ‖uvec q‖ = 1 := by
    intro q hq
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one (hd_ge1 q hq)
    dsimp only [uvec]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_id : ∀ q ∈ Nlt, ∀ r ∈ Nlt, q ≠ r →
      2 * dist p q * dist p r * ⟪uvec q, uvec r⟫_ℝ ≤ dist p q ^ 2 + dist p r ^ 2 - 1 := by
    intro q hq r hr hqr
    have hqA : q ∈ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    have hrA : r ∈ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hqr1 : 1 ≤ dist q r := hsep q hqA r hrA hqr
    have hsq : 1 ≤ dist q r ^ 2 := by nlinarith
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hsq
    have hqn : ‖q - p‖ = dist p q := by rw [← dist_eq_norm, dist_comm]
    have hrn : ‖r - p‖ = dist p r := by rw [← dist_eq_norm, dist_comm]
    have hdq_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one (hd_ge1 q hq)
    have hdr_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one (hd_ge1 r hr)
    have hqp : q - p = dist p q • uvec q := by
      dsimp only [uvec]; rw [smul_smul, mul_inv_cancel₀ hdq_pos.ne', one_smul]
    have hrp : r - p = dist p r • uvec r := by
      dsimp only [uvec]; rw [smul_smul, mul_inv_cancel₀ hdr_pos.ne', one_smul]
    have hdot : ⟪q - p, r - p⟫_ℝ = dist p q * dist p r * ⟪uvec q, uvec r⟫_ℝ := by
      rw [hqp, hrp, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
    rw [hqn, hrn, hdot] at hsq
    linarith
  have hinner_gen : ∀ q ∈ Nlt, ∀ r ∈ Nlt, q ≠ r → ⟪uvec q, uvec r⟫_ℝ < 6255 / 10000 := by
    intro q hq r hr hqr
    have hle := hinner_id q hq r hr hqr
    have hq_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one (hd_ge1 q hq)
    have hr_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one (hd_ge1 r hr)
    have hquad := quad_lt_of_corners
      (b1 := (500 : ℝ) / 433) (b2 := (500 : ℝ) / 433) (c := (6255 : ℝ) / 10000)
      (by norm_num) (by norm_num)
      (hd_ge1 q hq) (hd_le_b2 q hq) (hd_ge1 r hr) (hd_le_b2 r hr)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_pos hq_pos hr_pos]
  have hinner_tight : ∀ q ∈ Nlt, ∀ r ∈ Nlt, q ≠ r → dist p q < 11 / 10 →
      ⟪uvec q, uvec r⟫_ℝ < 609 / 1000 := by
    intro q hq r hr hqr hq_lt
    have hle := hinner_id q hq r hr hqr
    have hq_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one (hd_ge1 q hq)
    have hr_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one (hd_ge1 r hr)
    have hquad := quad_lt_of_corners
      (b1 := (11 : ℝ) / 10) (b2 := (500 : ℝ) / 433) (c := (609 : ℝ) / 1000)
      (by norm_num) (by norm_num)
      (hd_ge1 q hq) hq_lt.le (hd_ge1 r hr) (hd_le_b2 r hr)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [mul_pos hq_pos hr_pos]
  have hcos_x1 : (6255 : ℝ) / 10000 ≤ Real.cos (179 / 200) := by
    have h := cos_ge_taylor6 (x := (179 : ℝ) / 200) (by norm_num)
    linarith [show (6255 : ℝ) / 10000 ≤
      1 - ((179 : ℝ) / 200) ^ 2 / 2 + ((179 : ℝ) / 200) ^ 4 / 24 - ((179 : ℝ) / 200) ^ 6 / 720 by
      norm_num]
  have hcos_x2 : (609 : ℝ) / 1000 ≤ Real.cos (183 / 200) := by
    have h := cos_ge_taylor6 (x := (183 : ℝ) / 200) (by norm_num)
    linarith [show (609 : ℝ) / 1000 ≤
      1 - ((183 : ℝ) / 200) ^ 2 / 2 + ((183 : ℝ) / 200) ^ 4 / 24 - ((183 : ℝ) / 200) ^ 6 / 720 by
      norm_num]
  have hgap_gen : ∀ q ∈ Nlt, ∀ r ∈ Nlt, q ≠ r →
      (179 : ℝ) / 200 < |ang q - ang r| ∧
      (179 : ℝ) / 200 < |ang q - ang r - 2 * Real.pi| ∧
      (179 : ℝ) / 200 < |ang r - ang q - 2 * Real.pi| := fun q hq r hr hqr =>
    angle_gap_of_inner_lt (hu_norm q hq) (hu_norm r hr) (hinner_gen q hq r hr hqr)
      (by linarith [Real.pi_gt_d2]) hcos_x1
  have hgap_tight : ∀ q ∈ Nlt, ∀ r ∈ Nlt, q ≠ r → (dist p q < 11 / 10 ∨ dist p r < 11 / 10) →
      (183 : ℝ) / 200 < |ang q - ang r| ∧
      (183 : ℝ) / 200 < |ang q - ang r - 2 * Real.pi| ∧
      (183 : ℝ) / 200 < |ang r - ang q - 2 * Real.pi| := by
    intro q hq r hr hqr hlt
    have hin : ⟪uvec q, uvec r⟫_ℝ < 609 / 1000 := by
      rcases hlt with hq1 | hr1
      · exact hinner_tight q hq r hr hqr hq1
      · rw [real_inner_comm]; exact hinner_tight r hr q hq hqr.symm hr1
    exact angle_gap_of_inner_lt (hu_norm q hq) (hu_norm r hr) hin
      (by linarith [Real.pi_gt_d2]) hcos_x2
  have hang_inj : Set.InjOn ang Nlt := by
    intro q hq r hr heq
    by_contra hne
    have h1 := (hgap_gen q hq r hr hne).1
    rw [heq, sub_self, abs_zero] at h1
    norm_num at h1
  let θs : Finset ℝ := Nlt.image ang
  have hθcard : θs.card = Nlt.card := Finset.card_image_of_injOn hang_inj
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : L.length = Nlt.card := by rw [Finset.length_sort, hθcard]
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  constructor
  · by_contra! hgt
    have h8 : 8 ≤ L.length := by omega
    let x : Fin 8 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt h8)
    have hmem : ∀ i : Fin 8, x i ∈ θs := fun i =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlt : ∀ i j : Fin 8, i < j → x i < x j := by
      intro i j hij
      have hi : i.val < L.length := lt_of_lt_of_le i.isLt h8
      have hj : j.val < L.length := lt_of_lt_of_le j.isLt h8
      have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
      have hne' : x i ≠ x j := fun heq => by
        have hinj := List.nodup_iff_injective_getElem.mp hLnodup
        have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
        have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
        omega
      exact lt_of_le_of_ne hle' hne'
    have hx_gap : ∀ i j : Fin 8, i < j → (179 : ℝ) / 200 < x j - x i := by
      intro i j hij
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem i)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem j)
      have hne : q ≠ r := fun h => by
        have := hlt i j hij; rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hg := (hgap_gen r hr q hq hne.symm).1
      rw [hxr, hxq, abs_of_pos (sub_pos.mpr (hlt i j hij))] at hg
      exact hg
    have hwrap : (179 : ℝ) / 200 < (x 0 + 2 * Real.pi) - x 7 := by
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem 0)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem 7)
      have hne : q ≠ r := fun h => by
        have := hlt 0 7 (by decide); rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hg := (hgap_gen r hr q hq hne.symm).2.1
      have hbd0 : -Real.pi < x 0 ∧ x 0 ≤ Real.pi := by
        rw [← hxq]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hbd7 : -Real.pi < x 7 ∧ x 7 ≤ Real.pi := by
        rw [← hxr]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      rw [hxr, hxq, abs_of_neg (by linarith)] at hg
      linarith
    have g0 := hx_gap 0 1 (by decide)
    have g1 := hx_gap 1 2 (by decide)
    have g2 := hx_gap 2 3 (by decide)
    have g3 := hx_gap 3 4 (by decide)
    have g4 := hx_gap 4 5 (by decide)
    have g5 := hx_gap 5 6 (by decide)
    have g6 := hx_gap 6 7 (by decide)
    linarith
  · intro hcard7 q0 hq0
    by_contra! hq0_lt
    have h7 : L.length = 7 := by omega
    let x : Fin 7 → ℝ := fun i => L[i.val]'(by omega)
    have hmem : ∀ i : Fin 7, x i ∈ θs := fun i =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlt : ∀ i j : Fin 7, i < j → x i < x j := by
      intro i j hij
      have hi : i.val < L.length := by omega
      have hj : j.val < L.length := by omega
      have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
      have hne' : x i ≠ x j := fun heq => by
        have hinj := List.nodup_iff_injective_getElem.mp hLnodup
        have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
        have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
        omega
      exact lt_of_le_of_ne hle' hne'
    have hx_gap : ∀ i j : Fin 7, i < j → (179 : ℝ) / 200 < x j - x i := by
      intro i j hij
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem i)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem j)
      have hne : q ≠ r := fun h => by
        have := hlt i j hij; rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hg := (hgap_gen r hr q hq hne.symm).1
      rw [hxr, hxq, abs_of_pos (sub_pos.mpr (hlt i j hij))] at hg
      exact hg
    have hx_gap_tight : ∀ i j : Fin 7, i < j → (x i = ang q0 ∨ x j = ang q0) →
        (183 : ℝ) / 200 < x j - x i := by
      intro i j hij hhit
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem i)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem j)
      have hne : q ≠ r := fun h => by
        have := hlt i j hij; rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hdist_or : dist p r < 11 / 10 ∨ dist p q < 11 / 10 := by
        rcases hhit with hi0 | hj0
        · right
          have hqq0 : q = q0 := hang_inj hq hq0 (hxq.trans hi0)
          rwa [hqq0]
        · left
          have hrq0 : r = q0 := hang_inj hr hq0 (hxr.trans hj0)
          rwa [hrq0]
      have hg := (hgap_tight r hr q hq hne.symm hdist_or).1
      rw [hxr, hxq, abs_of_pos (sub_pos.mpr (hlt i j hij))] at hg
      exact hg
    have hwrap : (179 : ℝ) / 200 < (x 0 + 2 * Real.pi) - x 6 := by
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem 0)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem 6)
      have hne : q ≠ r := fun h => by
        have := hlt 0 6 (by decide); rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hg := (hgap_gen r hr q hq hne.symm).2.1
      have hbd0 : -Real.pi < x 0 ∧ x 0 ≤ Real.pi := by
        rw [← hxq]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hbd6 : -Real.pi < x 6 ∧ x 6 ≤ Real.pi := by
        rw [← hxr]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      rw [hxr, hxq, abs_of_neg (by linarith)] at hg
      linarith
    have hwrap_tight : (x 0 = ang q0 ∨ x 6 = ang q0) →
        (183 : ℝ) / 200 < (x 0 + 2 * Real.pi) - x 6 := by
      intro hhit
      obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hmem 0)
      obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hmem 6)
      have hne : q ≠ r := fun h => by
        have := hlt 0 6 (by decide); rw [← hxq, ← hxr, h] at this; exact lt_irrefl _ this
      have hdist_or : dist p r < 11 / 10 ∨ dist p q < 11 / 10 := by
        rcases hhit with h0 | h6
        · right
          have hqq0 : q = q0 := hang_inj hq hq0 (hxq.trans h0)
          rwa [hqq0]
        · left
          have hrq0 : r = q0 := hang_inj hr hq0 (hxr.trans h6)
          rwa [hrq0]
      have hg := (hgap_tight r hr q hq hne.symm hdist_or).2.1
      have hbd0 : -Real.pi < x 0 ∧ x 0 ≤ Real.pi := by
        rw [← hxq]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hbd6 : -Real.pi < x 6 ∧ x 6 ≤ Real.pi := by
        rw [← hxr]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      rw [hxr, hxq, abs_of_neg (by linarith)] at hg
      linarith
    have hq0_in_L : ang q0 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem ang hq0)
    obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hq0_in_L
    have hex_idx : ∃ idx : Fin 7, x idx = ang q0 := ⟨⟨k, by omega⟩, hxk⟩
    obtain ⟨idx, hidx⟩ := hex_idx
    have g0 := hx_gap 0 1 (by decide)
    have g1 := hx_gap 1 2 (by decide)
    have g2 := hx_gap 2 3 (by decide)
    have g3 := hx_gap 3 4 (by decide)
    have g4 := hx_gap 4 5 (by decide)
    have g5 := hx_gap 5 6 (by decide)
    fin_cases idx
    · have t0 := hx_gap_tight 0 1 (by decide) (Or.inl hidx)
      have tw := hwrap_tight (Or.inl hidx)
      linarith
    · have t0 := hx_gap_tight 0 1 (by decide) (Or.inr hidx)
      have t1 := hx_gap_tight 1 2 (by decide) (Or.inl hidx)
      linarith
    · have t1 := hx_gap_tight 1 2 (by decide) (Or.inr hidx)
      have t2 := hx_gap_tight 2 3 (by decide) (Or.inl hidx)
      linarith
    · have t2 := hx_gap_tight 2 3 (by decide) (Or.inr hidx)
      have t3 := hx_gap_tight 3 4 (by decide) (Or.inl hidx)
      linarith
    · have t3 := hx_gap_tight 3 4 (by decide) (Or.inr hidx)
      have t4 := hx_gap_tight 4 5 (by decide) (Or.inl hidx)
      linarith
    · have t4 := hx_gap_tight 4 5 (by decide) (Or.inr hidx)
      have t5 := hx_gap_tight 5 6 (by decide) (Or.inl hidx)
      linarith
    · have t5 := hx_gap_tight 5 6 (by decide) (Or.inr hidx)
      have tw := hwrap_tight (Or.inr hidx)
      linarith

end Erdos99H2Helpers

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2.H2 := by
  intro A hsep p hp
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let B0 : Set ℝ² := Metric.ball p (1 / Real.sqrt 3)
  let Vp : Set ℝ² := B0 ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
  let Nlt : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  let cap : ℝ² → Set ℝ² := fun q => B0 ∩ {x : ℝ² | dist x q ≤ dist x p}
  have hcover : B0 ⊆ Vp ∪ ⋃ q ∈ Nlt, cap q := by
    intro x hxB
    by_cases hxV : x ∈ Vp
    · exact Or.inl hxV
    · right
      have hxp : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxB
      have hnot_all : ¬ ∀ q ∈ A.erase p, dist x p < dist x q := fun hall =>
        hxV ⟨hxB, Set.mem_iInter₂.mpr (fun q hq => hall q hq)⟩
      push Not at hnot_all
      obtain ⟨q, hq_er, hq_le⟩ := hnot_all
      have hpq_lt : dist p q < 2 / Real.sqrt 3 := by
        have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
        rw [dist_comm p x] at htri
        have htwo : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
        linarith
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq_er, hpq_lt⟩) ⟨hxB, hq_le⟩
  have hVp_fin : volume Vp ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi / 3) := by
    rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
    congr 1
    have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
    rw [this]; ring
  have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
    have hpi := Real.pi_gt_d2
    have hs3_hi := sqrt3_bounds.2
    linarith
  have hd_ge1 : ∀ q ∈ Nlt, 1 ≤ dist p q := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    exact hsep p hp q hqA hq_ne.symm
  have hslack_nonneg : 0 ≤ (1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun q hq => sub_nonneg.mpr (hd_ge1 q hq))
  have hsum_enn : ENNReal.ofReal (Real.pi / 3) +
        ENNReal.ofReal ((1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1)) ≤
      volume Vp + ∑ q ∈ Nlt, (volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1))) := by
    have h1 : ENNReal.ofReal (Real.pi / 3) ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
      calc ENNReal.ofReal (Real.pi / 3)
          = volume B0 := hB0_vol.symm
        _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
        _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
        _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
    have h2 : ENNReal.ofReal ((1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1)) =
        ∑ q ∈ Nlt, ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro q hq
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hd_ge1 q hq))
    calc ENNReal.ofReal (Real.pi / 3) +
            ENNReal.ofReal ((1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1))
        ≤ (volume Vp + ∑ q ∈ Nlt, volume (cap q)) +
            ∑ q ∈ Nlt, ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)) := by
              rw [h2]; exact add_le_add h1 le_rfl
      _ = volume Vp + ∑ q ∈ Nlt, (volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1))) := by
            rw [add_assoc, Finset.sum_add_distrib]
  obtain ⟨hcard_le7, hcard7_min⟩ := near_neighbors_card_le_seven_and_min_dist A hsep p hp
  have hsum_ub : ∑ q ∈ Nlt, (volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1))) ≤
      ENNReal.ofReal (6 * (Real.pi / 18 - Real.sqrt 3 / 12)) := by
    by_cases h7 : Nlt.card = 7
    · have hmin11 := hcard7_min h7
      have hterm : ∀ q ∈ Nlt,
          volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)) ≤
            ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) +
              (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) := by
        intro q hq
        have hd1 := hd_ge1 q hq
        have hd_lt := (Finset.mem_filter.mp hq).2
        have hd11 := hmin11 q hq
        have hcap_q : volume (cap q) ≤ ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5)) :=
          (single_neighbor_cap_volume_le_V hd1).trans (canonical_cap_box_le (by linarith))
        have hslack_q : ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)) ≤
            ENNReal.ofReal ((1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        have hlen1 : 0 ≤ (1 / Real.sqrt 3 - 11 / 20) * (2 / 5) := by
          have hlt := sqrt3_bounds.2
          have h1 : (11 : ℝ) / 20 < 1 / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr (by linarith)
          nlinarith
        have hlen2 : 0 ≤ (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1) := by linarith
        calc volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1))
            ≤ ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5)) +
                ENNReal.ofReal ((1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) := add_le_add hcap_q hslack_q
          _ = ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) +
                (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) := (ENNReal.ofReal_add hlen1 hlen2).symm
      have h7num : (7 : ℝ) * ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) +
            (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) ≤
          6 * (Real.pi / 18 - Real.sqrt 3 / 12) := by
        have hpi := Real.pi_gt_d2
        obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
        have hinv_le : 1 / Real.sqrt 3 ≤ 1000 / 1732 := by
          rw [div_le_div_iff₀ hs3_pos (by norm_num : (0 : ℝ) < 1732)]
          linarith
        have h2inv_le : 2 / Real.sqrt 3 ≤ 2000 / 1732 := by
          have : 2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
          linarith
        linarith
      calc ∑ q ∈ Nlt, (volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)))
          ≤ ∑ _q ∈ Nlt, ENNReal.ofReal ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) +
              (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1)) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((7 : ℝ) * ((1 / Real.sqrt 3 - 11 / 20) * (2 / 5) +
              (1 / 12 : ℝ) * (2 / Real.sqrt 3 - 1))) := by
            rw [Finset.sum_const, h7, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
        _ ≤ ENNReal.ofReal (6 * (Real.pi / 18 - Real.sqrt 3 / 12)) := ENNReal.ofReal_le_ofReal h7num
    · have hle6 : Nlt.card ≤ 6 := by
        change Nlt.card ≤ 7 at hcard_le7
        omega
      have hterm : ∀ q ∈ Nlt,
          volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)) ≤
            ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
        intro q hq
        have hd1 := hd_ge1 q hq
        have hd_lt := (Finset.mem_filter.mp hq).2
        have hcap_q := single_neighbor_cap_volume_le_V hd1
        have hrew : (1 / 12 : ℝ) * (dist p q - 1) = (1 / 6 : ℝ) * (dist p q / 2 - 1 / 2) := by ring
        rw [hrew]
        have hhalf_lt : dist p q / 2 < 1 / Real.sqrt 3 := by
          have h2 : 2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
          linarith
        exact (add_le_add hcap_q le_rfl).trans
          (canonical_cap_slack_le (h := dist p q / 2) (by linarith) hhalf_lt)
      calc ∑ q ∈ Nlt, (volume (cap q) + ENNReal.ofReal ((1 / 12 : ℝ) * (dist p q - 1)))
          ≤ ∑ _q ∈ Nlt, ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (6 * (Real.pi / 18 - Real.sqrt 3 / 12)) := by
            apply ENNReal.ofReal_le_ofReal
            have hle6r : (Nlt.card : ℝ) ≤ 6 := by exact_mod_cast hle6
            nlinarith
  have hfinal_enn : ENNReal.ofReal (Real.pi / 3) +
        ENNReal.ofReal ((1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1)) ≤
      volume Vp + ENNReal.ofReal (6 * (Real.pi / 18 - Real.sqrt 3 / 12)) :=
    hsum_enn.trans (add_le_add le_rfl hsum_ub)
  have hrhs_fin : volume Vp + ENNReal.ofReal (6 * (Real.pi / 18 - Real.sqrt 3 / 12)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
  have htr := ENNReal.toReal_mono hrhs_fin hfinal_enn
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hslack_nonneg,
    ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)] at htr
  change Real.sqrt 3 / 2 + (1 / 12 : ℝ) * ∑ q ∈ Nlt, (dist p q - 1) ≤ (volume Vp).toReal
  linarith
