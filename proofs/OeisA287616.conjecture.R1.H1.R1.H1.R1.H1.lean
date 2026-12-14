import OMAReductions.R_OeisA287616_conjecture_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

-- Step OeisA287616.conjecture.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA287616.conjecture.R1.H1.R1.H1.R1
-- Credit: @seionwon

/-!
Hasse principle for rational representations by the ternary quadratic form
15 u^2 + 5 v^2 + 3 w^2 = m.

We reduce to squarefree positive targets d, extract the 5-adic congruence
obstruction d % 5 in {0, 2, 3}, choose an auxiliary prime q via Dirichlet's
theorem and quadratic reciprocity, and solve the two resulting diagonal
ternary equations via Minkowski's convex body theorem applied to an explicit
upper-triangular congruence lattice inside a cylinder.
-/

namespace OeisA287616H1

/- ### Section 1: Squarefree decomposition and 5-adic local obstruction -/

private lemma exists_sq_mul_squarefree (n : ℕ) (hn : 0 < n) :
    ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ Squarefree d ∧ n = k ^ 2 * d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨1, n, Nat.one_pos, hn, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hpp⟩ := hsq
      obtain ⟨m, hm⟩ := hpp
      have hp2 : 2 ≤ p := hp.two_le
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by
        have h4 : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨k, d, hk, hd, hsqd, hmd⟩ := ih m hm_lt hm_pos
      refine ⟨p * k, d, by positivity, hd, hsqd, ?_⟩
      rw [hm, hmd]
      ring

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod5_three_sq_eq_zero : ∀ x : ZMod 5, 3 * x ^ 2 = 0 → x = 0 := by decide

private lemma zmod5_nonisotropic : ∀ x y : ZMod 5, 3 * x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  decide

private lemma zmod5_residue_check :
    ∀ w k d : ZMod 5, k ≠ 0 → 3 * w ^ 2 = k ^ 2 * d → d = 0 ∨ d = 2 ∨ d = 3 := by
  decide

private lemma padic_five_dvd_iff (z : ℤ_[5]) :
    PadicInt.toZMod z = 0 ↔ (5 : ℤ_[5]) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

private lemma padic_five_strip_25 {m : ℕ}
    (h : ∃ u v w : ℤ_[5], 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = ((25 * m : ℕ) : ℤ_[5])) :
    ∃ u v w : ℤ_[5], 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = (m : ℤ_[5]) := by
  obtain ⟨u, v, w, heq⟩ := h
  let red := PadicInt.toZMod (p := 5)
  have h5ne : (5 : ℤ_[5]) ≠ 0 := by exact_mod_cast (by decide : (5 : ℕ) ≠ 0)
  have hw0 : red w = 0 := by
    apply zmod5_three_sq_eq_zero
    have hz := congrArg red heq
    have h15 : (15 : ZMod 5) = 0 := by decide
    have h5 : (5 : ZMod 5) = 0 := by decide
    have h25 : (25 : ZMod 5) = 0 := by decide
    simpa [red, map_add, map_mul, map_pow, map_natCast, map_ofNat, h15, h5, h25] using hz
  obtain ⟨w', hw'⟩ := (padic_five_dvd_iff w).mp hw0
  have heq1 : 3 * u ^ 2 + v ^ 2 + 15 * w' ^ 2 = 5 * (m : ℤ_[5]) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left h5ne
    rw [hw'] at heq
    push_cast at heq
    linear_combination heq
  have huv0 : red u = 0 ∧ red v = 0 := by
    apply zmod5_nonisotropic
    have hz := congrArg red heq1
    have h15 : (15 : ZMod 5) = 0 := by decide
    have h5 : (5 : ZMod 5) = 0 := by decide
    simpa [red, map_add, map_mul, map_pow, map_natCast, map_ofNat, h15, h5] using hz
  obtain ⟨u', hu'⟩ := (padic_five_dvd_iff u).mp huv0.1
  obtain ⟨v', hv'⟩ := (padic_five_dvd_iff v).mp huv0.2
  refine ⟨u', v', w', ?_⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left h5ne
  rw [hu', hv'] at heq1
  linear_combination heq1

private lemma padic_five_obstruction {k d : ℕ} (hk : 0 < k)
    (h : ∃ u v w : ℤ_[5], 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = ((k ^ 2 * d : ℕ) : ℤ_[5])) :
    d % 5 = 0 ∨ d % 5 = 2 ∨ d % 5 = 3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h5 : 5 ∣ k
    · obtain ⟨k', rfl⟩ := h5
      have hk'_pos : 0 < k' := by omega
      have hk'_lt : k' < 5 * k' := by omega
      have h25 : (5 * k') ^ 2 * d = 25 * (k' ^ 2 * d) := by ring
      rw [h25] at h
      exact ih k' hk'_lt hk'_pos (padic_five_strip_25 h)
    · obtain ⟨u, v, w, heq⟩ := h
      let red := PadicInt.toZMod (p := 5)
      have hz := congrArg red heq
      have h15 : (15 : ZMod 5) = 0 := by decide
      have h5z : (5 : ZMod 5) = 0 := by decide
      have hz' : 3 * red w ^ 2 = (k : ZMod 5) ^ 2 * (d : ZMod 5) := by
        simpa [red, map_add, map_mul, map_pow, map_natCast, map_ofNat, h15, h5z] using hz
      have hkne : (k : ZMod 5) ≠ 0 := by
        intro hk0
        exact h5 ((ZMod.natCast_eq_zero_iff k 5).mp hk0)
      have hcases := zmod5_residue_check (red w) (k : ZMod 5) (d : ZMod 5) hkne hz'
      have hval (r : ℕ) (hr : r < 5) (he : (d : ZMod 5) = (r : ZMod 5)) : d % 5 = r := by
        have hv := congrArg ZMod.val he
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hv
        exact hv
      rcases hcases with h0 | h2 | h3
      · left; exact hval 0 (by decide) (by simpa using h0)
      · right; left; exact hval 2 (by decide) (by simpa using h2)
      · right; right; exact hval 3 (by decide) (by simpa using h3)

/- ### Section 2: Minkowski cylinder lemma for ternary diagonal forms -/

private lemma pos_quad_eq_zero {a b : ℕ} {x y : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨sq_eq_zero_iff.mp hx2, sq_eq_zero_iff.mp hy2⟩

private lemma minkowski_cylinder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det = 2 * (a : ℤ) * b * c)
    (hdvd : ∀ u : Fin 3 → ℤ,
      (2 * (a : ℤ) * b * c) ∣
        (a : ℤ) * (M.mulVec u 0) ^ 2 + (b : ℤ) * (M.mulVec u 1) ^ 2 -
          (c : ℤ) * (M.mulVec u 2) ^ 2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 = (c : ℤ) * z ^ 2 := by
  open MeasureTheory in
  have har : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcr : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  let rx : ℝ := Real.sqrt (2 * (b : ℝ) * c)
  let ry : ℝ := Real.sqrt (2 * (a : ℝ) * c)
  let rz : ℝ := Real.sqrt (2 * (a : ℝ) * b)
  have hrx : 0 < rx := Real.sqrt_pos.mpr (by positivity)
  have hry : 0 < ry := Real.sqrt_pos.mpr (by positivity)
  have hrz : 0 < rz := Real.sqrt_pos.mpr (by positivity)
  have hrx2 : rx ^ 2 = 2 * (b : ℝ) * c := Real.sq_sqrt (by positivity)
  have hry2 : ry ^ 2 = 2 * (a : ℝ) * c := Real.sq_sqrt (by positivity)
  have hrz2 : rz ^ 2 = 2 * (a : ℝ) * b := Real.sq_sqrt (by positivity)
  have hprod : rx * ry * rz = 2 * Real.sqrt 2 * (a : ℝ) * b * c := by
    have hsq : (rx * ry * rz) ^ 2 = (2 * Real.sqrt 2 * (a : ℝ) * b * c) ^ 2 := by
      calc (rx * ry * rz) ^ 2 = rx ^ 2 * ry ^ 2 * rz ^ 2 := by ring
        _ = (2 * (b : ℝ) * c) * (2 * (a : ℝ) * c) * (2 * (a : ℝ) * b) := by rw [hrx2, hry2, hrz2]
        _ = 4 * (Real.sqrt 2) ^ 2 * ((a : ℝ) * b * c) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; ring
        _ = (2 * Real.sqrt 2 * (a : ℝ) * b * c) ^ 2 := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![rx⁻¹, ry⁻¹, rz⁻¹]
  let MR : Matrix (Fin 3) (Fin 3) ℝ := M.map (Int.cast : ℤ → ℝ)
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' (D * MR)
  have hMRdet : MR.det = 2 * (a : ℝ) * b * c := by
    have hmap : MR.det = ((M.det : ℤ) : ℝ) := by
      simpa [MR] using ((Int.castRingHom ℝ).map_det M).symm
    rw [hmap, hdet]
    push_cast
    ring
  have hDdet : D.det = (rx * ry * rz)⁻¹ := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  have hTdet : LinearMap.det T = (Real.sqrt 2)⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_mul, hDdet, hMRdet, hprod]
    have hne1 : (2 : ℝ) * (a : ℝ) * b * c ≠ 0 := by positivity
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let I1 : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let toE2 : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  let B2 : Set (Fin 2 → ℝ) := WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C : Set (Fin 3 → ℝ) := e ⁻¹' (I1 ×ˢ B2)
  let S : Set (Fin 3 → ℝ) := T ⁻¹' C
  have he_apply (w : Fin 3 → ℝ) : e w = (w 2, fun i : Fin 2 => w (Fin.succAbove 2 i)) := rfl
  have hC_iff (w : Fin 3 → ℝ) : w ∈ C ↔ |w 2| < 1 ∧ (w 0) ^ 2 + (w 1) ^ 2 < 1 := by
    have h0 : Fin.succAbove (2 : Fin 3) 0 = 0 := by decide
    have h1 : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
    have hball : (fun i : Fin 2 => w (Fin.succAbove 2 i)) ∈ B2 ↔ (w 0) ^ 2 + (w 1) ^ 2 < 1 := by
      simp only [B2, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have hnn : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin 2 => w (Fin.succAbove 2 i))‖ := norm_nonneg _
      rw [← sq_lt_sq₀ hnn (by norm_num), one_pow, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [h0, h1]
    simp only [C, Set.mem_preimage, he_apply, Set.mem_prod, I1, Set.mem_Ioo, hball, abs_lt]
  have hB2_meas : MeasurableSet B2 :=
    measurableSet_ball.preimage (PiLp.volume_preserving_toLp (Fin 2)).measurable
  have hB2_vol : volume B2 = ENNReal.ofReal Real.pi := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_two] at h1
    simpa [B2] using h1
  have hC_vol : volume C = ENNReal.ofReal (2 * Real.pi) := by
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have hI1_meas : MeasurableSet I1 := measurableSet_Ioo
    have h1 := he.measure_preimage (hI1_meas.prod hB2_meas).nullMeasurableSet
    rw [show e ⁻¹' (I1 ×ˢ B2) = C from rfl] at h1
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, hB2_vol]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hS_vol : volume S = ENNReal.ofReal (Real.sqrt 2 * (2 * Real.pi)) := by
    have hdet_ne : LinearMap.det T ≠ 0 := by rw [hTdet]; positivity
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := T) hdet_ne C
    rw [hTdet, hC_vol, inv_inv, abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  have hC_conv : Convex ℝ C := by
    let p2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (2 : Fin 3)
    let r01 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := {
      toFun := fun w i => w (Fin.succAbove 2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let p01 : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := toE2.comp r01
    have hCeq : C = (p2 ⁻¹' I1) ∩ (p01 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      ext w
      simp [C, B2, he_apply, p2, p01, r01, toE2, Set.mem_prod]
    rw [hCeq]
    exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage p2).inter
      ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage p01)
  have hS_conv : Convex ℝ S := hC_conv.linear_preimage T
  have hS_symm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Set.mem_preimage, map_neg, hC_iff] at hx ⊢
    simpa [Pi.neg_apply, abs_neg] using hx
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, hS_vol, Module.finrank_fin_fun, one_mul]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (8 : ℝ) ^ 2 < (Real.sqrt 2 * (2 * Real.pi)) ^ 2 := by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg Real.pi]
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hS_symm hS_conv hvol
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp x.2
  obtain ⟨u0, hu0⟩ := hint 0
  obtain ⟨u1, hu1⟩ := hint 1
  obtain ⟨u2, hu2⟩ := hint 2
  rw [Pi.basisFun_repr] at hu0 hu1 hu2
  simp only [algebraMap_int_eq, eq_intCast] at hu0 hu1 hu2
  let u : Fin 3 → ℤ := ![u0, u1, u2]
  have hux : (x : Fin 3 → ℝ) = fun i => (u i : ℝ) := by
    funext i
    fin_cases i <;> simp [u, hu0, hu1, hu2]
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hx0
    apply Subtype.ext
    rw [hux]
    funext i
    simp [h0]
  let v : Fin 3 → ℤ := M.mulVec u
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : M.adjugate.mulVec v = M.det • u := by
      change M.adjugate.mulVec (M.mulVec u) = M.det • u
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1
    have hdet_ne : M.det ≠ 0 := by rw [hdet]; positivity
    apply hu_ne
    funext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hdet_ne
  have hTx : T (x : Fin 3 → ℝ) = ![((v 0 : ℝ) * rx⁻¹), ((v 1 : ℝ) * ry⁻¹), ((v 2 : ℝ) * rz⁻¹)] := by
    have hmul : MR.mulVec (fun i => (u i : ℝ)) = fun i => (v i : ℝ) := by
      funext i
      simp [MR, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hux]
    change (D * MR).mulVec (fun i => (u i : ℝ)) = _
    rw [← Matrix.mulVec_mulVec, hmul]
    funext i
    fin_cases i <;> simp [D, Matrix.mulVec_diagonal, mul_comm]
  have hmem : T (x : Fin 3 → ℝ) ∈ C := hxs
  rw [hC_iff, hTx] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hmem
  have hlt1 : (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 < 2 * (a : ℤ) * b * c := by
    have hreal : (a : ℝ) * (v 0 : ℝ) ^ 2 + (b : ℝ) * (v 1 : ℝ) ^ 2 < 2 * (a : ℝ) * b * c := by
      have h1 := hmem.2
      have h2 : ((v 0 : ℝ) * rx⁻¹) ^ 2 + ((v 1 : ℝ) * ry⁻¹) ^ 2 =
          ((a : ℝ) * (v 0 : ℝ) ^ 2 + (b : ℝ) * (v 1 : ℝ) ^ 2) / (2 * (a : ℝ) * b * c) := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow, hrx2, hry2]
        field_simp
      rw [h2, div_lt_one (by positivity)] at h1
      exact h1
    exact_mod_cast hreal
  have hlt2 : (c : ℤ) * (v 2) ^ 2 < 2 * (a : ℤ) * b * c := by
    have hreal : (c : ℝ) * (v 2 : ℝ) ^ 2 < 2 * (a : ℝ) * b * c := by
      have h1 : ((v 2 : ℝ) * rz⁻¹) ^ 2 < 1 := by
        have hlt : |(v 2 : ℝ) * rz⁻¹| < 1 := hmem.1
        have hsq := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr hlt
        simpa [sq_abs] using hsq
      rw [mul_pow, inv_pow, hrz2] at h1
      have h2 : (v 2 : ℝ) ^ 2 < 2 * (a : ℝ) * b := by
        have hpos : (0 : ℝ) < 2 * (a : ℝ) * b := by positivity
        nlinarith [mul_inv_cancel₀ hpos.ne']
      nlinarith
    exact_mod_cast hreal
  obtain ⟨k, hk⟩ := hdvd u
  have hk0 : k = 0 := by
    have hnn1 : 0 ≤ (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 := by positivity
    have hnn2 : 0 ≤ (c : ℤ) * (v 2) ^ 2 := by positivity
    have hN : 0 < 2 * (a : ℤ) * b * c := by positivity
    nlinarith only [hk, hlt1, hlt2, hnn1, hnn2, hN]
  have heq : (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 = (c : ℤ) * (v 2) ^ 2 := by
    rw [hk0, mul_zero] at hk
    linarith only [hk]
  have hv2_ne : v 2 ≠ 0 := by
    intro hv2
    rw [hv2, zero_pow (by decide), mul_zero] at heq
    obtain ⟨h0, h1⟩ := pos_quad_eq_zero ha hb heq
    apply hv_ne
    funext i
    fin_cases i <;> simp [h0, h1, hv2]
  exact ⟨v 0, v 1, v 2, hv2_ne, heq⟩

/- ### Section 3: Explicit CRT and Legendre theorem for odd a, b -/

private lemma exists_inv_mod_nat {x m : ℕ} (h : Nat.Coprime x m) :
    ∃ y : ℤ, (m : ℤ) ∣ (x : ℤ) * y - 1 := by
  refine ⟨Nat.gcdA x m, -Nat.gcdB x m, ?_⟩
  have hg : (1 : ℤ) = (x : ℤ) * Nat.gcdA x m + (m : ℤ) * Nat.gcdB x m := by
    have := Nat.gcd_eq_gcd_ab x m
    rw [h.gcd_eq_one] at this
    exact_mod_cast this
  linarith

private lemma crt_two {m₁ m₂ : ℕ} (h : Nat.Coprime m₁ m₂) (a₁ a₂ : ℤ) :
    ∃ x : ℤ, (m₁ : ℤ) ∣ x - a₁ ∧ (m₂ : ℤ) ∣ x - a₂ := by
  let u : ℤ := Nat.gcdA m₁ m₂
  let v : ℤ := Nat.gcdB m₁ m₂
  have hbez : (m₁ : ℤ) * u + (m₂ : ℤ) * v = 1 := by
    have := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [h.gcd_eq_one] at this
    exact_mod_cast this.symm
  refine ⟨a₁ * ((m₂ : ℤ) * v) + a₂ * ((m₁ : ℤ) * u),
    ⟨u * (a₂ - a₁), ?_⟩, ⟨v * (a₁ - a₂), ?_⟩⟩
  · linear_combination a₁ * hbez
  · linear_combination a₂ * hbez

private lemma dvd_quad_of_lin_congr {m a b c w : ℤ} {x y z : ℤ}
    (hcop : IsCoprime m a) (hlin : m ∣ a * x - w * y) (hsq : m ∣ w ^ 2 + a * b) :
    m ∣ a * x ^ 2 + b * y ^ 2 - c * m * z ^ 2 := by
  have h1 : m ∣ a * (a * x ^ 2 + b * y ^ 2 - c * m * z ^ 2) := by
    obtain ⟨k1, hk1⟩ := hlin
    obtain ⟨k2, hk2⟩ := hsq
    refine ⟨(a * x + w * y) * k1 + y ^ 2 * k2 - a * c * z ^ 2, ?_⟩
    linear_combination (a * x + w * y) * hk1 + y ^ 2 * hk2
  exact hcop.dvd_of_dvd_mul_left h1

private lemma dvd_quad_of_lin_congr_neg {m a b c w : ℤ} {x y z : ℤ}
    (hcop : IsCoprime m b) (hlin : m ∣ b * y - w * z) (hsq : m ∣ w ^ 2 - b * c) :
    m ∣ m * a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
  have h1 : m ∣ b * (m * a * x ^ 2 + b * y ^ 2 - c * z ^ 2) := by
    obtain ⟨k1, hk1⟩ := hlin
    obtain ⟨k2, hk2⟩ := hsq
    refine ⟨(b * y + w * z) * k1 + z ^ 2 * k2 + a * b * x ^ 2, ?_⟩
    linear_combination (b * y + w * z) * hk1 + z ^ 2 * hk2
  exact hcop.dvd_of_dvd_mul_left h1

private lemma legendre_odd_ab {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (ha_odd : Odd a) (hb_odd : Odd b) (hc4 : ¬ 4 ∣ c)
    (s t r : ℤ)
    (hs : (a : ℤ) ∣ s ^ 2 - (b : ℤ) * c)
    (ht : (b : ℤ) ∣ t ^ 2 - (a : ℤ) * c)
    (hr : ((if c % 2 = 0 then c / 2 else c : ℕ) : ℤ) ∣ r ^ 2 + (a : ℤ) * b) :
    ∃ x y z : ℤ, z ≠ 0 ∧ (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 = (c : ℤ) * z ^ 2 := by
  let c' : ℕ := if c % 2 = 0 then c / 2 else c
  have hc'_dvd : c' ∣ c := by
    dsimp [c']
    split_ifs with h2
    · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2)
    · exact dvd_refl c
  have hc'_odd : Odd c' := by
    dsimp [c']
    split_ifs with h2
    · rw [Nat.odd_iff]
      omega
    · rw [Nat.odd_iff]
      omega
  have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hba' : IsCoprime (b : ℤ) (a : ℤ) := hab'.symm
  have hac' : Nat.Coprime a c' := hac.coprime_dvd_right hc'_dvd
  have hbc' : Nat.Coprime b c' := hbc.coprime_dvd_right hc'_dvd
  have hca' : IsCoprime (c' : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hac'.symm
  obtain ⟨binv, hbinv⟩ := exists_inv_mod_nat hab.symm
  obtain ⟨ainv_b, hainv_b⟩ := exists_inv_mod_nat hab
  obtain ⟨ainv_c, hainv_c⟩ := exists_inv_mod_nat hac'
  let α : ℤ := binv * s
  let β : ℤ := ainv_b * t
  let γ : ℤ := ainv_c * r
  have hα : (a : ℤ) ∣ (b : ℤ) * α - s := by
    obtain ⟨k, hk⟩ := hbinv
    refine ⟨s * k, ?_⟩
    dsimp [α]
    linear_combination s * hk
  have hβ : (b : ℤ) ∣ (a : ℤ) * β - t := by
    obtain ⟨k, hk⟩ := hainv_b
    refine ⟨t * k, ?_⟩
    dsimp [β]
    linear_combination t * hk
  have hγ : (c' : ℤ) ∣ (a : ℤ) * γ - r := by
    obtain ⟨k, hk⟩ := hainv_c
    refine ⟨r * k, ?_⟩
    dsimp [γ]
    linear_combination r * hk
  obtain ⟨p1, hp1_b, hp1_c⟩ := crt_two hbc' 0 γ
  obtain ⟨p2, hp2_b, hp2_c⟩ := crt_two hbc' β 0
  simp only [sub_zero] at hp1_b hp2_c
  have hbc'_odd : Odd (b * c') := hb_odd.mul hc'_odd
  have hbc'_cop2 : Nat.Coprime (b * c') 2 := by
    rw [Nat.coprime_two_right]
    exact hbc'_odd
  have ha_cop2 : Nat.Coprime a 2 := by
    rw [Nat.coprime_two_right]
    exact ha_odd
  have hodd_div : ∀ (v0 v1 v2 : ℤ),
      (a : ℤ) ∣ v1 - α * v2 →
      (b : ℤ) ∣ v0 - β * v2 →
      (c' : ℤ) ∣ v0 - γ * v1 →
      (a : ℤ) * (b : ℤ) * (c' : ℤ) ∣
        (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by
    intro v0 v1 v2 h1 h2 h3
    have hda : (a : ℤ) ∣ (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by
      have hlin : (a : ℤ) ∣ (b : ℤ) * v1 - s * v2 := by
        obtain ⟨k1, hk1⟩ := h1
        obtain ⟨k2, hk2⟩ := hα
        refine ⟨b * k1 + v2 * k2, ?_⟩
        linear_combination (b : ℤ) * hk1 + v2 * hk2
      simpa [mul_one] using
        dvd_quad_of_lin_congr_neg (m := (a : ℤ)) (a := 1) (b := (b : ℤ)) (c := (c : ℤ))
          (w := s) (x := v0) (y := v1) (z := v2) hab' hlin hs
    have hdb : (b : ℤ) ∣ (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by
      have hlin : (b : ℤ) ∣ (a : ℤ) * v0 - t * v2 := by
        obtain ⟨k1, hk1⟩ := h2
        obtain ⟨k2, hk2⟩ := hβ
        refine ⟨a * k1 + v2 * k2, ?_⟩
        linear_combination (a : ℤ) * hk1 + v2 * hk2
      have htmp :=
        dvd_quad_of_lin_congr_neg (m := (b : ℤ)) (a := 1) (b := (a : ℤ)) (c := (c : ℤ))
          (w := t) (x := v1) (y := v0) (z := v2) hba' hlin ht
      have hring : (b : ℤ) * 1 * v1 ^ 2 + (a : ℤ) * v0 ^ 2 - (c : ℤ) * v2 ^ 2 =
          (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by ring
      rwa [hring] at htmp
    have hdc' : (c' : ℤ) ∣ (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by
      have hlin : (c' : ℤ) ∣ (a : ℤ) * v0 - r * v1 := by
        obtain ⟨k1, hk1⟩ := h3
        obtain ⟨k2, hk2⟩ := hγ
        refine ⟨a * k1 + v1 * k2, ?_⟩
        linear_combination (a : ℤ) * hk1 + v1 * hk2
      obtain ⟨q, hq⟩ := hc'_dvd
      have htmp :=
        dvd_quad_of_lin_congr (m := (c' : ℤ)) (a := (a : ℤ)) (b := (b : ℤ)) (c := (q : ℤ))
          (w := r) (x := v0) (y := v1) (z := v2) hca' hlin hr
      have hring : (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (q : ℤ) * (c' : ℤ) * v2 ^ 2 =
          (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 := by
        rw [hq]; push_cast; ring
      rwa [hring] at htmp
    have hdab : (a : ℤ) * (b : ℤ) ∣
        (a : ℤ) * v0 ^ 2 + (b : ℤ) * v1 ^ 2 - (c : ℤ) * v2 ^ 2 :=
      hab'.mul_dvd hda hdb
    have habc' : IsCoprime ((a : ℤ) * (b : ℤ)) (c' : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hac').mul_left (Nat.isCoprime_iff_coprime.mpr hbc')
    exact habc'.mul_dvd hdab hdc'
  by_cases hc2 : c % 2 = 0
  · have hc_eq : c = 2 * c' := by dsimp [c']; rw [if_pos hc2]; omega
    by_cases hab4 : (a + b) % 4 = 0
    · obtain ⟨q1, hq1_bc, hq1_2⟩ := crt_two hbc'_cop2 p1 1
      let M : Matrix (Fin 3) (Fin 3) ℤ :=
        !![2 * (b : ℤ) * c', q1 * (a : ℤ), 2 * (q1 * α + p2);
           0, (a : ℤ), 2 * α;
           0, 0, 2]
      have hdet : M.det = 2 * (a : ℤ) * b * c := by
        simp [M, Matrix.det_fin_three, hc_eq]
        ring
      apply minkowski_cylinder ha hb hc M hdet
      intro u
      let v := M.mulVec u
      have hv0 : v 0 = 2 * (b : ℤ) * c' * u 0 + q1 * (v 1) + p2 * (v 2) := by
        simp [v, M, dotProduct, Fin.sum_univ_three]
        ring
      have hv1 : v 1 = (a : ℤ) * u 1 + α * (v 2) := by
        simp [v, M, dotProduct, Fin.sum_univ_three]
        ring
      have hv2 : v 2 = 2 * u 2 := by
        simp [v, M, dotProduct, Fin.sum_univ_three]
      have h_a : (a : ℤ) ∣ v 1 - α * v 2 := ⟨u 1, by linarith⟩
      have h_b : (b : ℤ) ∣ v 0 - β * v 2 := by
        obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_right (b : ℤ) (c' : ℤ)) (by simpa using hq1_bc)
        obtain ⟨k2, hk2⟩ := hp1_b
        obtain ⟨k3, hk3⟩ := hp2_b
        refine ⟨2 * c' * u 0 + (k1 + k2) * v 1 + k3 * v 2, ?_⟩
        linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3
      have h_c' : (c' : ℤ) ∣ v 0 - γ * v 1 := by
        obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_left (c' : ℤ) (b : ℤ)) (by simpa using hq1_bc)
        obtain ⟨k2, hk2⟩ := hp1_c
        obtain ⟨k3, hk3⟩ := hp2_c
        refine ⟨2 * b * u 0 + (k1 + k2) * v 1 + k3 * v 2, ?_⟩
        linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3
      have h_odd := hodd_div (v 0) (v 1) (v 2) h_a h_b h_c'
      have h_4 : (4 : ℤ) ∣ (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 - (c : ℤ) * (v 2) ^ 2 := by
        obtain ⟨k0, hk0⟩ := hq1_2
        have h01 : ∃ k, v 0 = v 1 + 2 * k := by
          refine ⟨(b : ℤ) * c' * u 0 + k0 * v 1 + p2 * u 2, ?_⟩
          linear_combination hv0 + v 1 * hk0 + p2 * hv2
        obtain ⟨k, hk⟩ := h01
        obtain ⟨m4, hm4⟩ : ∃ m4 : ℤ, (a : ℤ) + b = 4 * m4 := ⟨((a + b) / 4 : ℕ), by omega⟩
        refine ⟨m4 * (v 1) ^ 2 + (a : ℤ) * k * (v 1 + k) - 2 * (c' : ℤ) * (u 2) ^ 2, ?_⟩
        have hc_z : (c : ℤ) = 2 * (c' : ℤ) := by exact_mod_cast hc_eq
        rw [hc_z, hk, hv2]
        linear_combination (v 1) ^ 2 * hm4
      have hcop4 : IsCoprime ((a : ℤ) * (b : ℤ) * (c' : ℤ)) 4 := by
        have h1 : Nat.Coprime (a * b * c') 4 := by
          have ho : Odd (a * b * c') := (ha_odd.mul hb_odd).mul hc'_odd
          have h2 : Nat.Coprime (a * b * c') 2 := Nat.coprime_two_right.mpr ho
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr h1
      have hfin := hcop4.mul_dvd h_odd h_4
      have hmul : (a : ℤ) * (b : ℤ) * (c' : ℤ) * 4 = 2 * (a : ℤ) * b * c := by
        have hc_z : (c : ℤ) = 2 * (c' : ℤ) := by exact_mod_cast hc_eq
        rw [hc_z]; ring
      rwa [hmul] at hfin
    · obtain ⟨α', hα'_a, hα'_2⟩ := crt_two ha_cop2 α 1
      obtain ⟨q1, hq1_bc, hq1_2⟩ := crt_two hbc'_cop2 p1 1
      obtain ⟨q2, hq2_bc, hq2_2⟩ := crt_two hbc'_cop2 p2 0
      simp only [sub_zero] at hq2_2
      let M : Matrix (Fin 3) (Fin 3) ℤ :=
        !![2 * (b : ℤ) * c', 2 * (a : ℤ) * q1, q1 * α' + q2;
           0, 2 * (a : ℤ), α';
           0, 0, 1]
      have hdet : M.det = 2 * (a : ℤ) * b * c := by
        simp [M, Matrix.det_fin_three, hc_eq]
        ring
      apply minkowski_cylinder ha hb hc M hdet
      intro u
      let v := M.mulVec u
      have hv0 : v 0 = 2 * (b : ℤ) * c' * u 0 + q1 * (v 1) + q2 * (v 2) := by
        simp [v, M, dotProduct, Fin.sum_univ_three]
        ring
      have hv1 : v 1 = 2 * (a : ℤ) * u 1 + α' * (v 2) := by
        simp [v, M, dotProduct, Fin.sum_univ_three]
      have h_a : (a : ℤ) ∣ v 1 - α * v 2 := by
        obtain ⟨k, hk⟩ := hα'_a
        refine ⟨2 * u 1 + k * v 2, ?_⟩
        linear_combination hv1 + v 2 * hk
      have h_b : (b : ℤ) ∣ v 0 - β * v 2 := by
        obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_right (b : ℤ) (c' : ℤ)) (by simpa using hq1_bc)
        obtain ⟨k2, hk2⟩ := hp1_b
        obtain ⟨k3, hk3⟩ := dvd_trans (dvd_mul_right (b : ℤ) (c' : ℤ)) (by simpa using hq2_bc)
        obtain ⟨k4, hk4⟩ := hp2_b
        refine ⟨2 * c' * u 0 + (k1 + k2) * v 1 + (k3 + k4) * v 2, ?_⟩
        linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3 + v 2 * hk4
      have h_c' : (c' : ℤ) ∣ v 0 - γ * v 1 := by
        obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_left (c' : ℤ) (b : ℤ)) (by simpa using hq1_bc)
        obtain ⟨k2, hk2⟩ := hp1_c
        obtain ⟨k3, hk3⟩ := dvd_trans (dvd_mul_left (c' : ℤ) (b : ℤ)) (by simpa using hq2_bc)
        obtain ⟨k4, hk4⟩ := hp2_c
        refine ⟨2 * b * u 0 + (k1 + k2) * v 1 + (k3 + k4) * v 2, ?_⟩
        linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3 + v 2 * hk4
      have h_odd := hodd_div (v 0) (v 1) (v 2) h_a h_b h_c'
      have h_4 : (4 : ℤ) ∣ (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 - (c : ℤ) * (v 2) ^ 2 := by
        obtain ⟨kα, hkα⟩ := hα'_2
        obtain ⟨k1, hk1⟩ := hq1_2
        obtain ⟨k2, hk2⟩ := hq2_2
        have h12 : ∃ j1, v 1 = v 2 + 2 * j1 := by
          refine ⟨(a : ℤ) * u 1 + kα * v 2, ?_⟩
          linear_combination hv1 + v 2 * hkα
        have h01 : ∃ j0, v 0 = v 1 + 2 * j0 := by
          refine ⟨(b : ℤ) * c' * u 0 + k1 * v 1 + k2 * v 2, ?_⟩
          linear_combination hv0 + v 1 * hk1 + v 2 * hk2
        obtain ⟨j1, hj1⟩ := h12
        obtain ⟨j0, hj0⟩ := h01
        have hab2 : (a + b) % 4 = 2 := by
          have ha2 := Nat.odd_iff.mp ha_odd
          have hb2 := Nat.odd_iff.mp hb_odd
          omega
        have hc'2 : c' % 2 = 1 := Nat.odd_iff.mp hc'_odd
        obtain ⟨m4, hm4⟩ : ∃ m4 : ℤ, (a : ℤ) + b - 2 * c' = 4 * m4 := by
          refine ⟨((a : ℤ) + b - 2 * c') / 4, ?_⟩
          omega
        refine ⟨m4 * (v 2) ^ 2 + (a : ℤ) * (j0 + j1) * (v 2 + j0 + j1) +
            (b : ℤ) * j1 * (v 2 + j1), ?_⟩
        have hc_z : (c : ℤ) = 2 * (c' : ℤ) := by exact_mod_cast hc_eq
        rw [hc_z, hj0, hj1]
        linear_combination (v 2) ^ 2 * hm4
      have hcop4 : IsCoprime ((a : ℤ) * (b : ℤ) * (c' : ℤ)) 4 := by
        have h1 : Nat.Coprime (a * b * c') 4 := by
          have ho : Odd (a * b * c') := (ha_odd.mul hb_odd).mul hc'_odd
          have h2 : Nat.Coprime (a * b * c') 2 := Nat.coprime_two_right.mpr ho
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr h1
      have hfin := hcop4.mul_dvd h_odd h_4
      have hmul : (a : ℤ) * (b : ℤ) * (c' : ℤ) * 4 = 2 * (a : ℤ) * b * c := by
        have hc_z : (c : ℤ) = 2 * (c' : ℤ) := by exact_mod_cast hc_eq
        rw [hc_z]; ring
      rwa [hmul] at hfin
  · have hc_eq : c' = c := by dsimp [c']; exact if_neg hc2
    obtain ⟨q1, hq1_bc, hq1_2⟩ := crt_two hbc'_cop2 p1 1
    obtain ⟨q2, hq2_bc, hq2_2⟩ := crt_two hbc'_cop2 p2 1
    let M : Matrix (Fin 3) (Fin 3) ℤ :=
      !![2 * (b : ℤ) * c', q1 * (a : ℤ), q1 * α + q2;
         0, (a : ℤ), α;
         0, 0, 1]
    have hdet : M.det = 2 * (a : ℤ) * b * c := by
      simp [M, Matrix.det_fin_three, hc_eq]
      ring
    apply minkowski_cylinder ha hb hc M hdet
    intro u
    let v := M.mulVec u
    have hv0 : v 0 = 2 * (b : ℤ) * c' * u 0 + q1 * (v 1) + q2 * (v 2) := by
      simp [v, M, dotProduct, Fin.sum_univ_three]
      ring
    have hv1 : v 1 = (a : ℤ) * u 1 + α * (v 2) := by
      simp [v, M, dotProduct, Fin.sum_univ_three]
    have h_a : (a : ℤ) ∣ v 1 - α * v 2 := ⟨u 1, by linarith⟩
    have h_b : (b : ℤ) ∣ v 0 - β * v 2 := by
      obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_right (b : ℤ) (c' : ℤ)) (by simpa using hq1_bc)
      obtain ⟨k2, hk2⟩ := hp1_b
      obtain ⟨k3, hk3⟩ := dvd_trans (dvd_mul_right (b : ℤ) (c' : ℤ)) (by simpa using hq2_bc)
      obtain ⟨k4, hk4⟩ := hp2_b
      refine ⟨2 * c' * u 0 + (k1 + k2) * v 1 + (k3 + k4) * v 2, ?_⟩
      linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3 + v 2 * hk4
    have h_c' : (c' : ℤ) ∣ v 0 - γ * v 1 := by
      obtain ⟨k1, hk1⟩ := dvd_trans (dvd_mul_left (c' : ℤ) (b : ℤ)) (by simpa using hq1_bc)
      obtain ⟨k2, hk2⟩ := hp1_c
      obtain ⟨k3, hk3⟩ := dvd_trans (dvd_mul_left (c' : ℤ) (b : ℤ)) (by simpa using hq2_bc)
      obtain ⟨k4, hk4⟩ := hp2_c
      refine ⟨2 * b * u 0 + (k1 + k2) * v 1 + (k3 + k4) * v 2, ?_⟩
      linear_combination hv0 + v 1 * hk1 + v 1 * hk2 + v 2 * hk3 + v 2 * hk4
    have h_odd := hodd_div (v 0) (v 1) (v 2) h_a h_b h_c'
    have h_2 : (2 : ℤ) ∣ (a : ℤ) * (v 0) ^ 2 + (b : ℤ) * (v 1) ^ 2 - (c : ℤ) * (v 2) ^ 2 := by
      obtain ⟨k1, hk1⟩ := hq1_2
      obtain ⟨k2, hk2⟩ := hq2_2
      have hsum : (2 : ℤ) ∣ v 0 + v 1 + v 2 := by
        refine ⟨(b : ℤ) * c' * u 0 + (k1 + 1) * v 1 + (k2 + 1) * v 2, ?_⟩
        linear_combination hv0 + v 1 * hk1 + v 2 * hk2
      obtain ⟨ks, hks⟩ := hsum
      obtain ⟨ka, hka⟩ := ha_odd
      obtain ⟨kb, hkb⟩ := hb_odd
      obtain ⟨kc, hkc⟩ := hc'_odd
      have hcz : (c : ℤ) = 2 * (kc : ℤ) + 1 := by exact_mod_cast (hc_eq ▸ hkc)
      have haz : (a : ℤ) = 2 * (ka : ℤ) + 1 := by exact_mod_cast hka
      have hbz : (b : ℤ) = 2 * (kb : ℤ) + 1 := by exact_mod_cast hkb
      have hv0_eq : v 0 = 2 * ks - v 1 - v 2 := by linarith
      rw [haz, hbz, hcz, hv0_eq]
      refine ⟨(ka : ℤ) * (2 * ks - v 1 - v 2) ^ 2 + (kb : ℤ) * (v 1) ^ 2 - (kc : ℤ) * (v 2) ^ 2 +
          2 * ks ^ 2 - 2 * ks * v 1 - 2 * ks * v 2 + (v 1) ^ 2 + v 1 * v 2, ?_⟩
      ring
    have hcop2 : IsCoprime ((a : ℤ) * (b : ℤ) * (c' : ℤ)) 2 := by
      have ho : Odd (a * b * c') := (ha_odd.mul hb_odd).mul hc'_odd
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr ho)
    have hfin := hcop2.mul_dvd h_odd h_2
    have hmul : (a : ℤ) * (b : ℤ) * (c' : ℤ) * 2 = 2 * (a : ℤ) * b * c := by
      rw [hc_eq]; ring
    rwa [hmul] at hfin

/- ### Section 4: Auxiliary prime via Dirichlet and quadratic reciprocity -/

private lemma exists_aux_prime {m : ℕ} (hm_sq : Squarefree m) (hm5 : ¬ 5 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 5 * m < q ∧ 10 < q ∧
      q % 3 = 1 ∧
      q % 5 = m % 5 ∧
      ((if m % 2 = 0 then m / 2 else m : ℕ) : ℤ) ∣ 5 ^ 2 + 5 * (q : ℤ) ∧
      jacobiSym (-3) q = 1 ∧
      jacobiSym (5 * (m : ℤ)) q = 1 := by
  let m' : ℕ := if m % 2 = 0 then m / 2 else m
  have hm4 : ¬ 4 ∣ m := by
    have := Nat.squarefree_iff_prime_squarefree.mp hm_sq 2 Nat.prime_two
    simpa using this
  have hm'_odd : Odd m' := by
    dsimp [m']
    split_ifs with h2 <;> rw [Nat.odd_iff] <;> omega
  have hm'_pos : 0 < m' := hm'_odd.pos
  have hm'_dvd : m' ∣ m := by
    dsimp [m']
    split_ifs with h2
    · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2)
    · exact dvd_refl m
  have hm'5 : ¬ 5 ∣ m' := fun h => hm5 (dvd_trans h hm'_dvd)
  let M3 : ℕ := if 3 ∣ m' then m' else 3 * m'
  have hM3_pos : 0 < M3 := by dsimp [M3]; split_ifs <;> positivity
  have hM3_odd : Odd M3 := by
    dsimp [M3]
    split_ifs
    · exact hm'_odd
    · exact (by decide : Odd 3).mul hm'_odd
  have hM3_5 : ¬ 5 ∣ M3 := by
    dsimp [M3]
    split_ifs
    · exact hm'5
    · intro h
      rcases (by decide : Nat.Prime 5).dvd_mul.mp h with h3 | hm'
      · exact (by decide : ¬ 5 ∣ 3) h3
      · exact hm'5 hm'
  have h3_M3 : 3 ∣ M3 := by
    dsimp [M3]
    split_ifs with h3
    · exact h3
    · exact dvd_mul_right 3 m'
  have hm'_M3 : m' ∣ M3 := by
    dsimp [M3]
    split_ifs
    · exact dvd_refl m'
    · exact dvd_mul_left m' 3
  let r8 : ℕ :=
    if m % 2 = 0 then (if m' % 4 = 1 then 5 else 1)
    else (if m' % 4 = 1 then 1 else 3)
  have hr8_cop : Nat.Coprime r8 8 := by
    dsimp [r8]; split_ifs <;> decide
  obtain ⟨x40, hx8, hx5⟩ := crt_two (by decide : Nat.Coprime 8 5) (r8 : ℤ) (m : ℤ)
  have hcop40 : Nat.Coprime 40 M3 := by
    have h8 : Nat.Coprime 8 M3 := by
      have h2 : Nat.Coprime 2 M3 := Nat.coprime_two_left.mpr hM3_odd
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
    have h5 : Nat.Coprime 5 M3 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hM3_5
    simpa [show (40 : ℕ) = 8 * 5 by norm_num] using h8.mul_left h5
  obtain ⟨a0, ha40, haM3⟩ := crt_two hcop40 x40 (-5)
  have ha0_cop : IsCoprime a0 ((40 * M3 : ℕ) : ℤ) := by
    have h8 : IsCoprime a0 8 := by
      have hd : (8 : ℤ) ∣ a0 - r8 := by
        have h1 : (8 : ℤ) ∣ a0 - x40 := dvd_trans (by decide : (8 : ℤ) ∣ 40) ha40
        have := dvd_add h1 hx8
        simpa [sub_add_sub_cancel] using this
      obtain ⟨k, hk⟩ := hd
      have hr : IsCoprime (r8 : ℤ) 8 := Nat.isCoprime_iff_coprime.mpr hr8_cop
      obtain ⟨u, v, huv⟩ := hr
      refine ⟨u, v - u * k, ?_⟩
      linear_combination huv + u * hk
    have h5 : IsCoprime a0 5 := by
      have hd : (5 : ℤ) ∣ a0 - m := by
        have h1 : (5 : ℤ) ∣ a0 - x40 := dvd_trans (by decide : (5 : ℤ) ∣ 40) ha40
        have := dvd_add h1 hx5
        simpa [sub_add_sub_cancel] using this
      obtain ⟨k, hk⟩ := hd
      have hm5c : IsCoprime (m : ℤ) 5 :=
        Nat.isCoprime_iff_coprime.mpr (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm5).symm)
      obtain ⟨u, v, huv⟩ := hm5c
      refine ⟨u, v - u * k, ?_⟩
      linear_combination huv + u * hk
    have hM : IsCoprime a0 (M3 : ℤ) := by
      obtain ⟨k, hk⟩ := haM3
      have h5M : IsCoprime (5 : ℤ) (M3 : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hM3_5)
      obtain ⟨u, v, huv⟩ := h5M
      refine ⟨-u, v + u * k, ?_⟩
      linear_combination huv - u * hk
    have h40 : IsCoprime a0 40 := by
      simpa [show (40 : ℤ) = 8 * 5 by norm_num] using h8.mul_right h5
    push_cast
    exact h40.mul_right hM
  obtain ⟨q, hqgt, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max (5 * m) 10) (q := 40 * M3) (a := a0)
      (by positivity) ha0_cop
  have hq5m : 5 * m < q := lt_of_le_of_lt (le_max_left _ _) hqgt
  have hq10 : 10 < q := lt_of_le_of_lt (le_max_right _ _) hqgt
  have hq_odd : Odd q := hqprime.odd_of_ne_two (by omega)
  have hq_mod8 : q % 8 = r8 := by
    have h1 : (q : ℤ) ≡ a0 [ZMOD 8] :=
      hqmod.of_dvd (by exact_mod_cast dvd_trans (by decide : 8 ∣ 40) (dvd_mul_right 40 M3))
    have h2 : (8 : ℤ) ∣ a0 - r8 := by
      have := dvd_add (dvd_trans (by decide : (8 : ℤ) ∣ 40) ha40) hx8
      simpa [sub_add_sub_cancel] using this
    have h3 : (q : ℤ) ≡ r8 [ZMOD 8] :=
      h1.trans (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr h2))
    have h4 : (q : ℤ) % 8 = (r8 : ℤ) % 8 := h3
    have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> decide
    omega
  have hq_mod5 : q % 5 = m % 5 := by
    have h1 : (q : ℤ) ≡ a0 [ZMOD 5] :=
      hqmod.of_dvd (by exact_mod_cast dvd_trans (by decide : 5 ∣ 40) (dvd_mul_right 40 M3))
    have h2 : (5 : ℤ) ∣ a0 - m := by
      have := dvd_add (dvd_trans (by decide : (5 : ℤ) ∣ 40) ha40) hx5
      simpa [sub_add_sub_cancel] using this
    have h3 : (q : ℤ) ≡ m [ZMOD 5] :=
      h1.trans (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr h2))
    have h4 : (q : ℤ) % 5 = (m : ℤ) % 5 := h3
    omega
  have hq_M3 : (M3 : ℤ) ∣ (q : ℤ) + 5 := by
    have h1 : (q : ℤ) ≡ a0 [ZMOD (M3 : ℤ)] :=
      hqmod.of_dvd (by exact_mod_cast dvd_mul_left M3 40)
    have h2 : (M3 : ℤ) ∣ a0 - (q : ℤ) := Int.modEq_iff_dvd.mp h1
    have h3 : (M3 : ℤ) ∣ (a0 - (-5)) - (a0 - (q : ℤ)) := dvd_sub haM3 h2
    simpa [sub_neg_eq_add, add_comm] using h3
  have hq_mod3 : q % 3 = 1 := by
    have h3 : (3 : ℤ) ∣ (q : ℤ) + 5 := dvd_trans (by exact_mod_cast h3_M3) hq_M3
    omega
  have hq_m' : (m' : ℤ) ∣ (q : ℤ) + 5 := dvd_trans (by exact_mod_cast hm'_M3) hq_M3
  have hq_m'5 : (m' : ℤ) ∣ 5 ^ 2 + 5 * (q : ℤ) := by
    obtain ⟨k, hk⟩ := hq_m'
    refine ⟨5 * k, ?_⟩
    linear_combination 5 * hk
  have hJneg3 : jacobiSym (-3) q = 1 := by
    rw [jacobiSym.neg 3 hq_odd]
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
      have := Nat.odd_iff.mp hq_odd; omega
    rcases hq4 with hq4 | hq4
    · rw [ZMod.χ₄_nat_one_mod_four hq4, one_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hq4,
        jacobiSym.mod_left' (show (q : ℤ) % 3 = (1 : ℤ) % 3 by omega),
        jacobiSym.one_left]
    · rw [ZMod.χ₄_nat_three_mod_four hq4, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) hq4,
        jacobiSym.mod_left' (show (q : ℤ) % 3 = (1 : ℤ) % 3 by omega),
        jacobiSym.one_left]
      norm_num
  have hJ5q : jacobiSym 5 q = jacobiSym (m : ℤ) 5 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hq_odd,
      jacobiSym.mod_left' (show (q : ℤ) % 5 = (m : ℤ) % 5 by omega)]
  have hJqm' : jacobiSym (q : ℤ) m' = ZMod.χ₄ m' * jacobiSym (m' : ℤ) 5 := by
    have hmod : (q : ℤ) % (m' : ℕ) = (-5 : ℤ) % (m' : ℕ) := by
      rw [← Int.ModEq, Int.modEq_iff_dvd]
      simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr hq_m'
    rw [jacobiSym.mod_left' hmod, jacobiSym.neg 5 hm'_odd, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hm'_odd]
  have hJm'5_sq : jacobiSym (m' : ℤ) 5 ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm'5).symm
  have hJ5m : jacobiSym (5 * (m : ℤ)) q = 1 := by
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by
      have := Nat.odd_iff.mp hm'_odd; omega
    by_cases hm2 : m % 2 = 0
    · have hm_eq : m = 2 * m' := by dsimp [m']; rw [if_pos hm2]; omega
      have hJm5 : jacobiSym (m : ℤ) 5 = -jacobiSym (m' : ℤ) 5 := by
        rw [hm_eq, Nat.cast_mul, jacobiSym.mul_left]
        have h25 : jacobiSym 2 5 = -1 := by
          rw [jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
          norm_num
        rw [Nat.cast_ofNat, h25]
        ring
      rw [hm_eq, Nat.cast_mul, show (5 : ℤ) * ((2 : ℕ) * (m' : ℤ)) = 5 * 2 * (m' : ℤ) by ring,
        jacobiSym.mul_left, jacobiSym.mul_left, hJ5q, hJm5, jacobiSym.at_two hq_odd]
      rcases hm'4 with hm'4 | hm'4
      · have hr8_eq : r8 = 5 := by dsimp [r8]; rw [if_pos hm2, if_pos hm'4]
        have hq8 : q % 8 = 5 := by rw [hq_mod8, hr8_eq]
        have hχ8 : ZMod.χ₈ q = -1 := by
          rw [ZMod.χ₈_nat_mod_eight, hq8, ZMod.χ₈_nat_eq_if_mod_eight]
          norm_num
        rw [hχ8, jacobiSym.quadratic_reciprocity_one_mod_four hm'4 hq_odd, hJqm',
          ZMod.χ₄_nat_one_mod_four hm'4]
        linear_combination hJm'5_sq
      · have hm'ne : m' % 4 ≠ 1 := by rw [hm'4]; decide
        have hr8_eq : r8 = 1 := by dsimp [r8]; rw [if_pos hm2, if_neg hm'ne]
        have hq8 : q % 8 = 1 := by rw [hq_mod8, hr8_eq]
        have hq4 : q % 4 = 1 := by
          rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 8), hq8]
        have hχ8 : ZMod.χ₈ q = 1 := by
          rw [ZMod.χ₈_nat_mod_eight, hq8, ZMod.χ₈_nat_eq_if_mod_eight]
          norm_num
        rw [hχ8, jacobiSym.quadratic_reciprocity_one_mod_four' hm'_odd hq4, hJqm',
          ZMod.χ₄_nat_three_mod_four hm'4]
        linear_combination hJm'5_sq
    · have hm_eq : m = m' := by dsimp [m']; rw [if_neg hm2]
      rw [jacobiSym.mul_left, hJ5q, hm_eq]
      rcases hm'4 with hm'4 | hm'4
      · have hr8_eq : r8 = 1 := by dsimp [r8]; rw [if_neg hm2, if_pos hm'4]
        have hq8 : q % 8 = 1 := by rw [hq_mod8, hr8_eq]
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hm'4 hq_odd, hJqm',
          ZMod.χ₄_nat_one_mod_four hm'4]
        linear_combination hJm'5_sq
      · have hm'ne : m' % 4 ≠ 1 := by rw [hm'4]; decide
        have hr8_eq : r8 = 3 := by dsimp [r8]; rw [if_neg hm2, if_neg hm'ne]
        have hq8 : q % 8 = 3 := by rw [hq_mod8, hr8_eq]
        have hq4 : q % 4 = 3 := by
          rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 8), hq8]
        rw [jacobiSym.quadratic_reciprocity_three_mod_four hm'4 hq4, hJqm',
          ZMod.χ₄_nat_three_mod_four hm'4]
        linear_combination hJm'5_sq
  exact ⟨q, hqprime, hq5m, hq10, hq_mod3, hq_mod5, hq_m'5, hJneg3, hJ5m⟩

/- ### Section 5: Rational representation for squarefree targets -/

private lemma exists_sq_mod_prime {p : ℕ} [Fact p.Prime] {a : ℤ} (h : jacobiSym a p = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - a := by
  obtain ⟨u, hu⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨(u.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hu, sub_self]

private lemma solve_eq1 {q : ℕ} (hq : q.Prime) (hq10 : 10 < q) (hq3 : q % 3 = 1)
    (hJ : jacobiSym (-3) q = 1) :
    ∃ a b s : ℤ, s ≠ 0 ∧ 3 * a ^ 2 + b ^ 2 = (q : ℤ) * s ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := exists_sq_mod_prime hJ
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hq4 : ¬ 4 ∣ q := by omega
  have hq3_cop : Nat.Coprime 3 q :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hq_eq : (if q % 2 = 0 then q / 2 else q) = q := if_neg (by omega)
  have hs : (3 : ℤ) ∣ 1 ^ 2 - (1 : ℤ) * q := ⟨-((q / 3 : ℕ) : ℤ), by omega⟩
  have ht : (1 : ℤ) ∣ 0 ^ 2 - (3 : ℤ) * q := one_dvd _
  have hr' : ((if q % 2 = 0 then q / 2 else q : ℕ) : ℤ) ∣ r ^ 2 + (3 : ℤ) * 1 := by
    rw [hq_eq]
    simpa [sub_neg_eq_add] using hr
  simpa using legendre_odd_ab (a := 3) (b := 1) (c := q)
    (by decide) (by decide) hq.pos (by decide) hq3_cop (Nat.coprime_one_left q)
    (by decide) (by decide) hq4 1 0 r hs ht hr'

private lemma rat_rep_of_squarefree {d : ℕ} (hd_pos : 0 < d) (hd_sq : Squarefree d)
    (hd5 : d % 5 = 0 ∨ d % 5 = 2 ∨ d % 5 = 3) :
    ∃ u v w : ℚ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = (d : ℚ) := by
  by_cases h5d : 5 ∣ d
  · let d1 : ℕ := d / 5
    have hd_eq : d = 5 * d1 := by omega
    have hd1_pos : 0 < d1 := by omega
    have hd1_sq : Squarefree d1 := hd_sq.squarefree_of_dvd (by rw [hd_eq]; exact dvd_mul_left d1 5)
    have hd1_5 : ¬ 5 ∣ d1 := by
      intro h
      have h25 : 5 * 5 ∣ d := by rw [hd_eq]; exact mul_dvd_mul_left 5 h
      exact Nat.squarefree_iff_prime_squarefree.mp hd_sq 5 (by decide) h25
    let m : ℕ := if 3 ∣ d1 then d1 / 3 else 3 * d1
    have hm_pos : 0 < m := by dsimp [m]; split_ifs with h3 <;> omega
    have hm_sq : Squarefree m := by
      dsimp [m]
      split_ifs with h3
      · exact hd1_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd h3)
      · exact (Nat.squarefree_mul (Nat.prime_three.coprime_iff_not_dvd.mpr h3)).mpr
          ⟨Nat.prime_three.squarefree, hd1_sq⟩
    have hm5 : ¬ 5 ∣ m := by
      dsimp [m]
      split_ifs with h3
      · intro h
        exact hd1_5 (dvd_trans h (Nat.div_dvd_of_dvd h3))
      · intro h
        rcases (by decide : Nat.Prime 5).dvd_mul.mp h with h53 | h5d1
        · exact (by decide : ¬ 5 ∣ 3) h53
        · exact hd1_5 h5d1
    obtain ⟨q, hq, hq5m, hq10, hq3, hq5, hqm', hJneg3, hJ5m⟩ :=
      exists_aux_prime hm_sq hm5
    obtain ⟨a, b, s, hs0, heq1⟩ := solve_eq1 hq hq10 hq3 hJneg3
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨t, ht⟩ := exists_sq_mod_prime hJ5m
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hm4 : ¬ 4 ∣ m := by
      have := Nat.squarefree_iff_prime_squarefree.mp hm_sq 2 Nat.prime_two
      simpa using this
    have h5q : Nat.Coprime 5 q := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
      omega)
    have h5m : Nat.Coprime 5 m := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm5
    have hqm : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr (fun h =>
      absurd (Nat.le_of_dvd hm_pos h) (by omega))
    have hs5 : (5 : ℤ) ∣ (m : ℤ) ^ 2 - (q : ℤ) * m := by
      have h1 : (5 : ℤ) ∣ (m : ℤ) - q := by omega
      obtain ⟨k, hk⟩ := h1
      refine ⟨m * k, ?_⟩
      linear_combination (m : ℤ) * hk
    have hr5 : ((if m % 2 = 0 then m / 2 else m : ℕ) : ℤ) ∣ 5 ^ 2 + (5 : ℤ) * q := hqm'
    obtain ⟨w, z, u, hu0, heq2⟩ := legendre_odd_ab (a := 5) (b := q) (c := m)
      (by decide) hq.pos hm_pos h5q h5m hqm (by decide) hq_odd hm4 (m : ℤ) t 5 hs5 ht hr5
    have hs0q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
    have hu0q : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu0
    have heq1q : 3 * (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (q : ℚ) * (s : ℚ) ^ 2 := by exact_mod_cast heq1
    have heq2q : 5 * (w : ℚ) ^ 2 + (q : ℚ) * (z : ℚ) ^ 2 = (m : ℚ) * (u : ℚ) ^ 2 := by
      exact_mod_cast heq2
    by_cases h3d1 : 3 ∣ d1
    · have hdm : (d : ℚ) = 15 * (m : ℚ) := by
        have hnat : d = 15 * m := by dsimp [m]; rw [if_pos h3d1]; omega
        exact_mod_cast hnat
      refine ⟨(b : ℚ) * z / (s * u), 3 * (a : ℚ) * z / (s * u), 5 * (w : ℚ) / u, ?_⟩
      rw [hdm]
      field_simp
      linear_combination 15 * (z : ℚ) ^ 2 * heq1q + 15 * (s : ℚ) ^ 2 * heq2q
    · have hdm : 3 * (d : ℚ) = 5 * (m : ℚ) := by
        have hnat : 3 * d = 5 * m := by dsimp [m]; rw [if_neg h3d1]; omega
        exact_mod_cast hnat
      refine ⟨(b : ℚ) * z / (3 * s * u), (a : ℚ) * z / (s * u), 5 * (w : ℚ) / (3 * u), ?_⟩
      field_simp
      linear_combination 15 * (z : ℚ) ^ 2 * heq1q + 15 * (s : ℚ) ^ 2 * heq2q -
        3 * (s : ℚ) ^ 2 * (u : ℚ) ^ 2 * hdm
  · have hd5' : d % 5 = 2 ∨ d % 5 = 3 := by omega
    let m : ℕ := if 3 ∣ d then d / 3 else 3 * d
    have hm_pos : 0 < m := by dsimp [m]; split_ifs with h3 <;> omega
    have hm_sq : Squarefree m := by
      dsimp [m]
      split_ifs with h3
      · exact hd_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd h3)
      · exact (Nat.squarefree_mul (Nat.prime_three.coprime_iff_not_dvd.mpr h3)).mpr
          ⟨Nat.prime_three.squarefree, hd_sq⟩
    have hm5_mod : m % 5 = 1 ∨ m % 5 = 4 := by
      dsimp [m]
      split_ifs with h3 <;> omega
    have hm5 : ¬ 5 ∣ m := by omega
    obtain ⟨q, hq, hq5m, hq10, hq3, hq5, hqm', hJneg3, hJ5m⟩ :=
      exists_aux_prime hm_sq hm5
    obtain ⟨a, b, s, hs0, heq1⟩ := solve_eq1 hq hq10 hq3 hJneg3
    have : Fact q.Prime := ⟨hq⟩
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hJ5q : jacobiSym 5 q = 1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hq_odd,
        jacobiSym.mod_left' (show (q : ℤ) % 5 = (m : ℤ) % 5 by omega)]
      rcases hm5_mod with h1 | h4
      · rw [jacobiSym.mod_left' (show (m : ℤ) % 5 = (1 : ℤ) % 5 by omega)]
        exact jacobiSym.one_left 5
      · rw [jacobiSym.mod_left' (show (m : ℤ) % 5 = (4 : ℤ) % 5 by omega)]
        exact jacobiSym.at_four (by decide)
    have hJm : jacobiSym (m : ℤ) q = 1 := by
      rw [jacobiSym.mul_left, hJ5q, one_mul] at hJ5m
      exact hJ5m
    obtain ⟨tq, htq⟩ := exists_sq_mod_prime hJm
    have ht5 : ∃ t5 : ℤ, (5 : ℤ) ∣ t5 ^ 2 - (m : ℤ) := by
      rcases hm5_mod with h1 | h4
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨t5, ht5⟩ := ht5
    have h5q : Nat.Coprime 5 q := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
      omega)
    obtain ⟨t, ht_5, ht_q⟩ := crt_two h5q t5 tq
    have ht : ((5 * q : ℕ) : ℤ) ∣ t ^ 2 - (1 : ℤ) * m := by
      have h1 : (5 : ℤ) ∣ t ^ 2 - (m : ℤ) := by
        obtain ⟨k1, hk1⟩ := ht_5
        obtain ⟨k2, hk2⟩ := ht5
        refine ⟨(t + t5) * k1 + k2, ?_⟩
        linear_combination (t + t5) * hk1 + hk2
      have h2 : (q : ℤ) ∣ t ^ 2 - (m : ℤ) := by
        obtain ⟨k1, hk1⟩ := ht_q
        obtain ⟨k2, hk2⟩ := htq
        refine ⟨(t + tq) * k1 + k2, ?_⟩
        linear_combination (t + tq) * hk1 + hk2
      have hcop : IsCoprime (5 : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h5q
      simpa using hcop.mul_dvd h1 h2
    have hm4 : ¬ 4 ∣ m := by
      have := Nat.squarefree_iff_prime_squarefree.mp hm_sq 2 Nat.prime_two
      simpa using this
    have h5m : Nat.Coprime 5 m := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm5
    have hqm : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr (fun h =>
      absurd (Nat.le_of_dvd hm_pos h) (by omega))
    have h5qm : Nat.Coprime (5 * q) m := h5m.mul_left hqm
    have hr5 : ((if m % 2 = 0 then m / 2 else m : ℕ) : ℤ) ∣ 5 ^ 2 + (1 : ℤ) * (5 * q : ℕ) := by
      simpa using hqm'
    obtain ⟨w, z, u, hu0, heq2⟩ := legendre_odd_ab (a := 1) (b := 5 * q) (c := m)
      (by decide) (by positivity) hm_pos (Nat.coprime_one_left _) (Nat.coprime_one_left _) h5qm
      (by decide) ((by decide : Odd 5).mul hq_odd) hm4 0 t 5 (one_dvd _) ht hr5
    have hs0q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
    have hu0q : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu0
    have heq1q : 3 * (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (q : ℚ) * (s : ℚ) ^ 2 := by exact_mod_cast heq1
    have heq2q : (w : ℚ) ^ 2 + 5 * (q : ℚ) * (z : ℚ) ^ 2 = (m : ℚ) * (u : ℚ) ^ 2 := by
      have h2' : 1 * (w : ℤ) ^ 2 + (5 * q : ℕ) * (z : ℤ) ^ 2 = (m : ℤ) * (u : ℤ) ^ 2 := heq2
      exact_mod_cast (by simpa using h2' :
        (w : ℤ) ^ 2 + 5 * (q : ℤ) * (z : ℤ) ^ 2 = (m : ℤ) * (u : ℤ) ^ 2)
    by_cases h3d : 3 ∣ d
    · have hdm : (d : ℚ) = 3 * (m : ℚ) := by
        have hnat : d = 3 * m := by dsimp [m]; rw [if_pos h3d]; omega
        exact_mod_cast hnat
      refine ⟨(b : ℚ) * z / (s * u), 3 * (a : ℚ) * z / (s * u), (w : ℚ) / u, ?_⟩
      rw [hdm]
      field_simp
      linear_combination 15 * (z : ℚ) ^ 2 * heq1q + 3 * (s : ℚ) ^ 2 * heq2q
    · have hdm : 3 * (d : ℚ) = (m : ℚ) := by
        have hnat : 3 * d = m := by dsimp [m]; rw [if_neg h3d]
        exact_mod_cast hnat
      refine ⟨(b : ℚ) * z / (3 * s * u), (a : ℚ) * z / (s * u), (w : ℚ) / (3 * u), ?_⟩
      field_simp
      linear_combination 15 * (z : ℚ) ^ 2 * heq1q + 3 * (s : ℚ) ^ 2 * heq2q -
        3 * (s : ℚ) ^ 2 * (u : ℚ) ^ 2 * hdm

end OeisA287616H1

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro m hreal hpadic
  obtain ⟨ur, vr, wr, hreq⟩ := hreal
  have hm_nonneg : 0 ≤ m := by
    have h : (0 : ℝ) ≤ (m : ℝ) := by rw [← hreq]; positivity
    exact_mod_cast h
  rcases eq_or_lt_of_le hm_nonneg with rfl | hm_pos
  · exact ⟨0, 0, 0, by norm_num⟩
  · lift m to ℕ using hm_nonneg
    have hm_pos' : 0 < m := by exact_mod_cast hm_pos
    obtain ⟨k, d, hk_pos, hd_pos, hd_sq, rfl⟩ :=
      OeisA287616H1.exists_sq_mul_squarefree m hm_pos'
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5 := hpadic 5
    have h5' : ∃ u v w : ℤ_[5],
        15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = ((k ^ 2 * d : ℕ) : ℤ_[5]) := by
      simpa using h5
    have hd5 := OeisA287616H1.padic_five_obstruction hk_pos h5'
    obtain ⟨u, v, w, heq⟩ := OeisA287616H1.rat_rep_of_squarefree hd_pos hd_sq hd5
    refine ⟨(k : ℚ) * u, (k : ℚ) * v, (k : ℚ) * w, ?_⟩
    push_cast
    linear_combination (k : ℚ) ^ 2 * heq
