import OMAReductions.R_mo_491655_R1_H1_R1

-- Step mo-491655.R1.H1.R1.H3: hypothesis H3 of reduction mo-491655.R1.H1.R1
-- Credit: @seionwon
-- Adapted from the unweighted bivariate Laurent-period extraction inside
-- OMA.R_mo_491655_R1.main in reductions/mo-491655.R1.lean (credit to its upstream author).

noncomputable section
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

/-- Constant-term extraction in one Laurent variable. -/
private def ct {R : Type} [CommRing R] : LaurentPolynomial R →+ R :=
  (Finsupp.applyAddHom (0 : ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma ct_apply {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    ct f = f.coeff 0 := rfl

private lemma ct_C_right {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) :
    ct (f * C r) = ct f * r := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _

private lemma ct_C_left {R : Type} [CommRing R] (r : R) (f : LaurentPolynomial R) :
    ct (C r * f) = r * ct f := by
  rw [mul_comm, ct_C_right, mul_comm]

private lemma coeff_pos {R : Type} [CommRing R] (n i : ℕ) :
    (((1 + T 1 : LaurentPolynomial R) ^ n).coeff (i : ℤ)) = (n.choose i : R) := by
  let q : Polynomial R := (1 + Polynomial.X) ^ n
  have h : (Polynomial.toLaurent q : LaurentPolynomial R) = (1 + T 1) ^ n := by simp [q]
  rw [← h, coeff_toLaurent]
  change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) q.toFinsupp.coeff)
    (Nat.castEmbedding i) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  exact Polynomial.coeff_one_add_X_pow R n i

private lemma shift {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) (i : ℕ) :
    ct (f * (C r * T (-(i : ℤ)))) = f.coeff i * r := by
  rw [← single_eq_C_mul_T, ct_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

private def binBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (1 + C u * T (-1))

private lemma block_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ct ((binBlock u) ^ n) = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)),
    add_pow (C u * T (-1)) 1, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, T_pow, mul_neg_one, one_pow, mul_one]
  have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
  rw [hc]
  rw [show C u ^ i * T (-(i : ℤ)) * C (n.choose i : R) =
      C (u ^ i * (n.choose i : R)) * T (-(i : ℤ)) by rw [map_mul, map_pow]; ring,
    shift, coeff_pos]
  ring

private lemma mixed_ct {R : Type} [CommRing R] (i j : ℕ) :
    ct ((1 + T 1 : LaurentPolynomial R) ^ i * (1 + T (-1)) ^ j) = ((i + j).choose i : R) := by
  have hm : (1 + T (-1) : LaurentPolynomial R) = (1 + T 1) * T (-1) := by
    rw [add_mul, one_mul, ← T_add]
    norm_num [T_zero, add_comm]
  rw [hm, mul_pow, T_pow, mul_neg_one, ← mul_assoc, ← pow_add]
  have hh := shift (R := R) ((1 + T 1) ^ (i + j)) 1 j
  simp only [map_one, one_mul, mul_one] at hh
  rw [hh, coeff_pos]
  rw [Nat.choose_symm_add (a := i) (b := j)]

private def zp : LaurentPolynomial ℤ := 2 * (1 + T 1)
private def zm : LaurentPolynomial ℤ := 2 * (1 + T (-1))

/-- Three-variable Laurent polynomial whose n-th power has constant term a_n(2). -/
private def lambda : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  binBlock (C zp) * C (binBlock zm)

private def period : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+ ℤ :=
  ct.comp (ct.comp ct)

private lemma scalar_ct {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
    ct ((c : LaurentPolynomial R) * u) = (c : R) * ct u := by
  rw [show (c : LaurentPolynomial R) = C (c : R) by simp, ct_C_left]

private lemma oneLayer (n : ℕ) :
    ct (lambda ^ n) = ∑ i ∈ range (n + 1),
      C ((n.choose i : LaurentPolynomial ℤ) ^ 2 * zp ^ i) * (binBlock zm) ^ n := by
  dsimp only [lambda]
  rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow, ct_C_right, block_ct,
    Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp

private lemma period_eq (n : ℕ) : period (lambda ^ n) = OMA.S_mo_491655.a n := by
  change ct (ct (ct (lambda ^ n))) = _
  rw [oneLayer, map_sum, map_sum, OMA.S_mo_491655.a]
  apply sum_congr rfl
  intro i _
  rw [ct_C_left, block_ct, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  let m := n.choose i ^ 2 * n.choose j ^ 2 * 2 ^ (i + j)
  have hm : ((n.choose i : LaurentPolynomial ℤ) ^ 2 * zp ^ i) *
      ((n.choose j : LaurentPolynomial ℤ) ^ 2 * zm ^ j) =
      (m : LaurentPolynomial ℤ) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
    simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hm, scalar_ct, mixed_ct]
  simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private def moment (k : ℕ) : ℤ := period ((lambda - 1) ^ k)

private lemma sum_exact (p : ℕ) :
    ∑ n ∈ range p, OMA.S_mo_491655.a n =
    ∑ k ∈ range p, (p.choose (k + 1) : ℤ) * moment k := by
  simp_rw [← period_eq]
  rw [← map_sum, OMA.R_mo_491655_R1.geom_newton lambda p, map_sum]
  apply sum_congr rfl
  intro k _
  simpa only [moment, nsmul_eq_mul, Nat.cast_mul] using
    period.map_nsmul (p.choose (k + 1)) ((lambda - 1) ^ k)

/-- Swap two Laurent variables while preserving their joint constant coefficient. -/
private def swapL {R : Type} [CommRing R] :
    LaurentPolynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (LaurentPolynomial R) :=
  (AddMonoidAlgebra.curryRingEquiv (R := R) (M := ℤ) (N := ℤ)).symm.trans
    ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm : (ℤ × ℤ) ≃+ (ℤ × ℤ))).toRingEquiv.trans
      AddMonoidAlgebra.curryRingEquiv)

private lemma swap_single {R : Type} [CommRing R] (i j : ℤ) (v : R) :
    swapL (single i (single j v)) = single j (single i v) := by
  simp [swapL, -single_eq_C_mul_T]

private lemma at_swap {R : Type} [CommRing R]
    (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
    (((swapL f).coeff i).coeff j) = (f.coeff j).coeff i := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a u =>
    induction u using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh =>
      simpa only [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply] using congrArg₂ (· + ·) hg hh
    | single b r =>
      rw [swap_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases bi : b = i <;> by_cases aj : a = j <;>
        simp [bi, aj, -single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

private lemma swap_T {R : Type} [CommRing R] (i : ℤ) :
    swapL (T i : LaurentPolynomial (LaurentPolynomial R)) = C (T i) := by
  change swapL (single i (single 0 1)) = single 0 (single i 1)
  exact swap_single ..

private lemma swap_CT {R : Type} [CommRing R] (i : ℤ) :
    swapL (C (T i) : LaurentPolynomial (LaurentPolynomial R)) = T i := by
  change swapL (single 0 (single i 1)) = single i (single 0 1)
  exact swap_single ..

private lemma swap_CC {R : Type} [CommRing R] (r : R) :
    swapL (C (C r)) = C (C r) :=
  swap_single 0 0 r

private def innerSwap :
    LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+*
      LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom

private lemma inner_C (f : LaurentPolynomial (LaurentPolynomial ℤ)) :
    innerSwap (C f) = C (swapL f) :=
  AddMonoidAlgebra.mapRingHom_single ..

private lemma inner_T (i : ℤ) : innerSwap (T i) = T i := by
  simp [innerSwap, T, -single_eq_C_mul_T]

private def rotateV :
    LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+*
      LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  swapL.toRingHom.comp innerSwap

private lemma rotate_period (f) : period (rotateV f) = period f := by
  change ((((swapL (innerSwap f)).coeff 0).coeff 0).coeff 0) = _
  rw [at_swap]
  change (((AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom f).coeff 0).coeff 0).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact at_swap _ _ _

/-- Trinomial in one Laurent variable with exponents -1, 0, and 1. -/
private def tri {R : Type} [CommRing R] (a b c : R) : LaurentPolynomial R :=
  C a + (C b * T 1 + C c * T (-1))

private lemma ct_mono {R : Type} [CommRing R] (r : R) (v : ℤ) :
    ct (C r * T v) = if v = 0 then r else 0 := by
  rw [← single_eq_C_mul_T, ct_apply]
  exact Finsupp.single_apply

private lemma pairTerm {R : Type} [CommRing R] (b c : R) (m i : ℕ) (hi : i ≤ m) :
    ct ((C b * T 1) ^ i * (C c * T (-1)) ^ (m - i) * (m.choose i : LaurentPolynomial R)) =
    if 2 * i = m then (m.choose i : R) * (b * c) ^ i else 0 := by
  have hc : ((m.choose i : ℕ) : LaurentPolynomial R) = C (m.choose i : R) := by simp
  rw [hc]
  have he : (C b * T 1) ^ i * (C c * T (-1)) ^ (m - i) * C (m.choose i : R) =
      C ((m.choose i : R) * b ^ i * c ^ (m - i)) * T ((i : ℤ) - (m - i : ℕ)) := by
    simp only [mul_pow, T_pow, mul_one, mul_neg_one, T_sub, map_mul, map_pow]
    ring
  rw [he, ct_mono]
  by_cases hm : 2 * i = m
  · have hzero : (i : ℤ) - (m - i : ℕ) = 0 := by omega
    rw [if_pos hzero, if_pos hm, show m - i = i by omega, mul_pow]
    ring
  · rw [if_neg (by omega), if_neg hm]

private lemma sided {R : Type} [CommRing R] (b c : R) (m : ℕ) :
    ct ((C b * T 1 + C c * T (-1)) ^ m) =
      if 2 * (m / 2) = m then (m.choose (m / 2) : R) * (b * c) ^ (m / 2) else 0 := by
  rw [add_pow, map_sum]
  rw [sum_eq_single (m / 2)]
  · exact pairTerm _ _ _ _ (Nat.div_le_self _ _)
  · intro i hi hne
    rw [pairTerm _ _ _ _ (by simpa using hi), if_neg (by omega)]
  · simp [Nat.lt_succ_of_le (Nat.div_le_self m 2)]

private lemma tri_ct {R : Type} [CommRing R] (a b c : R) (n : ℕ) :
    ct ((tri a b c) ^ n) =
      ∑ j ∈ range (n / 2 + 1),
        (n.choose (2 * j) : R) * (Nat.centralBinom j : R) * (b * c) ^ j * a ^ (n - 2 * j) := by
  dsimp only [tri]
  rw [add_comm, add_pow, map_sum]
  let f (m : ℕ) : R :=
    (if 2 * (m / 2) = m then (m.choose (m / 2) : R) * (b * c) ^ (m / 2) else 0) *
      a ^ (n - m) * (n.choose m : R)
  trans ∑ m ∈ range (n + 1), f m
  · apply sum_congr rfl
    intro m _
    have hc : ((n.choose m : ℕ) : LaurentPolynomial R) = C (n.choose m : R) := by simp
    rw [hc, ct_C_right, ← map_pow, ct_C_right, sided]
  · symm
    apply Finset.sum_bij_ne_zero (fun j _ _ => 2 * j)
    · intro j hj _; simp only [mem_range] at *; omega
    · intro i _ _ j _ _ e; omega
    · intro m hm hn
      have he : 2 * (m / 2) = m := by
        by_contra h
        simp [f, h] at hn
      exact ⟨m / 2, by simp only [mem_range] at *; omega, by
        intro h
        apply hn
        simp only [f, if_pos he]
        rw [← he] at *
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at *
        simpa [Nat.centralBinom, mul_assoc, mul_comm, mul_left_comm] using h, he⟩
    · intro j hj _
      dsimp [f]
      simp [Nat.centralBinom, mul_comm, mul_left_comm]

private def xU : LaurentPolynomial (LaurentPolynomial ℤ) := (1 + T 1) * (1 + 2 * T (-1))
private def xV : LaurentPolynomial (LaurentPolynomial ℤ) := (1 + T 1) * 2 * T (-1)
private def yU : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1 + T 1) * (1 + 2 * T (-1)))
private def yV : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1 + T 1) * 2 * T (-1))
private def mid : LaurentPolynomial (LaurentPolynomial ℤ) := xU * yU + xV * yV - 1
private def high : LaurentPolynomial (LaurentPolynomial ℤ) := xV * yU
private def low : LaurentPolynomial (LaurentPolynomial ℤ) := xU * yV

private lemma cross {R : Type} [CommRing R] (A B D E : R) :
    (C A + C B * T 1) * (C D + C E * T (-1)) - 1 =
      tri (A * D + B * E - 1) (B * D) (A * E) := by
  have h : (T 1 : LaurentPolynomial R) * T (-1) = 1 := by rw [← T_add]; norm_num [T_zero]
  have hb : C B * T 1 * (C E * T (-1)) = C B * C E := by
    calc
      _ = C B * C E * (T 1 * T (-1)) := by ring
      _ = _ := by rw [h, mul_one]
  rw [add_mul, mul_add, mul_add, hb]
  simp only [tri, map_sub, map_add, map_mul, map_one]
  ring

private lemma rotate_lambda : rotateV (lambda - 1) = tri mid high low := by
  have hrot : rotateV (lambda - 1) =
      (C xU + C xV * T 1) * (C yU + C yV * T (-1)) - 1 := by
    simp only [rotateV, RingHom.comp_apply, lambda, map_sub, map_mul, map_one, binBlock,
      map_add, inner_C, inner_T, zp, zm, map_ofNat, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, swap_T, swap_CT, swap_CC, xU, xV, yU, yV]
    ring
  rw [hrot, cross]
  rfl

private def m2 (n : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) :=
  ∑ j ∈ range (n / 2 + 1),
    (n.choose (2 * j) : LaurentPolynomial (LaurentPolynomial ℤ)) *
      (Nat.centralBinom j : LaurentPolynomial (LaurentPolynomial ℤ)) *
      (high * low) ^ j * mid ^ (n - 2 * j)

private lemma moment_plane (n : ℕ) :
    period ((lambda - 1) ^ n) = ct (ct (m2 n)) := by
  rw [← rotate_period, map_pow, rotate_lambda]
  change ct (ct (ct ((tri mid high low) ^ n))) = _
  rw [tri_ct]
  rfl

theorem OMA.solution : OMA.R_mo_491655_R1_H1_R1.H3 := by
  intro p
  dsimp only
  symm
  change ∑ n ∈ range p, OMA.S_mo_491655.a n =
    ∑ k ∈ range p, (p.choose (k + 1) : ℤ) * ct (ct (m2 k))
  rw [sum_exact]
  apply sum_congr rfl
  intro k _
  dsimp only [moment]
  rw [moment_plane]

end
