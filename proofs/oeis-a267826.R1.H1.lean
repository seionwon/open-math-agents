import OMAReductions.R_oeis_a267826_R1

open OMA.S_oeis_a267826

namespace OMA.P_oeis_a267826_R1_H1

private def B : ℕ := 524288

private def fastPowAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, n =>
      if n == 0 then 1
      else
        let h := fastPowAux fuel a (n / 2)
        if n % 2 == 0 then h * h else h * h * a

private theorem fastPowAux_eq : ∀ (fuel a n : ℕ), n < 2 ^ fuel → fastPowAux fuel a n = a ^ n
  | 0, a, n, hn => by
      have h0 : n = 0 := by omega
      subst h0
      rfl
  | fuel + 1, a, n, hn => by
      unfold fastPowAux
      by_cases h0 : n = 0
      · subst h0; simp
      · have hlt : n / 2 < 2 ^ fuel := by
          rw [pow_succ] at hn
          omega
        have ih := fastPowAux_eq fuel a (n / 2) hlt
        simp only [beq_iff_eq, h0, ↓reduceIte, ih]
        split_ifs with hev
        · rw [← pow_add]
          congr 1
          omega
        · rw [← pow_add, ← pow_succ]
          congr 1
          omega

private def powB (n : ℕ) : ℕ := fastPowAux 16 B n

private theorem powB_eq (n : ℕ) (hn : n < 65536) : powB n = B ^ n :=
  fastPowAux_eq 16 B n (by simpa using hn)

private def powB2 : ℕ → ℕ
  | 0 => B
  | k + 1 =>
      let x := powB2 k
      x * x

private theorem powB2_eq : ∀ k : ℕ, powB2 k = B ^ (2 ^ k)
  | 0 => by simp [powB2]
  | k + 1 => by
      simp only [powB2, powB2_eq k, ← pow_add, pow_succ]
      congr 1
      omega

private def sumPow (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPow c k + powB (c * k ^ 3)

private def Q : ℕ :=
  sumPow 1 35 * sumPow 2 28 * sumPow 3 24 * sumPow 4 22

private def countZerosAux : ℕ → ℕ → ℕ → ℕ
  | 0, len, q => if len == 0 then 0 else if q % B == 0 then 1 else 0
  | k + 1, len, q =>
      let half := 2 ^ k
      if len ≤ half then countZerosAux k len q
      else
        let p := powB2 k
        countZerosAux k half (q % p) + countZerosAux k (len - half) (q / p)

private theorem sumPow_eq_sum (c : ℕ) : ∀ n : ℕ,
    (∀ k < n, c * k ^ 3 < 65536) →
    sumPow c n = ∑ k ∈ Finset.range n, B ^ (c * k ^ 3)
  | 0, _ => by simp [sumPow]
  | n + 1, hlt => by
      rw [sumPow, Finset.sum_range_succ, sumPow_eq_sum c n (fun k hk => hlt k (by omega)),
        powB_eq _ (hlt n (by omega))]

private def S : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range 35 ×ˢ (Finset.range 28 ×ˢ (Finset.range 24 ×ˢ Finset.range 22))

private def f (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 ^ 3 + 2 * t.2.1 ^ 3 + 3 * t.2.2.1 ^ 3 + 4 * t.2.2.2 ^ 3

private def cnt (n : ℕ) : ℕ :=
  (S.filter (fun t => f t = n)).card

private theorem Q_eq_sum_S : Q = ∑ t ∈ S, B ^ f t := by
  unfold Q S f
  have h1 : ∀ k < 35, 1 * k ^ 3 < 65536 := fun k hk => by
    have : k ^ 3 ≤ 34 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h2 : ∀ k < 28, 2 * k ^ 3 < 65536 := fun k hk => by
    have : k ^ 3 ≤ 27 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h3 : ∀ k < 24, 3 * k ^ 3 < 65536 := fun k hk => by
    have : k ^ 3 ≤ 23 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h4 : ∀ k < 22, 4 * k ^ 3 < 65536 := fun k hk => by
    have : k ^ 3 ≤ 21 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  rw [sumPow_eq_sum 1 35 h1, sumPow_eq_sum 2 28 h2, sumPow_eq_sum 3 24 h3, sumPow_eq_sum 4 22 h4]
  rw [mul_assoc, mul_assoc]
  simp_rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, ← pow_add, one_mul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring_nf

private theorem f_lt_M {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ S) : f t < 160000 := by
  have h1 : t.1 < 35 := Finset.mem_range.mp (Finset.mem_product.mp ht).1
  have ht2 := Finset.mem_product.mp (Finset.mem_product.mp ht).2
  have h2 : t.2.1 < 28 := Finset.mem_range.mp ht2.1
  have ht3 := Finset.mem_product.mp ht2.2
  have h3 : t.2.2.1 < 24 := Finset.mem_range.mp ht3.1
  have h4 : t.2.2.2 < 22 := Finset.mem_range.mp ht3.2
  have p1 : t.1 ^ 3 ≤ 34 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have p2 : t.2.1 ^ 3 ≤ 27 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have p3 : t.2.2.1 ^ 3 ≤ 23 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have p4 : t.2.2.2 ^ 3 ≤ 21 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  unfold f
  omega

private theorem Q_eq_sum_cnt : Q = ∑ n ∈ Finset.range 160000, cnt n * B ^ n := by
  rw [Q_eq_sum_S]
  have hmap : ∀ t ∈ S, f t ∈ Finset.range 160000 := fun t ht =>
    Finset.mem_range.mpr (f_lt_M ht)
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun t => B ^ f t)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hcongr : ∑ t ∈ S.filter (fun t => f t = n), B ^ f t =
      ∑ _t ∈ S.filter (fun t => f t = n), B ^ n :=
    Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, cnt]

private theorem cnt_lt_B (n : ℕ) : cnt n < B := by
  have hle : cnt n ≤ S.card := Finset.card_filter_le _ _
  have hcard : S.card = 517440 := by
    unfold S
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range, Finset.card_range]
  unfold B
  omega

private theorem digit_sum_pow : ∀ (k M : ℕ) (c : ℕ → ℕ),
    (∀ i, c i < B) → k < M →
    ((∑ i ∈ Finset.range M, c i * B ^ i) / B ^ k) % B = c k
  | 0, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | 0, m + 1, c, hc, _ => by
      rw [pow_zero, Nat.div_one, Finset.sum_range_succ']
      have hB : ∑ i ∈ Finset.range m, c (i + 1) * B ^ (i + 1) =
          B * ∑ i ∈ Finset.range m, c (i + 1) * B ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        ring
      rw [hB, pow_zero, mul_one, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
  | k + 1, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, m + 1, c, hc, hk => by
      have hBpos : 0 < B := by unfold B; omega
      have hdiv : (∑ i ∈ Finset.range (m + 1), c i * B ^ i) / B =
          ∑ i ∈ Finset.range m, c (i + 1) * B ^ i := by
        rw [Finset.sum_range_succ', pow_zero, mul_one]
        have hB : ∑ i ∈ Finset.range m, c (i + 1) * B ^ (i + 1) =
            B * ∑ i ∈ Finset.range m, c (i + 1) * B ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]
          ring
        rw [hB, add_comm, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt (hc 0), zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact digit_sum_pow k m (fun i => c (i + 1)) (fun i => hc (i + 1)) (by omega)

private theorem Q_digit (n : ℕ) (hn : n < 160000) : (Q / B ^ n) % B = cnt n := by
  rw [Q_eq_sum_cnt]
  exact digit_sum_pow n 160000 cnt cnt_lt_B hn

private theorem rep_iff_cnt_ne_zero (n : ℕ) (hn : n ≤ 41405) : Rep n ↔ cnt n ≠ 0 := by
  constructor
  · rintro ⟨w, x, y, z, h⟩
    have hw : w < 35 := by
      by_contra hc
      have h1 : 35 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hx : x < 28 := by
      by_contra hc
      have h1 : 28 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hy : y < 24 := by
      by_contra hc
      have h1 : 24 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hz : z < 22 := by
      by_contra hc
      have h1 : 22 ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hS : (w, x, y, z) ∈ S :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hw,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy, Finset.mem_range.mpr hz⟩⟩⟩
    have hmem : (w, x, y, z) ∈ S.filter (fun t => f t = n) :=
      Finset.mem_filter.mpr ⟨hS, h⟩
    exact Finset.card_ne_zero_of_mem hmem
  · intro hne
    obtain ⟨⟨w, x, y, z⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact ⟨w, x, y, z, (Finset.mem_filter.mp hmem).2⟩

private theorem not_rep_iff_digit_zero (n : ℕ) (hn : n ≤ 41405) :
    ¬ Rep n ↔ (Q / B ^ n) % B = 0 := by
  rw [rep_iff_cnt_ne_zero n hn, not_not, Q_digit n (by omega)]

private theorem mod_pow_div_mod (q half i : ℕ) (hi : i < half) :
    ((q % B ^ half) / B ^ i) % B = (q / B ^ i) % B := by
  have hBpos : 0 < B := by unfold B; omega
  have hBip : 0 < B ^ i := pow_pos hBpos i
  have hpow : B ^ half = B ^ i * (B * B ^ (half - i - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hdecomp : q = q % B ^ half + B ^ i * (B * B ^ (half - i - 1) * (q / B ^ half)) := by
    calc q = q % B ^ half + B ^ half * (q / B ^ half) := (Nat.mod_add_div q (B ^ half)).symm
      _ = q % B ^ half + B ^ i * (B * B ^ (half - i - 1) * (q / B ^ half)) := by
          rw [hpow, mul_assoc]
  conv_rhs => rw [hdecomp]
  rw [Nat.add_mul_div_left _ _ hBip, mul_assoc, Nat.add_mul_mod_self_left]

private theorem countZerosAux_eq : ∀ (k len q : ℕ), len ≤ 2 ^ k →
    countZerosAux k len q = ((Finset.range len).filter (fun i => (q / B ^ i) % B = 0)).card
  | 0, len, q, hlen => by
      have h01 : len = 0 ∨ len = 1 := by omega
      rcases h01 with rfl | rfl
      · simp [countZerosAux]
      · simp only [countZerosAux, one_ne_zero, beq_iff_eq, ↓reduceIte, Finset.range_one,
          Finset.filter_singleton, pow_zero, Nat.div_one]
        split_ifs <;> simp
  | k + 1, len, q, hlen => by
      unfold countZerosAux
      dsimp only
      split_ifs with hle
      · exact countZerosAux_eq k len q hle
      · have hrem : len - 2 ^ k ≤ 2 ^ k := by
          rw [pow_succ] at hlen
          omega
        rw [powB2_eq k,
          countZerosAux_eq k (2 ^ k) (q % B ^ (2 ^ k)) le_rfl,
          countZerosAux_eq k (len - 2 ^ k) (q / B ^ (2 ^ k)) hrem]
        have hsplit : len = 2 ^ k + (len - 2 ^ k) := by omega
        conv_rhs => rw [hsplit, Finset.range_add]
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        · congr 1
          · congr 1
            refine Finset.filter_congr fun i hi => ?_
            rw [mod_pow_div_mod q (2 ^ k) i (Finset.mem_range.mp hi)]
          · rw [Finset.filter_map, Finset.card_map]
            congr 1
            refine Finset.filter_congr fun j _ => ?_
            simp only [Function.comp_apply, addLeftEmbedding_apply, Nat.div_div_eq_div_mul, ← pow_add]
        · exact Finset.disjoint_filter_filter (Finset.disjoint_range_addLeftEmbedding _ _)

private theorem eval_countZeros : countZerosAux 16 41406 Q = 122 := rfl

private theorem eval_41405 : (Q / powB 41405) % B = 0 := rfl

end OMA.P_oeis_a267826_R1_H1

theorem OMA.solution : OMA.R_oeis_a267826_R1.H1 := by
  refine ⟨?_, ?_⟩
  · have hset : {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} =
        (((Finset.range 41406).filter (fun i =>
          (OMA.P_oeis_a267826_R1_H1.Q / OMA.P_oeis_a267826_R1_H1.B ^ i) %
            OMA.P_oeis_a267826_R1_H1.B = 0) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hn, hnr⟩
        exact ⟨by omega, (OMA.P_oeis_a267826_R1_H1.not_rep_iff_digit_zero n hn).mp hnr⟩
      · rintro ⟨hn, hd⟩
        exact ⟨by omega, (OMA.P_oeis_a267826_R1_H1.not_rep_iff_digit_zero n (by omega)).mpr hd⟩
    rw [hset, Set.ncard_coe_finset, ← OMA.P_oeis_a267826_R1_H1.countZerosAux_eq 16 41406 _ (by omega)]
    exact OMA.P_oeis_a267826_R1_H1.eval_countZeros
  · have h41405 : (OMA.P_oeis_a267826_R1_H1.Q / OMA.P_oeis_a267826_R1_H1.B ^ 41405) %
        OMA.P_oeis_a267826_R1_H1.B = 0 := by
      rw [← OMA.P_oeis_a267826_R1_H1.powB_eq 41405 (by omega)]
      exact OMA.P_oeis_a267826_R1_H1.eval_41405
    exact (OMA.P_oeis_a267826_R1_H1.not_rep_iff_digit_zero 41405 le_rfl).mpr h41405
