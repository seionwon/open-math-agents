import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter Finset
open scoped Topology BigOperators

private lemma prob_pos (j : ℕ) : 0 < prob j := by
  unfold prob
  positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  have h1 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ']
  rw [h1]
  have h2 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma prob_lt_one (j : ℕ) : prob j < 1 :=
  lt_of_le_of_lt (prob_le_half j) (by norm_num)

private lemma mode_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hn : n = 0
  · subst hn
    exact Nat.div_eq_of_lt (by omega) |>.le
  · have hdiv : (n + 1) / 2 ^ (j + 1) ≤ (n + 1) / 2 := Nat.div_le_div_left h2 (by norm_num)
    omega

private lemma binMass_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binMass n p k := by
  unfold binMass
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma binMass_pos {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have h1 : 0 < 1 - p := by linarith
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  positivity

private lemma sum_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binMass n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  exact h.symm

private lemma binMass_le_one {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binMass n p k ≤ 1 := by
  by_cases hk : k ≤ n
  · rw [← sum_binMass n p]
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (f := fun m => binMass n p m) (fun m _ => binMass_nonneg hp0 hp1) hk'
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma cylinder_nonneg (n : ℕ) (k : ℕ → ℕ) (d : ℕ) :
    0 ≤ cylinder n prob k d := by
  unfold cylinder
  exact Finset.prod_nonneg fun j _ =>
    binMass_nonneg (le_of_lt (prob_pos j)) (le_of_lt (prob_lt_one j))

private lemma cylinder_pos (n d : ℕ) :
    0 < cylinder n prob (mode n) d := by
  unfold cylinder
  exact Finset.prod_pos fun j _ =>
    binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)

private lemma cylinder_antitone (n : ℕ) (k : ℕ → ℕ) :
    Antitone (cylinder n prob k) := by
  refine antitone_nat_of_succ_le fun d => ?_
  unfold cylinder
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ j ∈ Finset.range d, binMass n (prob j) (k j) := cylinder_nonneg n k d
  have h1 : binMass n (prob d) (k d) ≤ 1 :=
    binMass_le_one (le_of_lt (prob_pos d)) (le_of_lt (prob_lt_one d))
  nlinarith

private lemma modalMass_le_cylinder (n d : ℕ) :
    modalMass n ≤ cylinder n prob (mode n) d := by
  unfold modalMass pointMass
  refine ciInf_le ⟨0, ?_⟩ d
  rintro _ ⟨m, rfl⟩
  exact cylinder_nonneg n (mode n) m

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    nlinarith

private lemma bernoulli_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hkx : 0 ≤ (k : ℝ) * x := by positivity
    nlinarith

private lemma sum_prob_Ico_le (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, prob j ≤ (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hsum : ∑ j ∈ Finset.Ico a b, prob j =
        ∑ m ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ (a + 1 + m) := by
      refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_range]
        omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_Ico] at hj1 hj2
        omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨a + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        unfold prob
        congr 1
        omega
    rw [hsum]
    have hfac : ∑ m ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ (a + 1 + m) =
        (1 / 2 : ℝ) ^ (a + 1) * ∑ m ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add]
    rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (b - a) := by positivity
    have h1 : ((1 / 2 : ℝ) ^ (b - a) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (b - a)) := by
      ring
    rw [h1, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) a]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma half_cylinder_le_modalMass (n : ℕ) :
    (1 / 2 : ℝ) * cylinder n prob (mode n) (Nat.log 2 (n + 1) + 2) ≤ modalMass n := by
  set J2 := Nat.log 2 (n + 1) + 2
  unfold modalMass pointMass
  refine le_ciInf fun d => ?_
  by_cases hd : d ≤ J2
  · have hanti := cylinder_antitone n (mode n) hd
    have hpos := cylinder_nonneg n (mode n) J2
    linarith
  · push Not at hd
    have hsplit : cylinder n prob (mode n) d =
        cylinder n prob (mode n) J2 * ∏ j ∈ Finset.Ico J2 d, binMass n (prob j) (mode n j) := by
      unfold cylinder
      rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt hd)]
    rw [hsplit, mul_comm (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (cylinder_nonneg n (mode n) J2)
    have hmode0 : ∀ j ∈ Finset.Ico J2 d, mode n j = 0 := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      unfold mode
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have hle : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (j + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle)
    have hprod_eq : ∏ j ∈ Finset.Ico J2 d, binMass n (prob j) (mode n j) =
        (∏ j ∈ Finset.Ico J2 d, (1 - prob j)) ^ n := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hmode0 j hj]
      unfold binMass
      simp
    rw [hprod_eq]
    have htail1 : 1 - (1 / 2 : ℝ) ^ J2 ≤ ∏ j ∈ Finset.Ico J2 d, (1 - prob j) := by
      have h1 := one_sub_sum_le_prod (Finset.Ico J2 d) prob
        (fun j _ => le_of_lt (prob_pos j)) (fun j _ => le_of_lt (prob_lt_one j))
      have h2 := sum_prob_Ico_le J2 d
      linarith
    have hpow_le : (1 - (1 / 2 : ℝ) ^ J2) ^ n ≤ (∏ j ∈ Finset.Ico J2 d, (1 - prob j)) ^ n := by
      refine pow_le_pow_left₀ ?_ htail1 n
      have : (1 / 2 : ℝ) ^ J2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hbern : 1 - (n : ℝ) * (1 / 2 : ℝ) ^ J2 ≤ (1 - (1 / 2 : ℝ) ^ J2) ^ n :=
      bernoulli_sub (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) n
    have hbound : (n : ℝ) * (1 / 2 : ℝ) ^ J2 ≤ 1 / 2 := by
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have h2J : (2 * n : ℝ) ≤ (2 : ℝ) ^ J2 := by
        have hnat : 2 * n ≤ 2 ^ J2 := by
          have : 2 ^ J2 = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by
            show 2 ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1)
            rw [pow_succ']
          omega
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ J2 := by positivity
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith

private lemma modalMass_pos (n : ℕ) : 0 < modalMass n := by
  have h1 := half_cylinder_le_modalMass n
  have h2 := cylinder_pos n (Nat.log 2 (n + 1) + 2)
  linarith

private lemma binMass_ratio (n m : ℕ) (p : ℝ) (hm : m < n) :
    ((m + 1 : ℕ) : ℝ) * (1 - p) * binMass n p (m + 1) =
      ((n - m : ℕ) : ℝ) * p * binMass n p m := by
  unfold binMass
  have hchoose : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    have h := Nat.add_one_mul_choose_eq n m
    -- h : (n + 1) * n.choose m ... wait, let us use Nat.choose_succ_right_eq
    have h2 := Nat.choose_succ_right_eq n m
    linarith
  have hchooseR : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) =
      ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast hchoose
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  rw [hsub, pow_succ (1 - p), pow_succ p]
  have hcast : ((n - (m + 1) + 1 : ℕ) : ℝ) * (n.choose m : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) := by
    rw [← hsub]
    exact hchooseR.symm
  calc ((m + 1 : ℕ) : ℝ) * (1 - p) * (p ^ m * p * (1 - p) ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ))
      = (((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1)) * (1 - p)) := by ring
    _ = (((n - (m + 1) + 1 : ℕ) : ℝ) * (n.choose m : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1)) * (1 - p)) := by
          rw [← hcast]
    _ = ((n - (m + 1) + 1 : ℕ) : ℝ) * p * (p ^ m * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * (n.choose m : ℝ)) := by ring

private lemma binMass_le_mode {n k m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p) (hk2 : ((n + 1 : ℕ) : ℝ) * p < (k : ℝ) + 1)
    (hm : m ≤ n) :
    binMass n p m ≤ binMass n p k := by
  have hup : ∀ t, t < k → binMass n p t ≤ binMass n p (t + 1) := by
    intro t ht
    have htn : t < n := by
      have : (k : ℝ) < (n : ℝ) + 1 := by
        calc (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := hk1
          _ < ((n + 1 : ℕ) : ℝ) * 1 := by
              push_cast
              exact mul_lt_mul_of_pos_left hp1 (by positivity)
          _ = (n : ℝ) + 1 := by push_cast; ring
      have hkn : k ≤ n := by
        by_contra h
        push Not at h
        have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
        linarith
      omega
    have hr := binMass_ratio n t p htn
    have hcmp : ((t + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - t : ℕ) : ℝ) * p := by
      have ht1 : ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
      have hnt : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htn)
      rw [hnt]
      push_cast at hk1 ht1 ⊢
      nlinarith
    have hpos : 0 < ((t + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hbm := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1) (n := n) (k := t)
    nlinarith
  have hdown : ∀ t, k ≤ t → t < n → binMass n p (t + 1) ≤ binMass n p t := by
    intro t hkt htn
    have hr := binMass_ratio n t p htn
    have hcmp : ((n - t : ℕ) : ℝ) * p ≤ ((t + 1 : ℕ) : ℝ) * (1 - p) := by
      have ht1 : (k : ℝ) + 1 ≤ ((t + 1 : ℕ) : ℝ) := by
        push_cast
        exact_mod_cast Nat.succ_le_succ hkt
      have hnt : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htn)
      rw [hnt]
      push_cast at hk2 ht1 ⊢
      nlinarith
    have hpos : 0 < ((t + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hbm := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1) (n := n) (k := t)
    nlinarith
  rcases le_total m k with hmk | hkm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk hm
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : m + d < m + (d + 1) := by omega
      have ih' : binMass n p m ≤ binMass n p (m + d) := by
        have : ∀ s ≤ d, binMass n p m ≤ binMass n p (m + s) := by
          intro s hs
          induction s with
          | zero => simp
          | succ s ihs =>
            exact le_trans (ihs (by omega)) (hup (m + s) (by omega))
        exact this d le_rfl
      exact le_trans ih' (hup (m + d) h1)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hdown (k + d) (by omega) (by omega)) (ih (by omega))

private lemma sum_mul_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * binMass n p m = (n : ℝ) * p := by
  cases n with
  | zero => simp [binMass]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((m + 1 : ℕ) : ℝ) * binMass (n + 1) p (m + 1) =
          ((n + 1 : ℕ) : ℝ) * p * binMass n p m := by
      intro m _
      unfold binMass
      have hc : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
        linarith [Nat.add_one_mul_choose_eq n m]
      have hcR : ((m + 1 : ℕ) : ℝ) * ((n + 1).choose (m + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by exact_mod_cast hc
      have hsub : n + 1 - (m + 1) = n - m := by omega
      rw [hsub, pow_succ p]
      calc ((m + 1 : ℕ) : ℝ) * (p ^ m * p * (1 - p) ^ (n - m) * ((n + 1).choose (m + 1) : ℝ))
          = (((m + 1 : ℕ) : ℝ) * ((n + 1).choose (m + 1) : ℝ)) * (p ^ m * p * (1 - p) ^ (n - m)) := by ring
        _ = (((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ)) * (p ^ m * p * (1 - p) ^ (n - m)) := by rw [hcR]
        _ = ((n + 1 : ℕ) : ℝ) * p * (p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binMass, mul_one]

private lemma sum_mul_sub_one_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * ((m : ℝ) - 1) * binMass n p m =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp [binMass]
  | succ n =>
    cases n with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [binMass]
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, sub_self, mul_zero]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * binMass (n + 2) p (m + 2) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binMass n p m := by
        intro m _
        unfold binMass
        have hc1 : (m + 2) * (n + 2).choose (m + 2) = (n + 2) * (n + 1).choose (m + 1) := by
          linarith [Nat.add_one_mul_choose_eq (n + 1) (m + 1)]
        have hc2 : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
          linarith [Nat.add_one_mul_choose_eq n m]
        have hc : (m + 2) * (m + 1) * (n + 2).choose (m + 2) = (n + 2) * (n + 1) * n.choose m := by
          calc (m + 2) * (m + 1) * (n + 2).choose (m + 2)
              = (m + 1) * ((m + 2) * (n + 2).choose (m + 2)) := by ring
            _ = (m + 1) * ((n + 2) * (n + 1).choose (m + 1)) := by rw [hc1]
            _ = (n + 2) * ((m + 1) * (n + 1).choose (m + 1)) := by ring
            _ = (n + 2) * ((n + 1) * n.choose m) := by rw [hc2]
            _ = (n + 2) * (n + 1) * n.choose m := by ring
        have hcR : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((n + 2).choose (m + 2) : ℝ) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by exact_mod_cast hc
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hn1 : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        have hsub : n + 2 - (m + 2) = n - m := by omega
        rw [hm1, hn1, hsub, pow_add p m 2]
        calc ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              (p ^ m * p ^ 2 * (1 - p) ^ (n - m) * ((n + 2).choose (m + 2) : ℝ))
            = (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((n + 2).choose (m + 2) : ℝ)) *
                (p ^ m * p ^ 2 * (1 - p) ^ (n - m)) := by ring
          _ = (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ)) *
                (p ^ m * p ^ 2 * (1 - p) ^ (n - m)) := by rw [hcR]
          _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 *
                (p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binMass, mul_one]

private lemma binMass_variance (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
      (n : ℝ) * p * (1 - p) := by
  have h0 := sum_binMass n p
  have h1 := sum_mul_binMass n p
  have h2 := sum_mul_sub_one_binMass n p
  have hexp : ∀ m ∈ Finset.range (n + 1),
      ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
        (m : ℝ) * ((m : ℝ) - 1) * binMass n p m +
        (1 - 2 * (n : ℝ) * p) * ((m : ℝ) * binMass n p m) +
        ((n : ℝ) * p) ^ 2 * binMass n p m := by
    intro m _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h2, h1, h0]
  ring

private lemma binMass_mode_lower {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p) (hk2 : ((n + 1 : ℕ) : ℝ) * p < (k : ℝ) + 1) :
    3 / (4 * (4 * Real.sqrt ((n : ℝ) * p) + 3)) ≤ binMass n p k := by
  classical
  set R : ℝ := 2 * Real.sqrt ((n : ℝ) * p) + 1
  have hRpos : 0 < R := by positivity
  have hR2 : 4 * ((n : ℝ) * p) ≤ R ^ 2 := by
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    have hsq : Real.sqrt ((n : ℝ) * p) ^ 2 = (n : ℝ) * p := Real.sq_sqrt hnp
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * p)]
  set S_in := (Finset.range (n + 1)).filter (fun m : ℕ => |(m : ℝ) - (n : ℝ) * p| ≤ R)
  set S_out := (Finset.range (n + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - (n : ℝ) * p| ≤ R)
  have hsplit : ∑ m ∈ S_in, binMass n p m + ∑ m ∈ S_out, binMass n p m = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_binMass]
  have hout : ∑ m ∈ S_out, binMass n p m ≤ 1 / 4 := by
    have h1 : R ^ 2 * ∑ m ∈ S_out, binMass n p m ≤
        ∑ m ∈ S_out, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hgt : R < |(m : ℝ) - (n : ℝ) * p| := by
        simpa [S_out] using (Finset.mem_filter.mp hm).2
      have hsq : R ^ 2 ≤ ((m : ℝ) - (n : ℝ) * p) ^ 2 := by
        rw [← sq_abs ((m : ℝ) - (n : ℝ) * p)]
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (binMass_nonneg (le_of_lt hp0) (le_of_lt hp1))
    have h2 : ∑ m ∈ S_out, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m ≤
        ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro m _ _
      exact mul_nonneg (sq_nonneg _) (binMass_nonneg (le_of_lt hp0) (le_of_lt hp1))
    have h3 : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) * p := by
      have hnp0 : 0 ≤ (n : ℝ) * p := by positivity
      nlinarith
    rw [binMass_variance] at h2
    have h4 : R ^ 2 * ∑ m ∈ S_out, binMass n p m ≤ R ^ 2 * (1 / 4) := by linarith
    exact le_of_mul_le_mul_left h4 (sq_pos_of_pos hRpos)
  have hin : 3 / 4 ≤ ∑ m ∈ S_in, binMass n p m := by linarith
  have hcard : (S_in.card : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) * p) + 3 := by
    by_cases hne : S_in.Nonempty
    · let a := S_in.min' hne
      let b := S_in.max' hne
      have ha : a ∈ S_in := Finset.min'_mem S_in hne
      have hb : b ∈ S_in := Finset.max'_mem S_in hne
      have hab : a ≤ b := Finset.min'_le S_in b hb
      have hsub : S_in ⊆ Finset.Icc a b := by
        intro m hm
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S_in m hm, Finset.le_max' S_in m hm⟩
      have hcle : S_in.card ≤ b + 1 - a := by
        calc S_in.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
          _ = b + 1 - a := Nat.card_Icc a b
      have haR : |(a : ℝ) - (n : ℝ) * p| ≤ R := (Finset.mem_filter.mp ha).2
      have hbR : |(b : ℝ) - (n : ℝ) * p| ≤ R := (Finset.mem_filter.mp hb).2
      have hba : (b : ℝ) - (a : ℝ) ≤ 2 * R := by
        rw [abs_le] at haR hbR
        linarith
      have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hcleR : (S_in.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcle
      rw [hcast] at hcleR
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le : ∑ m ∈ S_in, binMass n p m ≤ (S_in.card : ℝ) * binMass n p k := by
    calc ∑ m ∈ S_in, binMass n p m
        ≤ ∑ _m ∈ S_in, binMass n p k := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmle : m ≤ n := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            omega
          exact binMass_le_mode hp0 hp1 hk1 hk2 hmle
      _ = (S_in.card : ℝ) * binMass n p k := by simp
  have hbm_nonneg : 0 ≤ binMass n p k := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1)
  have hdenom_pos : 0 < 4 * Real.sqrt ((n : ℝ) * p) + 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma binMass_mode_upper {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hk1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p) (_hk2 : ((n + 1 : ℕ) : ℝ) * p < (k : ℝ) + 1)
    (hk16 : 16 ≤ k) :
    binMass n p k ≤ 16 / Real.sqrt (k : ℝ) := by
  have hp1 : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  set r : ℕ := Nat.sqrt k / 4
  have hr_sq : 16 * r ^ 2 ≤ k := by
    have h1 : 4 * r ≤ Nat.sqrt k := Nat.mul_div_le (Nat.sqrt k) 4
    have h2 : (Nat.sqrt k) ^ 2 ≤ k := Nat.sqrt_le' k
    nlinarith
  have hr_le_k : 4 * r ≤ k := by
    have : 4 * r ≤ Nat.sqrt k := Nat.mul_div_le (Nat.sqrt k) 4
    have : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
    omega
  have hkr_le_n : k + r ≤ n := by
    have hk_le_half : (k : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      push_cast at hk1
      nlinarith
    have hkrR : (k : ℝ) + (r : ℝ) ≤ (n : ℝ) := by
      have : (4 * r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
      have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      linarith
    exact_mod_cast hkrR
  have hstep : ∀ t < r,
      (1 - 2 * (r : ℝ) / (k : ℝ)) * binMass n p (k + t) ≤ binMass n p (k + t + 1) := by
    intro t ht
    have htn : k + t < n := by omega
    have hr := binMass_ratio n (k + t) p htn
    have h1mp : 1 / 2 ≤ 1 - p := by linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_pos : 0 < ((k + t + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hnum_le : ((k + t + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p ≤ (r : ℝ) := by
      have ht1 : (t : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast ht
      push_cast at hk1 ⊢
      linarith
    have hden_ge : (k : ℝ) / 2 ≤ ((k + t + 1 : ℕ) : ℝ) * (1 - p) := by
      have hkt : (k : ℝ) ≤ ((k + t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + t + 1)
      nlinarith
    have hfrac : (((k + t + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) /
        (((k + t + 1 : ℕ) : ℝ) * (1 - p)) ≤ 2 * (r : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hkpos]
      nlinarith
    have hid : ((n - (k + t) : ℕ) : ℝ) * p =
        ((k + t + 1 : ℕ) : ℝ) * (1 - p) - (((k + t + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) := by
      rw [Nat.cast_sub (le_of_lt htn)]
      push_cast
      ring
    have hbm_nn : 0 ≤ binMass n p (k + t) := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1)
    have hmul : (1 - 2 * (r : ℝ) / (k : ℝ)) * (((k + t + 1 : ℕ) : ℝ) * (1 - p)) ≤
        ((n - (k + t) : ℕ) : ℝ) * p := by
      rw [hid]
      have : (((k + t + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) ≤
          (2 * (r : ℝ) / (k : ℝ)) * (((k + t + 1 : ℕ) : ℝ) * (1 - p)) := by
        rwa [div_le_iff₀ hden_pos] at hfrac
      linarith
    have hmul2 : (1 - 2 * (r : ℝ) / (k : ℝ)) * (((k + t + 1 : ℕ) : ℝ) * (1 - p)) * binMass n p (k + t) ≤
        ((n - (k + t) : ℕ) : ℝ) * p * binMass n p (k + t) :=
      mul_le_mul_of_nonneg_right hmul hbm_nn
    rw [← hr] at hmul2
    nlinarith
  have hratio_nn : 0 ≤ 1 - 2 * (r : ℝ) / (k : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 : 2 * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ k)
    rw [sub_nonneg, div_le_one hkpos]
    exact h1
  have hge_pow : ∀ s ≤ r,
      (1 - 2 * (r : ℝ) / (k : ℝ)) ^ s * binMass n p k ≤ binMass n p (k + s) := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := hstep s (by omega)
      have h2 := ih (by omega)
      have h3 : (1 - 2 * (r : ℝ) / (k : ℝ)) *
          ((1 - 2 * (r : ℝ) / (k : ℝ)) ^ s * binMass n p k) ≤
          (1 - 2 * (r : ℝ) / (k : ℝ)) * binMass n p (k + s) :=
        mul_le_mul_of_nonneg_left h2 hratio_nn
      calc (1 - 2 * (r : ℝ) / (k : ℝ)) ^ (s + 1) * binMass n p k
          = (1 - 2 * (r : ℝ) / (k : ℝ)) * ((1 - 2 * (r : ℝ) / (k : ℝ)) ^ s * binMass n p k) := by
            rw [pow_succ']; ring
        _ ≤ (1 - 2 * (r : ℝ) / (k : ℝ)) * binMass n p (k + s) := h3
        _ ≤ binMass n p (k + s + 1) := h1
  have hge_half : ∀ s ≤ r, (1 / 2 : ℝ) * binMass n p k ≤ binMass n p (k + s) := by
    intro s hs
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hx0 : 0 ≤ 2 * (r : ℝ) / (k : ℝ) := by positivity
    have hx1 : 2 * (r : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkpos]
      exact_mod_cast (by omega : 2 * r ≤ k)
    have hbern := bernoulli_sub hx0 hx1 s
    have h12 : (1 / 2 : ℝ) ≤ 1 - (s : ℝ) * (2 * (r : ℝ) / (k : ℝ)) := by
      have hrs : (s : ℝ) * (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
        nlinarith
      have h16 : 16 * (r : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hr_sq
      have hsr : (s : ℝ) * (2 * (r : ℝ) / (k : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hkpos]
        nlinarith
      linarith
    have hbm_nn : 0 ≤ binMass n p k := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1)
    exact le_trans (mul_le_mul_of_nonneg_right (le_trans h12 hbern) hbm_nn) (hge_pow s hs)
  have hsum : ((r + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * binMass n p k) ≤ 1 := by
    calc ((r + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * binMass n p k)
        = ∑ _s ∈ Finset.range (r + 1), (1 / 2 : ℝ) * binMass n p k := by simp
      _ ≤ ∑ s ∈ Finset.range (r + 1), binMass n p (k + s) := by
          refine Finset.sum_le_sum fun s hs => hge_half s (by simp only [Finset.mem_range] at hs; omega)
      _ = ∑ m ∈ Finset.Ico k (k + r + 1), binMass n p m := by
          refine Finset.sum_bij (fun s _ => k + s) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_range] at hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro s1 _ s2 _ h; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s _; rfl
      _ ≤ ∑ m ∈ Finset.range (n + 1), binMass n p m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => binMass_nonneg (le_of_lt hp0) (le_of_lt hp1))
          intro m hm
          simp only [Finset.mem_Ico] at hm
          exact Finset.mem_range.mpr (by omega)
      _ = 1 := sum_binMass n p
  have hsqrt_lt : Real.sqrt (k : ℝ) ≤ 8 * ((r + 1 : ℕ) : ℝ) := by
    have hsq1 : k < (Nat.sqrt k + 1) ^ 2 := Nat.lt_succ_sqrt' k
    have hsq2 : 4 ≤ Nat.sqrt k := by
      rw [Nat.le_sqrt]
      omega
    have hsq3 : Nat.sqrt k + 1 ≤ 8 * (r + 1) := by
      have : Nat.sqrt k < 4 * (r + 1) := by
        dsimp only [r]
        omega
      omega
    have hk_le : (k : ℝ) ≤ (8 * ((r + 1 : ℕ) : ℝ)) ^ 2 := by
      have hnat : k ≤ (8 * (r + 1)) ^ 2 := by nlinarith
      exact_mod_cast hnat
    calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((8 * ((r + 1 : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hk_le
      _ = 8 * ((r + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact Real.sqrt_pos.mpr this
  rw [le_div_iff₀ hsqrt_pos]
  have hbm_nn : 0 ≤ binMass n p k := binMass_nonneg (le_of_lt hp0) (le_of_lt hp1)
  nlinarith

private lemma mode_spec (n j : ℕ) :
    (mode n j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * prob j ∧
      ((n + 1 : ℕ) : ℝ) * prob j < (mode n j : ℝ) + 1 := by
  unfold mode prob
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ h2pos]
    have hnat : ((n + 1) / 2 ^ (j + 1)) * 2 ^ (j + 1) ≤ n + 1 := Nat.div_mul_le_self (n + 1) _
    exact_mod_cast hnat
  · rw [div_lt_iff₀ h2pos]
    have hnat : n + 1 < ((n + 1) / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) := by
      have := Nat.lt_div_mul_add (a := n + 1) (b := 2 ^ (j + 1)) (by positivity)
      linarith
    have hcast : ((n + 1 : ℕ) : ℝ) < (((n + 1) / 2 ^ (j + 1) + 1 : ℕ) : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hcast

private lemma sum_nat_succ (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma log_div_log_tendsto :
    Tendsto (fun n : ℕ => ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1 / Real.log 2) - 1 / Real.log (n : ℝ) ≤
        ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := by
      have : n < 2 ^ (Nat.log 2 (n + 1) + 1) := by omega
      exact_mod_cast this
    have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 (n + 1) : ℕ) + 1 : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (le_of_lt hltR)
      rw [Real.log_pow] at h1
      push_cast at h1 ⊢
      linarith
    rw [div_sub_div _ _ (ne_of_gt hlog2) (ne_of_gt hlogn), div_le_div_iff₀ (by positivity) hlogn]
    nlinarith
  have hhigh : ∀ᶠ n : ℕ in atTop,
      ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) ≤
        (1 / Real.log 2) + 1 / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hle2 : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ 2 * (n : ℝ) := by
      have : 2 ^ Nat.log 2 (n + 1) ≤ 2 * n := by omega
      exact_mod_cast this
    have hlog_le : ((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) + Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hle2
      rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at h1
      linarith
    have hdiv : ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) ≤
        (Real.log (n : ℝ) + Real.log 2) / (Real.log 2 * Real.log (n : ℝ)) := by
      rw [div_le_div_iff₀ hlogn (by positivity)]
      nlinarith
    have heq : (Real.log (n : ℝ) + Real.log 2) / (Real.log 2 * Real.log (n : ℝ)) =
        1 / Real.log 2 + 1 / Real.log (n : ℝ) := by
      field_simp
    linarith
  have hinv0 : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have htlow : Tendsto (fun n : ℕ => (1 / Real.log 2) - 1 / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    simpa using tendsto_const_nhds.sub hinv0
  have hthigh : Tendsto (fun n : ℕ => (1 / Real.log 2) + 1 / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    simpa using tendsto_const_nhds.add hinv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlow hthigh hlow hhigh

theorem OMA.solution : OMA.R_mo_190458_R1.H3 := by
  refine ⟨modalMass_pos, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := log_div_log_tendsto
  have hinv0 : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hinv20 : Tendsto (fun n : ℕ => 1 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_inf
    exact tendsto_const_nhds.div_atTop hsq
  -- Lower bound for log (modalMass n) / (log n)^2
  let lowSeq : ℕ → ℝ := fun n =>
    let M : ℝ := ((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ);
    let x : ℝ := M / Real.log (n : ℝ);
    (-(1 / 2) * x) + (1 / 4) * x * ((M + 1) / Real.log (n : ℝ)) * Real.log 2
      - Real.log 32 * x / Real.log (n : ℝ) - Real.log 2 / (Real.log (n : ℝ)) ^ 2
  let highSeq : ℕ → ℝ := fun n =>
    let M : ℝ := ((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ);
    let x : ℝ := M / Real.log (n : ℝ);
    (-(1 / 2) * x) + (1 / 4) * x * ((M + 1) / Real.log (n : ℝ)) * Real.log 2
      + Real.log 32 * x / Real.log (n : ℝ)
  have hlow_le : ∀ᶠ n : ℕ in atTop,
      lowSeq n ≤ Real.log (modalMass n) / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    set J2 := Nat.log 2 (n + 1) + 2
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 := half_cylinder_le_modalMass n
    have hcyl_pos : 0 < cylinder n prob (mode n) J2 := cylinder_pos n J2
    have hlog_ge : Real.log (1 / 2 : ℝ) + Real.log (cylinder n prob (mode n) J2) ≤
        Real.log (modalMass n) := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hcyl_pos)]
      exact Real.log_le_log (by positivity) h1
    have hcyl_log : Real.log (cylinder n prob (mode n) J2) =
        ∑ j ∈ Finset.range J2, Real.log (binMass n (prob j) (mode n j)) := by
      unfold cylinder
      rw [Real.log_prod fun j _ => ne_of_gt (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))]
    have hterm_ge : ∀ j ∈ Finset.range J2,
        -Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) ≤
          Real.log (binMass n (prob j) (mode n j)) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hms := mode_spec n j
      have hbm := binMass_mode_lower (prob_pos j) (prob_lt_one j) hms.1 hms.2
      have hnp_ge : (1 / 8 : ℝ) ≤ (n : ℝ) * prob j := by
        unfold prob
        have h2L : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
        have hj1 : j + 1 ≤ Nat.log 2 (n + 1) + 2 := by omega
        have h2j : 2 ^ (j + 1) ≤ 8 * n := by
          have hpow : 2 ^ (j + 1) ≤ 2 ^ (Nat.log 2 (n + 1) + 2) :=
            Nat.pow_le_pow_right (by norm_num) hj1
          have hexp : 2 ^ (Nat.log 2 (n + 1) + 2) = 4 * 2 ^ Nat.log 2 (n + 1) := by
            rw [pow_add]; ring
          omega
        have h2jR : (2 : ℝ) ^ (j + 1) ≤ 8 * (n : ℝ) := by exact_mod_cast h2j
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt ((n : ℝ) * prob j) := by
        calc (1 / 4 : ℝ) = Real.sqrt (1 / 16 : ℝ) := by norm_num
          _ ≤ Real.sqrt ((n : ℝ) * prob j) := Real.sqrt_le_sqrt (by linarith)
      have hbm2 : 1 / (32 * Real.sqrt ((n : ℝ) * prob j)) ≤ binMass n (prob j) (mode n j) := by
        refine le_trans ?_ hbm
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hlog1 : Real.log (1 / (32 * Real.sqrt ((n : ℝ) * prob j))) ≤
          Real.log (binMass n (prob j) (mode n j)) :=
        Real.log_le_log (by positivity) hbm2
      have hnp_pos : 0 < (n : ℝ) * prob j := by linarith
      have hlog_eq : Real.log (1 / (32 * Real.sqrt ((n : ℝ) * prob j))) =
          -Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hnp_pos)),
          Real.log_sqrt (le_of_lt hnp_pos),
          Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (ne_of_gt (prob_pos j))]
        unfold prob
        rw [one_div, inv_pow, Real.log_inv, Real.log_pow]
        push_cast
        ring
      linarith
    have hsum_ge : ∑ j ∈ Finset.range J2,
        (-Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2)) ≤
        Real.log (cylinder n prob (mode n) J2) := by
      rw [hcyl_log]
      exact Finset.sum_le_sum hterm_ge
    have hsum_eval : ∑ j ∈ Finset.range J2,
        (-Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2)) =
        -(J2 : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (J2 : ℝ) * Real.log (n : ℝ) +
          (1 / 4 : ℝ) * (J2 : ℝ) * ((J2 : ℝ) + 1) * Real.log 2 := by
      have hsub : ∀ j ∈ Finset.range J2,
          -Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) =
            (-Real.log 32 - (1 / 2 : ℝ) * Real.log (n : ℝ)) +
              ((1 / 2 : ℝ) * Real.log 2) * ((j : ℝ) + 1) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, sum_nat_succ]
      ring
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have htotal : -(J2 : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (J2 : ℝ) * Real.log (n : ℝ) +
        (1 / 4 : ℝ) * (J2 : ℝ) * ((J2 : ℝ) + 1) * Real.log 2 - Real.log 2 ≤
        Real.log (modalMass n) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right htotal (sq_nonneg (Real.log (n : ℝ)))
    have hlow_eq : lowSeq n =
        (-(J2 : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (J2 : ℝ) * Real.log (n : ℝ) +
          (1 / 4 : ℝ) * (J2 : ℝ) * ((J2 : ℝ) + 1) * Real.log 2 - Real.log 2) /
          (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [lowSeq]
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn
      field_simp [hne]
      ring
    linarith
  -- Upper bound for log (modalMass n) / (log n)^2
  have hhigh_ge : ∀ᶠ n : ℕ in atTop,
      Real.log (modalMass n) / (Real.log (n : ℝ)) ^ 2 ≤ highSeq n := by
    filter_upwards [Filter.eventually_ge_atTop 64] with n hn
    set Jhi := Nat.log 2 (n + 1) - 5
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hLge : 6 ≤ Nat.log 2 (n + 1) := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      norm_num
      omega
    have hle_cyl : modalMass n ≤ cylinder n prob (mode n) Jhi := modalMass_le_cylinder n Jhi
    have hlog_le : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) Jhi) :=
      Real.log_le_log (modalMass_pos n) hle_cyl
    have hcyl_log : Real.log (cylinder n prob (mode n) Jhi) =
        ∑ j ∈ Finset.range Jhi, Real.log (binMass n (prob j) (mode n j)) := by
      unfold cylinder
      rw [Real.log_prod fun j _ => ne_of_gt (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))]
    have hterm_le : ∀ j ∈ Finset.range Jhi,
        Real.log (binMass n (prob j) (mode n j)) ≤
          Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hk16 : 16 ≤ mode n j := by
        unfold mode
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have h2L : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
        have hj4 : j + 5 ≤ Nat.log 2 (n + 1) := by omega
        have hpow : 16 * 2 ^ (j + 1) = 2 ^ (j + 5) := by
          have : (16 : ℕ) = 2 ^ 4 := by norm_num
          rw [this, ← pow_add]
          congr 1
          omega
        rw [hpow]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hj4) h2L
      have hms := mode_spec n j
      have hbm := binMass_mode_upper (prob_pos j) (prob_le_half j) hms.1 hms.2 hk16
      have hnp_le : (n : ℝ) * prob j ≤ 2 * (mode n j : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) * prob j < (mode n j : ℝ) + 1 := hms.2
        have h2 : (n : ℝ) * prob j ≤ ((n + 1 : ℕ) : ℝ) * prob j := by
          push_cast
          nlinarith [prob_pos j]
        have h16R : (16 : ℝ) ≤ (mode n j : ℝ) := by exact_mod_cast hk16
        linarith
      have hsqrt_le : Real.sqrt ((n : ℝ) * prob j) ≤ 2 * Real.sqrt (mode n j : ℝ) := by
        calc Real.sqrt ((n : ℝ) * prob j) ≤ Real.sqrt (4 * (mode n j : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 4 * Real.sqrt (mode n j : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (mode n j : ℝ) := by norm_num
      have hnp_pos : 0 < (n : ℝ) * prob j := mul_pos (by exact_mod_cast (by omega : 0 < n)) (prob_pos j)
      have hbm2 : binMass n (prob j) (mode n j) ≤ 32 / Real.sqrt ((n : ℝ) * prob j) := by
        refine le_trans hbm ?_
        have hkpos : (0 : ℝ) < (mode n j : ℝ) := by exact_mod_cast (by omega : 0 < mode n j)
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hkpos) (Real.sqrt_pos.mpr hnp_pos)]
        linarith
      have hlog1 : Real.log (binMass n (prob j) (mode n j)) ≤
          Real.log (32 / Real.sqrt ((n : ℝ) * prob j)) :=
        Real.log_le_log (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)) hbm2
      have hlog_eq : Real.log (32 / Real.sqrt ((n : ℝ) * prob j)) =
          Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) := by
        rw [Real.log_div (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hnp_pos)),
          Real.log_sqrt (le_of_lt hnp_pos),
          Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (ne_of_gt (prob_pos j))]
        unfold prob
        rw [one_div, inv_pow, Real.log_inv, Real.log_pow]
        push_cast
        ring
      linarith
    have hsum_le : Real.log (cylinder n prob (mode n) Jhi) ≤
        ∑ j ∈ Finset.range Jhi,
          (Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2)) := by
      rw [hcyl_log]
      exact Finset.sum_le_sum hterm_le
    have hsum_eval : ∑ j ∈ Finset.range Jhi,
        (Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2)) =
        (Jhi : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (Jhi : ℝ) * Real.log (n : ℝ) +
          (1 / 4 : ℝ) * (Jhi : ℝ) * ((Jhi : ℝ) + 1) * Real.log 2 := by
      have hsub : ∀ j ∈ Finset.range Jhi,
          Real.log 32 - (1 / 2 : ℝ) * (Real.log (n : ℝ) - ((j : ℝ) + 1) * Real.log 2) =
            (Real.log 32 - (1 / 2 : ℝ) * Real.log (n : ℝ)) +
              ((1 / 2 : ℝ) * Real.log 2) * ((j : ℝ) + 1) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, sum_nat_succ]
      ring
    have htotal : Real.log (modalMass n) ≤
        (Jhi : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (Jhi : ℝ) * Real.log (n : ℝ) +
          (1 / 4 : ℝ) * (Jhi : ℝ) * ((Jhi : ℝ) + 1) * Real.log 2 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right htotal (sq_nonneg (Real.log (n : ℝ)))
    have hhigh_eq : highSeq n =
        ((Jhi : ℝ) * Real.log 32 - (1 / 2 : ℝ) * (Jhi : ℝ) * Real.log (n : ℝ) +
          (1 / 4 : ℝ) * (Jhi : ℝ) * ((Jhi : ℝ) + 1) * Real.log 2) /
          (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [highSeq]
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn
      field_simp [hne]
      ring
    linarith
  -- Limits of lowSeq and highSeq
  have hM_plus : Tendsto (fun n : ℕ => ((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    have heq : (fun n : ℕ => ((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ)) =
        fun n => ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) + 2 * (1 / Real.log (n : ℝ)) := by
      funext n
      push_cast
      ring
    rw [heq]
    simpa using hL.add (tendsto_const_nhds.mul hinv0)
  have hM_plus3 : Tendsto (fun n : ℕ => (((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) + 1) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    have heq : (fun n : ℕ => (((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) + 1) / Real.log (n : ℝ)) =
        fun n => ((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by
      funext n
      ring
    rw [heq]
    simpa using hM_plus.add hinv0
  have hM_minus : Tendsto (fun n : ℕ => ((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    have hev : (fun n : ℕ => ((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ)) =ᶠ[atTop]
        fun n => ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) - 5 * (1 / Real.log (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 64] with n hn
      have hLge : 5 ≤ Nat.log 2 (n + 1) := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
        norm_num
        omega
      rw [Nat.cast_sub hLge]
      push_cast
      ring
    refine Tendsto.congr' hev.symm ?_
    simpa using hL.sub (tendsto_const_nhds.mul hinv0)
  have hM_minus4 : Tendsto (fun n : ℕ => (((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) + 1) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    have heq : (fun n : ℕ => (((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) + 1) / Real.log (n : ℝ)) =
        fun n => ((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by
      funext n
      ring
    rw [heq]
    simpa using hM_minus.add hinv0
  have hlim_val :
      -(1 / 2 : ℝ) * (1 / Real.log 2) +
        (1 / 4 : ℝ) * (1 / Real.log 2) * (1 / Real.log 2) * Real.log 2 =
        -(1 / (4 * Real.log 2)) := by
    have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp [hne]
    ring
  have htlow : Tendsto lowSeq atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    rw [← hlim_val]
    have h1 := ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hM_plus).add
      ((((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hM_plus).mul hM_plus3).mul (tendsto_const_nhds (x := Real.log 2)))
    have h2 : Tendsto (fun n : ℕ =>
        Real.log 32 * (((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ =>
          Real.log 32 * (((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ)) =
          fun n => Real.log 32 * (((Nat.log 2 (n + 1) + 2 : ℕ) : ℝ) / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := by
        funext n; ring
      rw [heq]
      simpa using ((tendsto_const_nhds.mul hM_plus).mul hinv0)
    have h3 : Tendsto (fun n : ℕ => Real.log 2 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => Real.log 2 / (Real.log (n : ℝ)) ^ 2) =
          fun n : ℕ => Real.log 2 * (1 / (Real.log (n : ℝ)) ^ 2) := by
        funext n; ring
      rw [heq]
      simpa using tendsto_const_nhds.mul hinv20
    simpa [lowSeq] using (h1.sub h2).sub h3
  have hthigh : Tendsto highSeq atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    rw [← hlim_val]
    have h1 := ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hM_minus).add
      ((((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hM_minus).mul hM_minus4).mul (tendsto_const_nhds (x := Real.log 2)))
    have h2 : Tendsto (fun n : ℕ =>
        Real.log 32 * (((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ =>
          Real.log 32 * (((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ)) =
          fun n => Real.log 32 * (((Nat.log 2 (n + 1) - 5 : ℕ) : ℝ) / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := by
        funext n; ring
      rw [heq]
      simpa using ((tendsto_const_nhds.mul hM_minus).mul hinv0)
    simpa [highSeq] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlow hthigh hlow_le hhigh_ge
