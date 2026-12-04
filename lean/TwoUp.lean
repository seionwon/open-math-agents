import Mathlib

/-!
# OEIS A354255: Even numbers in A090252 in order of appearance

Source: https://oeis.org/A354255
Credit: Sudharsan Rajendiran

A090252 (the Two-Up sequence, offset 1) is defined by: `b(n)` is the least positive number not
already used that is coprime to the previous `floor(n/2)` terms. A354255 lists its even terms.
N. J. A. Sloane conjectured (May 22 2022) that the indices of the even numbers in A090252 are
precisely the numbers A083329(m) = `3 * 2^(m-1) - 1`, `m ≥ 1`, i.e. `2, 5, 11, 23, 47, ...`.

Conventions: `terms k` is the list `[b(1), ..., b(k)]` in index order, built greedily; `b n` is the
`n`-th entry (offset 1). The conjecture is stated as: for every `n ≥ 1`, `b n` is even iff
`n = 3 * 2^(m-1) - 1` for some `m ≥ 1`.
-/

namespace OMA.S_oeis_a354255

/-- The next term after the prefix `L = [b(1), ..., b(k)]`: the least positive number not in `L`
coprime to the last `floor((k+1)/2)` entries of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x}

/-- `terms k = [b(1), ..., b(k)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A090252(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

end OMA.S_oeis_a354255

namespace TwoUp
open OMA.S_oeis_a354255

noncomputable def val (i : ℕ) := OMA.S_oeis_a354255.next (terms i)

lemma terms_map (n : ℕ) : terms n = (List.range n).map val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.range_succ, List.map_append, ← ih]; rfl

lemma length_terms (n : ℕ) : (terms n).length = n := by simp [terms_map]

lemma val_b (i : ℕ) : b (i+1) = val i := by
  simp only [b, terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [length_terms]),
    length_terms, Nat.sub_self]
  rfl

lemma prior {n x : ℕ} : x ∈ terms n ↔ ∃ i < n, val i = x := by
  simp [terms_map]

lemma recent {n x : ℕ} : x ∈ (terms n).drop (n/2) ↔ ∃ i, n/2 ≤ i ∧ i < n ∧ val i=x := by
  rw [terms_map, List.mem_drop_iff_getElem]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨n/2+j,by omega,by omega,e⟩
  · rintro ⟨i,lo,hi,e⟩
    exact ⟨i-n/2,by omega,by simpa only [Nat.add_sub_of_le lo] using e⟩

lemma least_on_list (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length-(L.length+1)/2), Nat.Coprime m x} (OMA.S_oeis_a354255.next L) := by
  classical
  let M := L.toFinset.sup id
  obtain ⟨p,lp,hp⟩ := Nat.exists_infinite_primes (M+1)
  have bound (x) (hx : x ∈ L) : x ≤ M := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hx)
  have exists_ : ∃ m : ℕ, 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length-(L.length+1)/2), Nat.Coprime m x := by
    refine ⟨p,hp.pos,fun hpL => ?_,?_⟩
    · have := bound p hpL
      omega
    · intro x hx
      have hx' := List.mem_of_mem_drop hx
      apply hp.coprime_iff_not_dvd.mpr
      intro divides
      have := Nat.le_of_dvd (pos x hx') divides
      have := bound x hx'
      omega
  exact ⟨Nat.sInf_mem exists_,fun _ h => Nat.sInf_le h⟩

lemma terms_pos (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp only [List.mem_singleton] at hx
      exact hx ▸ (least_on_list (terms n) ih).1.1

def Eligible (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i < n, val i ≠ m) ∧ ∀ i, n/2 ≤ i → i < n → Nat.Coprime m (val i)

lemma val_least (n : ℕ) : IsLeast {m : ℕ | Eligible n m} (val n) := by
  have h := least_on_list (terms n) (terms_pos n)
  have eq : n-(n+1)/2=n/2 := by omega
  simp only [length_terms,eq] at h
  have conv (m : ℕ) : (0 < m ∧ m ∉ terms n ∧ ∀ x ∈ (terms n).drop (n/2), Nat.Coprime m x) ↔ Eligible n m := by
    constructor
    · rintro ⟨hm,fresh,cop⟩
      exact ⟨hm,fun i hi e => fresh (prior.mpr ⟨i,hi,e⟩),
        fun i lo hi => cop _ (recent.mpr ⟨i,lo,hi,rfl⟩)⟩
    · rintro ⟨hm,fresh,cop⟩
      refine ⟨hm,fun mem => ?_,fun x mem => ?_⟩
      · obtain ⟨i,hi,e⟩ := prior.mp mem
        exact fresh i hi e
      · obtain ⟨i,lo,hi,rfl⟩ := recent.mp mem
        exact cop i lo hi
  exact ⟨(conv _).mp h.1,fun m hm => h.2 ((conv m).mpr hm)⟩

lemma val_injective : Function.Injective val := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact ((val_least j).1.2.1 i h e).elim
  · exact h
  · exact ((val_least i).1.2.1 j h e.symm).elim

/-- Equal prime factors cannot reappear while the earlier term remains in the window. -/
theorem separated {p i j : ℕ} (hp : p.Prime) (hij : i < j)
    (hpi : p ∣ val i) (hpj : p ∣ val j) : 2*i+2 ≤ j := by
  by_contra! hj
  have cop := (val_least j).1.2.2 i (by omega) hij
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpj,hpi⟩) cop

noncomputable def hits (p n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => p ∣ val i)

/-- After the first n terms, a multiple of p returns within a bounded interval. -/
theorem next_hit {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ j, n ≤ j ∧ j < 2*n+p^((hits p n).card+1) ∧ p ∣ val j := by
  classical
  let r := (hits p n).card
  let powers := (Finset.Icc 1 (r+1)).image (p ^ ·)
  let used := (hits p n).image val
  have many : used.card < powers.card := by
    dsimp only [used,powers]
    rw [Finset.card_image_of_injective _ val_injective,
      Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le),Nat.card_Icc]
    dsimp [r]
    omega
  obtain ⟨q,hq,hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card many
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨elo,ehi⟩ := Finset.mem_Icc.mp he
  let q := p^e
  have hqpos : 0 < q := pow_pos hp.pos _
  have pd : p ∣ q := dvd_pow_self p (by omega : e ≠ 0)
  have qbound : q ≤ p^(r+1) := Nat.pow_le_pow_right hp.pos ehi
  by_contra! absent
  have avoid (i : ℕ) (hi : n ≤ i) (lim : i < 2*n+q) : ¬p ∣ val i :=
    absent i hi (by change i < 2*n+p^(r+1); omega)
  have small (j : ℕ) (hj : j ∈ Finset.Ico (2*n) (2*n+q)) :
      val j ∈ Finset.Ico 1 q := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
    have neq (i : ℕ) (hij : i < j) : val i ≠ q := by
      intro eq
      have di : p ∣ val i := eq ▸ pd
      by_cases hin : i < n
      · apply hfresh
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,di⟩,eq⟩
      · exact avoid i (by omega) (by omega) di
    have elig : Eligible j q := ⟨hqpos,neq,by
      intro i il ij
      exact (hp.coprime_iff_not_dvd.mpr (avoid i (by omega) (by omega))).pow_left e⟩
    have le := (val_least j).2 elig
    have ne : val j ≠ q := fun eq => avoid j (by omega) hi (eq ▸ pd)
    exact Finset.mem_Ico.mpr ⟨(val_least j).1.1,lt_of_le_of_ne le ne⟩
  have sub : (Finset.Ico (2*n) (2*n+q)).image val ⊆ Finset.Ico 1 q := by
    rintro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact small j hj
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ val_injective,Nat.card_Ico,Nat.card_Ico] at count
  omega

theorem infinitely_often {p : ℕ} (hp : p.Prime) :
    Set.Infinite {n : ℕ | 0 < n ∧ p ∣ b n} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨j,hj,_,hit⟩ := next_hit hp n
  exact ⟨j+1,⟨by omega,by rwa [val_b]⟩,by omega⟩

/-- One-based position of the (k+1)-st even entry. -/
noncomputable def evenPos (k : ℕ) := Nat.nth (fun i => 2 ∣ val i) k + 1

lemma rank_bounds (k : ℕ) :
    2^k ≤ evenPos k ∧ evenPos k ≤ (k+1)*2^(k+1) := by
  classical
  let P (i : ℕ) := 2 ∣ val i
  let E := Nat.nth P
  have inf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨j,lo,_,hj⟩ := next_hit Nat.prime_two (n+1)
    exact ⟨j,hj,by omega⟩
  have upper (n : ℕ) : E (Nat.count P n) < 2*n+2^(Nat.count P n+1) := by
    obtain ⟨j,lo,hi,hj⟩ := next_hit Nat.prime_two n
    have card : (hits 2 n).card = Nat.count P n := (Nat.count_eq_card_filter_range P n).symm
    simp only [card] at hi
    apply lt_of_le_of_lt _ hi
    change Nat.nth P (Nat.count P n) ≤ j
    rw [Nat.nth_count_eq_sInf]
    exact Nat.sInf_le ⟨hj,lo⟩
  have base : E 0 < 2 := by simpa using upper 0
  have lower_step (k : ℕ) : 2*E k+2 ≤ E (k+1) :=
    separated Nat.prime_two (Nat.nth_strictMono inf (Nat.lt_succ_self k))
      (Nat.nth_mem_of_infinite inf k) (Nat.nth_mem_of_infinite inf (k+1))
  have upper_step (k : ℕ) : E (k+1) < 2*(E k+1)+2^(k+2) := by
    have eq := Nat.count_nth_succ_of_infinite inf k
    simpa only [E,eq] using upper (E k+1)
  change 2^k ≤ E k+1 ∧ E k+1 ≤ (k+1)*2^(k+1)
  induction k with
  | zero => simp only [pow_zero,zero_add,pow_one,one_mul]; omega
  | succ k ih =>
    have lo := lower_step k
    have hi := upper_step k
    constructor
    · rw [pow_succ]
      omega
    · calc
        E (k+1)+1 ≤ 2*(E k+1)+2^(k+2) := hi
        _ ≤ 2*((k+1)*2^(k+1))+2^(k+2) := by gcongr; exact ih.2
        _ = _ := by ring

open Filter Topology

/-- The logarithm of the position grows by log 2 per even entry, on average. -/
theorem log_rank :
    Tendsto (fun k : ℕ => Real.log (evenPos k) / ((k:ℝ)+1)) atTop (𝓝 (Real.log 2)) := by
  have lower : Tendsto (fun k : ℕ => (k:ℝ)/((k:ℝ)+1)*Real.log 2) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_natCast_div_add_atTop (1:ℝ)).mul_const (Real.log 2)
  have plus : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun k : ℕ => Real.log ((k:ℝ)+1)/((k:ℝ)+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp plus
  have upper : Tendsto (fun k : ℕ => Real.log ((k:ℝ)+1)/((k:ℝ)+1) + Real.log 2) atTop
      (𝓝 (Real.log 2)) := by simpa using small.add_const (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro k
    dsimp only
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity),← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (rank_bounds k).1)
  · intro k
    dsimp only
    have er : 0 < (evenPos k : ℝ) := by
      exact_mod_cast (show 0 < evenPos k from (by dsimp [evenPos]; omega))
    have up : (evenPos k : ℝ) ≤ ((k:ℝ)+1)*(2:ℝ)^(k+1) := by exact_mod_cast (rank_bounds k).2
    have bound := Real.log_le_log er up
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at bound
    calc
      _ ≤ (Real.log ((k:ℝ)+1)+((k:ℝ)+1)*Real.log 2)/((k:ℝ)+1) :=
        (div_le_div_iff_of_pos_right (by positivity)).mpr bound
      _ = _ := by field_simp

noncomputable def evenCount (n : ℕ) := Nat.count (fun i => 2 ∣ val i) n

/-- Count of even entries in the first N terms is asymptotic to log N / log 2. -/
theorem even_count_asymptotic :
    Tendsto (fun n : ℕ => (evenCount n : ℝ)/Real.log n) atTop (𝓝 (1/Real.log 2)) := by
  classical
  let P (i : ℕ) := 2 ∣ val i
  have inf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨j,lo,_,hj⟩ := next_hit Nat.prime_two (n+1)
    exact ⟨j,hj,by omega⟩
  have grow : Tendsto evenCount atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    refine ⟨Nat.nth P k,fun n hn => ?_⟩
    simpa only [evenCount,Nat.count_nth_of_infinite inf k] using Nat.count_monotone P hn
  have positive : ∀ᶠ n in atTop, 0 < evenCount n := grow.eventually_ge_atTop 1
  have below := log_rank.comp ((tendsto_sub_atTop_nat 1).comp grow)
  have lower : Tendsto (fun n : ℕ => Real.log (evenPos (evenCount n - 1))/(evenCount n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    apply below.congr'
    filter_upwards [positive] with n hn
    dsimp [Function.comp_def]
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
  have ratio : Tendsto (fun k : ℕ => ((k:ℝ)+1)/k) atTop (𝓝 (1:ℝ)) := by
    simpa only [inv_one,inv_div] using (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero
  have upper : Tendsto (fun n : ℕ => Real.log (evenPos (evenCount n))/(evenCount n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    have h := (log_rank.mul ratio).comp grow
    rw [mul_one] at h
    apply h.congr
    intro n
    dsimp [Function.comp_def]
    field_simp
  have center : Tendsto (fun n : ℕ => Real.log n/(evenCount n : ℝ)) atTop (𝓝 (Real.log 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    · filter_upwards [positive] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.log_le_log (by dsimp [evenPos]; positivity)
      have bound := Nat.nth_lt_of_lt_count (p:=P) (n:=n) (k:=evenCount n-1)
        (by change evenCount n - 1 < evenCount n; omega)
      exact_mod_cast (show evenPos (evenCount n-1) ≤ n from bound)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.log_le_log (by exact_mod_cast (show 0 < n from hn))
      have bound := Nat.le_nth_count (p:=P) inf n
      exact_mod_cast (show n ≤ evenPos (evenCount n) from bound.trans (Nat.le_succ _))
  simpa only [one_div,inv_div] using center.inv₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

end TwoUp
#print axioms TwoUp.next_hit
#print axioms TwoUp.infinitely_often
#print axioms TwoUp.rank_bounds
#print axioms TwoUp.even_count_asymptotic

namespace TwoUp

lemma val_zero : val 0 = 1 := by
  apply Nat.le_antisymm _ (val_least 0).1.1
  exact (val_least 0).2 (by simp [Eligible])

lemma even_indices_infinite : (Set.ofPred (fun i => 2 ∣ val i)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨j,lo,_,hj⟩ := next_hit Nat.prime_two (n+1)
  exact ⟨j,hj,by omega⟩

lemma evenPos_zero : evenPos 0 = 2 := by
  obtain ⟨_,upper⟩ := rank_bounds 0
  simp only [zero_add,pow_one,one_mul] at upper
  have hit := Nat.nth_mem_of_infinite even_indices_infinite 0
  have notZero : Nat.nth (fun i => 2 ∣ val i) 0 ≠ 0 := by
    intro he
    change 2 ∣ val (Nat.nth (fun i => 2 ∣ val i) 0) at hit
    rw [he,val_zero] at hit
    norm_num at hit
  unfold evenPos at *
  omega

lemma evenPos_step (k : ℕ) : 2 * (evenPos k + 1) ≤ evenPos (k+1) + 1 := by
  have h := separated Nat.prime_two (Nat.nth_strictMono even_indices_infinite (Nat.lt_succ_self k))
      (Nat.nth_mem_of_infinite even_indices_infinite k) (Nat.nth_mem_of_infinite even_indices_infinite (k+1))
  change 2*Nat.nth (fun i => 2 ∣ val i) k+2 ≤ Nat.nth (fun i => 2 ∣ val i) (k+1) at h
  unfold evenPos
  omega

/-- A single delayed return propagates through every subsequent rank. -/
theorem delay_persists (k t : ℕ) : (evenPos k+1)*2^t ≤ evenPos (k+t)+1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simpa only [pow_succ,mul_assoc,Nat.add_succ] using
      (calc
        (evenPos k+1)*(2^t*2) = 2*((evenPos k+1)*2^t) := by ring
        _ ≤ 2*(evenPos (k+t)+1) := by omega
        _ ≤ evenPos ((k+t)+1)+1 := evenPos_step (k+t))

theorem sharp_rank_lower (k : ℕ) : 3*2^k ≤ evenPos k+1 := by
  simpa [evenPos_zero] using delay_persists 0 k

/-- Matching the lower bound to arbitrarily small relative error along arbitrarily late ranks
already gives exact equality at every rank. -/
theorem exact_iff_sparse_approximation :
    (∀ k, evenPos k + 1 = 3*2^k) ↔
    (∀ d K : ℕ, 0 < d → ∃ j ≥ K, d*(evenPos j+1) < (3*d+1)*2^j) := by
  constructor
  · intro hEq d K hd
    refine ⟨K,le_rfl,?_⟩
    rw [hEq]
    have h : 0 < 2^K := by positivity
    nlinarith only [h]
  · intro approximation k
    apply Nat.le_antisymm _ (sharp_rank_lower k)
    by_contra! late
    obtain ⟨j,hj,hupper⟩ := approximation (2^k) k (by positivity)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
    have propagate := delay_persists k t
    have integerGap : 3*2^k+1 ≤ evenPos k+1 := by omega
    have lower : (3*2^k+1)*2^t ≤ evenPos (k+t)+1 :=
      (Nat.mul_le_mul_right _ integerGap).trans propagate
    have scaled := Nat.mul_le_mul_left (2^k) lower
    rw [pow_add] at hupper
    nlinarith only [scaled,hupper]

end TwoUp
#print axioms TwoUp.exact_iff_sparse_approximation

namespace TwoUp
open OMA.S_oeis_a354255

lemma even_iff_rank {n : ℕ} (hn : 0<n) :
    Even (b n) ↔ ∃ k, evenPos k = n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [val_b, even_iff_two_dvd]
  constructor
  · intro hit
    refine ⟨Nat.count (fun j => 2 ∣ val j) i,?_⟩
    unfold evenPos
    rw [Nat.nth_count (p:=fun j => 2 ∣ val j) hit]
  · rintro ⟨k,h⟩
    change Nat.nth (fun j => 2 ∣ val j) k+1 = i+1 at h
    rw [← Nat.add_right_cancel h]
    exact Nat.nth_mem_of_infinite even_indices_infinite k

theorem exact_target_iff_rank :
    (∀ n : ℕ, 1 ≤ n → (Even (b n) ↔ ∃ m : ℕ, 1 ≤ m ∧ n = 3*2^(m-1)-1)) ↔
    (∀ k, evenPos k + 1 = 3*2^k) := by
  constructor
  · intro claimed k
    induction k using Nat.strong_induction_on with
    | h k earlier =>
      have big : 0 < 2^k := by positivity
      have pos : 1 ≤ 3*2^k-1 := by omega
      obtain ⟨j,hj⟩ := (even_iff_rank pos).mp ((claimed _ pos).mpr
        ⟨k+1,by omega,by rw [Nat.add_sub_cancel]⟩)
      have same : evenPos j+1 = 3*2^k := by omega
      have lower := sharp_rank_lower j
      have le : j ≤ k := by
        by_contra! gt
        have grow : (2:ℕ)^k < 2^j := Nat.pow_lt_pow_right (by decide) gt
        omega
      have eq : j = k := by
        by_contra ne
        have lt : j<k := by omega
        have small := earlier j lt
        have grow : (2:ℕ)^j < 2^k := Nat.pow_lt_pow_right (by decide) lt
        omega
      simpa only [eq] using same
  · intro known n hn
    rw [even_iff_rank hn]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i+1,by omega,?_⟩
      rw [Nat.add_sub_cancel]
      have eq := known i
      omega
    · rintro ⟨m,hm,rfl⟩
      refine ⟨m-1,?_⟩
      have eq := known (m-1)
      omega

end TwoUp
#print axioms TwoUp.exact_target_iff_rank

namespace TwoUp

lemma power_eligible {p i : ℕ} (hp : p.Prime) (hit : p ∣ val i) (a : ℕ)
    (fresh : ∀ j < i, val j ≠ p^a) : Eligible i (p^a) := by
  refine ⟨pow_pos hp.pos _, fresh, ?_⟩
  intro j lo hi
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro other
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hit,other⟩) ((val_least i).1.2.2 j lo hi)

/-- Each pure prime power occurs, even though it is open which mixed composites occur. -/
theorem prime_power_occurs {p : ℕ} (hp : p.Prime) (a : ℕ) : ∃ i, val i = p^a := by
  by_contra! missing
  have inf : Set.Infinite {i : ℕ | p ∣ val i} := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i,lo,_,hi⟩ := next_hit hp (n+1)
    exact ⟨i,hi,by omega⟩
  have bounded : val '' {i : ℕ | p ∣ val i} ⊆ Set.Iic (p^a) := by
    rintro _ ⟨i,hit,rfl⟩
    exact (val_least i).2 (power_eligible hp hit a (fun j _ => missing j))
  exact (inf.image val_injective.injOn) ((Set.finite_Iic _).subset bounded)

/-- The term p^(a+1) occurs no later than the (p^a)-th term divisible by p. -/
theorem prime_power_rank {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∃ i, val i = p^(a+1) ∧ (hits p i).card < p^a := by
  classical
  obtain ⟨i,eq⟩ := prime_power_occurs hp (a+1)
  refine ⟨i,eq,?_⟩
  have fresh (j : ℕ) (hj : j < i) : val j ≠ p^(a+1) := by
    intro he
    exact (Nat.ne_of_lt hj) (val_injective (he.trans eq.symm))
  let q (j : ℕ) := val j / p
  have dvd_of_mem {j : ℕ} (h : j ∈ hits p i) : p ∣ val j := (Finset.mem_filter.mp h).2
  have inj : Set.InjOn q (hits p i : Finset ℕ) := by
    intro j hj k hk same
    apply val_injective
    have s := congrArg (fun t : ℕ => t*p) same
    change val j/p*p = val k/p*p at s
    rwa [Nat.div_mul_cancel (dvd_of_mem hj),Nat.div_mul_cancel (dvd_of_mem hk)] at s
  have bounds : (hits p i).image q ⊆ Finset.Ico 1 (p^a) := by
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have ji := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have d := dvd_of_mem hj
    have small := lt_of_le_of_ne ((val_least j).2
      (power_eligible hp d (a+1) (fun t ht => fresh t (ht.trans ji)))) (fresh j ji)
    change q j ∈ Finset.Ico 1 (p^a)
    apply Finset.mem_Ico.mpr
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (val_least j).1.1 d) hp.pos
    · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_succ] using small)
  have size := Finset.card_le_card bounds
  rw [Finset.card_image_of_injOn inj,Nat.card_Ico] at size
  have pos : 0 < p^a := pow_pos hp.pos _
  omega

end TwoUp
#print axioms TwoUp.prime_power_rank

theorem TwoUp.target_iff_sparse :
    (∀ n : ℕ, 1 ≤ n → (Even (OMA.S_oeis_a354255.b n) ↔ ∃ m : ℕ, 1 ≤ m ∧ n = 3*2^(m-1)-1)) ↔
    (∀ d K : ℕ, 0 < d → ∃ j ≥ K, d*(TwoUp.evenPos j+1) < (3*d+1)*2^j) :=
  TwoUp.exact_target_iff_rank.trans TwoUp.exact_iff_sparse_approximation
#print axioms TwoUp.target_iff_sparse
