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
