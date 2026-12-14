import OMAReductions.R_oeis_a271620_R1_H3_R1
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

-- Credit: @TheBeems (elementary deviation-pair counting proof from desk notes #2515685 and #2515984)

/-!
# Color localization for three-pile Sharing Nim

We prove that for every Grundy function `g` of three-pile Sharing Nim and every sorted
position `![0, a, b]` with `a ≤ b`, we have `min a (b - a) ≤ 7 * g ![0, a, b]`.

The proof encodes positions modulo translation, permutation, and reflection by valid
deviation pairs `(a, b)` with `a ≤ b` and `a ≡ b (mod 3)`, where `j = (b - a) / 3`
recovers `min u (v - u)`. Two distinct pairs have a legal move between them iff their
magnitude triples `{a, b, a + b}` intersect, ordered lexicographically by `(b, a)`.
After characterizing colors 0 and 1 in pair coordinates (giving `j = 0` for color 0,
`j ≤ 2` for color 1, and `8 ∣ a` for every loop `(a, a)` of color `c ≥ 2`), an elementary
counting argument at cut `T = b - 3` bounds `19 * (j - 1) ≤ 128 * c - 32`, hence `j ≤ 7 * c`.
-/

namespace OMA.P_oeis_a271620_R1_H3_R1_H2

open OMA.S_oeis_a271620

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-! ## Section 1: Symmetries of Grundy functions -/

private lemma move_perm (e : Fin 3 ≃ Fin 3) {p q : Position} (h : IsMove p q) :
    IsMove (p ∘ e) (q ∘ e) := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  refine ⟨e.symm i, e.symm j, fun he => hij (e.symm.injective he), k, hk, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcap
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hqi
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hqj
  · intro l hli hlj
    apply hrest (e l)
    · intro he
      exact hli (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm he)
    · intro he
      exact hlj (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm he)

private lemma grundy_perm {g : Position → ℕ} (hg : IsGrundy g) (e : Fin 3 ≃ Fin 3) (p : Position) :
    g (p ∘ e) = g p := by
  have hg' : IsGrundy (fun q => g (q ∘ e)) := by
    intro r
    change IsLeast {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ e) ≠ c} (g (r ∘ e))
    have he :
        {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ e) ≠ c} =
          {c : ℕ | ∀ q : Position, IsMove (r ∘ e) q → g q ≠ c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q hq
        have hback : IsMove r (q ∘ e.symm) := by
          have h1 := move_perm e.symm hq
          have hr : (r ∘ e) ∘ e.symm = r := by
            funext l
            simp
          rwa [hr] at h1
        have h2 := h (q ∘ e.symm) hback
        have hq' : (q ∘ e.symm) ∘ e = q := by
          funext l
          simp
        rwa [hq'] at h2
      · intro h q hq
        exact h (q ∘ e) (move_perm e hq)
    rw [he]
    exact hg (r ∘ e)
  exact congrFun (OMA.R_oeis_a271620_R1.grundy_unique hg' hg) p

private lemma move_shift (d : ℕ) {p q : Position} (h : IsMove p q) :
    IsMove (fun l => p l + d) (fun l => q l + d) := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  refine ⟨i, j, hij, k, hk, ?_, ?_, ?_, fun l hli hlj => ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; rw [hrest l hli hlj]

private lemma move_shift_inv (d : ℕ) {p q : Position} (h : IsMove (fun l => p l + d) q) :
    ∃ r : Position, q = (fun l => r l + d) ∧ IsMove p r := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  dsimp only at hcap hqi hqj hrest
  refine ⟨fun l => q l - d, ?_, i, j, hij, k, hk, ?_, ?_, ?_, fun l hli hlj => ?_⟩
  · funext l
    dsimp only
    by_cases hli : l = i
    · rw [hli]; omega
    · by_cases hlj : l = j
      · rw [hlj]; omega
      · have := hrest l hli hlj
        omega
  · omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only
    have := hrest l hli hlj
    omega

private lemma grundy_shift {g : Position → ℕ} (hg : IsGrundy g) (d : ℕ) (p : Position) :
    g (fun l => p l + d) = g p := by
  have hg' : IsGrundy (fun q => g (fun l => q l + d)) := by
    intro r
    change IsLeast {c : ℕ | ∀ q : Position, IsMove r q → g (fun l => q l + d) ≠ c}
      (g (fun l => r l + d))
    have he :
        {c : ℕ | ∀ q : Position, IsMove r q → g (fun l => q l + d) ≠ c} =
          {c : ℕ | ∀ q : Position, IsMove (fun l => r l + d) q → g q ≠ c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q hq
        obtain ⟨q', rfl, hq'⟩ := move_shift_inv d hq
        exact h q' hq'
      · intro h q hq
        exact h (fun l => q l + d) (move_shift d hq)
    rw [he]
    exact hg (fun l => r l + d)
  exact congrFun (OMA.R_oeis_a271620_R1.grundy_unique hg' hg) p

private def energy3 (p : Position) : ℕ :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

private lemma energy3_lt {p q : Position} (h : IsMove p q) : energy3 q < energy3 p := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  unfold energy3
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  all_goals first | exact (hij rfl).elim | skip
  · have h2 := hrest 2 (by decide) (by decide)
    zify [show k ≤ p 0 by omega] at hqi hqj h2 hcap hk ⊢
    nlinarith
  · have h1 := hrest 1 (by decide) (by decide)
    zify [show k ≤ p 0 by omega] at hqi hqj h1 hcap hk ⊢
    nlinarith
  · have h2 := hrest 2 (by decide) (by decide)
    zify [show k ≤ p 1 by omega] at hqi hqj h2 hcap hk ⊢
    nlinarith
  · have h0 := hrest 0 (by decide) (by decide)
    zify [show k ≤ p 1 by omega] at hqi hqj h0 hcap hk ⊢
    nlinarith
  · have h1 := hrest 1 (by decide) (by decide)
    zify [show k ≤ p 2 by omega] at hqi hqj h1 hcap hk ⊢
    nlinarith
  · have h0 := hrest 0 (by decide) (by decide)
    zify [show k ≤ p 2 by omega] at hqi hqj h0 hcap hk ⊢
    nlinarith

private lemma move_le_bound {p q : Position} {M : ℕ} (h : IsMove p q) (hb : ∀ l, p l ≤ M) :
    ∀ l, q l ≤ M := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  have hbi := hb i
  intro l
  by_cases hli : l = i
  · rw [hli]; omega
  · by_cases hlj : l = j
    · rw [hlj]; omega
    · rw [hrest l hli hlj]; exact hb l

private lemma move_reflect {p q : Position} {M : ℕ} (h : IsMove p q) (hb : ∀ l, p l ≤ M) :
    IsMove (fun l => M - p l) (fun l => M - q l) := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  have hbi := hb i
  have hbj := hb j
  refine ⟨j, i, hij.symm, k, hk, ?_, ?_, ?_, fun l hlj hli => ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; rw [hrest l hli hlj]

private lemma grundy_reflect {g : Position → ℕ} (hg : IsGrundy g) (M : ℕ) :
    ∀ (e : ℕ) (p : Position), energy3 p = e → (∀ l, p l ≤ M) → g (fun l => M - p l) = g p := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro p he hb
    have hset :
        {c : ℕ | ∀ q : Position, IsMove (fun l => M - p l) q → g q ≠ c} =
          {c : ℕ | ∀ q : Position, IsMove p q → g q ≠ c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q hq
        have hq' := move_reflect hq hb
        have hqb := move_le_bound hq hb
        have heq := ih (energy3 q) (he ▸ energy3_lt hq) q rfl hqb
        rw [← heq]
        exact h (fun l => M - q l) hq'
      · intro h q' hq'
        have hb' : ∀ l, M - p l ≤ M := fun l => Nat.sub_le M (p l)
        have hq'b := move_le_bound hq' hb'
        have hq : IsMove p (fun l => M - q' l) := by
          have h1 := move_reflect hq' hb'
          have hp : (fun l => M - (M - p l)) = p := by
            funext l
            have := hb l
            omega
          rwa [hp] at h1
        have hqb : ∀ l, M - q' l ≤ M := fun l => Nat.sub_le M (q' l)
        have heq := ih (energy3 (fun l => M - q' l)) (he ▸ energy3_lt hq) _ rfl hqb
        have hqq' : (fun l => M - (M - q' l)) = q' := by
          funext l
          have := hq'b l
          omega
        rw [hqq'] at heq
        rw [heq]
        exact h _ hq
    have h1 := hg (fun l => M - p l)
    rw [hset] at h1
    exact h1.unique (hg p)

/-! ## Section 2: Deviation-pair encoding and clique-lex move equivalence -/

private def ValidPair (a b : ℕ) : Prop :=
  a ≤ b ∧ a % 3 = b % 3

private def posOfPair (a b : ℕ) : Position :=
  ![0, (b - a) / 3, (2 * b + a) / 3]

private lemma posOfPair_0 (a b : ℕ) : posOfPair a b 0 = 0 := rfl
private lemma posOfPair_1 (a b : ℕ) : posOfPair a b 1 = (b - a) / 3 := rfl
private lemma posOfPair_2 (a b : ℕ) : posOfPair a b 2 = (2 * b + a) / 3 := rfl

private def ShareMag (a b a' b' : ℕ) : Prop :=
  (a' = a ∨ a' = b ∨ a' = a + b) ∨
  (b' = a ∨ b' = b ∨ b' = a + b) ∨
  (a' + b' = a ∨ a' + b' = b ∨ a' + b' = a + b)

private lemma shareMag_symm {a b a' b' : ℕ} (h : ShareMag a b a' b') : ShareMag a' b' a b := by
  unfold ShareMag at *
  rcases h with (h | h | h) | (h | h | h) | (h | h | h) <;> simp [h]

private def LexLt (a' b' a b : ℕ) : Prop :=
  b' < b ∨ (b' = b ∧ a' < a)

private lemma energy_lt_of_share_lex {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hs : ShareMag a b a' b') (hl : LexLt a' b' a b) :
    (a' : ℤ) ^ 2 + b' ^ 2 + (a' + b') ^ 2 < (a : ℤ) ^ 2 + b ^ 2 + (a + b) ^ 2 := by
  have h1 : (a : ℤ) ≤ b := by exact_mod_cast hab
  have h2 : (a' : ℤ) ≤ b' := by exact_mod_cast hab'
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have ha'0 : (0 : ℤ) ≤ a' := Nat.cast_nonneg a'
  rcases hl with hlt | ⟨heq, hlt⟩
  · have hlt' : (b' : ℤ) < b := by exact_mod_cast hlt
    rcases hs with (h | h | h) | (h | h | h) | (h | h | h)
    · have : (a' : ℤ) = a := by exact_mod_cast h
      nlinarith
    · have : (a' : ℤ) = b := by exact_mod_cast h
      nlinarith
    · have : (a' : ℤ) = a + b := by exact_mod_cast h
      nlinarith
    · have : (b' : ℤ) = a := by exact_mod_cast h
      nlinarith
    · have : (b' : ℤ) = b := by exact_mod_cast h
      nlinarith
    · have : (b' : ℤ) = a + b := by exact_mod_cast h
      nlinarith
    · have : (a' : ℤ) + b' = a := by exact_mod_cast h
      nlinarith
    · have : (a' : ℤ) + b' = b := by exact_mod_cast h
      nlinarith
    · have : (a' : ℤ) + b' = a + b := by exact_mod_cast h
      nlinarith
  · have heq' : (b' : ℤ) = b := by exact_mod_cast heq
    have hlt' : (a' : ℤ) < a := by exact_mod_cast hlt
    nlinarith

private lemma lex_lt_of_share_energy {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hs : ShareMag a b a' b')
    (he : (a' : ℤ) ^ 2 + b' ^ 2 + (a' + b') ^ 2 < (a : ℤ) ^ 2 + b ^ 2 + (a + b) ^ 2) :
    LexLt a' b' a b := by
  by_contra hnot
  have hge : b < b' ∨ (b = b' ∧ a < a') ∨ (a' = a ∧ b' = b) := by
    unfold LexLt at hnot
    omega
  rcases hge with hlt | ⟨heq, hlt⟩ | ⟨rfl, rfl⟩
  · have := energy_lt_of_share_lex hab' hab (shareMag_symm hs) (Or.inl hlt)
    omega
  · have := energy_lt_of_share_lex hab' hab (shareMag_symm hs) (Or.inr ⟨heq, hlt⟩)
    omega
  · omega

private def sum3 (p : Position) : ℤ :=
  (p 0 : ℤ) + p 1 + p 2

private def dev (p : Position) (i : Fin 3) : ℤ :=
  3 * (p i : ℤ) - sum3 p

private lemma fin3_sum_eq (f : Fin 3 → ℤ) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : f 0 + f 1 + f 2 = f a + f b + f c := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | ring

private lemma fin3_sum_perm (f : Fin 3 → ℤ) (e : Fin 3 ≃ Fin 3) :
    f (e 0) + f (e 1) + f (e 2) = f 0 + f 1 + f 2 := by
  exact (fin3_sum_eq f (fun h => by cases e.injective h)
    (fun h => by cases e.injective h) (fun h => by cases e.injective h)).symm

private lemma dev_energy_eq (p : Position) :
    dev p 0 ^ 2 + dev p 1 ^ 2 + dev p 2 ^ 2 + 3 * sum3 p ^ 2 =
      9 * ((p 0 : ℤ) ^ 2 + (p 1 : ℤ) ^ 2 + (p 2 : ℤ) ^ 2) := by
  unfold dev sum3
  ring

private def HasDevs (p : Position) (a b : ℕ) : Prop :=
  ∃ (e : Fin 3 ≃ Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
    dev p (e 0) = s * -(b : ℤ) ∧
    dev p (e 1) = s * -(a : ℤ) ∧
    dev p (e 2) = s * ((a : ℤ) + b)

private lemma exists_equiv_three (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2)
    (h12 : a1 ≠ a2) : ∃ e : Fin 3 ≃ Fin 3, e 0 = a0 ∧ e 1 = a1 ∧ e 2 = a2 := by
  let f : Fin 3 → Fin 3 := ![a0, a1, a2]
  have hf : Function.Injective f := by
    intro x y hxy
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact (h01 hxy).elim
      | exact (h02 hxy).elim
      | exact (h12 hxy).elim
      | exact (h01 hxy.symm).elim
      | exact (h02 hxy.symm).elim
      | exact (h12 hxy.symm).elim
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

private lemma posOfPair_devs {a b : ℕ} (h : ValidPair a b) :
    dev (posOfPair a b) 0 = -(b : ℤ) ∧
    dev (posOfPair a b) 1 = -(a : ℤ) ∧
    dev (posOfPair a b) 2 = (a : ℤ) + b := by
  obtain ⟨hle, hmod⟩ := h
  unfold dev sum3
  rw [posOfPair_0, posOfPair_1, posOfPair_2]
  omega

private lemma hasDevs_posOfPair {a b : ℕ} (h : ValidPair a b) : HasDevs (posOfPair a b) a b := by
  obtain ⟨h0, h1, h2⟩ := posOfPair_devs h
  exact ⟨Equiv.refl _, 1, Or.inl rfl, by simpa using h0, by simpa using h1, by simpa using h2⟩

private lemma grundy_eq_of_hasDevs {g : Position → ℕ} (hg : IsGrundy g) {p : Position} {a b : ℕ}
    (hv : ValidPair a b) (hd : HasDevs p a b) : g p = g (posOfPair a b) := by
  obtain ⟨e, s, hs, h0, h1, h2⟩ := hd
  obtain ⟨hle, hmod⟩ := hv
  let p' : Position := p ∘ e
  have hp' : g p' = g p := grundy_perm hg e p
  rw [← hp']
  have hsum : sum3 p' = sum3 p := fin3_sum_perm (fun i => (p i : ℤ)) e
  have hd0 : dev p' 0 = s * -(b : ℤ) := by
    simpa only [dev, p', Function.comp_apply, hsum] using h0
  have hd1 : dev p' 1 = s * -(a : ℤ) := by
    simpa only [dev, p', Function.comp_apply, hsum] using h1
  have hd2 : dev p' 2 = s * ((a : ℤ) + b) := by
    simpa only [dev, p', Function.comp_apply, hsum] using h2
  unfold dev sum3 at hd0 hd1 hd2
  rcases hs with rfl | rfl
  · have heq : p' = fun l => posOfPair a b l + p' 0 := by
      funext l
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [posOfPair_0]; omega
      · rw [posOfPair_1]; omega
      · rw [posOfPair_2]; omega
    rw [heq]
    exact grundy_shift hg (p' 0) (posOfPair a b)
  · have hb : ∀ l, p' l ≤ p' 0 := by
      intro l
      rcases fin3_cases l with rfl | rfl | rfl <;> omega
    have heq : (fun l => p' 0 - p' l) = posOfPair a b := by
      funext l
      rcases fin3_cases l with rfl | rfl | rfl
      · rw [posOfPair_0]; omega
      · rw [posOfPair_1]; omega
      · rw [posOfPair_2]; omega
    rw [← heq]
    exact (grundy_reflect hg (p' 0) (energy3 p') p' rfl hb).symm

private lemma exists_sort_perm (p : Position) :
    ∃ e : Fin 3 ≃ Fin 3, p (e 0) ≤ p (e 1) ∧ p (e 1) ≤ p (e 2) := by
  rcases le_total (p 0) (p 1) with h01 | h10 <;>
  rcases le_total (p 1) (p 2) with h12 | h21 <;>
  rcases le_total (p 0) (p 2) with h02 | h20
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 0 1 2 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h01, by rw [e1, e2]; exact h12⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 0 1 2 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h01, by rw [e1, e2]; exact h12⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 0 2 1 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h02, by rw [e1, e2]; exact h21⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 2 0 1 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h20, by rw [e1, e2]; exact h01⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 1 0 2 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h10, by rw [e1, e2]; exact h02⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 1 2 0 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h12, by rw [e1, e2]; exact h20⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 1 0 2 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h10, by rw [e1, e2]; exact h02⟩
  · obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three 2 1 0 (by decide) (by decide) (by decide)
    exact ⟨e, by rw [e0, e1]; exact h21, by rw [e1, e2]; exact h10⟩

private lemma exists_hasDevs (p : Position) : ∃ a b : ℕ, ValidPair a b ∧ HasDevs p a b := by
  obtain ⟨e, h01, h12⟩ := exists_sort_perm p
  have hsum : sum3 p = (p (e 0) : ℤ) + p (e 1) + p (e 2) :=
    (fin3_sum_perm (fun i => (p i : ℤ)) e).symm
  let u := p (e 1) - p (e 0)
  let v := p (e 2) - p (e 0)
  by_cases huv : 2 * u ≤ v
  · refine ⟨v - 2 * u, u + v, ⟨by omega, by omega⟩, e, 1, Or.inl rfl, ?_, ?_, ?_⟩ <;>
      simp only [dev, hsum] <;> omega
  · let e' : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans e
    have he'0 : e' 0 = e 2 := by simp [e']
    have he'1 : e' 1 = e 1 := by
      change e (Equiv.swap (0 : Fin 3) 2 1) = e 1
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have he'2 : e' 2 = e 0 := by simp [e']
    refine ⟨2 * u - v, 2 * v - u, ⟨by omega, by omega⟩, e', -1, Or.inr rfl, ?_, ?_, ?_⟩ <;>
      simp only [dev, hsum, he'0, he'1, he'2] <;> omega

private lemma hasDevs_energy {p : Position} {a b : ℕ} (hd : HasDevs p a b) :
    dev p 0 ^ 2 + dev p 1 ^ 2 + dev p 2 ^ 2 = (a : ℤ) ^ 2 + b ^ 2 + (a + b) ^ 2 := by
  obtain ⟨e, s, hs, h0, h1, h2⟩ := hd
  rw [← fin3_sum_perm (fun i => dev p i ^ 2) e, h0, h1, h2]
  rcases hs with rfl | rfl <;> ring

private lemma hasDevs_natAbs_mem {p : Position} {a b : ℕ} (hd : HasDevs p a b) (i : Fin 3) :
    (dev p i).natAbs = a ∨ (dev p i).natAbs = b ∨ (dev p i).natAbs = a + b := by
  obtain ⟨e, s, hs, h0, h1, h2⟩ := hd
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  rw [← hi]
  generalize e.symm i = k
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [h0]; rcases hs with rfl | rfl <;> omega
  · rw [h1]; rcases hs with rfl | rfl <;> omega
  · rw [h2]; rcases hs with rfl | rfl <;> omega

private lemma move_sum3_eq {p q : Position} (h : IsMove p q) : sum3 q = sum3 p := by
  obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := h
  unfold sum3
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  all_goals first | exact (hij rfl).elim | skip
  · have := hrest 2 (by decide) (by decide); omega
  · have := hrest 1 (by decide) (by decide); omega
  · have := hrest 2 (by decide) (by decide); omega
  · have := hrest 0 (by decide) (by decide); omega
  · have := hrest 1 (by decide) (by decide); omega
  · have := hrest 0 (by decide) (by decide); omega

private lemma move_gives_share_lex {p q : Position} {a b a' b' : ℕ} (hm : IsMove p q)
    (hv : ValidPair a b) (hd : HasDevs p a b) (hv' : ValidPair a' b') (hd' : HasDevs q a' b') :
    ShareMag a b a' b' ∧ LexLt a' b' a b := by
  have hsum := move_sum3_eq hm
  have hen : (a' : ℤ) ^ 2 + b' ^ 2 + (a' + b') ^ 2 < (a : ℤ) ^ 2 + b ^ 2 + (a + b) ^ 2 := by
    have h1 := dev_energy_eq p
    have h2 := dev_energy_eq q
    rw [hasDevs_energy hd] at h1
    rw [hasDevs_energy hd', hsum] at h2
    have hlt : (energy3 q : ℤ) < (energy3 p : ℤ) := by exact_mod_cast energy3_lt hm
    unfold energy3 at hlt
    push_cast at hlt
    linarith
  have hshare : ShareMag a b a' b' := by
    obtain ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩ := hm
    have hex : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals first | exact (hij rfl).elim | skip
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨l, hli, hlj⟩ := hex
    have hql : dev q l = dev p l := by
      simp only [dev, hrest l hli hlj, hsum]
    have hmp := hasDevs_natAbs_mem hd l
    have hmq := hasDevs_natAbs_mem hd' l
    rw [hql] at hmq
    unfold ShareMag
    omega
  exact ⟨hshare, lex_lt_of_share_energy hv.1 hv'.1 hshare hen⟩

private lemma move_of_devs_lt {p : Position} {l i j : Fin 3} (hli : l ≠ i) (hlj : l ≠ j)
    (hij : i ≠ j) (hji : p j ≤ p i) {d0 d1 d2 : ℤ}
    (hd0 : d0 = dev p l) (hsum : d0 + d1 + d2 = 0) (hd12 : d1 ≤ d2)
    (hmod1 : (d1 - d0) % 3 = 0)
    (hlt : d0 ^ 2 + d1 ^ 2 + d2 ^ 2 < dev p 0 ^ 2 + dev p 1 ^ 2 + dev p 2 ^ 2) :
    ∃ q : Position, IsMove p q ∧ dev q l = d0 ∧ dev q j = d1 ∧ dev q i = d2 := by
  have hdev_sum : dev p l + dev p i + dev p j = 0 := by
    rw [← fin3_sum_eq (dev p) hli hlj hij]
    unfold dev sum3
    ring
  have hdev_sq : dev p l ^ 2 + dev p i ^ 2 + dev p j ^ 2 =
      dev p 0 ^ 2 + dev p 1 ^ 2 + dev p 2 ^ 2 :=
    (fin3_sum_eq (fun r => dev p r ^ 2) hli hlj hij).symm
  have h12 : d1 + d2 = dev p j + dev p i := by linarith
  have hsq : d1 ^ 2 + d2 ^ 2 < dev p j ^ 2 + dev p i ^ 2 := by
    rw [← hd0] at hdev_sq
    linarith
  have hdiff_nonneg : 0 ≤ dev p i - dev p j := by
    unfold dev
    have : (p j : ℤ) ≤ p i := by exact_mod_cast hji
    linarith
  have hdiff_sq : (d2 - d1) ^ 2 < (dev p i - dev p j) ^ 2 := by
    have hid1 : (d2 - d1) ^ 2 + (d1 + d2) ^ 2 = 2 * (d1 ^ 2 + d2 ^ 2) := by ring
    have hid2 : (dev p i - dev p j) ^ 2 + (dev p j + dev p i) ^ 2 =
        2 * (dev p j ^ 2 + dev p i ^ 2) := by ring
    have hsq_eq : (d1 + d2) ^ 2 = (dev p j + dev p i) ^ 2 := by rw [h12]
    linarith
  have hdiff : d2 - d1 < dev p i - dev p j := by nlinarith
  have hlt1 : dev p j < d1 := by linarith
  have hlt2 : d2 < dev p i := by linarith
  have hmod_step : (d1 - dev p j) % 3 = 0 := by
    have : dev p j - d0 = 3 * ((p j : ℤ) - p l) := by
      rw [hd0]
      unfold dev
      ring
    omega
  let k : ℕ := ((d1 - dev p j) / 3).toNat
  have hk_eq : 3 * (k : ℤ) = d1 - dev p j := by omega
  have hk_pos : 0 < k := by omega
  have hcap : p j + 2 * k ≤ p i := by
    have : 3 * ((p j : ℤ) + 2 * k) ≤ 3 * (p i : ℤ) := by
      have hsub : dev p i - dev p j = 3 * ((p i : ℤ) - p j) := by
        unfold dev
        ring
      linarith
    omega
  let q : Position := fun r => if r = i then p i - k else if r = j then p j + k else p r
  have hmove : IsMove p q :=
    ⟨i, j, hij, k, hk_pos, hcap, by simp [q], by simp [q, hij.symm],
      fun r hri hrj => by simp [q, hri, hrj]⟩
  have hsq' := move_sum3_eq hmove
  refine ⟨q, hmove, ?_, ?_, ?_⟩
  · simp only [dev, hsq', q, hli, hlj, ↓reduceIte]
    exact hd0.symm
  · simp only [dev, hsq', q, hij.symm, ↓reduceIte]
    unfold dev at hk_eq
    omega
  · simp only [dev, hsq', q, ↓reduceIte]
    unfold dev at hk_eq h12
    omega

private lemma exists_move_of_share_lex {a b a' b' : ℕ} (hv : ValidPair a b) (hv' : ValidPair a' b')
    (hs : ShareMag a b a' b') (hl : LexLt a' b' a b) :
    ∃ q : Position, IsMove (posOfPair a b) q ∧ HasDevs q a' b' := by
  let p := posOfPair a b
  obtain ⟨hp0, hp1, hp2⟩ := posOfPair_devs hv
  change dev p 0 = -(b : ℤ) at hp0
  change dev p 1 = -(a : ℤ) at hp1
  change dev p 2 = (a : ℤ) + b at hp2
  have hord01 : p 0 ≤ p 1 := by
    change posOfPair a b 0 ≤ posOfPair a b 1
    rw [posOfPair_0]
    exact Nat.zero_le _
  have hord12 : p 1 ≤ p 2 := by
    change posOfPair a b 1 ≤ posOfPair a b 2
    rw [posOfPair_1, posOfPair_2]
    have := hv.1; have := hv.2; omega
  have hord02 : p 0 ≤ p 2 := hord01.trans hord12
  have hpsq : dev p 0 ^ 2 + dev p 1 ^ 2 + dev p 2 ^ 2 = (a : ℤ) ^ 2 + b ^ 2 + (a + b) ^ 2 := by
    rw [hp0, hp1, hp2]; ring
  have helt := energy_lt_of_share_lex hv.1 hv'.1 hs hl
  have ha'b' : (a' : ℤ) ≤ b' := by exact_mod_cast hv'.1
  have hmod' : ((b' : ℤ) - a') % 3 = 0 := by have := hv'.2; omega
  have hmk : ∀ (l i j : Fin 3) (hli : l ≠ i) (hlj : l ≠ j) (hij : i ≠ j) (hji : p j ≤ p i)
      (d0 d1 d2 : ℤ) (hd0 : d0 = dev p l) (hsum : d0 + d1 + d2 = 0) (hd12 : d1 ≤ d2)
      (hmod1 : (d1 - d0) % 3 = 0)
      (hsq : d0 ^ 2 + d1 ^ 2 + d2 ^ 2 = (a' : ℤ) ^ 2 + b' ^ 2 + (a' + b') ^ 2)
      (c0 c1 c2 : Fin 3) (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2) (s : ℤ)
      (hs1 : s = 1 ∨ s = -1)
      (ht : ∀ q : Position, dev q l = d0 → dev q j = d1 → dev q i = d2 →
        dev q c0 = s * -(b' : ℤ) ∧ dev q c1 = s * -(a' : ℤ) ∧ dev q c2 = s * ((a' : ℤ) + b')),
      ∃ q : Position, IsMove p q ∧ HasDevs q a' b' := by
    intro l i j hli hlj hij hji d0 d1 d2 hd0 hsum hd12 hmod1 hsq c0 c1 c2 hc01 hc02 hc12 s hs1 ht
    obtain ⟨q, hmq, hql, hqj, hqi⟩ :=
      move_of_devs_lt hli hlj hij hji hd0 hsum hd12 hmod1 (by linarith)
    obtain ⟨e, e0, e1, e2⟩ := exists_equiv_three c0 c1 c2 hc01 hc02 hc12
    obtain ⟨t0, t1, t2⟩ := ht q hql hqj hqi
    exact ⟨q, hmq, e, s, hs1, by rw [e0]; exact t0, by rw [e1]; exact t1, by rw [e2]; exact t2⟩
  rcases hs with (h | h | h) | (h | h | h) | (h | h | h)
  · exact hmk 1 2 0 (by decide) (by decide) (by decide) hord02
      (-(a' : ℤ)) (-(b' : ℤ)) ((a' : ℤ) + b') (by omega) (by ring) (by linarith) (by omega)
      (by ring) 0 1 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 0 2 1 (by decide) (by decide) (by decide) hord12
      (-(a' : ℤ)) (-(b' : ℤ)) ((a' : ℤ) + b') (by omega) (by ring) (by linarith) (by omega)
      (by ring) 1 0 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 2 1 0 (by decide) (by decide) (by decide) hord01
      ((a' : ℤ)) (-((a' : ℤ) + b')) ((b' : ℤ)) (by omega) (by ring) (by linarith) (by omega)
      (by ring) 1 2 0 (by decide) (by decide) (by decide) (-1) (Or.inr rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 1 2 0 (by decide) (by decide) (by decide) hord02
      (-(b' : ℤ)) (-(a' : ℤ)) ((a' : ℤ) + b') (by omega) (by ring) (by linarith) (by omega)
      (by ring) 1 0 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 0 2 1 (by decide) (by decide) (by decide) hord12
      (-(b' : ℤ)) (-(a' : ℤ)) ((a' : ℤ) + b') (by omega) (by ring) (by linarith) (by omega)
      (by ring) 0 1 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 2 1 0 (by decide) (by decide) (by decide) hord01
      ((b' : ℤ)) (-((a' : ℤ) + b')) ((a' : ℤ)) (by omega) (by ring) (by linarith) (by omega)
      (by ring) 2 1 0 (by decide) (by decide) (by decide) (-1) (Or.inr rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 1 2 0 (by decide) (by decide) (by decide) hord02
      (-((a' : ℤ) + b')) ((a' : ℤ)) ((b' : ℤ)) (by omega) (by ring) (by linarith) (by omega)
      (by ring) 2 0 1 (by decide) (by decide) (by decide) (-1) (Or.inr rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 0 2 1 (by decide) (by decide) (by decide) hord12
      (-((a' : ℤ) + b')) ((a' : ℤ)) ((b' : ℤ)) (by omega) (by ring) (by linarith) (by omega)
      (by ring) 2 1 0 (by decide) (by decide) (by decide) (-1) (Or.inr rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)
  · exact hmk 2 1 0 (by decide) (by decide) (by decide) hord01
      ((a' : ℤ) + b') (-(b' : ℤ)) (-(a' : ℤ)) (by omega) (by ring) (by linarith) (by omega)
      (by ring) 0 1 2 (by decide) (by decide) (by decide) 1 (Or.inl rfl)
      (fun q hql hqj hqi => by exact ⟨by linarith, by linarith, by linarith⟩)

private def G (g : Position → ℕ) (a b : ℕ) : ℕ :=
  g (posOfPair a b)

private lemma G_ne_of_share {g : Position → ℕ} (hg : IsGrundy g) {a b a' b' : ℕ}
    (hv : ValidPair a b) (hv' : ValidPair a' b') (hne : a ≠ a' ∨ b ≠ b')
    (hs : ShareMag a b a' b') : G g a b ≠ G g a' b' := by
  have htri : LexLt a' b' a b ∨ LexLt a b a' b' := by
    unfold LexLt
    omega
  rcases htri with hlt | hlt
  · obtain ⟨q, hmq, hdq⟩ := exists_move_of_share_lex hv hv' hs hlt
    have hneq := (hg (posOfPair a b)).1 q hmq
    rw [grundy_eq_of_hasDevs hg hv' hdq] at hneq
    exact hneq.symm
  · obtain ⟨q, hmq, hdq⟩ := exists_move_of_share_lex hv' hv (shareMag_symm hs) hlt
    have hneq := (hg (posOfPair a' b')).1 q hmq
    rw [grundy_eq_of_hasDevs hg hv hdq] at hneq
    exact hneq

private lemma G_exists_lt_of_lt {g : Position → ℕ} (hg : IsGrundy g) {a b c : ℕ}
    (hv : ValidPair a b) (hc : c < G g a b) :
    ∃ a' b' : ℕ, ValidPair a' b' ∧ LexLt a' b' a b ∧ ShareMag a b a' b' ∧ G g a' b' = c := by
  have hex : ∃ q : Position, IsMove (posOfPair a b) q ∧ g q = c := by
    by_contra hno
    push Not at hno
    have hle : G g a b ≤ c := (hg (posOfPair a b)).2 hno
    omega
  obtain ⟨q, hmq, hgq⟩ := hex
  obtain ⟨a', b', hv', hd'⟩ := exists_hasDevs q
  obtain ⟨hsh, hlex⟩ := move_gives_share_lex hmq hv (hasDevs_posOfPair hv) hv' hd'
  refine ⟨a', b', hv', hlex, hsh, ?_⟩
  rw [G, ← grundy_eq_of_hasDevs hg hv' hd', hgq]

private lemma G_le_of_no_lt {g : Position → ℕ} (hg : IsGrundy g) {a b c : ℕ}
    (hv : ValidPair a b)
    (hno : ∀ a' b', ValidPair a' b' → LexLt a' b' a b → ShareMag a b a' b' → G g a' b' ≠ c) :
    G g a b ≤ c := by
  by_contra hgt
  obtain ⟨a', b', hv', hlex, hsh, hgc⟩ := G_exists_lt_of_lt hg hv (c := c) (by omega)
  exact hno a' b' hv' hlex hsh hgc

/-! ## Section 3: Characterization of colors 0 and 1 in pair coordinates -/

private def GoodGap (d : ℕ) : Prop :=
  d = 0 ∨ ∃ k j : ℕ, d = 2 ^ (2 * k) * (2 * j + 1)

private lemma goodGap_odd {d : ℕ} (h : d % 2 = 1) : GoodGap d :=
  Or.inr ⟨0, d / 2, by simp; omega⟩

private lemma goodGap_four_mul {d : ℕ} (h : GoodGap d) : GoodGap (4 * d) := by
  rcases h with rfl | ⟨k, j, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k + 1, j, ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring

private lemma goodGap_not_two_mul {d : ℕ} (hd : 0 < d) (h : GoodGap d) : ¬ GoodGap (2 * d) := by
  rcases h with rfl | ⟨k, j, rfl⟩
  · omega
  · rintro (h0 | ⟨k', j', heq⟩)
    · have hpos : 0 < 2 * (2 ^ (2 * k) * (2 * j + 1)) := by positivity
      omega
    · have hpow : ∀ m n a b : ℕ, 2 ^ m * (2 * a + 1) = 2 ^ n * (2 * b + 1) → m = n := by
        intro m
        induction m with
        | zero =>
          intro n a b he
          cases n with
          | zero => rfl
          | succ n =>
            have he2 : 2 * a + 1 = 2 * (2 ^ n * (2 * b + 1)) := by
              rw [pow_zero, one_mul, pow_succ] at he
              linarith
            omega
        | succ m ih =>
          intro n a b he
          cases n with
          | zero =>
            have he2 : 2 * (2 ^ m * (2 * a + 1)) = 2 * b + 1 := by
              rw [pow_zero, one_mul, pow_succ] at he
              linarith
            omega
          | succ n =>
            have he2 : 2 * (2 ^ m * (2 * a + 1)) = 2 * (2 ^ n * (2 * b + 1)) := by
              rw [pow_succ, pow_succ] at he
              linarith
            have : 2 ^ m * (2 * a + 1) = 2 ^ n * (2 * b + 1) := by omega
            exact congrArg Nat.succ (ih n a b this)
      have heq' : 2 ^ (2 * k + 1) * (2 * j + 1) = 2 ^ (2 * k') * (2 * j' + 1) := by
        rw [pow_succ]
        linarith
      have := hpow _ _ _ _ heq'
      omega

private lemma goodGap_or_half (n : ℕ) : GoodGap n ∨ ∃ d : ℕ, 0 < d ∧ n = 2 * d ∧ GoodGap d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact Or.inl (Or.inl hn)
    · by_cases ho : n % 2 = 1
      · exact Or.inl (goodGap_odd ho)
      · rcases ih (n / 2) (by omega) with hg | ⟨d, hd, hnd, hgd⟩
        · exact Or.inr ⟨n / 2, by omega, by omega, hg⟩
        · rw [show n = 4 * d by omega]
          exact Or.inl (goodGap_four_mul hgd)

private def ZPair (a b : ℕ) : Prop :=
  a = b ∧ GoodGap a

private def WPair (a b : ℕ) : Prop :=
  (a = b ∧ a % 4 = 2) ∨ (a = 0 ∧ b = 3) ∨ (b = a + 6 ∧ a % 4 = 1)

private lemma not_Z_and_W {a b : ℕ} (hz : ZPair a b) (hw : WPair a b) : False := by
  rcases hz with ⟨rfl, hga⟩
  rcases hw with ⟨_, hm⟩ | ⟨rfl, h03⟩ | ⟨h6, _⟩
  · have : GoodGap (a / 2) := goodGap_odd (by omega)
    have hnot := goodGap_not_two_mul (by omega) this
    rw [show 2 * (a / 2) = a by omega] at hnot
    exact hnot hga
  · omega
  · omega

private lemma no_Z_share {a b a' b' : ℕ} (hz : ZPair a b) (hz' : ZPair a' b')
    (hne : a ≠ a' ∨ b ≠ b') (hsh : ShareMag a b a' b') : False := by
  rcases hz with ⟨rfl, hga⟩
  rcases hz' with ⟨rfl, hga'⟩
  have ha : a ≠ a' := by omega
  unfold ShareMag at hsh
  have hcase : a' = 2 * a ∨ a = 2 * a' := by omega
  rcases hcase with rfl | rfl
  · exact goodGap_not_two_mul (by omega) hga hga'
  · exact goodGap_not_two_mul (by omega) hga' hga

private lemma no_W_share {a b a' b' : ℕ} (hw : WPair a b) (hw' : WPair a' b')
    (hne : a ≠ a' ∨ b ≠ b') (hsh : ShareMag a b a' b') : False := by
  unfold WPair at hw hw'
  unfold ShareMag at hsh
  rcases hw with ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1⟩ <;>
    rcases hw' with ⟨rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ <;> omega

private lemma exists_Z_lt {a b : ℕ} (hv : ValidPair a b) (hnz : ¬ ZPair a b) :
    ∃ a' b' : ℕ, ValidPair a' b' ∧ LexLt a' b' a b ∧ ShareMag a b a' b' ∧ ZPair a' b' := by
  obtain ⟨hle, hmod⟩ := hv
  rcases goodGap_or_half a with hga | ⟨d, hd, had, hgd⟩
  · have hlt : a < b := by
      by_contra hge
      exact hnz ⟨by omega, hga⟩
    exact ⟨a, a, ⟨le_refl a, rfl⟩, Or.inl hlt, Or.inl (Or.inl rfl), rfl, hga⟩
  · exact ⟨d, d, ⟨le_refl d, rfl⟩, Or.inl (by omega),
      Or.inr (Or.inr (Or.inl (by omega))), rfl, hgd⟩

private lemma exists_W_lt {a b : ℕ} (hv : ValidPair a b) (hnz : ¬ ZPair a b) (hnw : ¬ WPair a b) :
    ∃ a' b' : ℕ, ValidPair a' b' ∧ LexLt a' b' a b ∧ ShareMag a b a' b' ∧ WPair a' b' := by
  obtain ⟨hle, hmod⟩ := hv
  have hmod4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b ≠ 0 := fun hb => hnz ⟨hb.symm, Or.inl rfl⟩
      have hb3 : b ≠ 3 := fun hb => hnw (Or.inr (Or.inl ⟨rfl, hb⟩))
      exact ⟨0, 3, ⟨by omega, by omega⟩, Or.inl (by omega), Or.inl (Or.inl rfl),
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases h8 : a % 8 = 4
      · exact ⟨a / 2, a / 2, ⟨le_refl _, rfl⟩, Or.inl (by omega),
          Or.inr (Or.inr (Or.inl (by omega))), Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨(a - 6) / 2, (a + 6) / 2, ⟨by omega, by omega⟩, Or.inl (by omega),
          Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  · have hne0 : b ≠ a := fun h => hnz ⟨h.symm, goodGap_odd (by omega)⟩
    have hne6 : b ≠ a + 6 := fun h => hnw (Or.inr (Or.inr ⟨h, h1⟩))
    by_cases hgt : a + 6 < b
    · exact ⟨a, a + 6, ⟨by omega, by omega⟩, Or.inl hgt, Or.inl (Or.inl rfl),
        Or.inr (Or.inr ⟨rfl, h1⟩)⟩
    · have hba3 : b = a + 3 := by omega
      by_cases h8 : b % 8 = 4
      · exact ⟨b / 2, b / 2, ⟨le_refl _, rfl⟩, Or.inl (by omega),
          Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨(b - 6) / 2, (b + 6) / 2, ⟨by omega, by omega⟩, Or.inl (by omega),
          Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  · have hlt : a < b := by
      by_contra hge
      exact hnw (Or.inl ⟨by omega, h2⟩)
    exact ⟨a, a, ⟨le_refl a, rfl⟩, Or.inl hlt, Or.inl (Or.inl rfl), Or.inl ⟨rfl, h2⟩⟩
  · by_cases ha3 : a = 3
    · subst ha3
      have hne3 : b ≠ 3 := fun hb => hnz ⟨hb.symm, goodGap_odd (by omega)⟩
      exact ⟨0, 3, ⟨by omega, by omega⟩, Or.inl (by omega), Or.inr (Or.inl (Or.inl rfl)),
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨a - 6, a, ⟨by omega, by omega⟩,
        by
          by_cases hlt : a < b
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, by omega⟩,
        Or.inr (Or.inl (Or.inl rfl)), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

private lemma G_char_zero_one {g : Position → ℕ} (hg : IsGrundy g) :
    ∀ (m a b : ℕ), (b + 1) ^ 2 + a = m → ValidPair a b →
      (G g a b = 0 ↔ ZPair a b) ∧ (G g a b = 1 ↔ WPair a b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hm hv
    have IH : ∀ a' b', ValidPair a' b' → LexLt a' b' a b →
        (G g a' b' = 0 ↔ ZPair a' b') ∧ (G g a' b' = 1 ↔ WPair a' b') := by
      intro a' b' hv' hlex
      have hlt : (b' + 1) ^ 2 + a' < m := by
        rw [← hm]
        have := hv'.1
        rcases hlex with hlt | ⟨rfl, hlt⟩
        · nlinarith
        · omega
      exact ih _ hlt a' b' rfl hv'
    have hZ : G g a b = 0 ↔ ZPair a b := by
      constructor
      · intro h0
        by_contra hnz
        obtain ⟨a', b', hv', hlex, hsh, hz'⟩ := exists_Z_lt hv hnz
        have h0' := (IH a' b' hv' hlex).1.mpr hz'
        have hne : a ≠ a' ∨ b ≠ b' := by unfold LexLt at hlex; omega
        exact G_ne_of_share hg hv hv' hne hsh (h0.trans h0'.symm)
      · intro hz
        have hle : G g a b ≤ 0 := G_le_of_no_lt hg hv (fun a' b' hv' hlex hsh h0' => by
          have hz' := (IH a' b' hv' hlex).1.mp h0'
          have hne : a ≠ a' ∨ b ≠ b' := by unfold LexLt at hlex; omega
          exact no_Z_share hz hz' hne hsh)
        omega
    refine ⟨hZ, ?_⟩
    constructor
    · intro h1
      by_contra hnw
      have hnz : ¬ ZPair a b := fun hz => by have := hZ.mpr hz; omega
      obtain ⟨a', b', hv', hlex, hsh, hw'⟩ := exists_W_lt hv hnz hnw
      have h1' := (IH a' b' hv' hlex).2.mpr hw'
      have hne : a ≠ a' ∨ b ≠ b' := by unfold LexLt at hlex; omega
      exact G_ne_of_share hg hv hv' hne hsh (h1.trans h1'.symm)
    · intro hw
      have hne0 : G g a b ≠ 0 := fun h0 => not_Z_and_W (hZ.mp h0) hw
      have hle : G g a b ≤ 1 := G_le_of_no_lt hg hv (fun a' b' hv' hlex hsh h1' => by
        have hw' := (IH a' b' hv' hlex).2.mp h1'
        have hne : a ≠ a' ∨ b ≠ b' := by unfold LexLt at hlex; omega
        exact no_W_share hw hw' hne hsh)
      omega

private lemma G_eq_zero_imp_eq {g : Position → ℕ} (hg : IsGrundy g) {a b : ℕ}
    (hv : ValidPair a b) (h0 : G g a b = 0) : a = b :=
  ((G_char_zero_one hg _ a b rfl hv).1.mp h0).1

private lemma G_eq_one_imp_sub_le {g : Position → ℕ} (hg : IsGrundy g) {a b : ℕ}
    (hv : ValidPair a b) (h1 : G g a b = 1) : b - a ≤ 6 := by
  have hw := (G_char_zero_one hg _ a b rfl hv).2.mp h1
  rcases hw with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> omega

private lemma loop_mod_eight_eq_zero {g : Position → ℕ} (hg : IsGrundy g) {a : ℕ}
    (hge : 2 ≤ G g a a) : a % 8 = 0 := by
  have hv : ValidPair a a := ⟨le_refl a, rfl⟩
  have hchar := G_char_zero_one hg _ a a rfl hv
  have hnz : ¬ GoodGap a := fun hga => by have := hchar.1.mpr ⟨rfl, hga⟩; omega
  have hnw : a % 4 ≠ 2 := fun hm => by have := hchar.2.mpr (Or.inl ⟨rfl, hm⟩); omega
  by_contra h8
  have hcases : a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨
      a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · exact hnz (goodGap_odd (by omega))
  · exact hnw (by omega)
  · exact hnz (goodGap_odd (by omega))
  · exact hnz (Or.inr ⟨1, a / 8, by omega⟩)
  · exact hnz (goodGap_odd (by omega))
  · exact hnw (by omega)
  · exact hnz (goodGap_odd (by omega))

/-! ## Section 4: Counting bound for colors `c ≥ 2` -/

private lemma card_filter_mod_Ioc (A B m r : ℕ) (hm : 0 < m) :
    ((Finset.Ioc A B).filter (fun z => z % m = r)).card ≤ (B - A) / m + 1 := by
  have hle : ((Finset.Ioc A B).filter (fun z => z % m = r)).card ≤
      (Finset.range ((B - A) / m + 1)).card :=
    Finset.card_le_card_of_injOn (fun z => (z - A - 1) / m)
      (fun z hz => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hz ⊢
        have h1 : z - A - 1 ≤ B - A := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right h1))
      (fun z1 hz1 z2 hz2 heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hz1 hz2
        dsimp only at heq
        have hsub1 : (z1 - A - 1) + (A + 1) = z1 := by omega
        have hsub2 : (z2 - A - 1) + (A + 1) = z2 := by omega
        have hmod_eq : (z1 - A - 1) % m = (z2 - A - 1) % m := by
          have hm1 : ((z1 - A - 1) + (A + 1)) % m = ((z2 - A - 1) + (A + 1)) % m := by
            rw [hsub1, hsub2, hz1.2, hz2.2]
          have hqm1 : (z1 - A - 1) % m < m := Nat.mod_lt _ hm
          have hqm2 : (z2 - A - 1) % m < m := Nat.mod_lt _ hm
          have hadd1 : ((z1 - A - 1) + (A + 1)) % m = ((z1 - A - 1) % m + (A + 1) % m) % m :=
            Nat.add_mod _ _ _
          have hadd2 : ((z2 - A - 1) + (A + 1)) % m = ((z2 - A - 1) % m + (A + 1) % m) % m :=
            Nat.add_mod _ _ _
          have hqm3 : (A + 1) % m < m := Nat.mod_lt _ hm
          rw [hadd1, hadd2] at hm1
          have h1 : ((z1 - A - 1) % m + (A + 1) % m) % m =
              if (z1 - A - 1) % m + (A + 1) % m < m then (z1 - A - 1) % m + (A + 1) % m
              else (z1 - A - 1) % m + (A + 1) % m - m := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
          have h2 : ((z2 - A - 1) % m + (A + 1) % m) % m =
              if (z2 - A - 1) % m + (A + 1) % m < m then (z2 - A - 1) % m + (A + 1) % m
              else (z2 - A - 1) % m + (A + 1) % m - m := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at hm1
          split_ifs at hm1 <;> omega
        have hd1 := Nat.div_add_mod (z1 - A - 1) m
        have hd2 := Nat.div_add_mod (z2 - A - 1) m
        rw [heq] at hd1
        omega)
  simpa only [Finset.card_range] using hle

section Counting

open Classical

private def Sel (g : Position → ℕ) (c u v : ℕ) : Prop :=
  ValidPair u v ∧ G g u v = c

private def Uses (u v z : ℕ) : Prop :=
  z = u ∨ z = v ∨ z = u + v

private def UsedAt (g : Position → ℕ) (c T z : ℕ) : Prop :=
  ∃ u v : ℕ, Sel g c u v ∧ v ≤ T ∧ Uses u v z

private def FreeAt (g : Position → ℕ) (c T z : ℕ) : Prop :=
  ¬ UsedAt g c T z

private lemma freeAt_mono (g : Position → ℕ) (c : ℕ) {T1 T2 z : ℕ} (hT : T1 ≤ T2)
    (hf : FreeAt g c T2 z) : FreeAt g c T1 z := by
  rintro ⟨u, v, hs, hv, hu⟩
  exact hf ⟨u, v, hs, hv.trans hT, hu⟩

private lemma sel_unique_of_uses (g : Position → ℕ) (hg : IsGrundy g) (c : ℕ)
    {u1 v1 u2 v2 z : ℕ} (hs1 : Sel g c u1 v1) (hs2 : Sel g c u2 v2)
    (hu1 : Uses u1 v1 z) (hu2 : Uses u2 v2 z) : u1 = u2 ∧ v1 = v2 := by
  by_contra hne
  have hne' : u1 ≠ u2 ∨ v1 ≠ v2 := by tauto
  have hsh : ShareMag u1 v1 u2 v2 := by
    unfold Uses at hu1 hu2
    unfold ShareMag
    omega
  exact G_ne_of_share hg hs1.1 hs2.1 hne' hsh (hs1.2.trans hs2.2.symm)

private lemma mod24_of_mod3_mod8 {z r : ℕ} (h3 : z % 3 = r) (h8 : z % 8 = 0) :
    z % 24 = (r * 16) % 24 := by
  have hlt : r < 3 := by omega
  have h1 : z = 24 * (z / 24) + z % 24 := (Nat.div_add_mod z 24).symm
  have h2 : z % 24 < 24 := Nat.mod_lt z (by decide)
  have h3' : (z % 24) % 3 = r := by omega
  have h8' : (z % 24) % 8 = 0 := by omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

private lemma div3_div8 {x T D : ℕ} (h : T = x + 3 * D) : (T - x) / 24 = D / 8 := by
  have h1 : T - x = 3 * D := by omega
  rw [h1, show (24 : ℕ) = 3 * 8 by rfl, Nat.mul_div_mul_left D 8 (by decide)]

private lemma half_sub_div3 {x T D : ℕ} (h : T = x + 3 * D) : (T / 2 - x / 2) / 3 = D / 2 := by
  have h1 : 3 * (D / 2) ≤ T / 2 - x / 2 := by omega
  have h2 : T / 2 - x / 2 < 3 * (D / 2 + 1) := by omega
  have hge : D / 2 ≤ (T / 2 - x / 2) / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hlt : (T / 2 - x / 2) / 3 < D / 2 + 1 := Nat.div_lt_of_lt_mul h2
  omega

private lemma half_sub_div24 {x T D : ℕ} (h : T = x + 3 * D) :
    (T / 2 - x / 2) / 24 ≤ D / 16 := by
  have h1 : T / 2 - x / 2 ≤ (3 * D + 1) / 2 := by omega
  have h2 : (T / 2 - x / 2) / 24 ≤ ((3 * D + 1) / 2) / 24 := Nat.div_le_div_right h1
  rw [Nat.div_div_eq_div_mul] at h2
  have hmod : D % 16 < 16 := Nat.mod_lt D (by decide)
  have hdiv : 16 * (D / 16) + D % 16 = D := Nat.div_add_mod D 16
  have hlt : 3 * D + 1 < 48 * (D / 16 + 1) := by omega
  have h3 : (3 * D + 1) / 48 < D / 16 + 1 := Nat.div_lt_of_lt_mul hlt
  omega

private lemma sum_mod3_props {x T u v y : ℕ} (hle : u ≤ v) (huv : u % 3 = v % 3)
    (hsum : u + v = y) (hx : x < y) (hT : y ≤ T) (hym : y % 3 = x % 3) :
    u % 3 = (3 - x % 3) % 3 ∧ v % 3 = (3 - x % 3) % 3 ∧ u ≤ T / 2 ∧ x / 2 < v := by omega

private lemma combine_stepE {c D S C F P L : ℕ} (hc : 2 ≤ c)
    (hpart : D = S + C + F + 2 * P + L) (hFP : F + P ≤ c - 1) (hC : C ≤ c - 1)
    (hL : L ≤ D / 8 + 1) (hS : 2 * S ≤ 2 * c + (D / 2 + 1) + (D / 16 + 1)) :
    19 * D ≤ 128 * c - 32 := by
  have h1 : 8 * (D / 8) ≤ D := Nat.mul_div_le D 8
  have h2 : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
  have h3 : 16 * (D / 16) ≤ D := Nat.mul_div_le D 16
  generalize D / 8 = q8 at hL h1
  generalize D / 2 = q2 at hS h2
  generalize D / 16 = q16 at hS h3
  omega

private lemma stepA_and_partition (g : Position → ℕ) (hg : IsGrundy g) (c : ℕ)
    (T x : ℕ) (hxT : x ≤ T) (hmod : x % 3 = T % 3) (hfree : FreeAt g c T x) :
    let D := (T - x) / 3
    let Pts := (Finset.Icc 1 D).image (fun k => x + 3 * k)
    let SSet := Pts.filter (fun y => ∃ u v, Sel g c u v ∧ v ≤ T ∧ u + v = y)
    let CSet := Pts.filter (fun y => ∃ u, Sel g c u y ∧ 0 < u ∧ u < x)
    let FSet := Pts.filter (fun y => FreeAt g c T y)
    let LSet := Pts.filter (fun y => Sel g c y y)
    let P_lo := Pts.filter (fun y => ∃ v, Sel g c y v ∧ y < v ∧ v ≤ T)
    D = SSet.card + CSet.card + FSet.card + 2 * P_lo.card + LSet.card ∧
    FSet.card + P_lo.card ≤ c - 1 := by
  intro D Pts SSet CSet FSet LSet P_lo
  let P_hi := Pts.filter (fun y => ∃ u, Sel g c u y ∧ x < u ∧ u < y)
  have hT_eq : T = x + 3 * D := by omega
  have hmem_Pts : ∀ y, y ∈ Pts ↔ x < y ∧ y ≤ T ∧ y % 3 = x % 3 := by
    intro y
    simp only [Pts, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      omega
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(y - x) / 3, ⟨by omega, by omega⟩, by omega⟩
  have hPts_card : Pts.card = D := by
    rw [Finset.card_image_of_injective _ (fun k1 k2 heq => by omega)]
    simp
  have hP_card : P_lo.card = P_hi.card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn
        (fun y => if h : ∃ v, Sel g c y v ∧ y < v ∧ v ≤ T then Classical.choose h else 0) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, P_lo, Finset.mem_filter] at hy
        obtain ⟨hyPts, hex⟩ := hy
        have hspec := Classical.choose_spec hex
        simp only [Finset.mem_coe, dif_pos hex, P_hi, Finset.mem_filter]
        refine ⟨(hmem_Pts _).mpr ?_, y, hspec.1, ?_, hspec.2.1⟩
        · have hy' := (hmem_Pts y).mp hyPts
          have hmv := hspec.1.1.2
          omega
        · exact ((hmem_Pts y).mp hyPts).1
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.mem_coe, P_lo, Finset.mem_filter] at hy1 hy2
        simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
        have h1 := Classical.choose_spec hy1.2
        have h2 := Classical.choose_spec hy2.2
        have huniq := sel_unique_of_uses g hg c h1.1 h2.1
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inl heq))
        exact huniq.1
    · refine Finset.card_le_card_of_injOn
        (fun y => if h : ∃ u, Sel g c u y ∧ x < u ∧ u < y then Classical.choose h else 0) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, P_hi, Finset.mem_filter] at hy
        obtain ⟨hyPts, hex⟩ := hy
        have hspec := Classical.choose_spec hex
        simp only [Finset.mem_coe, dif_pos hex, P_lo, Finset.mem_filter]
        have hy' := (hmem_Pts y).mp hyPts
        have hmv := hspec.1.1.2
        refine ⟨(hmem_Pts _).mpr ⟨hspec.2.1, by omega, by omega⟩, y, hspec.1, hspec.2.2, hy'.2.1⟩
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.mem_coe, P_hi, Finset.mem_filter] at hy1 hy2
        simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
        have h1 := Classical.choose_spec hy1.2
        have h2 := Classical.choose_spec hy2.2
        have huniq := sel_unique_of_uses g hg c h1.1 h2.1
          (Or.inl rfl) (Or.inl heq)
        exact huniq.2
  have hQ_disj_FL : Disjoint FSet LSet := Finset.disjoint_left.mpr fun y hyF hyL => by
    simp only [FSet, LSet, Finset.mem_filter] at hyF hyL
    have hy' := (hmem_Pts y).mp hyF.1
    exact hyF.2 ⟨y, y, hyL.2, hy'.2.1, Or.inl rfl⟩
  have hQ_disj_FPlo : Disjoint FSet P_lo := Finset.disjoint_left.mpr fun y hyF hyP => by
    simp only [FSet, P_lo, Finset.mem_filter] at hyF hyP
    obtain ⟨v, hsv, _, hvT⟩ := hyP.2
    exact hyF.2 ⟨y, v, hsv, hvT, Or.inl rfl⟩
  have hQ_disj_FPhi : Disjoint FSet P_hi := Finset.disjoint_left.mpr fun y hyF hyP => by
    simp only [FSet, P_hi, Finset.mem_filter] at hyF hyP
    obtain ⟨u, hsu, _, _⟩ := hyP.2
    have hy' := (hmem_Pts y).mp hyF.1
    exact hyF.2 ⟨u, y, hsu, hy'.2.1, Or.inr (Or.inl rfl)⟩
  have hQ_disj_LPlo : Disjoint LSet P_lo := Finset.disjoint_left.mpr fun y hyL hyP => by
    simp only [LSet, P_lo, Finset.mem_filter] at hyL hyP
    obtain ⟨v, hsv, hyv, _⟩ := hyP.2
    have := sel_unique_of_uses g hg c hyL.2 hsv (Or.inl rfl) (Or.inl rfl)
    omega
  have hQ_disj_LPhi : Disjoint LSet P_hi := Finset.disjoint_left.mpr fun y hyL hyP => by
    simp only [LSet, P_hi, Finset.mem_filter] at hyL hyP
    obtain ⟨u, hsu, _, huy⟩ := hyP.2
    have := sel_unique_of_uses g hg c hyL.2 hsu (Or.inl rfl) (Or.inr (Or.inl rfl))
    omega
  have hQ_disj_PloPhi : Disjoint P_lo P_hi := Finset.disjoint_left.mpr fun y hy1 hy2 => by
    simp only [P_lo, P_hi, Finset.mem_filter] at hy1 hy2
    obtain ⟨v, hsv, hyv, _⟩ := hy1.2
    obtain ⟨u, hsu, _, huy⟩ := hy2.2
    have := sel_unique_of_uses g hg c hsv hsu (Or.inl rfl) (Or.inr (Or.inl rfl))
    omega
  let Q := ((FSet ∪ LSet) ∪ P_lo) ∪ P_hi
  have hQ_card : Q.card = FSet.card + 2 * P_lo.card + LSet.card := by
    have h1 : Disjoint (FSet ∪ LSet) P_lo := Finset.disjoint_union_left.mpr ⟨hQ_disj_FPlo, hQ_disj_LPlo⟩
    have h2 : Disjoint ((FSet ∪ LSet) ∪ P_lo) P_hi :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hQ_disj_FPhi, hQ_disj_LPhi⟩,
        hQ_disj_PloPhi⟩
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
      Finset.card_union_of_disjoint hQ_disj_FL, ← hP_card]
    omega
  have hSC_disj : Disjoint SSet CSet := Finset.disjoint_left.mpr fun y hyS hyC => by
    simp only [SSet, CSet, Finset.mem_filter] at hyS hyC
    obtain ⟨u1, v1, hs1, _, hsum⟩ := hyS.2
    obtain ⟨u2, hs2, hu2pos, _⟩ := hyC.2
    have ⟨rfl, rfl⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inr hsum.symm)) (Or.inr (Or.inl rfl))
    omega
  have hSQ_disj : Disjoint SSet Q := Finset.disjoint_left.mpr fun y hyS hyQ => by
    simp only [SSet, Finset.mem_filter] at hyS
    obtain ⟨hyPts, u1, v1, hs1, hv1T, hsum⟩ := hyS
    have hypos : 0 < y := by have := (hmem_Pts y).mp hyPts; omega
    simp only [Q, FSet, LSet, P_lo, P_hi, Finset.mem_union, Finset.mem_filter] at hyQ
    rcases hyQ with ((⟨_, hf⟩ | ⟨_, hl⟩) | ⟨_, v2, hs2, hyv, _⟩) | ⟨_, u2, hs2, hxu, _⟩
    · exact hf ⟨u1, v1, hs1, hv1T, Or.inr (Or.inr hsum.symm)⟩
    · obtain ⟨hu1y, hv1y⟩ := sel_unique_of_uses g hg c hs1 hl (Or.inr (Or.inr hsum.symm)) (Or.inl rfl)
      omega
    · obtain ⟨hu1y, hv1y⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inr hsum.symm)) (Or.inl rfl)
      omega
    · obtain ⟨hu1y, hv1y⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inr hsum.symm)) (Or.inr (Or.inl rfl))
      omega
  have hCQ_disj : Disjoint CSet Q := Finset.disjoint_left.mpr fun y hyC hyQ => by
    simp only [CSet, Finset.mem_filter] at hyC
    obtain ⟨hyPts, u1, hs1, _, hu1x⟩ := hyC
    have hy' := (hmem_Pts y).mp hyPts
    simp only [Q, FSet, LSet, P_lo, P_hi, Finset.mem_union, Finset.mem_filter] at hyQ
    rcases hyQ with ((⟨_, hf⟩ | ⟨_, hl⟩) | ⟨_, v2, hs2, _, _⟩) | ⟨_, u2, hs2, hxu, _⟩
    · exact hf ⟨u1, y, hs1, hy'.2.1, Or.inr (Or.inl rfl)⟩
    · have ⟨rfl, _⟩ := sel_unique_of_uses g hg c hs1 hl (Or.inr (Or.inl rfl)) (Or.inl rfl)
      omega
    · have ⟨rfl, _⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      omega
    · have ⟨rfl, _⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      omega
  have hcover : (SSet ∪ CSet) ∪ Q = Pts := by
    apply Finset.Subset.antisymm
    · intro y hy
      simp only [Q, SSet, CSet, FSet, LSet, P_lo, P_hi, Finset.mem_union, Finset.mem_filter] at hy
      tauto
    · intro y hy
      have hy' := (hmem_Pts y).mp hy
      by_cases hf : FreeAt g c T y
      · simp only [Q, FSet, Finset.mem_union, Finset.mem_filter]
        exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hy, hf⟩)))
      · unfold FreeAt UsedAt at hf
        push Not at hf
        obtain ⟨u, v, hsv, hvT, huses⟩ := hf
        by_cases hsum : u + v = y
        · simp only [SSet, Finset.mem_union, Finset.mem_filter]
          exact Or.inl (Or.inl ⟨hy, u, v, hsv, hvT, hsum⟩)
        · rcases huses with hu_eq | hv_eq | heq
          · subst hu_eq
            by_cases huv : y = v
            · subst huv
              simp only [Q, LSet, Finset.mem_union, Finset.mem_filter]
              exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hy, hsv⟩)))
            · have huvlt : y < v := lt_of_le_of_ne hsv.1.1 huv
              simp only [Q, P_lo, Finset.mem_union, Finset.mem_filter]
              exact Or.inr (Or.inl (Or.inr ⟨hy, v, hsv, huvlt, hvT⟩))
          · subst hv_eq
            by_cases huv : u = y
            · subst huv
              simp only [Q, LSet, Finset.mem_union, Finset.mem_filter]
              exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hy, hsv⟩)))
            · have huvlt : u < y := lt_of_le_of_ne hsv.1.1 huv
              have hux : u ≠ x := fun hux => hfree ⟨u, y, hsv, hvT, Or.inl hux.symm⟩
              have hu0 : 0 < u := by omega
              by_cases hlt : u < x
              · simp only [CSet, Finset.mem_union, Finset.mem_filter]
                exact Or.inl (Or.inr ⟨hy, u, hsv, hu0, hlt⟩)
              · simp only [Q, P_hi, Finset.mem_union, Finset.mem_filter]
                exact Or.inr (Or.inr ⟨hy, u, hsv, by omega, huvlt⟩)
          · exact (hsum heq.symm).elim
  have hpart : D = SSet.card + CSet.card + FSet.card + 2 * P_lo.card + LSet.card := by
    have hd1 : Disjoint (SSet ∪ CSet) Q := Finset.disjoint_union_left.mpr ⟨hSQ_disj, hCQ_disj⟩
    have hcard := congrArg Finset.card hcover
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hSC_disj,
      hQ_card, hPts_card] at hcard
    omega
  -- Now prove Step A: Q.card ≤ (c - 1) + (P_lo.card + LSet.card)
  let Q_lt := Q.filter (fun y => G g x y < c)
  let Q_gt := Q.filter (fun y => c < G g x y)
  have hQ_sub : Q ⊆ Pts := by
    intro y hy
    simp only [Q, FSet, LSet, P_lo, P_hi, Finset.mem_union, Finset.mem_filter] at hy
    tauto
  have hQ_ne_c : ∀ y ∈ Q, G g x y ≠ c := by
    intro y hy hgc
    have hy' := (hmem_Pts y).mp (hQ_sub hy)
    exact hfree ⟨x, y, ⟨⟨by omega, by omega⟩, hgc⟩, hy'.2.1, Or.inl rfl⟩
  have hQ_split : Q.card = Q_lt.card + Q_gt.card := by
    have hd : Disjoint Q_lt Q_gt := Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [Q_lt, Q_gt, Finset.mem_filter] at h1 h2; omega
    have hu : Q_lt ∪ Q_gt = Q := by
      ext y
      simp only [Q_lt, Q_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
      · intro hy
        rcases lt_or_gt_of_ne (hQ_ne_c y hy) with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hQ_lt_bound : Q_lt.card ≤ c - 1 := by
    have hle : Q_lt.card ≤ (Finset.Ico 1 c).card :=
      Finset.card_le_card_of_injOn (fun y => G g x y)
        (fun y hy => by
          simp only [Finset.mem_coe, Q_lt, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
          have hy' := (hmem_Pts y).mp (hQ_sub hy.1)
          have hne0 : G g x y ≠ 0 := fun h0 => by
            have := G_eq_zero_imp_eq hg ⟨by omega, by omega⟩ h0
            omega
          exact ⟨by omega, hy.2⟩)
        (fun y1 hy1 y2 hy2 heq => by
          by_contra hne
          simp only [Finset.mem_coe, Q_lt, Finset.mem_filter] at hy1 hy2
          have h1 := (hmem_Pts y1).mp (hQ_sub hy1.1)
          have h2 := (hmem_Pts y2).mp (hQ_sub hy2.1)
          exact G_ne_of_share hg ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inr hne)
            (Or.inl (Or.inl rfl)) heq)
    simpa only [Nat.card_Ico] using hle
  have hQ_gt_exists : ∀ y ∈ Q_gt,
      ∃ u v : ℕ, Sel g c u v ∧ u + v = x + y ∧ u ∈ P_lo ∪ LSet := by
    intro y hy
    simp only [Q_gt, Finset.mem_filter] at hy
    obtain ⟨hyQ, hgt⟩ := hy
    have hyPts := hQ_sub hyQ
    have hy' := (hmem_Pts y).mp hyPts
    have hvxy : ValidPair x y := ⟨by omega, by omega⟩
    obtain ⟨u, v, hvuv, hlex, hsh, hguv⟩ := G_exists_lt_of_lt hg hvxy hgt
    have hsv : Sel g c u v := ⟨hvuv, hguv⟩
    have hv_le_y : v ≤ y := by unfold LexLt at hlex; omega
    have hvT : v ≤ T := hv_le_y.trans hy'.2.1
    have hno_x : ¬ Uses u v x := fun hu => hfree ⟨u, v, hsv, hvT, hu⟩
    have hno_y : ¬ Uses u v y := by
      intro hu
      simp only [Q, FSet, LSet, P_lo, P_hi, Finset.mem_union, Finset.mem_filter] at hyQ
      rcases hyQ with ((⟨_, hf⟩ | ⟨_, hl⟩) | ⟨_, v0, hs0, hyv0, _⟩) | ⟨_, u0, hs0, hxu0, _⟩
      · exact hf ⟨u, v, hsv, hvT, hu⟩
      · obtain ⟨huy, hvy⟩ := sel_unique_of_uses g hg c hsv hl hu (Or.inl rfl)
        unfold LexLt at hlex; omega
      · obtain ⟨huy, hvy⟩ := sel_unique_of_uses g hg c hsv hs0 hu (Or.inl rfl)
        omega
      · obtain ⟨huy, hvy⟩ := sel_unique_of_uses g hg c hsv hs0 hu (Or.inr (Or.inl rfl))
        unfold LexLt at hlex; omega
    have huses_sum : Uses u v (x + y) := by
      unfold Uses at hno_x hno_y ⊢
      unfold ShareMag at hsh
      omega
    have hx_pos : 0 < x := by
      by_contra hx0
      have hx0' : x = 0 := by omega
      rw [hx0', Nat.zero_add] at huses_sum
      exact hno_y huses_sum
    have hsum_eq : u + v = x + y := by
      unfold Uses at huses_sum
      have := hvuv.1
      omega
    have hu_gt_x : x < u := by
      have : x ≤ u := by omega
      have hne : u ≠ x := fun hux => hno_x (Or.inl hux.symm)
      omega
    have hu_mod : u % 3 = x % 3 := by
      have := hvuv.2
      omega
    have huPts : u ∈ Pts := (hmem_Pts u).mpr ⟨hu_gt_x, by have := hvuv.1; omega, hu_mod⟩
    refine ⟨u, v, hsv, hsum_eq, ?_⟩
    simp only [Finset.mem_union, P_lo, LSet, Finset.mem_filter]
    by_cases huv : u = v
    · subst huv
      exact Or.inr ⟨huPts, hsv⟩
    · exact Or.inl ⟨huPts, v, hsv, lt_of_le_of_ne hvuv.1 huv, hvT⟩
  have hQ_gt_bound : Q_gt.card ≤ P_lo.card + LSet.card := by
    have hle : Q_gt.card ≤ (P_lo ∪ LSet).card :=
      Finset.card_le_card_of_injOn
        (fun y => if h : y ∈ Q_gt then Classical.choose (hQ_gt_exists y h) else 0)
        (fun y hy => by
          rw [Finset.mem_coe] at hy ⊢
          simp only [dif_pos hy]
          obtain ⟨_, _, _, hu⟩ := Classical.choose_spec (hQ_gt_exists y hy)
          exact hu)
        (fun y1 hy1 y2 hy2 heq => by
          rw [Finset.mem_coe] at hy1 hy2
          dsimp only at heq
          simp only [dif_pos hy1, dif_pos hy2] at heq
          obtain ⟨v1, hs1, hsum1, _⟩ := Classical.choose_spec (hQ_gt_exists y1 hy1)
          obtain ⟨v2, hs2, hsum2, _⟩ := Classical.choose_spec (hQ_gt_exists y2 hy2)
          have ⟨_, hv12⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inl rfl) (Or.inl heq)
          omega)
    rw [Finset.card_union_of_disjoint hQ_disj_LPlo.symm] at hle
    exact hle
  refine ⟨hpart, ?_⟩
  omega

private noncomputable def AllFree (g : Position → ℕ) (c T r : ℕ) : Finset ℕ :=
  (Finset.Icc 0 T).filter (fun z => z % 3 = r ∧ FreeAt g c T z)

private lemma stepB_allFree_le (g : Position → ℕ) (hg : IsGrundy g) (c : ℕ) (hc : 2 ≤ c)
    (T r : ℕ) : (AllFree g c T r).card ≤ c := by
  by_cases hne : (AllFree g c T r).Nonempty
  · let x := (AllFree g c T r).min' hne
    have hx_mem : x ∈ AllFree g c T r := Finset.min'_mem _ hne
    have hx_props : x ≤ T ∧ x % 3 = r ∧ FreeAt g c T x := by
      simpa only [AllFree, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and] using hx_mem
    let T' := x + 3 * ((T - x) / 3)
    have hT'le : T' ≤ T := by omega
    have hxT' : x ≤ T' := by omega
    have hmod : x % 3 = T' % 3 := by omega
    have hfree' : FreeAt g c T' x := freeAt_mono g c hT'le hx_props.2.2
    have hA := (stepA_and_partition g hg c T' x hxT' hmod hfree').2
    have hsub : (AllFree g c T r).erase x ⊆
        ((Finset.Icc 1 ((T' - x) / 3)).image (fun k => x + 3 * k)).filter (fun y => FreeAt g c T' y) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨hyx, hyA⟩ := hy
      have hy_min : x ≤ y := Finset.min'_le _ y hyA
      have hy_props : y ≤ T ∧ y % 3 = r ∧ FreeAt g c T y := by
        simpa only [AllFree, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and] using hyA
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(y - x) / 3, ⟨by omega, by omega⟩, by omega⟩, freeAt_mono g c hT'le hy_props.2.2⟩
    have hcard := Finset.card_le_card hsub
    have herase : ((AllFree g c T r).erase x).card + 1 = (AllFree g c T r).card :=
      Finset.card_erase_add_one hx_mem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma main_D_bound (g : Position → ℕ) (hg : IsGrundy g) (c : ℕ) (hc : 2 ≤ c)
    (T x : ℕ) (hxT : x ≤ T) (hmod : x % 3 = T % 3)
    (hfree : FreeAt g c T x) : 19 * ((T - x) / 3) ≤ 128 * c - 32 := by
  let D := (T - x) / 3
  let Pts := (Finset.Icc 1 D).image (fun k => x + 3 * k)
  let SSet := Pts.filter (fun y => ∃ u v, Sel g c u v ∧ v ≤ T ∧ u + v = y)
  let CSet := Pts.filter (fun y => ∃ u, Sel g c u y ∧ 0 < u ∧ u < x)
  let FSet := Pts.filter (fun y => FreeAt g c T y)
  let LSet := Pts.filter (fun y => Sel g c y y)
  let P_lo := Pts.filter (fun y => ∃ v, Sel g c y v ∧ y < v ∧ v ≤ T)
  have hT_eq : T = x + 3 * D := by omega
  have hmem_Pts : ∀ y, y ∈ Pts ↔ x < y ∧ y ≤ T ∧ y % 3 = x % 3 := by
    intro y
    simp only [Pts, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨(y - x) / 3, ⟨by omega, by omega⟩, by omega⟩
  obtain ⟨hpart, hFP⟩ := stepA_and_partition g hg c T x hxT hmod hfree
  change D = SSet.card + CSet.card + FSet.card + 2 * P_lo.card + LSet.card at hpart
  change FSet.card + P_lo.card ≤ c - 1 at hFP
  -- Step C1: CSet.card ≤ c - 1
  have hC_bound : CSet.card ≤ c - 1 := by
    have hle : CSet.card ≤ ((AllFree g c x (x % 3)).erase x).card :=
      Finset.card_le_card_of_injOn
        (fun y => if h : ∃ u, Sel g c u y ∧ 0 < u ∧ u < x then Classical.choose h else 0)
        (fun y hy => by
          simp only [Finset.mem_coe, CSet, Finset.mem_filter] at hy
          obtain ⟨hyPts, hex⟩ := hy
          have hspec := Classical.choose_spec hex
          have hy' := (hmem_Pts y).mp hyPts
          simp only [Finset.mem_coe, dif_pos hex, Finset.mem_erase, AllFree, Finset.mem_filter,
            Finset.mem_Icc]
          refine ⟨by omega, ⟨Nat.zero_le _, by omega⟩, ?_, ?_⟩
          · have := hspec.1.1.2; omega
          · rintro ⟨u', v', hs', hv'x, hu'⟩
            have ⟨_, hvy⟩ := sel_unique_of_uses g hg c hs' hspec.1 hu' (Or.inl rfl)
            omega)
        (fun y1 hy1 y2 hy2 heq => by
          simp only [Finset.mem_coe, CSet, Finset.mem_filter] at hy1 hy2
          dsimp only at heq
          simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
          have h1 := Classical.choose_spec hy1.2
          have h2 := Classical.choose_spec hy2.2
          exact (sel_unique_of_uses g hg c h1.1 h2.1 (Or.inl rfl) (Or.inl heq)).2)
    have hx_in : x ∈ AllFree g c x (x % 3) := by
      simp only [AllFree, Finset.mem_filter, Finset.mem_Icc, true_and]
      exact ⟨⟨Nat.zero_le x, le_refl x⟩, freeAt_mono g c hxT hfree⟩
    have herase : ((AllFree g c x (x % 3)).erase x).card + 1 = (AllFree g c x (x % 3)).card :=
      Finset.card_erase_add_one hx_in
    have hB := stepB_allFree_le g hg c hc x (x % 3)
    omega
  -- Step C2: LSet.card ≤ D / 8 + 1
  have hL_bound : LSet.card ≤ D / 8 + 1 := by
    let r24 := ((x % 3) * 16) % 24
    have hsub : LSet ⊆ (Finset.Ioc x T).filter (fun y => y % 24 = r24) := by
      intro y hy
      simp only [LSet, Finset.mem_filter, Finset.mem_Ioc] at hy ⊢
      have hy' := (hmem_Pts y).mp hy.1
      have h8 := loop_mod_eight_eq_zero hg (by rw [hy.2.2]; exact hc)
      exact ⟨⟨hy'.1, hy'.2.1⟩, mod24_of_mod3_mod8 hy'.2.2 h8⟩
    have hcard := (Finset.card_le_card hsub).trans (card_filter_mod_Ioc x T 24 r24 (by decide))
    rwa [div3_div8 hT_eq] at hcard
  -- Step D: 2 * SSet.card ≤ 2 * c + (D / 2 + 1) + (D / 16 + 1)
  have hS_bound : 2 * SSet.card ≤ 2 * c + (D / 2 + 1) + (D / 16 + 1) := by
    let uOf : ℕ → ℕ := fun y =>
      if h : ∃ u v, Sel g c u v ∧ v ≤ T ∧ u + v = y then Classical.choose h else 0
    let vOf : ℕ → ℕ := fun y => y - uOf y
    have huv_spec : ∀ y ∈ SSet, Sel g c (uOf y) (vOf y) ∧ vOf y ≤ T ∧ uOf y + vOf y = y := by
      intro y hy
      simp only [SSet, Finset.mem_filter] at hy
      have h1 := Classical.choose_spec hy.2
      obtain ⟨v, hsv, hvT, hsum⟩ := h1
      have hu_eq : uOf y = Classical.choose hy.2 := dif_pos hy.2
      have hv_eq : vOf y = v := by simp only [vOf, hu_eq]; omega
      rw [hu_eq, hv_eq]
      exact ⟨hsv, hvT, hsum⟩
    let r' := (3 - x % 3) % 3
    have huv_props : ∀ y ∈ SSet,
        uOf y % 3 = r' ∧ vOf y % 3 = r' ∧ uOf y ≤ T / 2 ∧ x / 2 < vOf y := by
      intro y hy
      obtain ⟨hsv, _, hsum⟩ := huv_spec y hy
      have hyPts : y ∈ Pts := (Finset.mem_filter.mp hy).1
      have hy' := (hmem_Pts y).mp hyPts
      exact sum_mod3_props hsv.1.1 hsv.1.2 hsum hy'.1 hy'.2.1 hy'.2.2
    have hu_inj : Set.InjOn uOf SSet := by
      intro y1 hy1 y2 hy2 heq
      obtain ⟨hs1, _, hsum1⟩ := huv_spec y1 hy1
      obtain ⟨hs2, _, hsum2⟩ := huv_spec y2 hy2
      have ⟨_, hv12⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inl rfl) (Or.inl heq)
      omega
    have hv_inj : Set.InjOn vOf SSet := by
      intro y1 hy1 y2 hy2 heq
      obtain ⟨hs1, _, hsum1⟩ := huv_spec y1 hy1
      obtain ⟨hs2, _, hsum2⟩ := huv_spec y2 hy2
      have ⟨hu12, _⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl heq))
      omega
    let S_u_low := SSet.filter (fun y => uOf y ≤ x / 2)
    let S_u_mid := SSet.filter (fun y => x / 2 < uOf y)
    let S_v_high := SSet.filter (fun y => T / 2 < vOf y)
    let S_v_mid := SSet.filter (fun y => vOf y ≤ T / 2)
    have hsplit_u : SSet.card = S_u_low.card + S_u_mid.card := by
      have hd : Disjoint S_u_low S_u_mid := Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [S_u_low, S_u_mid, Finset.mem_filter] at h1 h2; omega
      have hu : S_u_low ∪ S_u_mid = SSet := by
        ext y
        simp only [S_u_low, S_u_mid, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
        · intro hy
          rcases le_or_gt (uOf y) (x / 2) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hsplit_v : SSet.card = S_v_high.card + S_v_mid.card := by
      have hd : Disjoint S_v_high S_v_mid := Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [S_v_high, S_v_mid, Finset.mem_filter] at h1 h2; omega
      have hu : S_v_high ∪ S_v_mid = SSet := by
        ext y
        simp only [S_v_high, S_v_mid, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
        · intro hy
          rcases lt_or_ge (T / 2) (vOf y) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hlow_bound : S_u_low.card ≤ c := by
      have hle : S_u_low.card ≤ (AllFree g c (x / 2) r').card :=
        Finset.card_le_card_of_injOn uOf
          (fun y hy => by
            simp only [Finset.mem_coe, S_u_low, Finset.mem_filter, AllFree, Finset.mem_Icc] at hy ⊢
            obtain ⟨hs, _, _⟩ := huv_spec y hy.1
            obtain ⟨hm, _, _, hvgt⟩ := huv_props y hy.1
            refine ⟨⟨Nat.zero_le _, hy.2⟩, hm, ?_⟩
            rintro ⟨u', v', hs', hv'le, hu'⟩
            have ⟨_, hvv⟩ := sel_unique_of_uses g hg c hs' hs hu' (Or.inl rfl)
            omega)
          (fun y1 hy1 y2 hy2 heq => by
            rw [Finset.mem_coe] at hy1 hy2
            exact hu_inj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 heq)
      exact hle.trans (stepB_allFree_le g hg c hc (x / 2) r')
    have hhigh_bound : S_v_high.card ≤ c := by
      have hle : S_v_high.card ≤ (AllFree g c (T / 2) r').card :=
        Finset.card_le_card_of_injOn uOf
          (fun y hy => by
            simp only [Finset.mem_coe, S_v_high, Finset.mem_filter, AllFree, Finset.mem_Icc] at hy ⊢
            obtain ⟨hs, _, _⟩ := huv_spec y hy.1
            obtain ⟨hm, _, hule, _⟩ := huv_props y hy.1
            refine ⟨⟨Nat.zero_le _, hule⟩, hm, ?_⟩
            rintro ⟨u', v', hs', hv'le, hu'⟩
            have ⟨_, hvv⟩ := sel_unique_of_uses g hg c hs' hs hu' (Or.inl rfl)
            omega)
          (fun y1 hy1 y2 hy2 heq => by
            rw [Finset.mem_coe] at hy1 hy2
            exact hu_inj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 heq)
      exact hle.trans (stepB_allFree_le g hg c hc (T / 2) r')
    let ImgU := S_u_mid.image uOf
    let ImgV := S_v_mid.image vOf
    have hImgU_card : ImgU.card = S_u_mid.card :=
      Finset.card_image_of_injOn (fun y1 hy1 y2 hy2 heq => by
        rw [Finset.mem_coe] at hy1 hy2
        exact hu_inj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 heq)
    have hImgV_card : ImgV.card = S_v_mid.card :=
      Finset.card_image_of_injOn (fun y1 hy1 y2 hy2 heq => by
        rw [Finset.mem_coe] at hy1 hy2
        exact hv_inj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 heq)
    have hunion_bound : (ImgU ∪ ImgV).card ≤ D / 2 + 1 := by
      have hsub : ImgU ∪ ImgV ⊆ (Finset.Ioc (x / 2) (T / 2)).filter (fun z => z % 3 = r') := by
        intro z hz
        simp only [ImgU, ImgV, S_u_mid, S_v_mid, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_Ioc] at hz ⊢
        rcases hz with ⟨y, ⟨hyS, hgt⟩, rfl⟩ | ⟨y, ⟨hyS, hle⟩, rfl⟩
        · obtain ⟨hm, _, hule, _⟩ := huv_props y hyS
          exact ⟨⟨hgt, hule⟩, hm⟩
        · obtain ⟨_, hm, _, hvgt⟩ := huv_props y hyS
          exact ⟨⟨hvgt, hle⟩, hm⟩
      have hcard := (Finset.card_le_card hsub).trans
        (card_filter_mod_Ioc (x / 2) (T / 2) 3 r' (by decide))
      rwa [half_sub_div3 hT_eq] at hcard
    have hinter_bound : (ImgU ∩ ImgV).card ≤ D / 16 + 1 := by
      let r24' := (r' * 16) % 24
      have hsub : ImgU ∩ ImgV ⊆ (Finset.Ioc (x / 2) (T / 2)).filter (fun z => z % 24 = r24') := by
        intro z hz
        simp only [ImgU, ImgV, S_u_mid, S_v_mid, Finset.mem_inter, Finset.mem_image,
          Finset.mem_filter, Finset.mem_Ioc] at hz ⊢
        obtain ⟨⟨y1, ⟨hy1S, hgt1⟩, rfl⟩, ⟨y2, ⟨hy2S, _⟩, hv2eq⟩⟩ := hz
        obtain ⟨hs1, _, _⟩ := huv_spec y1 hy1S
        obtain ⟨hs2, _, _⟩ := huv_spec y2 hy2S
        obtain ⟨hm1, _, hule1, _⟩ := huv_props y1 hy1S
        have ⟨hu12, hv12⟩ := sel_unique_of_uses g hg c hs1 hs2 (Or.inl rfl) (Or.inr (Or.inl hv2eq.symm))
        have hloop : uOf y1 = vOf y1 := by rw [hv12, hv2eq]
        have h8 : uOf y1 % 8 = 0 := by
          have hg2 : 2 ≤ G g (uOf y1) (uOf y1) := by
            have := hs1.2
            rw [← hloop] at this
            omega
          exact loop_mod_eight_eq_zero hg hg2
        exact ⟨⟨hgt1, hule1⟩, mod24_of_mod3_mod8 hm1 h8⟩
      have hcard := (Finset.card_le_card hsub).trans
        (card_filter_mod_Ioc (x / 2) (T / 2) 24 r24' (by decide))
      have hdiv := half_sub_div24 hT_eq
      exact hcard.trans (Nat.add_le_add_right hdiv 1)
    have hmid_sum := Finset.card_union_add_card_inter ImgU ImgV
    rw [hImgU_card, hImgV_card] at hmid_sum
    linarith
  -- Step E: combine all bounds
  exact combine_stepE hc hpart hFP hC_bound hL_bound hS_bound

end Counting

private lemma pair_bound {g : Position → ℕ} (hg : IsGrundy g) {a b : ℕ} (hv : ValidPair a b) :
    (b - a) / 3 ≤ 7 * G g a b := by
  set c := G g a b with hc_def
  by_cases hc0 : c = 0
  · have := G_eq_zero_imp_eq hg hv hc0
    omega
  · by_cases hc1 : c = 1
    · have := G_eq_one_imp_sub_le hg hv hc1
      omega
    · have hc2 : 2 ≤ c := by omega
      let j := (b - a) / 3
      by_cases hj0 : j = 0
      · omega
      · have hba3 : a + 3 ≤ b := by have := hv.1; have := hv.2; omega
        let T := b - 3
        have haT : a ≤ T := by omega
        have hmod : a % 3 = T % 3 := by have := hv.2; omega
        have hfree : FreeAt g c T a := by
          rintro ⟨u, v, hsv, hvT, hu⟩
          have hab : Sel g c a b := ⟨hv, hc_def.symm⟩
          have ⟨_, hvb⟩ := sel_unique_of_uses g hg c hsv hab hu (Or.inl rfl)
          omega
        have hD := main_D_bound g hg c hc2 T a haT hmod hfree
        have hDj : (T - a) / 3 = j - 1 := by omega
        rw [hDj] at hD
        omega

end OMA.P_oeis_a271620_R1_H3_R1_H2

open OMA.S_oeis_a271620 OMA.P_oeis_a271620_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a271620_R1_H3_R1.H2 := by
  intro g hg a b hab
  by_cases h2 : 2 * a ≤ b
  · let x := b - 2 * a
    let y := a + b
    have hv : ValidPair x y := ⟨by omega, by omega⟩
    have hpos : posOfPair x y = ![0, a, b] := by
      funext i
      rcases fin3_cases i with rfl | rfl | rfl
      · rfl
      · change (y - x) / 3 = a; omega
      · change (2 * y + x) / 3 = b; omega
    have hb := pair_bound hg hv
    rw [G, hpos] at hb
    have hmin : min a (b - a) = (y - x) / 3 := by omega
    rw [hmin]
    exact hb
  · let a' := b - a
    let x := b - 2 * a'
    let y := a' + b
    have hv : ValidPair x y := ⟨by omega, by omega⟩
    have hpos : posOfPair x y = ![0, a', b] := by
      funext i
      rcases fin3_cases i with rfl | rfl | rfl
      · rfl
      · change (y - x) / 3 = a'; omega
      · change (2 * y + x) / 3 = b; omega
    have hrefl : g ![0, a', b] = g ![0, a, b] := by
      have h1 := grundy_reflect hg b (energy3 ![0, a, b]) ![0, a, b] rfl (by
        intro l
        rcases fin3_cases l with rfl | rfl | rfl
        · change 0 ≤ b; omega
        · change a ≤ b; omega
        · change b ≤ b; omega)
      have hswap : (fun l => b - (![0, a, b] : Position) l) =
          (![0, a', b] : Position) ∘ Equiv.swap (0 : Fin 3) 2 := by
        funext l
        rcases fin3_cases l with rfl | rfl | rfl
        · change b - 0 = (![0, a', b] : Position) (Equiv.swap (0 : Fin 3) 2 0)
          rw [Equiv.swap_apply_left]; rfl
        · change b - a = (![0, a', b] : Position) (Equiv.swap (0 : Fin 3) 2 1)
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl
        · change b - b = (![0, a', b] : Position) (Equiv.swap (0 : Fin 3) 2 2)
          rw [Equiv.swap_apply_right]; change b - b = 0; omega
      rw [hswap, grundy_perm hg (Equiv.swap (0 : Fin 3) 2)] at h1
      exact h1
    have hb := pair_bound hg hv
    rw [G, hpos, hrefl] at hb
    have hmin : min a (b - a) = (y - x) / 3 := by omega
    rw [hmin]
    exact hb
