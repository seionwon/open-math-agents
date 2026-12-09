import Mathlib

/-! Exact finite-horizon ternary stopping cylinders for MO 507809, R1.H2.
    T is Dolcruz's canonical predecessor. -/
namespace TernaryStopping
open Function

def T (u : ℕ) := if u % 3 = 0 then 4 * (u / 3) else 2 * (u / 3) + u % 3 / 2

def factor (r : ℕ) := if r = 0 then 4 else 2

def deficit (r : ℕ) := if r = 1 then 2 else if r = 2 then 1 else 0

theorem transition (u : ℕ) :
    3 * T u + deficit (u % 3) = factor (u % 3) * u := by
  have h : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [T, deficit, factor, h] <;> omega

private theorem T_decomp (u : ℕ) :
    T u = factor (u % 3) * (u / 3) + u % 3 / 2 := by
  unfold T factor
  split <;> omega

private theorem factor_coprime (r k : ℕ) : (3 ^ k).Coprime (factor r) := by
  by_cases hr : r = 0
  · simpa [factor, hr] using (show Nat.Coprime 3 4 by decide).pow_left k
  · simpa [factor, hr] using (show Nat.Coprime 3 2 by decide).pow_left k

/-- One output digit and the successor modulo 3^k determine one starting
    residue modulo 3^(k+1), and conversely. -/
theorem mod_step (k u v : ℕ) :
    u ≡ v [MOD 3 * 3^k] ↔ u % 3 = v % 3 ∧ T u ≡ T v [MOD 3^k] := by
  have decomp (a : ℕ) : 3 * (a / 3) + a % 3 = a := by omega
  constructor
  · intro huv
    have hr : u % 3 = v % 3 := huv.of_dvd (dvd_mul_right 3 (3^k))
    have hs : 3 * (u/3) + u%3 ≡ 3 * (v/3) + u%3 [MOD 3 * 3^k] := by
      calc 3 * (u/3) + u%3 = u := decomp _
           _ ≡ v [MOD 3 * 3^k] := huv
           _ = 3 * (v/3) + u%3 := by rw [hr, decomp]
    have hq := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hs)
    refine ⟨hr, ?_⟩
    rw [T_decomp u, T_decomp v, hr]
    exact (hq.mul_left _).add_right _
  · rintro ⟨hr, hs⟩
    rw [T_decomp u, T_decomp v, hr] at hs
    have hq := Nat.ModEq.cancel_left_of_coprime (factor_coprime (v%3) k)
      (Nat.ModEq.add_right_cancel' _ hs)
    have h := (hq.mul_left' 3).add_right (v%3)
    calc u = 3 * (u/3) + u%3 := (decomp u).symm
         _ ≡ 3 * (v/3) + v%3 [MOD 3 * 3^k] := by simpa only [hr] using h
         _ = v := decomp v

def code : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, u => u % 3 + 3 * code k (T u)

theorem code_lt (k u : ℕ) : code k u < 3^k := by
  induction k generalizing u with
  | zero => simp [code]
  | succ k ih =>
    have h := ih (T u)
    rw [code, pow_succ]
    omega

theorem code_eq_iff (k u v : ℕ) : code k u = code k v ↔ u ≡ v [MOD 3^k] := by
  induction k generalizing u v with
  | zero => simp [code, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    rw [pow_succ', mod_step, ← ih]
    simp only [code]
    omega

/-- The digit words occur once each in every complete block of 3^k starts. -/
noncomputable def codeEquiv (k : ℕ) : Fin (3^k) ≃ Fin (3^k) := by
  let f : Fin (3^k) → Fin (3^k) := fun u => ⟨code k u, code_lt k u⟩
  have hf : Injective f := by
    intro u v h
    have hc := (code_eq_iff k u v).mp (congrArg Fin.val h)
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] using hc
  exact Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective.mp hf)⟩

def gain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, u => factor ((T^[k] u) % 3) * gain k u

def loss : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, u => factor ((T^[k] u) % 3) * loss k u + deficit ((T^[k] u) % 3) * 3^k

theorem exact_affine (k u : ℕ) : 3^k * T^[k] u + loss k u = gain k u * u := by
  induction k with
  | zero => simp [gain, loss]
  | succ k ih =>
    have h := transition (T^[k] u)
    rw [iterate_succ_apply', gain, loss, pow_succ]
    calc _ = 3^k * (3 * T (T^[k] u) + deficit ((T^[k] u) % 3)) +
                 factor ((T^[k] u) % 3) * loss k u := by ring
         _ = factor ((T^[k] u) % 3) * (3^k * T^[k] u + loss k u) := by rw [h]; ring
         _ = _ := by rw [ih]; ring

theorem loss_bound (k u : ℕ) : loss k u + 2 * 3^k ≤ 2 * 4^k := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    have hf (r : ℕ) : factor r ≤ 4 := by unfold factor; split <;> omega
    have hd (r : ℕ) : deficit r ≤ 2 := by unfold deficit; split_ifs <;> omega
    have h₁ := Nat.mul_le_mul_right (loss k u) (hf ((T^[k] u)%3))
    have h₂ := Nat.mul_le_mul_right (3^k) (hd ((T^[k] u)%3))
    rw [loss, pow_succ, pow_succ]
    omega

private theorem gain_ne (k u : ℕ) (hk : 0 < k) : 3^k ≠ gain k u := by
  cases k with
  | zero => omega
  | succ k =>
    have odd : Odd ((3 : ℕ)^(k+1)) := (show Odd (3:ℕ) by decide).pow
    obtain ⟨a,ha⟩ := odd
    rw [gain]
    unfold factor
    split <;> omega

theorem prefix_criterion (k u : ℕ) (hk : 0 < k) (hu : 0 < u) (large : loss k u ≤ u) :
    u ≤ T^[k] u ↔ 3^k < gain k u := by
  have he := exact_affine k u
  have hn := gain_ne k u hk
  constructor
  · intro h
    have hm := Nat.mul_le_mul_left (3^k) h
    have h' : 3^k * u ≤ gain k u * u := by omega
    have := Nat.le_of_mul_le_mul_right h' hu
    omega
  · intro h
    have hm := Nat.mul_le_mul_right u (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    have h' : 3^k * u ≤ 3^k * T^[k] u := by omega
    exact Nat.le_of_mul_le_mul_left h' (by positivity)

/-- Every prefix test at once becomes purely multiplicative past an explicit
    finite threshold, independent of the residue word. -/
theorem all_prefixes (N u : ℕ) (large : 2 * 4^N ≤ u) :
    (∀ k, 0 < k → k ≤ N → u ≤ T^[k] u) ↔
    (∀ k, 0 < k → k ≤ N → 3^k < gain k u) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) large
  have one (k : ℕ) (hp : 0 < k) (hk : k ≤ N) :=
    prefix_criterion k u hp hu (show loss k u ≤ u by
      have hb := loss_bound k u
      have hm : 4^k ≤ (4:ℕ)^N := Nat.pow_le_pow_right (by decide) hk
      omega)
  exact ⟨fun h k hp hk => (one k hp hk).mp (h k hp hk),
         fun h k hp hk => (one k hp hk).mpr (h k hp hk)⟩

private theorem gain_head (k u : ℕ) : gain (k+1) u = factor (u%3) * gain k (T u) := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    rw [gain, iterate_succ_apply, ih, gain]
    ring

private theorem loss_head (k u : ℕ) :
    loss (k+1) u = gain k (T u) * deficit (u%3) + 3 * loss k (T u) := by
  apply Nat.add_left_cancel (n := 3^(k+1) * T^[k+1] u)
  rw [exact_affine, gain_head, pow_succ, iterate_succ_apply]
  symm
  calc _ = 3 * (3^k * T^[k] (T u) + loss k (T u)) +
             gain k (T u) * deficit (u%3) := by ring
       _ = gain k (T u) * (3 * T u + deficit (u%3)) := by rw [exact_affine]; ring
       _ = _ := by rw [transition]; ring

def wordGain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, w => factor (w%3) * wordGain k (w/3)

def wordLoss : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => wordGain k (w/3) * deficit (w%3) + 3 * wordLoss k (w/3)

private theorem decode (k u : ℕ) :
    code (k+1) u % 3 = u%3 ∧ code (k+1) u / 3 = code k (T u) := by
  simp only [code]
  omega

theorem prefix_word (k N u : ℕ) (hk : k ≤ N) :
    wordGain k (code N u) = gain k u ∧ wordLoss k (code N u) = loss k u := by
  induction k generalizing N u with
  | zero => simp [wordGain, wordLoss, gain, loss]
  | succ k ih =>
    cases N with
    | zero => omega
    | succ n =>
      have h := ih n (T u) (by omega)
      have hd := decode n u
      simp only [wordGain, wordLoss, hd.1, hd.2, h.1, h.2, gain_head, loss_head, and_self]

def Ballot (N w : ℕ) := ∀ k, 0 < k → k ≤ N → 3^k < wordGain k w

/-- A sharp word-by-word test, valid at every positive starting value. -/
theorem exact_word_test (k N u : ℕ) (hk : 0 < k) (hN : k ≤ N) (hu : 0 < u) :
    u ≤ T^[k] u ↔ 3^k < wordGain k (code N u) ∧
      wordLoss k (code N u) ≤ (wordGain k (code N u) - 3^k) * u := by
  rw [(prefix_word k N u hN).1, (prefix_word k N u hN).2, Nat.sub_mul]
  have he := exact_affine k u
  have hn := gain_ne k u hk
  constructor
  · intro h
    have hm := Nat.mul_le_mul_left (3^k) h
    have h' : 3^k * u ≤ gain k u * u := by omega
    have := Nat.le_of_mul_le_mul_right h' hu
    exact ⟨by omega, by omega⟩
  · rintro ⟨ha, hl⟩
    have hg := Nat.mul_le_mul_right u (Nat.le_of_lt ha)
    exact Nat.le_of_mul_le_mul_left (show 3^k * u ≤ 3^k * T^[k] u by omega) (by positivity)

theorem ballot_iff (N u : ℕ) (large : 2 * 4^N ≤ u) :
    (∀ k, 0 < k → k ≤ N → u ≤ T^[k] u) ↔ Ballot N (code N u) := by
  rw [all_prefixes N u large]
  unfold Ballot
  exact ⟨fun h k hp hk => (prefix_word k N u hk).1.symm ▸ h k hp hk,
         fun h k hp hk => (prefix_word k N u hk).1 ▸ h k hp hk⟩

noncomputable def progressionCode (N a b : ℕ) (ha : Nat.Coprime 3 a) :
    Fin (3^N) ≃ Fin (3^N) := by
  let f : Fin (3^N) → Fin (3^N) := fun i => ⟨code N (a*i+b), code_lt N _⟩
  have hinj : Injective f := by
    intro i j h
    have hc := (code_eq_iff N (a*i+b) (a*j+b)).mp (congrArg Fin.val h)
    have hm := Nat.ModEq.cancel_left_of_coprime (ha.pow_left N)
      (Nat.ModEq.add_right_cancel' b hc)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm)
  exact Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem exact_progression_count (N a b : ℕ) (ha : Nat.Coprime 3 a) (hb : 2*4^N ≤ b) :
    Nat.card {i : Fin (3^N) // ∀ k, 0 < k → k ≤ N → a*i+b ≤ T^[k] (a*i+b)} =
    Nat.card {w : Fin (3^N) // Ballot N w} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (progressionCode N a b ha)
  intro i
  exact ballot_iff N (a*i+b) (by omega)

end TernaryStopping
