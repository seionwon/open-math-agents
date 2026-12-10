import Mathlib

/-!
# Character bias under sampling disjoint pairs without replacement

For a binary coloring with a and b positions of each color, noMixed counts
the probability that j successive uniformly selected pairs are monochrome.
The finite survival bound gives the quantitative estimate for the
pairing construction in the sparse-recovery Fourier argument.
-/

namespace OMA.SparsePairs

noncomputable def noMixed : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j+1,a,b =>
      ((a:ℝ)*((a:ℝ)-1)*noMixed j (a-2) b +
       (b:ℝ)*((b:ℝ)-1)*noMixed j a (b-2)) /
      (((a:ℝ)+b)*((a:ℝ)+b-1))

theorem survive {s N : ℕ} (hp : 0 < N) (j a b : ℕ)
    (hn : a+b≤N) (ha : s+2*j≤a) (hb : s+2*j≤b) :
    noMixed j a b ≤ (1-2*(s:ℝ)^2/(N:ℝ)^2)^j := by
  induction j generalizing a b with
  | zero => simp [noMixed]
  | succ j ih =>
    have aa : 2≤a := by omega
    have bb : 2≤b := by omega
    have ia := ih (a-2) b (by omega) (by omega) (by omega)
    have ib := ih a (b-2) (by omega) (by omega) (by omega)
    let A : ℝ := a
    let B : ℝ := b
    let S : ℝ := s
    let M : ℝ := N
    have hA : (2:ℝ)≤A := by dsimp [A];exact_mod_cast aa
    have hB : (2:ℝ)≤B := by dsimp [B];exact_mod_cast bb
    have hS : 0≤S := by dsimp [S];positivity
    have hM : 0 < M := by dsimp [M];exact_mod_cast hp
    have sA : S≤A := by dsimp [S,A];exact_mod_cast (show s≤a by omega)
    have sB : S≤B := by dsimp [S,B];exact_mod_cast (show s≤b by omega)
    have hsum : A+B≤M := by dsimp [A,B,M];exact_mod_cast hn
    let D := (A+B)*(A+B-1)
    have dpos : 0 < D := mul_pos (by linarith) (by linarith)
    have dmax : D≤M^2 := by
      dsimp [D]
      have h := mul_self_le_mul_self (by linarith : 0≤A+B) hsum
      nlinarith
    have product : S*S≤A*B := mul_le_mul sA sB hS (by linarith)
    have drop : 2*S^2/M^2 ≤ 2*A*B/D := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hM) dpos).mpr
      have p := mul_le_mul dmax product (mul_nonneg hS hS) (sq_nonneg M)
      nlinarith
    have qa : 0≤1-2*S^2/M^2 := by
      have h4 : (2*S)*(2*S)≤M*M :=
        mul_self_le_mul_self (by linarith) (by linarith)
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
      nlinarith [sq_nonneg S]
    have coeff : (A*(A-1)+B*(B-1))/D ≤ 1-2*S^2/M^2 := by
      calc
        _ = 1-2*A*B/D := by field_simp [D,dpos.ne'];ring
        _ ≤ _ := by linarith
    let q := 1-2*S^2/M^2
    change noMixed (j+1) a b ≤ q^(j+1)
    rw [noMixed,pow_succ]
    change (A*(A-1)*noMixed j (a-2) b+B*(B-1)*noMixed j a (b-2))/D ≤ q^j*q
    have za : 0≤A*(A-1) := mul_nonneg (by linarith) (by linarith)
    have zb : 0≤B*(B-1) := mul_nonneg (by linarith) (by linarith)
    calc
      _ ≤ (A*(A-1)*q^j+B*(B-1)*q^j)/D :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ia za)
          (mul_le_mul_of_nonneg_left ib zb)) dpos.le
      _ = q^j*((A*(A-1)+B*(B-1))/D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left coeff (pow_nonneg qa j)

theorem exponential {s N : ℕ} (hp : 0 < N) (j a b : ℕ)
    (hn : a+b≤N) (ha : s+2*j≤a) (hb : s+2*j≤b) :
    noMixed j a b ≤ Real.exp ((j:ℝ)*(-2*(s:ℝ)^2/(N:ℝ)^2)) := by
  have bound := survive hp j a b hn ha hb
  have sm : (2*s:ℕ)≤N := by omega
  have hpR : (0:ℝ)<N := by exact_mod_cast hp
  have smR : (2:ℝ)*s≤N := by exact_mod_cast sm
  have s0 : (0:ℝ) ≤ s := by positivity
  have sq := mul_self_le_mul_self (by positivity : (0:ℝ)≤2*s) smR
  have h0 : 0≤1-2*(s:ℝ)^2/(N:ℝ)^2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos hpR)).mpr
    nlinarith [sq_nonneg (s:ℝ)]
  have ex := Real.add_one_le_exp (-2*(s:ℝ)^2/(N:ℝ)^2)
  rw [Real.exp_nat_mul]
  have step : 1-2*(s:ℝ)^2/(N:ℝ)^2 ≤ Real.exp (-2*(s:ℝ)^2/(N:ℝ)^2) := by
    calc
      _ = -2*(s:ℝ)^2/(N:ℝ)^2+1 := by ring
      _ ≤ _ := ex
  exact bound.trans (pow_le_pow_left₀ h0 step j)

end OMA.SparsePairs
