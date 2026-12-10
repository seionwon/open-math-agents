import WalkSupportMinors

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal

/-- A jump imbalance of absolute size at least four forbids two further pairs
of jump sizes. This is the order-three real Toeplitz determinant. -/
theorem fair_forbidden_pairs {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0))
    (hg : 3 < |(b : ℤ)-a|) :
    let s : ℤ := (b : ℤ)-a
    (p (s+2)=0 ∨ p (s-1)=0) ∧ (p (s-2)=0 ∨ p (s+1)=0) := by
  let s : ℤ := (b : ℤ)-a
  have hne : a≠b := by rintro rfl; simp at hg
  have hz : p s=0 := fair_support_missing_difference ha hb hp hpa hpb h hne
  have hd := fair_odd_toeplitz_zero (q:=1) ha hb hp hpa hpb h (by norm_num; exact hg)
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (p (s+j.val-i.val)).toReal
  replace hd : A.det=0 := hd
  rw [Matrix.det_fin_three] at hd
  norm_num [A] at hd
  have he3 : s+2-1=s+1 := by omega
  have he4 : s+1-2=s-1 := by omega
  simp only [he3,he4,hz,ENNReal.toReal_zero,zero_mul,mul_zero,zero_add,sub_zero] at hd
  have a1 : 0≤(p (s+2)).toReal := ENNReal.toReal_nonneg
  have b1 : 0≤(p (s-1)).toReal := ENNReal.toReal_nonneg
  have a2 : 0≤(p (s-2)).toReal := ENNReal.toReal_nonneg
  have b2 : 0≤(p (s+1)).toReal := ENNReal.toReal_nonneg
  change (p (s+2)=0 ∨ p (s-1)=0) ∧ (p (s-2)=0 ∨ p (s+1)=0)
  constructor
  · by_contra! hf
    have hA := ENNReal.toReal_pos hf.1 (p.apply_ne_top _)
    have hB := ENNReal.toReal_pos hf.2 (p.apply_ne_top _)
    nlinarith only [hd,mul_pos hA (mul_pos hB hB),mul_nonneg a2 (mul_nonneg b2 b2)]
  · by_contra! hf
    have hA := ENNReal.toReal_pos hf.1 (p.apply_ne_top _)
    have hB := ENNReal.toReal_pos hf.2 (p.apply_ne_top _)
    nlinarith only [hd,mul_pos hA (mul_pos hB hB),mul_nonneg a1 (mul_nonneg b1 b1)]

end OMA.IntervalWalk
