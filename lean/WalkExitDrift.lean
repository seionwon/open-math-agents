import WalkExitDirichlet

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def drift (p : PMF ℤ) (a b : ℕ) : ℝ :=
  ∑ j ∈ band a b, (p j).toReal*(j : ℝ)

private theorem average_affine {a b : ℕ} {p : PMF ℤ}
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (A B C : ℝ) (f g : ℤ → ℝ) :
    ∑ j ∈ band a b, (p j).toReal*(A*f j+B*g j+C) =
      A*(∑ j ∈ band a b, (p j).toReal*f j)+B*(∑ j ∈ band a b, (p j).toReal*g j)+C := by
  calc
    _ = ∑ j ∈ band a b, (A*((p j).toReal*f j)+B*((p j).toReal*g j)+C*(p j).toReal) := by
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
          ←Finset.mul_sum,←Finset.mul_sum,band_total hp,mul_one]

/-- At a fair barrier, the drift decays inversely in the barrier distance. -/
theorem drift_test {a b n : ℕ} {p : PMF ℤ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b ≠ 0)
    (hf : signed p n 0=0) :
    |drift p a b| * (n : ℝ) ≤ ((a : ℝ)+b)^2 := by
  let K : ℝ := a+b
  let m := drift p a b
  let d : ℝ := if 0 ≤ m then 1 else -1
  have hd : |d|=1 := by dsimp [d]; split <;> norm_num
  have hdm : d*m = |m| := by dsimp [d]; split <;> rename_i h
                             · simp [abs_of_nonneg h]
                             · simp [abs_of_neg (lt_of_not_ge h)]
  have hK : 0≤K := by dsimp [K]; positivity
  let H := signed p n
  let g (y : ℤ) := K*d*((y : ℝ) - (n : ℝ)*H y) + |m| * ((n : ℝ)-|(y : ℝ)|)
  have hbnd (y : ℤ) (he : |(y : ℝ)-(n : ℝ)*H y| ≤ K) (hy : (n : ℝ) ≤ |(y : ℝ)|) : g y ≤ K^2 := by
    have hm : d*((y : ℝ)-(n : ℝ)*H y)≤K := (le_abs_self _).trans (by rw [abs_mul,hd,one_mul]; exact he)
    have ht := mul_le_mul_of_nonneg_left hm hK
    have ht' := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg m) (sub_nonpos.mpr hy)
    dsimp [g]
    nlinarith only [ht,ht']
  have hl (y : ℤ) (hy : y ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ))) : g y≤K^2 := by
    have hy0 : (y : ℝ)≤-(n : ℝ) := by exact_mod_cast hy.2
    have hy1 : 1-(n : ℝ)-a≤y := by exact_mod_cast hy.1
    apply hbnd
    · simp only [H,signed_left hn p hy.2,mul_neg,mul_one,sub_neg_eq_add]
      rw [abs_le]; dsimp [K]; constructor <;> linarith
    · rw [abs_of_nonpos (by linarith : (y : ℝ)≤0)]; linarith
  have hr (y : ℤ) (hy : y ∈ Icc (n : ℤ) ((n : ℤ)+b-1)) : g y≤K^2 := by
    have hy0 : (n : ℝ)≤y := by exact_mod_cast hy.1
    have hy1 : (y : ℝ)≤(n : ℝ)+b-1 := by exact_mod_cast hy.2
    apply hbnd
    · simp only [H,signed_right hn p hy.1,mul_one]
      rw [abs_le]; dsimp [K]; constructor <;> linarith
    · rw [abs_of_nonneg (by linarith : (0 : ℝ)≤y)]; exact hy0
  have hi (x : ℤ) (hx : x ∈ Ioo (-(n : ℤ)) n) :
      g x≤∑ j ∈ band a b, (p j).toReal*g (x+j) := by
    have hH : H x=∑ j ∈ band a b, (p j).toReal*H (x+j) := signed_step hp hx.1 hx.2
    let C := K*d*(x : ℝ) + |m| * ((n : ℝ)-|(x : ℝ)| - K)
    calc
      g x = K*d*(∑ j ∈ band a b, (p j).toReal*(j : ℝ))+
          (-K*d*(n : ℝ))*(∑ j ∈ band a b, (p j).toReal*H (x+j))+C := by
        change _ = K*d*m+_+C
        rw [←hH]
        dsimp only [g,C]
        linear_combination -K*hdm
      _ = _ := (average_affine hp (K*d) (-K*d*(n : ℝ)) C (fun j => (j : ℝ)) (fun j => H (x+j))).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hj1 : -(a : ℝ)≤(j : ℝ) := by exact_mod_cast hj'.1
        have hj2 : (j : ℝ)≤b := by exact_mod_cast hj'.2
        have hjK : |(j : ℝ)| ≤ K := abs_le.mpr (by dsimp [K]; constructor <;> linarith)
        have he := (abs_add_le (x : ℝ) (j : ℝ)).trans (add_le_add (le_refl |(x : ℝ)|) hjK)
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        dsimp only [g,C]
        push_cast
        nlinarith only [mul_nonneg (abs_nonneg m) (sub_nonneg.mpr he)]
  have hh := sub_max hn hb hp hpb g (K^2) hl hr hi 0 (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  simpa [g,H,hf,K,m] using hh

theorem zero_drift_of_eventual_fairness {a b : ℕ} {p : PMF ℤ} (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b ≠ 0)
    (hf : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) : drift p a b=0 := by
  obtain ⟨N,hN⟩ := hf
  by_contra h
  have hm := abs_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt ((((a : ℝ)+b)^2)/|drift p a b|)
  let n := k+N+1
  have hn : 0<n := by dsimp [n]; omega
  have hne : N≤n := by dsimp [n]; omega
  have hkn : (k : ℝ)≤(n : ℝ) := by exact_mod_cast (show k≤n by dsimp [n]; omega)
  have hlt := (div_lt_iff₀ hm).mp (hk.trans_le hkn)
  have hle := drift_test hn hb hp hpb ((signed_zero_iff _ _).2 (hN n hne))
  linarith [mul_comm (n : ℝ) |drift p a b|]

end OMA.IntervalWalk
