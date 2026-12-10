import Mathlib

namespace OMA.WalkResponse
open scoped BigOperators

/-- Cubic truncated-power coefficient written with natural subtraction. -/
def B (j : ℕ) : ℝ := ((j+1).choose 3 : ℝ)
def correction (n j : ℕ) : ℝ := 2*B (j-n)-B (j-2*n)
def kernel (n j : ℕ) : ℝ := (n : ℝ)^2*j-B j+correction n j

theorem B_small {j : ℕ} (hj : j ≤ 1) : B j=0 := by
  unfold B
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  norm_num

theorem correction_small {n j : ℕ} (hj : j ≤ n+1) : correction n j=0 := by
  simp only [correction,B_small (j:=j-n) (by omega),B_small (j:=j-2*n) (by omega),mul_zero,sub_zero]

theorem correction_edge {n : ℕ} (hn : 0 < n) : correction n (n+2)=2 := by
  rw [correction,show n+2-n=2 by omega,B_small (j:=n+2-2*n) (by omega)]
  norm_num [B,Nat.choose]

/-- The scaled response rows for barriers 1,...,m-1, together with the
drift, distinguish every first-order signed change of a bounded jump law. -/
theorem response_injective {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ)
    (hd : ∑ i : Fin m, ((i.val+1 : ℕ) : ℝ)*w i=0)
    (h : ∀ n : ℕ, 0 < n → n < m → ∑ i : Fin m, kernel n (i.val+1)*w i=0) :
    w=0 := by
  classical
  let n₀:=m-1
  have hn₀ : 0 < n₀ := by dsimp [n₀]; omega
  have hn₁ : n₀ < m := by dsimp [n₀]; omega
  have row (n : ℕ) :
      (∑ i : Fin m, kernel n (i.val+1)*w i) =
        (n : ℝ)^2*(∑ i : Fin m, ((i.val+1 : ℕ):ℝ)*w i) -
        (∑ i : Fin m, B (i.val+1)*w i) +
        ∑ i : Fin m, correction n (i.val+1)*w i := by
    simp only [kernel,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have tail : (∑ i : Fin m, correction n₀ (i.val+1)*w i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi:=i.isLt
    rw [correction_small (by dsimp [n₀]; omega),zero_mul]
  have hb : (∑ i : Fin m, B (i.val+1)*w i)=0 := by
    have hh:=h _ hn₀ hn₁
    rw [row,hd,tail] at hh
    linarith
  have hcorr (n : ℕ) (hn : 0 < n) (hn' : n < m) : (∑ i : Fin m, correction n (i.val+1)*w i)=0 := by
    simpa only [row,hd,hb,mul_zero,sub_zero,zero_add] using h n hn hn'
  have hhigh (i : Fin m) (hi : 2 ≤ i.val) : w i=0 := by
    by_contra hw
    let S := Finset.univ.filter (fun j : Fin m => 2 ≤ j.val ∧ w j ≠ 0)
    have hiS : i∈S := by simp [S,hi,hw]
    let k := S.max' ⟨i,hiS⟩
    have hkS : k∈S := Finset.max'_mem _ _
    have hk := (Finset.mem_filter.mp hkS).2
    let n:=k.val-1
    have hn : 0 < n := by dsimp [n]; omega
    have hn' : n < m := by dsimp [n]; have := k.isLt; omega
    have he:=hcorr n hn hn'
    rw [Finset.sum_eq_single k] at he
    · have hed : k.val+1=n+2 := by dsimp [n]; omega
      rw [hed,correction_edge hn] at he
      exact hk.2 (by linarith)
    · intro j _ hj
      by_cases hjk : j.val < k.val
      · rw [correction_small (by dsimp [n]; omega),zero_mul]
      · have hgt : k.val < j.val := by
          have heq : j.val ≠ k.val := fun e => hj (Fin.ext e)
          omega
        have hz : w j=0 := by
          by_contra hjw
          have hjS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hjw⟩
          have hle : j ≤ k := Finset.le_max' _ _ hjS
          exact (not_le_of_gt hgt) hle
        rw [hz,mul_zero]
    · simp
  let j₂ : Fin m := ⟨1,by omega⟩
  have h2 : w j₂=0 := by
    rw [Finset.sum_eq_single j₂] at hb
    · simpa [j₂,B,Nat.choose] using hb
    · intro j _ hj
      by_cases h' : 2 ≤ j.val
      · rw [hhigh j h',mul_zero]
      · have hneq : j.val ≠ 1 := fun e => hj (Fin.ext e)
        have hz : j.val=0 := by omega
        rw [hz,B_small (by omega),zero_mul]
    · simp
  let j₁ : Fin m := ⟨0,by omega⟩
  have hsmall (j : Fin m) (hj : j ≠ j₁) : w j=0 := by
    by_cases h' : 2 ≤ j.val
    · exact hhigh _ h'
    · have hneq : j.val ≠ 0 := fun e => hj (Fin.ext e)
      have he : j=j₂ := Fin.ext (by dsimp [j₂]; omega)
      rwa [he]
  have h1 : w j₁=0 := by
    rw [Finset.sum_eq_single j₁] at hd
    · simpa [j₁] using hd
    · intro j _ hj; rw [hsmall j hj,mul_zero]
    · simp
  funext j
  by_cases h' : j=j₁
  · exact h' ▸ h1
  · exact hsmall j h'

end OMA.WalkResponse
