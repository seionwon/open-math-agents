import WalkResponseRank

namespace OMA.WalkResponse
open scoped BigOperators

private theorem sum_k (j : ℕ) :
    (∑ k ∈ Finset.range (j+1), (k : ℝ)) = ((j+1).choose 2 : ℝ) := by
  induction j with
  | zero => norm_num [Nat.choose]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    have he : (j+1+1).choose 2=(j+1).choose 1+(j+1).choose 2 := Nat.choose_succ_succ _ _
    rw [he,Nat.choose_one_right]
    push_cast; ring

/-- The convolution of two discrete linear ramps is a truncated cubic. -/
theorem two_ramps (j : ℕ) :
    (∑ k ∈ Finset.range (j+1), (k : ℝ)*(j-k : ℕ))=B j := by
  induction j with
  | zero => norm_num [B,Nat.choose]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hs : (∑ k ∈ Finset.range (j+1), (k : ℝ)*(j+1-k : ℕ)) =
        ∑ k ∈ Finset.range (j+1), ((k : ℝ)*(j-k : ℕ)+k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hlt:=Finset.mem_range.mp hk
      have hval : j+1-k=(j-k)+1 := by omega
      rw [hval]; push_cast; ring
    rw [hs,Finset.sum_add_distrib,ih,sum_k]
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero,B,Nat.choose_succ_succ]
    push_cast
    ring

theorem shifted_ramps (a j : ℕ) :
    (∑ k ∈ Finset.range (j+1), ((k-a : ℕ):ℝ)*(j-k : ℕ))=B (j-a) := by
  by_cases h : a≤j
  · have he : j+1=a+(j-a+1) := by omega
    rw [he,Finset.sum_range_add]
    have hzero : (∑ k ∈ Finset.range a, ((k-a : ℕ):ℝ)*(j-k : ℕ))=0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hlt:=Finset.mem_range.mp hk
      simp [Nat.sub_eq_zero_of_le (by omega : k≤a)]
    rw [hzero,zero_add,←two_ramps]
    apply Finset.sum_congr rfl
    intro k _
    rw [show a+k-a=k by omega,show j-(a+k)=j-a-k by omega]
  · have he : j-a=0 := by omega
    rw [he,B_small (by omega)]
    apply Finset.sum_eq_zero; intro k hk
    have hlt:=Finset.mem_range.mp hk
    simp [Nat.sub_eq_zero_of_le (by omega : k≤a)]

/-- The tent Green weight of the symmetric nearest-neighbour walk, evaluated at n-k. -/
def tent (n k : ℕ) : ℝ := (k : ℝ)-2*((k-n : ℕ):ℝ)+((k-2*n : ℕ):ℝ)

theorem tent_value (n k : ℕ) :
    tent n k = max 0 ((n : ℝ)-|(n : ℝ)-k|) := by
  unfold tent
  by_cases h : k≤n
  · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : k≤2*n)]
    have h' : (k : ℝ)≤n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    push_cast;ring
  · by_cases h' : k≤2*n
    · rw [Nat.cast_sub (by omega : n≤k),Nat.sub_eq_zero_of_le h']
      have h₁ : (n : ℝ)≤k := by exact_mod_cast (by omega : n≤k)
      have h₂ : (k : ℝ)≤2*(n : ℝ) := by exact_mod_cast h'
      rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
      push_cast;ring
    · rw [Nat.cast_sub (by omega : n≤k),Nat.cast_sub (by omega : 2*n≤k)]
      have h₁ : (n : ℝ)≤k := by exact_mod_cast (by omega : n≤k)
      have h₂ : 2*(n : ℝ)≤k := by exact_mod_cast (by omega : 2*n≤k)
      rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]
      push_cast;ring

/-- The exact clipped harmonic response expressed as a sum of Green weights. -/
theorem kernel_tent (n j : ℕ) : kernel n j =
    (n : ℝ)^2*j - ∑ k ∈ Finset.range (j+1), tent n k*(j-k : ℕ) := by
  simp only [tent,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    two_ramps,shifted_ramps,kernel,correction]
  ring

end OMA.WalkResponse
