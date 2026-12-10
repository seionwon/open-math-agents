import WalkSimpleGreen
import WalkResponseKernel

namespace OMA.IntervalWalk
open Set MeasureTheory
open OMA.WalkResponse
open scoped BigOperators ENNReal

private theorem half_open_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ x : OpenSite n, f (((n:ℤ)-x.val).toNat)) = ∑ k ∈ Finset.Ioo 0 (2*n), f k := by
  apply Finset.sum_bij (fun x _ => ((n:ℤ)-x.val).toNat)
  · intro x _
    have h:=Finset.mem_Ioo.mp x.property
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  · intro x _ y _ h
    have hx:=Finset.mem_Ioo.mp x.property
    have hy:=Finset.mem_Ioo.mp y.property
    apply Subtype.ext; omega
  · intro k hk
    have h:=Finset.mem_Ioo.mp hk
    refine ⟨⟨(n:ℤ)-k,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩,Finset.mem_univ _,?_⟩
    simp
  · intro x _; rfl

private theorem reflected_sum (n : ℕ) (f : ℤ → ℝ) :
    (∑ x : OpenSite n, f (-x.val)) = ∑ x : OpenSite n, f x.val := by
  let flip (x : OpenSite n) : OpenSite n := ⟨-x.val, by
    have h:=Finset.mem_Ioo.mp x.property
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩
  apply Finset.sum_bij' (fun x _ => flip x) (fun x _ => flip x)
  · simp
  · simp
  · intro x _; apply Subtype.ext; simp [flip]
  · intro x _; apply Subtype.ext; simp [flip]
  · intro x _; rfl

private theorem tent_cast {n : ℕ} (x : OpenSite n) :
    simpleTent n x=tent n (((n:ℤ)-x.val).toNat) := by
  have hx:=Finset.mem_Ioo.mp x.property
  have hc : ((((n:ℤ)-x.val).toNat:ℕ):ℝ)=(n:ℝ)-(x.val:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ (n:ℤ)-x.val))
  have hreal : |(x.val:ℝ)| ≤ n := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  rw [tent_value,hc,sub_sub_cancel,max_eq_right (by linarith)]
  rfl

private theorem tent_zero_from {n k : ℕ} (h : 2*n ≤ k) : tent n k=0 := by
  rw [tent_value]
  have hh : (2:ℝ)*n ≤ k := by exact_mod_cast h
  rw [abs_of_nonpos (by linarith [show (0:ℝ)≤n by positivity]),max_eq_left (by linarith)]

private theorem add_ends (n : ℕ) (f : ℕ → ℝ) (h₀ : f 0=0) (h₂ : f (2*n)=0) :
    ∑ k ∈ Finset.Ioo 0 (2*n), f k = ∑ k ∈ Finset.range (2*n+1), f k := by
  apply Finset.sum_subset_zero_on_sdiff
  · intro k hk
    have h:=Finset.mem_Ioo.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    have h:=Finset.mem_sdiff.mp hk
    simp only [Finset.mem_range,Finset.mem_Ioo] at h
    rcases (by omega : k=0 ∨ k=2*n) with rfl|rfl <;> assumption
  · intro k _; rfl

private theorem ramp_total (a l : ℕ) :
    (∑ k ∈ Finset.range (l+1), ((k-a:ℕ):ℝ)) = ((l-a:ℕ):ℝ)*(((l-a:ℕ):ℝ)+1)/2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : a≤l
    · rw [show l+1-a=(l-a)+1 by omega]
      push_cast; ring
    · have h₁ : l-a=0 := by omega
      have h₂ : l+1-a=0 := by omega
      simp [h₁,h₂]

private theorem tent_total (n : ℕ) : (∑ x : OpenSite n, simpleTent n x)=(n:ℝ)^2 := by
  simp_rw [tent_cast]
  rw [half_open_sum,add_ends _ _ (by simp [tent]) (tent_zero_from (le_refl _))]
  simp only [tent,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have h₁:=ramp_total 0 (2*n)
  simp only [Nat.sub_zero] at h₁
  rw [h₁,ramp_total,ramp_total,show 2*n-n=n by omega,Nat.sub_self]
  push_cast;ring

private theorem slack_sum (n j : ℕ) :
    (∑ x : OpenSite n, simpleTent n x*((j-((n:ℤ)-x.val).toNat:ℕ):ℝ)) =
       ∑ k ∈ Finset.range (j+1), tent n k*(j-k:ℕ) := by
  simp_rw [tent_cast]
  rw [half_open_sum n (fun k => tent n k*((j-k:ℕ):ℝ)),add_ends _ _ (by simp [tent]) (by simp [tent_zero_from (le_refl (2*n))])]
  by_cases h : 2*n≤j
  · apply Finset.sum_subset_zero_on_sdiff
    · intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk
      have hh:=Finset.mem_sdiff.mp hk
      simp only [Finset.mem_range] at hh
      simp [tent_zero_from (n:=n) (k:=k) (by omega)]
    · intro k _; rfl
  · symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk
      have hh:=Finset.mem_sdiff.mp hk
      simp only [Finset.mem_range] at hh
      simp [show j-k=0 by omega]
    · intro k _; rfl

private theorem local_clip {n j : ℕ} (hn : 0<n) (x : OpenSite n) :
    (n:ℝ)*(signed simpleStep n (x.val+j)-signed simpleStep n (x.val-j)) =
    2*(j:ℝ) - ((j-((n:ℤ)-x.val).toNat:ℕ):ℝ) - ((j-((n:ℤ)+x.val).toNat:ℕ):ℝ) := by
  have hx:=Finset.mem_Ioo.mp x.property
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [simple_signed hn,simple_signed hn]
  have hplus : max (-(n:ℤ)) (min (n:ℤ) (x.val+j)) =
      x.val+j-((j-((n:ℤ)-x.val).toNat : ℕ):ℤ) := by omega
  have hminus : max (-(n:ℤ)) (min (n:ℤ) (x.val-j)) =
      x.val-j+((j-((n:ℤ)+x.val).toNat : ℕ):ℤ) := by omega
  rw [hplus,hminus]
  push_cast
  field_simp
  ring

/-- Exact signed response at the symmetric nearest-neighbour law. -/
theorem simple_kernel {n : ℕ} (hn : 0<n) (j : ℕ) :
    (n:ℝ)/2*greenAtZero hn (by decide : 0<1) simple_support simple_right
      (fun x : OpenSite n => signed simpleStep n (x.val+j)-signed simpleStep n (x.val-j)) =
      kernel n j := by
  let right (z : ℤ) := ((j-((n:ℤ)-z).toNat : ℕ):ℝ)
  let left (z : ℤ) := ((j-((n:ℤ)+z).toNat : ℕ):ℝ)
  have he : (∑ x : OpenSite n, simpleTent n x*left x.val) =
              ∑ x : OpenSite n, simpleTent n x*right x.val := by
    have h:=reflected_sum n (fun z => ((n:ℝ)-|(z:ℝ)|)*right z)
    simpa only [left,right,simpleTent,Int.cast_neg,abs_neg,sub_neg_eq_add] using h
  have hslack : (∑ x : OpenSite n, simpleTent n x*right x.val) =
           ∑ k ∈ Finset.range (j+1), tent n k*(j-k:ℕ) := slack_sum n j
  have hloc : ∀ x : OpenSite n, (n:ℝ)*(signed simpleStep n (x.val+j)-signed simpleStep n (x.val-j)) =
                  2*(j:ℝ)-right x.val-left x.val := local_clip hn
  rw [simple_green,Finset.mul_sum,kernel_tent]
  calc
    _ = (∑ x : OpenSite n, simpleTent n x*(2*(j:ℝ)-right x.val-left x.val))/2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [←hloc]
      ring
    _ = _ := by
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,he,hslack,tent_total]
      ring

end OMA.IntervalWalk
