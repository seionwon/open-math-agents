import Mathlib

/-!
# Finite lower-weight tail for a uniformly sampled Hamming ball

The relative mass below weight k-s is bounded by q^s/(1-q), where
q=k/(n-k+1)<1. All binomial bounds hold for their finite parameters.
-/

namespace OMA.SparseBinomial
open Finset
open scoped BigOperators

noncomputable def ratio (n k : ℕ) : ℝ := (k:ℝ)/((n-k+1:ℕ):ℝ)

theorem ratio_nonneg (n k : ℕ) : 0≤ratio n k := by unfold ratio;positivity

theorem adjacent {n k i : ℕ} (hi : i < k) (hk : k≤n) :
    (n.choose i:ℝ) ≤ (n.choose (i+1):ℝ)*ratio n k := by
  have b : n.choose i*(n-k+1) ≤ n.choose (i+1)*k := calc
    _ ≤ n.choose i*(n-i) := Nat.mul_le_mul_left _ (by omega)
    _ = n.choose (i+1)*(i+1) := (Nat.choose_succ_right_eq _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold ratio
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (show 0 < n-k+1 by omega))]
  exact_mod_cast b

theorem layer {n k : ℕ} (hk : k≤n) (d : ℕ) (hd : d≤k) :
    (n.choose (k-d):ℝ) ≤ (n.choose k:ℝ)*ratio n k^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have fact : k-(d+1)+1 = k-d := by omega
    have h := adjacent (n:=n) (k:=k) (i:=k-(d+1)) (by omega) hk
    rw [fact] at h
    calc
      _ ≤ _ := h
      _ ≤ ((n.choose k:ℝ)*ratio n k^d)*ratio n k :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (ratio_nonneg ..)
      _ = _ := by ring

theorem tail {n k s : ℕ} (hk : k≤n) (hs : s≤k) (hq : ratio n k<1) :
    (∑ r ∈ range (k-s+1), (n.choose r:ℝ)) ≤
      (n.choose k:ℝ)*ratio n k^s/(1-ratio n k) := by
  let q := ratio n k
  have h0 : 0 ≤ q := ratio_nonneg ..
  have geom := summable_geometric_of_lt_one h0 hq
  have short : (∑ i ∈ range (k-s+1),q^i) ≤ (1-q)⁻¹ := by
    rw [←tsum_geometric_of_lt_one h0 hq]
    exact geom.sum_le_tsum _ (fun i _ => pow_nonneg h0 i)
  rw [←Finset.sum_range_reflect (fun r => (n.choose r:ℝ)) (k-s+1)]
  calc
    _ ≤ ∑ i ∈ range (k-s+1), (n.choose k:ℝ)*q^s*q^i := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      have b := layer hk (s+i) (by omega)
      rw [pow_add,←mul_assoc] at b
      have eq : k-s+1-1-i=k-(s+i) := by omega
      rw [eq]
      exact b
    _ = ((n.choose k:ℝ)*q^s)*(∑ i ∈ range (k-s+1), q^i) := by rw [Finset.mul_sum]
    _ ≤ ((n.choose k:ℝ)*q^s)*(1-q)⁻¹ := mul_le_mul_of_nonneg_left short (by positivity)
    _ = _ := by rfl

theorem subhalf {n k : ℕ} (h : 2*k≤n) : ratio n k<1 := by
  unfold ratio
  rw [div_lt_one (by exact_mod_cast (show 0 < n-k+1 by omega))]
  exact_mod_cast (show k < n-k+1 by omega)

theorem relative_tail {n k s : ℕ} (hk : k≤n) (hs : s≤k) (hq : ratio n k<1) :
    (∑ r ∈ range (k-s+1), (n.choose r:ℝ)) / (∑ r ∈ range (k+1), (n.choose r:ℝ)) ≤
      ratio n k^s/(1-ratio n k) := by
  let D := ∑ r ∈ range (k+1), (n.choose r:ℝ)
  have inc : (n.choose k:ℝ) ≤ D := Finset.single_le_sum
    (f:=fun r => (n.choose r:ℝ)) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have pos : (0:ℝ)<n.choose k := by exact_mod_cast Nat.choose_pos hk
  have nonneg : 0≤ratio n k^s/(1-ratio n k) :=
    div_nonneg (pow_nonneg (ratio_nonneg ..) _) (sub_nonneg.mpr hq.le)
  apply (div_le_iff₀ (pos.trans_le inc)).mpr
  calc
    _ ≤ _ := tail hk hs hq
    _ = (ratio n k^s/(1-ratio n k))*(n.choose k:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inc nonneg

end OMA.SparseBinomial
