import Mathlib

/-! Binary endpoint certificates for positive arithmetic progressions. -/
namespace Erdos963Progressions
open Finset

/-- A superincreasing binary family of offsets fits below the positive right endpoint.
The extra endpoint is recorded by index k, whose offset is zero. -/
theorem endpoint_certificate (k d b : ℕ) (hd : 0 < d) (hb : d * (2^k - 1) < b) :
    let f := fun i : ℕ => if i = k then b else b - d * 2^i
    ∀ U V : Finset ℕ, U ⊆ range (k+1) → V ⊆ range (k+1) →
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V := by
  dsimp only
  let off := fun i : ℕ => if i = k then 0 else d * 2^i
  have rangeSum : (∑ i ∈ range k, 2^i) + 1 = 2^k := by
    simpa using geom_sum_mul_add (1 : ℕ) k
  have eraseBound (T : Finset ℕ) (hT : T ⊆ range (k+1)) : T.erase k ⊆ range k := by
    intro x hx
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    have := mem_range.mp (hT hmem)
    exact mem_range.mpr (by omega)
  have offSum (T : Finset ℕ) :
      (∑ i ∈ T, off i) = d * ∑ i ∈ T.erase k, 2^i := by
    have es (H : ∀ i ∈ T.erase k, i ≠ k) :
        (∑ i ∈ T.erase k, off i) = d * ∑ i ∈ T.erase k, 2^i := by
      rw [mul_sum]
      exact sum_congr rfl (fun i hi => if_neg (H i hi))
    have e := es (fun _ hi => (mem_erase.mp hi).1)
    by_cases hk : k ∈ T
    · have := sum_erase_add T off hk
      simpa [off] using this.symm.trans (by simpa [off] using e)
    · simpa [erase_eq_of_notMem hk] using e
  have budget (T : Finset ℕ) (hT : T ⊆ range (k+1)) : (∑ i ∈ T, off i) < b := by
    have bound := sum_le_sum_of_subset (f := fun i : ℕ => 2^i) (eraseBound T hT)
    have hsmall : (∑ i ∈ T.erase k, 2^i) ≤ 2^k - 1 := by omega
    rw [offSum]
    exact (Nat.mul_le_mul_left _ hsmall).trans_lt hb
  have component (i : ℕ) (hi : i ∈ range (k+1)) :
      (if i = k then b else b - d * 2^i) + off i = b := by
    have lim := budget {i} (singleton_subset_iff.mpr hi)
    by_cases eq : i = k
    · simp [eq, off]
    · simp [eq, off] at lim ⊢
      omega
  have total (T : Finset ℕ) (hT : T ⊆ range (k+1)) :
      (∑ i ∈ T, (if i = k then b else b - d * 2^i)) + (∑ i ∈ T, off i) = T.card * b := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ T, b := sum_congr rfl (fun i hi => component i (hT hi))
      _ = _ := by simp
  intro U V hU hV he
  have bu := budget U hU
  have bv := budget V hV
  have eu := total U hU
  have ev := total V hV
  have hc : U.card = V.card := by
    by_contra ng
    rcases lt_or_gt_of_ne ng with h | h
    · have mult := Nat.mul_le_mul_right b (show U.card + 1 ≤ V.card from h)
      rw [Nat.add_mul, one_mul] at mult
      omega
    · have mult := Nat.mul_le_mul_right b (show V.card + 1 ≤ U.card from h)
      rw [Nat.add_mul, one_mul] at mult
      omega
  rw [hc] at eu
  have offEq : (∑ i ∈ U, off i) = ∑ i ∈ V, off i := by omega
  rw [offSum, offSum] at offEq
  have bits := Nat.eq_of_mul_eq_mul_left hd offEq
  have eraseEq : U.erase k = V.erase k := by
    simpa using congrArg (fun n : ℕ => n.bitIndices.toFinset) bits
  by_cases ku : k ∈ U
  · have kv : k ∈ V := by
      by_contra hn
      have eu' := card_erase_add_one ku
      rw [eraseEq, erase_eq_of_notMem hn] at eu'
      omega
    simpa [insert_erase ku, insert_erase kv] using congrArg (insert k) eraseEq
  · have kv : k ∉ V := by
      intro hv
      have ev' := card_erase_add_one hv
      rw [← eraseEq, erase_eq_of_notMem ku] at ev'
      omega
    simpa [erase_eq_of_notMem ku, erase_eq_of_notMem kv] using eraseEq

/-- A set containing any positive arithmetic progression of length 2^k has a
dissociated subset of size k+1. The chosen labels are explicit. -/
theorem progression_extract (k a d : ℕ) (ha : 0 < a) (hd : 0 < d) (P : Finset ℕ)
    (hP : ∀ j, j < 2^k → a + d*j ∈ P) :
    ∃ B ⊆ P, B.card = k + 1 ∧ ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B →
      (∑ x ∈ U, x) = (∑ x ∈ V, x) → U = V := by
  let W := 2^k - 1
  let b := a + d*W
  let f := fun i : ℕ => if i = k then b else b - d * 2^i
  let S := range (k+1)
  have wlt : W < 2^k := by dsimp [W]; have := Nat.two_pow_pos k; omega
  have cap (i : ℕ) (hi : i ∈ S) (hne : i ≠ k) : 2^i ≤ W := by
    have x := mem_range.mp hi
    have p := (Nat.pow_lt_pow_right (by decide : 1 < 2)) (show i < k by omega)
    dsimp [W]
    omega
  have hS : S.image f ⊆ P := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    by_cases eq : i = k
    · simpa [f, eq, b] using hP W wlt
    · have bound := Nat.mul_le_mul_left d (cap i hi eq)
      have e : b - d*2^i = a + d*(W - 2^i) := by
        rw [Nat.mul_sub]; dsimp [b]; omega
      have small : W - 2^i < 2^k := (Nat.sub_le _ _).trans_lt wlt
      simpa [f, eq, e] using hP (W - 2^i) small
  have sep := endpoint_certificate k d b hd (show d*(2^k-1) < b by dsimp [b,W]; omega)
  change ∀ U V : Finset ℕ, U ⊆ S → V ⊆ S → U.sum f = V.sum f → U = V at sep
  have inj : Set.InjOn f S := by
    intro i hi j hj he
    have h := sep {i} {j} (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
      (by simpa using he)
    simpa using h
  refine ⟨S.image f, hS, ?_, ?_⟩
  · rw [card_image_of_injOn inj, card_range]
  · intro U V hU hV he
    obtain ⟨L, hL, eL⟩ := subset_image_iff.mp hU
    obtain ⟨R, hR, eR⟩ := subset_image_iff.mp hV
    have sl : (∑ x ∈ L.image f, x) = L.sum f := sum_image (fun _ hu _ hv => inj (hL hu) (hL hv))
    have sr : (∑ x ∈ R.image f, x) = R.sum f := sum_image (fun _ hu _ hv => inj (hR hu) (hR hv))
    rw [eL] at sl
    rw [eR] at sr
    have e := sep L R hL hR (sl.symm.trans (he.trans sr))
    exact eL.symm.trans ((congrArg (image f) e).trans eR)
end Erdos963Progressions
