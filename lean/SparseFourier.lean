import Mathlib

/-!
# An iid sum bound for sparse binary recovery

This finite Fourier lemma applies to any finite abelian group. For a uniform
row distribution the point mass of a j-fold sum is at most the exceptional
fraction of dual characters plus the j-th power of the remaining bias bound.
-/

namespace OMA.SparseFourier
open Finset
open scoped BigOperators

variable {A G : Type*} [Fintype A] [AddCommGroup G] [Fintype G]

noncomputable def hits (v : A → G) (t : G) (j : ℕ) : ℕ := by
  classical
  exact (univ.filter fun f : Fin j → A => ∑ i,v (f i) = t).card

omit [Fintype G] in
theorem char_sum {ι : Type*} (ψ : AddChar G ℂ) (S : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ S,f i) = ∏ i ∈ S,ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [ha,ψ.map_add_eq_mul,ih]

theorem inversion (v : A → G) (t : G) (j : ℕ) :
    (Fintype.card G:ℂ)*(hits v t j:ℂ) =
      ∑ ψ : AddChar G ℂ, ψ (-t)*(∑ a : A, ψ (v a))^j := by
  classical
  calc
    _ = ∑ f : Fin j → A, if ∑ i,v (f i)=t then (Fintype.card G:ℂ) else 0 := by
      rw [←Finset.sum_filter]
      simp [hits,mul_comm]
    _ = ∑ f : Fin j → A, ∑ ψ : AddChar G ℂ, ψ ((∑ i,v (f i))-t) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [AddChar.sum_apply_eq_ite]
      simp [sub_eq_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      have prodsum := Fintype.prod_sum (fun (_ : Fin j) (a : A) => ψ (v a))
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at prodsum
      rw [prodsum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [sub_eq_add_neg,ψ.map_add_eq_mul,char_sum,mul_comm]

theorem bias_le_card (ψ : AddChar G ℂ) (v : A → G) :
    ‖∑ a : A, ψ (v a)‖ ≤ (Fintype.card A:ℝ) := by
  calc
    _ ≤ ∑ a : A, ‖ψ (v a)‖ := norm_sum_le _ _
    _ = _ := by simp [AddChar.norm_apply]

theorem sparse_dual_bound [Nonempty A] (v : A → G) (t : G) (j : ℕ)
    (bad : Finset (AddChar G ℂ)) {δ : ℝ} (hd : 0≤δ)
    (good : ∀ ψ ∉ bad, ‖∑ a : A, ψ (v a)‖ ≤ δ*(Fintype.card A:ℝ)) :
    (hits v t j:ℝ)/(Fintype.card A:ℝ)^j ≤ (bad.card:ℝ)/(Fintype.card G:ℝ)+δ^j := by
  classical
  let m : ℝ := Fintype.card A
  let n : ℝ := Fintype.card G
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α:=A)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α:=G)
  have eq := congrArg (fun z : ℂ => ‖z‖) (inversion v t j)
  simp only [norm_mul,Complex.norm_natCast] at eq
  have single (ψ : AddChar G ℂ) :
      ‖ψ (-t)*(∑ a : A,ψ (v a))^j‖ ≤ (if ψ∈bad then m^j else 0)+(δ*m)^j := by
    rw [norm_mul,AddChar.norm_apply,one_mul,norm_pow]
    by_cases h : ψ∈bad
    · rw [if_pos h]
      exact (pow_le_pow_left₀ (norm_nonneg _) (bias_le_card ψ v) j).trans
        (le_add_of_nonneg_right (pow_nonneg (mul_nonneg hd hm.le) _))
    · rw [if_neg h,zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (good ψ h) j
  have total : n*(hits v t j:ℝ) ≤ (bad.card:ℝ)*m^j+n*(δ*m)^j := by
    calc
      _ = ‖∑ ψ : AddChar G ℂ, ψ (-t)*(∑ a : A,ψ (v a))^j‖ := eq
      _ ≤ ∑ ψ : AddChar G ℂ, ‖ψ (-t)*(∑ a : A,ψ (v a))^j‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : AddChar G ℂ, ((if ψ∈bad then m^j else 0)+(δ*m)^j) := Finset.sum_le_sum (fun ψ _ => single ψ)
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter]
        have e : univ.filter (fun ψ : AddChar G ℂ => ψ∈bad) = bad := by ext;simp
        simp [e,n,AddChar.card_eq,nsmul_eq_mul]
  change (hits v t j:ℝ)/m^j ≤ (bad.card:ℝ)/n+δ^j
  rw [div_le_iff₀ (pow_pos hm _)]
  apply (le_of_mul_le_mul_left _ hn)
  rw [mul_pow] at total
  calc
    _ ≤ _ := total
    _ = _ := by field_simp

omit [Fintype G] in
/-- Conditional on disjoint pairs, a single pair with opposite character
values annihilates the entire average over the independent endpoint coins. -/
theorem mixed_pair_cancels {j : ℕ} (ψ : AddChar G ℂ) (u w : Fin j → G)
    (base : G) (i : Fin j) (hmix : ψ (u i) = -ψ (w i)) :
    (∑ b : Fin j → Bool, ψ (base + ∑ h, if b h then u h else w h)) = 0 := by
  classical
  let row (h : Fin j) (b : Bool) := if b then u h else w h
  have polys := Fintype.prod_sum (fun (h : Fin j) (b : Bool) => ψ (row h b))
  have hi : (∑ b : Bool, ψ (row i b)) = 0 := by simp [row,hmix]
  have hz : (∏ h : Fin j, ∑ b : Bool, ψ (row h b))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  calc
    _ = ψ base * ∑ b : Fin j → Bool, ∏ h, ψ (row h (b h)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [ψ.map_add_eq_mul,char_sum]
    _ = _ := by rw [←polys,hz,mul_zero]

end OMA.SparseFourier
