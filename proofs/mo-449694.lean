import OMAStatements.S_mo_449694
import Mathlib

/-! Countable path congestion and the sharp linear birth–death example. Credit: @seionwon. -/

open OMA.S_mo_449694
open scoped ENNReal Classical
open Finset

namespace CountablePaths

theorem list_sum_fin {α β : Type*} [AddCommMonoid β] (xs : List α) (g : α → β) :
    (xs.map g).sum = ∑ i : Fin xs.length, g xs[i] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change g a + (xs.map g).sum = ∑ i : Fin (xs.length+1), g (a::xs)[i]
    rw [Fin.sum_univ_succ,ih]
    rfl

theorem telescope {α : Type*} {x y : α} {es : List (α × α)} (p : Walk x y es) (f : α → ℝ) :
    (es.map (fun e => f e.2 - f e.1)).sum = f y - f x := by
  induction p with
  | nil => simp
  | cons _ ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem group_by_edge {α : Type*} [BEq α] [LawfulBEq α] (es : List α) (h : α → ℝ≥0∞) :
    (es.map h).sum = ∑' e : α, (es.count e : ℝ≥0∞)*h e := by
  classical
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,Nat.cast_add,add_mul,
      ENNReal.tsum_add]
    have hd : (∑' e : α, (if a == e then (1:ℕ) else 0 : ℕ) * h e) = h a := by
      simp only [beq_iff_eq]
      simpa [apply_ite Nat.cast,ite_mul] using (tsum_ite_eq a (fun x : α => h x))
    rw [hd,add_comm]

theorem path_bound {α : Type*} {x y : α} {es : List (α × α)} (p : Walk x y es) (f : α → ℝ) :
    squaredJump (f y-f x) ≤ (es.length : ℝ≥0∞) * ∑' e : α × α, (es.count e : ℝ≥0∞)*squaredJump (f e.2-f e.1) := by
  let d := fun e : α × α => f e.2 - f e.1
  have hsum : (∑ i : Fin es.length, d es[i]) = f y-f x := (list_sum_fin es d).symm.trans (telescope p f)
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin es.length => d es[i])
  rw [hsum,Finset.card_univ,Fintype.card_fin] at cs
  apply (ENNReal.ofReal_le_ofReal cs).trans_eq
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← group_by_edge es (fun e => squaredJump (f e.2-f e.1))]
  exact congrArg _ (list_sum_fin es (fun e => squaredJump (f e.2-f e.1))).symm

theorem all_paths {α : Type*} (π : α → ℝ≥0∞) (q : α → α → ℝ≥0∞)
    (paths : α → α → List (α × α)) (C : ℝ≥0∞) (hp : ∀ x y, Walk x y (paths x y))
    (hc : ∀ e : α × α, load π paths e ≤ C*(π e.1*q e.1 e.2)) (f : α → ℝ) :
    (∑' x, ∑' y, π x * π y * squaredJump (f y - f x)) ≤
       C * ∑' e : α × α, (π e.1 * q e.1 e.2) * squaredJump (f e.2 - f e.1) := by
  classical
  let d := fun e : α × α => squaredJump (f e.2-f e.1)
  let w := fun x y (e : α × α) =>
    π x*π y*((paths x y).length:ℝ≥0∞)*((paths x y).count e : ℝ≥0∞)
  have bound (x y : α) : π x * π y * squaredJump (f y - f x) ≤ ∑' e : α × α, w x y e*d e := by
    apply (mul_le_mul_right (path_bound (hp x y) f) (π x * π y)).trans_eq
    simp only [w,d,mul_assoc,ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' x, ∑' y, ∑' e : α × α, w x y e*d e :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum (bound x)
    _ = ∑' e : α × α, load π paths e * d e := by
      calc _ = ∑' x, ∑' e : α × α, ∑' y, w x y e*d e :=
             tsum_congr fun _ => ENNReal.tsum_comm
           _ = _ := by
             rw [ENNReal.tsum_comm]
             simp only [load,w,ENNReal.tsum_mul_right]
    _ ≤ ∑' e : α × α, (C*(π e.1*q e.1 e.2))*d e :=
      ENNReal.tsum_le_tsum fun e => mul_le_mul_left (hc e) (d e)
    _ = _ := by simp only [mul_assoc,ENNReal.tsum_mul_left,d]

end CountablePaths


namespace CountablePaths

theorem telescoping_range (v : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, (v i-v (i+1)) = v 0 - v N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring

theorem geometric_load {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) (k : ℕ) : lineLoad ρ k = (k+1)*ρ^(k+1) := by
  have hn : ‖ρ‖<1 := by simpa [Real.norm_eq_abs,abs_of_pos hp] using hr
  have hdiff : 1-ρ ≠ 0 := by linarith
  have h0 := hasSum_geometric_of_lt_one hp.le hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  let v := fun i : ℕ => ((k:ℝ)+1-i)*ρ^i
  have term (i : ℕ) :
      (∑' d : ℕ, mass ρ i * mass ρ (k+1+d) * ((k:ℝ)+1+d-i)) = ρ^(k+1)*(v i-v (i+1)) := by
    have h := ((h0.mul_left ((k:ℝ)+1-i)).add h1).mul_left (mass ρ i*(1-ρ)*ρ^(k+1))
    have point (d : ℕ) : mass ρ i * mass ρ (k+1+d) * ((k:ℝ)+1+d-i) =
          mass ρ i*(1-ρ)*ρ^(k+1)*(((k:ℝ)+1-i)*ρ^d + (d:ℝ)*ρ^d) := by
      simp only [mass,pow_add]
      ring
    simp_rw [point]
    rw [h.tsum_eq]
    dsimp [v,mass]
    push_cast
    rw [pow_succ ρ i]
    field_simp
    ring
  unfold lineLoad
  simp_rw [term]
  rw [← Finset.mul_sum, telescoping_range]
  simp [v,mul_comm]

theorem geometric_moments {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) :
    HasSum (fun i => mass ρ i) 1 ∧
    HasSum (fun i : ℕ => mass ρ i*i) (ρ/(1-ρ)) ∧
    HasSum (fun i : ℕ => mass ρ i*((i:ℝ)-ρ/(1-ρ))^2) (ρ/(1-ρ)^2) := by
  have hn : ‖ρ‖<1 := by simpa [Real.norm_eq_abs,abs_of_pos hp] using hr
  have hdiff : 1-ρ ≠ 0 := by linarith
  have h0 := hasSum_geometric_of_lt_one hp.le hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hn
  have two (k : ℕ) : ((k+2).choose 2:ℝ)*2 = (k+2)*(k+1) := by
    have a := Nat.add_one_mul_choose_eq (k+1) 1
    rw [Nat.choose_one_right] at a
    exact_mod_cast a.symm
  constructor
  · have h := h0.mul_left (1-ρ)
    rw [mul_inv_cancel₀ hdiff] at h
    exact h
  constructor
  · have f : (fun i : ℕ => mass ρ i*i) = (fun i : ℕ => (1-ρ)*((i:ℝ)*ρ^i)) := by
      funext i
      dsimp [mass]
      ring
    rw [f,show ρ/(1-ρ)=(1-ρ)*(ρ/(1-ρ)^2) by field_simp]
    exact h1.mul_left (1-ρ)
  · let m := ρ/(1-ρ)
    have hh := (((h2.mul_left 2).sub (h1.mul_left (3+2*m))).add
      (h0.mul_left (m^2-2))).mul_left (1-ρ)
    have form (k : ℕ) : mass ρ k*((k:ℝ)-m)^2 =
        (1-ρ)*(2*((((k+2).choose 2:ℕ):ℝ)*ρ^k)-(3+2*m)*((k:ℝ)*ρ^k)+(m^2-2)*ρ^k) := by
      unfold mass
      linear_combination -(1-ρ)*ρ^k * (two k)
    have val : (1-ρ)*(2*(1/(1-ρ)^(2+1:ℕ))-(3+2*m)*(ρ/(1-ρ)^2)+(m^2-2)*(1-ρ)⁻¹) = ρ/(1-ρ)^2 := by
      dsimp [m]
      field_simp
      ring
    rw [val] at hh
    change HasSum (fun i : ℕ => mass ρ i*((i:ℝ)-m)^2) _
    simp_rw [form]
    exact hh

theorem birth_death_example (birth death : ℝ) (hb : 0 < birth) (hbd : birth < death) :
    let ρ := birth/death
    (∑' i : ℕ, mass ρ i) = 1 ∧
    (∑' k : ℕ, mass ρ k * k) = ρ/(1-ρ) ∧
    (∀ k : ℕ, mass ρ k * (birth*(k+1)) = mass ρ (k+1) * (death*(k+1))) ∧
    (∀ k : ℕ, lineLoad ρ k / (mass ρ k * (birth*(k+1))) = 1/(death-birth)) ∧
    (∑' k : ℕ, mass ρ k * ((k:ℝ) - ρ/(1-ρ))^2) =
      (1/(death-birth)) * (∑' k : ℕ, mass ρ k * (birth*(k+1))) := by
  intro ρ
  have hd := hb.trans hbd
  have hp : 0 < ρ := div_pos hb hd
  have hr : ρ < 1 := (div_lt_one hd).mpr hbd
  have hid : ρ*death = birth := div_mul_cancel₀ _ hd.ne'
  clear_value ρ
  have hgap := sub_pos.mpr hr
  obtain ⟨h0,h1,h2⟩ := geometric_moments hp hr
  refine ⟨h0.tsum_eq,h1.tsum_eq,?_,?_,?_⟩
  · intro k
    simp only [mass,pow_succ]
    linear_combination -(1-ρ)*ρ^k*(k+1)*hid
  · intro k
    rw [geometric_load hp hr,mass,pow_succ]
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    apply (div_eq_div_iff (by positivity) (sub_pos.mpr hbd).ne').mpr
    linear_combination (k+1)*ρ^k*hid
  · have he : HasSum (fun k : ℕ => mass ρ k * (birth*(k+1))) (birth*(ρ/(1-ρ)+1)) := by
      rw [show (fun k : ℕ => mass ρ k * (birth*(k+1))) =
          (fun k : ℕ => birth*(mass ρ k*k+mass ρ k)) by funext k; ring]
      exact (h1.add h0).mul_left birth
    rw [h2.tsum_eq,he.tsum_eq]
    have hsimple : ρ/(1-ρ)+1 = 1/(1-ρ) := by field_simp; ring
    rw [hsimple]
    field_simp [hgap.ne', (sub_pos.mpr hbd).ne']
    linear_combination hid

end CountablePaths


theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  constructor
  · intro α _ π q paths C _ _ hp hc f
    exact CountablePaths.all_paths π q paths C hp hc f
  · exact CountablePaths.birth_death_example
