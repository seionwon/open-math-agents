import Mathlib

/-!
# A finite certificate for an entire congruence class of a bivariate polynomial
Credit: @seionwon. Application: open-grid Tutte values at (4u-1,4v-1).
-/
open Finset Polynomial
open scoped Polynomial
namespace GridNewton

def scale (i : ℕ) : ℤ := 4^i*i.factorial
noncomputable def basis (i : ℕ) (x : ℤ) := scale i*Ring.choose x i

theorem basis_eq (i : ℕ) (x : ℤ) : basis i x=4^i*(descPochhammer ℤ i).eval x := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x i
  rw [←Polynomial.eval_eq_smeval] at h
  simp only [nsmul_eq_mul] at h
  rw [basis,scale,mul_assoc,←h]

theorem step (i : ℕ) (x : ℤ) :
    (4*x-1)*basis i x=(4*(i:ℤ)-1)*basis i x+basis (i+1) x := by
  rw [basis_eq,basis_eq,descPochhammer_succ_eval,pow_succ]
  ring

noncomputable def term (a : ℕ × ℤ) (x : ℤ) := a.2*basis a.1 x

noncomputable def expansion : ℕ → List (ℕ × ℤ)
  | 0 => [(0,1)]
  | d+1 => (expansion d).flatMap (fun t => [(t.1,t.2*(4*(t.1:ℤ)-1)),(t.1+1,t.2)])

theorem expand (d : ℕ) (x : ℤ) :
    ((expansion d).map (fun t => term t x)).sum=(4*x-1)^d := by
  induction d with
  | zero => simp [expansion,term,basis,scale]
  | succ d ih =>
    rw [pow_succ,←ih]
    change (((expansion d).flatMap _).map _).sum=_
    generalize expansion d=L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
      rw [ih,add_mul]
      dsimp only [term]
      nlinarith only [congrArg (fun z : ℤ => a.2*z) (step a.1 x)]

abbrev Mono := ℕ × ℕ × ℤ
def val (p : List Mono) (x y : ℤ) := (p.map (fun t => t.2.2*x^t.1*y^t.2.1)).sum

theorem has_expansion (p : List Mono) : ∃ terms : List Mono,∀ x y : ℤ,
    val p (4*x-1) (4*y-1) = (terms.map (fun t => t.2.2*basis t.1 x*basis t.2.1 y)).sum := by
  induction p with
  | nil => exact ⟨[],by simp [val]⟩
  | cons m p ih =>
    obtain ⟨rest,hr⟩ := ih
    let pairs := (expansion m.1).flatMap (fun a => (expansion m.2.1).map
      (fun b => (a.1,b.1,m.2.2*a.2*b.2)))
    refine ⟨pairs++rest,?_⟩
    intro x y
    simp only [val,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [←hr]
    change _+val p (4*x-1) (4*y-1)=_+val p (4*x-1) (4*y-1)
    congr 1
    rw [←expand m.1 x,←expand m.2.1 y]
    unfold pairs
    generalize expansion m.1 = A
    generalize expansion m.2.1 = B
    induction A with
    | nil => simp
    | cons a A ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      rw [mul_add,add_mul,ih]
      congr 1
      clear ih
      induction B with
      | nil => simp
      | cons b B ih =>
        simp only [List.map_cons,List.sum_cons,mul_add,ih]
        dsimp only [term]
        ring

abbrev Index := ℕ × ℕ

def coords (t : Mono) : Index := (t.1,t.2.1)

def raw (ts : List Mono) (k : Index) : ℤ :=
  (ts.map (fun t => if coords t=k then t.2.2 else 0)).sum

noncomputable def bin (k : Index) (x y : ℤ) := Ring.choose x k.1*Ring.choose y k.2

def factor (k : Index) := scale k.1*scale k.2

theorem group (ts : List Mono) (S : Finset Index) (h : ∀ t ∈ ts, coords t ∈ S)
    (x y : ℤ) :
    (ts.map (fun t => t.2.2*basis t.1 x*basis t.2.1 y)).sum =
      ∑ k ∈ S, raw ts k * (factor k * bin k x y) := by
  induction ts with
  | nil => simp [raw]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts : ∀ u ∈ ts,coords u ∈ S := fun u hu => h u (by simp [hu])
    simp only [List.map_cons,List.sum_cons]
    rw [ih hts]
    change _ = ∑ k ∈ S, ((if coords t=k then t.2.2 else 0)+raw ts k)*(factor k * bin k x y)
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq_of_mem S (coords t) (fun k => t.2.2*(factor k*bin k x y)) ht]
    simp only [basis,bin,factor,coords]
    ring

theorem finite_expansion (p : List Mono) : ∃ (S : Finset Index) (c : Index → ℤ),
    (∀ k, factor k ∣ c k) ∧
    ∀ x y : ℤ,val p (4*x-1) (4*y-1) = ∑ k ∈ S,c k*bin k x y := by
  classical
  obtain ⟨ts,h⟩ := has_expansion p
  let S := (ts.map coords).toFinset
  refine ⟨S,fun k => raw ts k * factor k,fun k => dvd_mul_left _ _,?_⟩
  intro x y
  rw [h,group ts S]
  · simp only [mul_assoc]
  · intro t ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem diagonal (a : Index) : bin a (a.1:ℤ) (a.2:ℤ)=1 := by
  simp [bin,Ring.choose_natCast]

theorem above (a b : Index) (h : a.1<b.1 ∨ a.2<b.2) : bin b (a.1:ℤ) (a.2:ℤ)=0 := by
  rcases h with h|h <;> simp [bin,Ring.choose_natCast,Nat.choose_eq_zero_of_lt h]

theorem triangular (m : ℤ) (S : Finset Index) (c : Index → ℤ)
    (ht : ∀ a ∈ S,m ∣ c a ∨ m ∣ ∑ b ∈ S,c b*bin b (a.1:ℤ) (a.2:ℤ)) :
    ∀ a ∈ S, m ∣ c a := by
  classical
  suffices aux : ∀ r : ℕ, ∀ a ∈ S,a.1+a.2=r → m ∣ c a by
    exact fun a ha => aux _ a ha rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a ha hr
    rcases ht a ha with good|node
    · exact good
    let f := fun b => c b * bin b (a.1:ℤ) (a.2:ℤ)
    have tail : m ∣ ∑ b ∈ S.erase a,f b := by
      apply Finset.dvd_sum
      intro b hb
      obtain ⟨hne,hbS⟩ := Finset.mem_erase.mp hb
      by_cases hab : a.1<b.1 ∨ a.2<b.2
      · simp [f,above a b hab]
      · have small : b.1+b.2<r := by
          by_contra! hlarge
          apply hne
          apply Prod.ext <;> omega
        exact dvd_mul_of_dvd_left (ih _ small b hbS rfl) _
    have all : m ∣ f a + ∑ b ∈ S.erase a,f b := by
      rw [Finset.add_sum_erase _ _ ha]
      exact node
    simpa [f,diagonal] using (dvd_sub all tail)

theorem finite_lifting (m : ℤ) (p : List Mono)
    (nodes : ∀ i j : ℕ, ¬ m ∣ factor (i,j) → m ∣ val p (4*(i:ℤ)-1) (4*(j:ℤ)-1)) :
    ∀ x y : ℤ,m ∣ val p (4*x-1) (4*y-1) := by
  obtain ⟨S,c,hfactor,h⟩ := finite_expansion p
  have hnode : ∀ a ∈ S,m ∣ c a ∨ m ∣ ∑ b ∈ S,c b*bin b (a.1:ℤ) (a.2:ℤ) := by
    intro a _
    by_cases hfa : m ∣ factor a
    · exact Or.inl (dvd_trans hfa (hfactor a))
    · simpa only [←h] using Or.inr (a:=m ∣ c a) (nodes a.1 a.2 hfa)
  intro x y
  rw [h]
  exact Finset.dvd_sum (fun a ha => dvd_mul_of_dvd_left (triangular m S c hnode a ha) _)

def active32 : Finset Index :=
  ((Finset.range 16) ×ˢ (Finset.range 16)).filter (fun a => ¬(2^32:ℤ) ∣ factor a)

theorem large_scale (i : ℕ) (hi : 16 ≤ i) : (2^32:ℤ) ∣ scale i := by
  have h : (2^32:ℤ)=4^16 := by norm_num
  exact dvd_mul_of_dvd_left (h ▸ pow_dvd_pow (4:ℤ) hi) _

theorem mem_active32 (i j : ℕ) (h : ¬(2^32:ℤ) ∣ factor (i,j)) : (i,j) ∈ active32 := by
  have hi : i<16 := by
    by_contra! hn
    exact h (dvd_mul_of_dvd_left (large_scale i hn) _)
  have hj : j<16 := by
    by_contra! hn
    exact h (dvd_mul_of_dvd_right (large_scale j hn) _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,h⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem active32_count : active32.card=80 := by decide

/-- A bound on the ordinary polynomial degree is unnecessary. -/
theorem finite_lifting32 (p : List Mono) (c : ℤ)
    (nodes : ∀ a ∈ active32, (2^32:ℤ) ∣ val p (4*(a.1:ℤ)-1) (4*(a.2:ℤ)-1)-c) :
    ∀ x y : ℤ,(2^32:ℤ) ∣ val p (4*x-1) (4*y-1)-c := by
  let q : List Mono := (0,0,-c)::p
  have diff (x y : ℤ) : val q x y=val p x y-c := by
    simp only [q,val,List.map_cons,List.sum_cons,pow_zero,mul_one]
    ring
  intro x y
  rw [←diff]
  apply finite_lifting
  intro i j h
  rw [diff]
  exact nodes (i,j) (mem_active32 i j h)

#print axioms finite_lifting32
#print axioms active32_count

end GridNewton
