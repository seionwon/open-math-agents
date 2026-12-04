import Mathlib

/-! Sharp delay-bin bounds for cluster durations in the Poisson branching
representation of a Volterra equation. Distances are in grid units. -/
namespace ClusterDurationGrid

open Real Set Filter
open scoped Topology

abbrev Mark := ℕ × ℝ

def legal (p : List Mark) : Prop := ∀ a ∈ p, 0 < a.2 ∧ a.2 ≤ 1

def actual (p : List Mark) : ℝ := (p.map fun a => (a.1 : ℝ) + a.2).sum

def lower (p : List Mark) : ℕ := (p.map Prod.fst).sum

def upper (p : List Mark) : ℕ := lower p + p.length

lemma path_bounds (p : List Mark) (h : legal p) :
    (lower p : ℝ) ≤ actual p ∧ actual p ≤ (upper p : ℝ) ∧ (p ≠ [] → (lower p : ℝ) < actual p) := by
  induction p with
  | nil => simp [lower,upper,actual]
  | cons a p ih =>
    have A := h a (List.mem_cons_self ..)
    have T : legal p := fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨l,u,_⟩ := ih T
    simp only [lower,upper,actual,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at l u ⊢
    exact ⟨by linarith [A.1],by linarith [A.2],fun _ => by linarith [A.1]⟩

/-- Move every delay in its own bin to the same interior fractional position. -/
def realize (e : ℝ) (p : List ℕ) : List Mark := p.map fun a => (a,e)

lemma realize_legal {e : ℝ} (he : 0<e) (le : e≤1) (p : List ℕ) : legal (realize e p) := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨he,le⟩

lemma realized_cost (e : ℝ) (p : List ℕ) : actual (realize e p) = (p.sum : ℝ) + p.length*e := by
  induction p with
  | nil => simp [realize,actual]
  | cons a p ih =>
    change ((a:ℝ)+e) + actual (realize e p) = _
    rw [ih]
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma near_endpoint (H : ℕ) : 0 < (1:ℝ)/((H:ℝ)+2) ∧ (1:ℝ)/((H:ℝ)+2) < 1 ∧
    ∀ k : ℕ, k≤H → (k:ℝ)*(1/((H:ℝ)+2)) < 1 := by
  have h : (0:ℝ)<(H:ℝ)+2 := by positivity
  refine ⟨by positivity,(div_lt_iff₀ h).mpr (by linarith [(Nat.cast_nonneg H : (0:ℝ)≤H)]),?_⟩
  intro k hk
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ h).mpr
  have : (k:ℝ)≤H := by exact_mod_cast hk
  linarith

/-- A positive integer deadline is achievable by arbitrarily short delays
within their bins precisely when every lower-rounded path is STRICTLY short. -/
theorem possible_iff (paths : Finset (List ℕ)) (j H : ℕ) (hj : 0<j)
    (height : ∀ p ∈ paths, p.length ≤ H) :
    (∃ e : ℝ, 0<e ∧ e<1 ∧ ∀ p ∈ paths, actual (realize e p) ≤ j) ↔
      ∀ p ∈ paths, p.sum < j := by
  constructor
  · rintro ⟨e,ep,_,h⟩ p hp
    have a := h p hp
    rw [realized_cost] at a
    by_cases empty : p = []
    · simpa [empty] using hj
    · have lp : 0 < (p.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr empty
      have t := mul_pos lp ep
      exact_mod_cast (show (p.sum:ℝ)<j by linarith)
  · intro h
    obtain ⟨ep,e1,small⟩ := near_endpoint H
    refine ⟨1/((H:ℝ)+2),ep,e1,?_⟩
    intro p hp
    have hi : (p.sum:ℝ)+1 ≤ j := by exact_mod_cast h p hp
    rw [realized_cost]
    linarith [small p.length (height p hp)]

/-- A deadline holds for every common interior position precisely when it
holds at the upper endpoints. Both extremal distributions can be approached
without assigning any probability to bin endpoints. -/
theorem forced_iff (paths : Finset (List ℕ)) (j H : ℕ) (height : ∀ p ∈ paths, p.length ≤ H) :
    (∀ e : ℝ, 0<e → e<1 → ∀ p ∈ paths, actual (realize e p) ≤ j) ↔
      ∀ p ∈ paths, p.sum+p.length ≤ j := by
  constructor
  · intro h p hp
    obtain ⟨ep,e1,small⟩ := near_endpoint H
    have a := h (1-1/((H:ℝ)+2)) (by linarith) (by linarith) p hp
    rw [realized_cost] at a
    by_contra! fail
    have gap : (j:ℝ)+1 ≤ (p.sum:ℝ)+p.length := by exact_mod_cast fail
    nlinarith [small p.length (height p hp)]
  · intro h e _ e1 p hp
    rw [realized_cost]
    have hi : (p.sum:ℝ)+p.length ≤ j := by exact_mod_cast h p hp
    have b := mul_le_mul_of_nonneg_left e1.le (Nat.cast_nonneg p.length)
    linarith

noncomputable def response (rate s : ℝ) : ℝ := exp (rate*(s-1))

/-- On extinction the supercritical Poisson law reduces to offspring mean λq. -/
theorem extinction_scaling (rate q z : ℝ) (hq : q=exp (rate*(q-1))) :
    response rate (q*z) = q * response (rate*q) z := by
  unfold response
  conv_rhs => lhs; rw [hq]
  rw [← exp_add]
  congr 1
  ring

lemma response_lipschitz {a b s t : ℝ} (hb : 0≤b) (hs : s≤t) (ht : a+b*t≤0) :
    0 ≤ exp (a+b*t)-exp (a+b*s) ∧ exp (a+b*t)-exp (a+b*s) ≤ b*(t-s) := by
  have d : a+b*s ≤ a+b*t := by gcongr
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr d),?_⟩
  have e := Real.add_one_le_exp ((a+b*s)-(a+b*t))
  rw [Real.exp_sub] at e
  have tpos := exp_pos (a+b*t)
  have bnd := (le_div_iff₀ tpos).mp e
  have ht1 := Real.exp_le_one_iff.mpr ht
  have extra := mul_le_mul_of_nonneg_left ht1 (sub_nonneg.mpr d)
  nlinarith

/-- The fixed point can be bracketed by signs of x−exp(a+bx). -/
lemma residual_strict {a b s t : ℝ} (hb : 0≤b) (hb1 : b<1) (hs : s<t) (ht : a+b*t≤0) :
    s-exp (a+b*s) < t-exp (a+b*t) := by
  have h := (response_lipschitz hb hs.le ht).2
  nlinarith [mul_pos (sub_pos.mpr hb1) (sub_pos.mpr hs)]

end ClusterDurationGrid
