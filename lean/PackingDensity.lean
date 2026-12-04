import Mathlib

/-! Finite and asymptotic estimates for the density of polynomial-graph packings.
The field construction supplies the lower bound q^l on the number of blocks.
The loss bound below is independent of the field and also applies to prime powers. -/
namespace PackingDensity
open Filter
open scoped Topology

/-- Fraction of ordered sequences obtained by choosing one of q symbols in each
of t distinct columns. The denominator here permits repetitions in the ambient set. -/
noncomputable def ordered (n k q t : ℕ) : ℝ :=
  (q : ℝ)^t * (k.descFactorial t : ℝ) / (n : ℝ)^t

lemma ordered_step {n k q t : ℕ} (hn : 0 < n) (ht : t ≤ k) :
    ordered n k q (t+1) = ordered n k q t * ((q : ℝ) * (k-t : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [ordered, pow_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub ht]
  field_simp

lemma ordered_le_one {n k q t : ℕ} (hn : 0 < n) (hfit : k*q ≤ n) :
    ordered n k q t ≤ 1 := by
  have fitted : (q : ℝ) * k ≤ n := by exact_mod_cast Nat.mul_comm k q ▸ hfit
  have df : (k.descFactorial t : ℝ) ≤ (k : ℝ)^t := by exact_mod_cast Nat.descFactorial_le_pow k t
  apply (div_le_one (by positivity : (0:ℝ) < (n:ℝ)^t)).mpr
  calc
    _ ≤ (q : ℝ)^t * (k : ℝ)^t := mul_le_mul_of_nonneg_left df (by positivity)
    _ = ((q : ℝ)*k)^t := (mul_pow _ _ _).symm
    _ ≤ (n : ℝ)^t := pow_le_pow_left₀ (by positivity) fitted _

/-- The loss comes from points beyond the grid and from pairs of equal columns. -/
theorem ordered_loss {n k q t : ℕ} (hn : 0<n) (fit : k*q≤n) (lk : t≤k) :
    (n:ℝ)*(1-ordered n k q t) ≤ (t:ℝ)*(n-k*q)+(q:ℝ)*t*(t-1)/2 := by
  induction t with
  | zero => simp [ordered]
  | succ t ih =>
    have ht : t ≤ k := by omega
    have fit' : (k:ℝ)*q ≤ n := by exact_mod_cast fit
    have htn : (t:ℝ) ≤ k := by exact_mod_cast ht
    have op := ordered_le_one (t:=t) hn fit
    have hnon : 0 ≤ (n:ℝ)-(q:ℝ)*(k-t) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (Nat.cast_nonneg t (α:=ℝ))]
    have inc := mul_le_mul_of_nonneg_right op hnon
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [ordered_step hn ht]
    push_cast
    have eq : (n:ℝ)*(1-ordered n k q t*((q:ℝ)*(k-t)/n)) =
        n*(1-ordered n k q t)+ordered n k q t*(n-q*(k-t)) := by field_simp; ring
    rw [eq]
    linarith [ih ht,inc]

/-- An explicit bound on the fraction of uncovered l-subsets, assuming that
at least q^l blocks are available. -/
theorem coverage_loss {n k q l m : ℕ} (hn : 0<n) (qpos : 0<q) (lk : l≤k)
    (fit : k*q≤n) (built : q^l ≤ m) :
    1-(m:ℝ)*k.choose l/n.choose l ≤
      ((l:ℝ)*(n-k*q)+(q:ℝ)*l*(l-1)/2)/n := by
  have kn : k≤n := (show k ≤ k*q by simpa using Nat.mul_le_mul_left k qpos).trans fit
  have nl := Nat.choose_pos (lk.trans kn)
  have denom : 0 < (n.choose l:ℝ) := by exact_mod_cast nl
  have fpos : 0 < (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
  have np : 0 < (n:ℝ)^l := by positivity
  have dpos : 0 < (n.descFactorial l:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    positivity
  have bound : (n.descFactorial l:ℝ) ≤ (n:ℝ)^l := by exact_mod_cast Nat.descFactorial_le_pow n l
  have comp : ordered n k q l ≤ (m:ℝ)*k.choose l/n.choose l := calc
    _ ≤ (q:ℝ)^l * (k.descFactorial l:ℝ) / (n.descFactorial l:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) dpos bound
    _ = (q:ℝ)^l * k.choose l / n.choose l := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp
    _ ≤ _ := by
      have b : (q:ℝ)^l ≤ m := by exact_mod_cast built
      gcongr
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  have h := ordered_loss hn fit lk
  nlinarith [mul_le_mul_of_nonneg_left comp (Nat.cast_nonneg n (α:=ℝ))]


/-- When the ambient and collision losses vanish, every packing between the
field construction and the subset-counting bound has asymptotic density one. -/
theorem tendsto_coverage (n k q l m : ℕ → ℕ)
    (valid : ∀ᶠ i in atTop, 0 < n i ∧ 0 < q i ∧ l i ≤ k i ∧ k i*q i ≤ n i ∧
      q i^(l i) ≤ m i ∧ m i*(k i).choose (l i) ≤ (n i).choose (l i))
    (loss : Tendsto (fun i => ((l i:ℝ)*(n i-k i*q i)+(q i:ℝ)*l i*(l i-1)/2)/n i)
      atTop (𝓝 0)) :
    Tendsto (fun i => (m i:ℝ)*(k i).choose (l i)/(n i).choose (l i)) atTop (𝓝 1) := by
  have low := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α:=ℕ))).sub loss
  simp only [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [valid] with i hi
    obtain ⟨hn,hq,hl,hf,hb,_⟩ := hi
    have step := coverage_loss hn hq hl hf hb
    linarith
  · filter_upwards [valid] with i hi
    obtain ⟨_,hq,hl,hf,_,hc⟩ := hi
    have kn : k i ≤ n i := (show k i ≤ k i*q i by simpa using Nat.mul_le_mul_left (k i) hq).trans hf
    have pos : 0 < ((n i).choose (l i):ℝ) := by exact_mod_cast Nat.choose_pos (hl.trans kn)
    exact (div_le_one pos).mpr (by exact_mod_cast hc)

end PackingDensity
#print axioms PackingDensity.coverage_loss
#print axioms PackingDensity.tendsto_coverage
