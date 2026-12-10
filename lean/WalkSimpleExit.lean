import WalkGreenResponse

namespace OMA.IntervalWalk
open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable def simpleStep : PMF ℤ :=
  PMF.ofFinset (fun z : ℤ => if z= -1 ∨ z=1 then (2 : ℝ≥0∞)⁻¹ else 0) {-1,1}
    (by norm_num [ENNReal.inv_two_add_inv_two])
    (by intro z hz
        rw [if_neg]; simpa only [Finset.mem_insert,Finset.mem_singleton] using hz)

theorem simple_value (z : ℤ) : (simpleStep z).toReal=(if z= -1 ∨ z=1 then (1/2 : ℝ) else 0) := by
  change (if z= -1 ∨ z=1 then (2 : ℝ≥0∞)⁻¹ else 0).toReal = _
  split_ifs <;> norm_num

theorem simple_support : simpleStep.support ⊆ Icc (-(1 : ℤ)) 1 := by
  intro z hz
  change (if z= -1 ∨ z=1 then (2 : ℝ≥0∞)⁻¹ else 0) ≠ 0 at hz
  split_ifs at hz with h
  · rcases h with rfl|rfl <;> norm_num
  · contradiction

theorem simple_right : simpleStep (1 : ℤ) ≠ 0 := by
  change (if (1:ℤ)= -1 ∨ (1:ℤ)=1 then (2 : ℝ≥0∞)⁻¹ else 0) ≠ 0
  norm_num

theorem simple_pair (f : ℤ → ℝ) : (∑ j ∈ band 1 1, (simpleStep j).toReal*f j)=(f (-1)+f 1)/2 := by
  have he : band 1 1 = {-1,0,1} := by decide
  rw [he]
  norm_num [simple_value]
  ring

/-- Scaled by n, the signed first-exit probability of simple symmetric
walk is the starting coordinate clipped to the closed interval. -/
theorem simple_signed {n : ℕ} (hn : 0<n) (z : ℤ) :
    signed simpleStep n z = ((max (-(n : ℤ)) (min (n : ℤ) z) : ℤ) : ℝ)/(n : ℝ) := by
  let f (x : ℤ) := ((max (-(n : ℤ)) (min (n : ℤ) x) : ℤ) : ℝ)/(n : ℝ)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have left (x : ℤ) (h : x ≤ -(n : ℤ)) : f x= -1 := by
    dsimp [f]; rw [min_eq_right (by omega),max_eq_left h,Int.cast_neg,Int.cast_natCast]
    field_simp
  have right (x : ℤ) (h : (n : ℤ) ≤ x) : f x=1 := by
    dsimp [f]; rw [min_eq_left h,max_eq_right (by omega),Int.cast_natCast,div_self hn']
  have middle (x : ℤ) (hx : x∈Icc (-(n : ℤ)) n) : f x = (x : ℝ)/n := by
    dsimp [f]; rw [min_eq_right hx.2,max_eq_right hx.1]
  by_cases hz : z∈Icc (-(n : ℤ)) n
  · have hw : z∈window 1 1 n := Finset.mem_Icc.mpr ⟨by have := hz.1; omega,by have := hz.2; omega⟩
    symm
    apply harmonic_unique hn (by decide : 0<1) simple_support simple_right f
      (fun x hx => left x hx.2) (fun x hx => right x hx.1) _ z hw
    intro x hx
    rw [simple_pair, middle x ⟨hx.1.le,hx.2.le⟩,middle (x+ -1) ⟨by have:=hx.1; omega,by have:=hx.2; omega⟩,
      middle (x+1) ⟨by have:=hx.1; omega,by have:=hx.2; omega⟩]
    push_cast; ring
  · have h : z ≤ -(n : ℤ) ∨ (n : ℤ) ≤ z := by simp only [mem_Icc] at hz; omega
    rcases h with h|h
    · exact (signed_left hn simpleStep h).trans (left z h).symm
    · exact (signed_right hn simpleStep h).trans (right z h).symm

end OMA.IntervalWalk
