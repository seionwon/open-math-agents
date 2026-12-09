import Mathlib

/-! A finite change-of-measure inequality for the rare min-cut event.
Credit: @seionwon. See the accompanying bipartite edge-count argument. -/
open Finset
namespace ConditionalPlanting

theorem normalized_distance {I : Type} [Fintype I] (u v : I → ℝ)
    (hu : ∀ i,0 ≤ u i) (uz : 0 < ∑ i,u i) (vz : 0 < ∑ i,v i) :
    (∑ i, |u i/(∑ j,u j)-v i/(∑ j,v j)|)/2 ≤
      (∑ i, |u i-v i|)/(∑ j,v j) := by
  let z := ∑ j,u j
  let μ := ∑ j,v j
  let D := ∑ i,|u i-v i|
  have zpos : 0 < z := uz
  have mpos : 0 < μ := vz
  have hD : |μ-z| ≤ D := by
    rw [abs_sub_comm]
    dsimp [z,μ,D];rw [←sum_sub_distrib];exact abs_sum_le_sum_abs _ _
  have localBound (i : I) : |u i/z-v i/μ| ≤ (u i/z)*|μ-z|/μ+|u i-v i|/μ := by
    have eq : u i/z-v i/μ=(u i/z)*(μ-z)/μ+(u i-v i)/μ := by field_simp [zpos.ne',mpos.ne'];ring
    rw [eq]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_div,abs_mul,abs_of_nonneg (hu i),abs_of_pos zpos,abs_of_pos mpos]
  have unit : (∑ i,u i/z)=1 := by rw [←sum_div,div_self uz.ne']
  have bound := sum_le_sum (fun i (_ : i ∈ univ) => localBound i)
  simp only [sum_add_distrib,←sum_div,←sum_mul,unit,one_mul] at bound
  change (∑ i, |u i/z-v i/μ|)/2 ≤ D/μ
  have zz : 0 < μ := vz
  have hfinal : |μ-z|/μ ≤ D/μ := (div_le_div_iff_of_pos_right zz).mpr hD
  change (∑ i,|u i/z-v i/μ|) ≤ |μ-z|/μ+D/μ at bound
  linarith

theorem bad_configuration (E A : Bool) (W D : ℕ) (hw : W ≤ D)
    (good : A=false → D ≤ 1 → E.toNat=W) :
    Int.natAbs ((E.toNat:ℤ)-(W:ℤ)) ≤ A.toNat + D*(D-1) := by
  by_cases hd : D ≤ 1
  · cases A <;> cases E <;> simp_all <;> omega
  · have low : D ≤ D*(D-1) := by
      calc D = D*1 := by simp
           _ ≤ _ := Nat.mul_le_mul_left D (by omega)
    cases E <;> simp_all <;> omega

end ConditionalPlanting
