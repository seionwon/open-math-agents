import WalkSimpleExit

namespace OMA.IntervalWalk
open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable def simpleTent (n : ℕ) (x : OpenSite n) : ℝ := (n : ℝ)-|(x.val : ℝ)|

private theorem single_site (n : ℕ) (z : ℤ) (j : OpenSite n) :
    siteAt n z (Pi.single j (1 : ℝ)) = if z=j.val then 1 else 0 := by
  classical
  by_cases hz : z∈Finset.Ioo (-(n : ℤ)) n
  · change siteAt n (⟨z,hz⟩ : OpenSite n).val _ = _
    rw [at_inside]
    by_cases he : (⟨z,hz⟩ : OpenSite n)=j
    · rcases he with rfl; simp
    · have hv : z≠j.val := fun e => he (Subtype.ext e)
      simp [he,hv]
  · have hv : z≠j.val := by rintro rfl; exact hz j.property
    simp [siteAt,hz,hv]

private theorem basis_symmetric {n : ℕ} (i j : OpenSite n) :
    killed simpleStep 1 1 n (Pi.single j 1) i = killed simpleStep 1 1 n (Pi.single i 1) j := by
  classical
  rw [killed_apply,killed_apply,simple_pair,simple_pair]
  simp_rw [single_site]
  have h₁ : i.val+ -1=j.val ↔ j.val+1=i.val := by omega
  have h₂ : i.val+1=j.val ↔ j.val+ -1=i.val := by omega
  simp only [h₁,h₂]
  rw [add_comm (ite (j.val+1=i.val) (1 : ℝ) 0)]
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

private theorem basis_expand {n : ℕ} (v : SiteValues n) :
    v=∑ j : OpenSite n, v j • Pi.single j (1 : ℝ) := by
  classical
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]

private theorem apply_as_sum {n : ℕ} (v : SiteValues n) (i : OpenSite n) :
    killed simpleStep 1 1 n v i=∑ j, v j*killed simpleStep 1 1 n (Pi.single j 1) i := by
  conv_lhs => rw [basis_expand v]
  simp [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

private theorem tent_at {n : ℕ} {z : ℤ} (hz : -(n : ℤ)≤z ∧ z≤n) :
    siteAt n z (simpleTent n)=(n : ℝ)-|(z : ℝ)| := by
  by_cases h : z∈Finset.Ioo (-(n : ℤ)) n
  · exact at_inside (⟨z,h⟩ : OpenSite n) (simpleTent n)
  · simp only [Finset.mem_Ioo] at h
    have he : z= -(n:ℤ) ∨ z=n := by omega
    rcases he with rfl|rfl <;> rw [at_outside _ (by omega)] <;> simp

private theorem killed_tent {n : ℕ} (i : OpenSite n) :
    killed simpleStep 1 1 n (simpleTent n) i=if i.val=0 then 1 else 0 := by
  have hi:=Finset.mem_Ioo.mp i.property
  rw [killed_apply,simple_pair,tent_at (by omega),tent_at (by omega)]
  unfold simpleTent
  push_cast
  by_cases hneg : i.val<0
  · have hx : (i.val:ℝ)≤ -1 := by exact_mod_cast (by omega : i.val ≤ -1)
    rw [if_neg (by omega),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  · by_cases hzero : i.val=0
    · simp [hzero]
    · have hxz : (1 : ℤ) ≤ i.val := by omega
      have hx : (1 : ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hxz
      rw [if_neg hzero,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      ring

/-- The expected visits at a site x before hitting either barrier are n-|x|. -/
theorem simple_green {n : ℕ} (hn : 0<n) (v : SiteValues n) :
    greenAtZero hn (by decide : 0<1) simple_support simple_right v =
      ∑ j : OpenSite n, simpleTent n j*v j := by
  classical
  obtain ⟨u,rfl⟩ := LinearMap.injective_iff_surjective.mp
    (killed_injective (p:=simpleStep) hn (by decide : 0<1) simple_support simple_right) v
  rw [green_killed]
  symm
  let z : OpenSite n := ⟨0,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩
  calc
    _ = ∑ i : OpenSite n, ∑ j : OpenSite n, u j*(simpleTent n i*killed simpleStep 1 1 n (Pi.single i 1) j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [apply_as_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [basis_symmetric j i]
      ring
    _ = ∑ j : OpenSite n, u j*killed simpleStep 1 1 n (simpleTent n) j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [apply_as_sum,Finset.mul_sum]
    _ = u z := by
      rw [Finset.sum_eq_single z]
      · simp [killed_tent,z]
      · intro b _ hb
        have h : b.val≠0 := fun he => hb (Subtype.ext he)
        simp [killed_tent,h]
      · simp

end OMA.IntervalWalk
