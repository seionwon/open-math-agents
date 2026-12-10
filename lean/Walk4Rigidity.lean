import Walk4Model
import Walk4Certificate

namespace OMA.Walk4.Law

theorem balance_one {v : Law} (hf : v.FairAt 1) :
    v.p₁+v.p₂+v.p₃+v.p₄ = v.q₁+v.q₂+v.q₃+v.q₄ := by
  obtain ⟨h,h0,hl,hr,he⟩ := hf
  have l4 := hl (-4) (by norm_num)
  have l3 := hl (-3) (by norm_num)
  have l2 := hl (-2) (by norm_num)
  have l1 := hl (-1) (by norm_num)
  have r1 := hr 1 (by norm_num)
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  have r4 := hr 4 (by norm_num)
  have e0 := he 0 (by norm_num) (by norm_num)
  norm_num [step, h0, l4, l3, l2, l1, r1, r2, r3, r4] at e0
  linarith only [e0]

theorem balance_two {v : Law} (hm : v.mass=1) (hf : v.FairAt 2)
    (hb : v.p₁+v.p₂+v.p₃+v.p₄=v.q₁+v.q₂+v.q₃+v.q₄) :
    (v.p₁-v.q₁)*(1-v.q₂*(1-v.p₁-v.q₁)) +
      (v.p₂-v.q₂)*v.q₁*(1-v.q₁) = 0 := by
  obtain ⟨h,h0,hl,hr,he⟩ := hf
  have l5 := hl (-5) (by norm_num)
  have l4 := hl (-4) (by norm_num)
  have l3 := hl (-3) (by norm_num)
  have l2 := hl (-2) (by norm_num)
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  have r4 := hr 4 (by norm_num)
  have r5 := hr 5 (by norm_num)
  have e0 := he (-1) (by norm_num) (by norm_num)
  norm_num [step, hm, h0, l5, l4, l3, l2, r2, r3, r4, r5] at e0
  have e1 := he 0 (by norm_num) (by norm_num)
  norm_num [step, hm, h0, l5, l4, l3, l2, r2, r3, r4, r5] at e1
  have e2 := he 1 (by norm_num) (by norm_num)
  norm_num [step, hm, h0, l5, l4, l3, l2, r2, r3, r4, r5] at e2
  let x := 1-h 1
  let y := 1+h (-1)
  have hf₁ : x+v.q₂*y=1-v.q₁ := by dsimp [x,y]; nlinarith only [e2,hb]
  have hf₂ : y+v.p₂*x=1-v.p₁ := by dsimp [x,y]; nlinarith only [e0,hb]
  have hf₃ : v.p₁*x=v.q₁*y := by dsimp [x,y]; nlinarith only [e1,hb]
  have hx : (1-v.p₂*v.q₂)*x=1-v.q₁-v.q₂*(1-v.p₁) := by
    linear_combination hf₁-v.q₂*hf₂
  have hy : (1-v.p₂*v.q₂)*y=1-v.p₁-v.p₂*(1-v.q₁) := by
    linear_combination hf₂-v.p₂*hf₁
  linear_combination -v.p₁*hx+v.q₁*hy+(1-v.p₂*v.q₂)*hf₃

theorem cone_law {r s t u a c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (fair : (Law.mk (r+a) s (t+5*a+2*c) u r (s+4*a+c) t (u+2*a+c)).FairAt 3) :
    a=0 ∧ c=0 := by
  obtain ⟨h,h0,hl,hright,he⟩ := fair
  have l6 := hl (-6) (by norm_num)
  have l5 := hl (-5) (by norm_num)
  have l4 := hl (-4) (by norm_num)
  have l3 := hl (-3) (by norm_num)
  have r3 := hright 3 (by norm_num)
  have r4 := hright 4 (by norm_num)
  have r5 := hright 5 (by norm_num)
  have r6 := hright 6 (by norm_num)
  have e0 := he (-2) (by norm_num) (by norm_num)
  norm_num [step, h0, l6, l5, l4, l3, r3, r4, r5, r6] at e0
  have e1 := he (-1) (by norm_num) (by norm_num)
  norm_num [step, h0, l6, l5, l4, l3, r3, r4, r5, r6] at e1
  have e2 := he 0 (by norm_num) (by norm_num)
  norm_num [step, h0, l6, l5, l4, l3, r3, r4, r5, r6] at e2
  have e3 := he 1 (by norm_num) (by norm_num)
  norm_num [step, h0, l6, l5, l4, l3, r3, r4, r5, r6] at e3
  have e4 := he 2 (by norm_num) (by norm_num)
  norm_num [step, h0, l6, l5, l4, l3, r3, r4, r5, r6] at e4
  simp only [mass] at e0 e1 e2 e3 e4
  apply cone_certificate r s t u a c (h (-2)) (h (-1)) (h 1) (h 2) hr hs ht hu ha hc
  · linear_combination e0
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination e4

private theorem rigidity_oriented {v : Law} (hn : v.nonneg) (hm : v.mass=1)
    (hz : v.mean=0) (h₁ : v.FairAt 1) (h₂ : v.FairAt 2) (h₃ : v.FairAt 3)
    (ho : v.q₁ < v.p₁ ∨ (v.q₁ = v.p₁ ∧ v.p₂ ≤ v.q₂)) : v = v.flip := by
  have hsum := balance_one h₁
  have hb := balance_two hm h₂ hsum
  obtain ⟨hp1,hp2,hp3,hp4,hq1,hq2,hq3,hq4⟩ := hn
  have hm' := hm
  unfold mass at hm'
  have htot : v.q₁+v.q₂ ≤ 1/2 := by linarith
  have hq : v.q₁ ≤ 1/2 := by linarith
  have hpq : v.q₁ ≤ v.p₁ := by rcases ho with h|⟨h,_⟩ <;> linarith
  have hupper : v.q₂*(1-v.p₁-v.q₁) ≤ (1/2-v.q₁)*(1-2*v.q₁) := by
    calc
      _ ≤ v.q₂*(1-2*v.q₁) := mul_le_mul_of_nonneg_left (by linarith) hq2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hcoef : 4*(v.q₁*(1-v.q₁)) ≤ 1-v.q₂*(1-v.p₁-v.q₁) := by
    nlinarith only [hupper,sq_nonneg (1-2*v.q₁)]
  have hno : 0 < 1-v.q₂*(1-v.p₁-v.q₁) := by
    have hq2' : v.q₂ ≤ 1/2 := by linarith
    nlinarith only [mul_nonneg hq2 hp1,mul_nonneg hq2 hq1,hq2']
  have hsize : 4*(v.p₁-v.q₁) ≤ v.q₂-v.p₂ := by
    by_cases hq0 : v.q₁=0
    · rw [hq0] at hb
      have hp0 : v.p₁=0 := by
        simp only [sub_zero,mul_zero,zero_mul,add_zero] at hb
        exact (mul_eq_zero.mp hb).resolve_right (by simpa [hq0] using ne_of_gt hno)
      rcases ho with h|⟨h,hd⟩ <;> linarith
    · have hw : 0 < v.q₁*(1-v.q₁) := mul_pos (lt_of_le_of_ne hq1 (Ne.symm hq0)) (by linarith)
      apply le_of_mul_le_mul_right (a := v.q₁*(1-v.q₁)) _ hw
      nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hcoef)]
  let a := v.p₁-v.q₁
  let c := v.q₂-v.p₂-4*a
  have ha : 0 ≤ a := sub_nonneg.mpr hpq
  have hc : 0 ≤ c := by dsimp [c,a]; linarith only [hsize]
  unfold mean at hz
  have hre : v = Law.mk (v.q₁+a) v.p₂ (v.q₃+5*a+2*c) v.p₄ v.q₁
      (v.p₂+4*a+c) v.q₃ (v.p₄+2*a+c) := by
    cases v; simp only [Law.mk.injEq]; dsimp [a,c] at *; constructor <;> try rfl
    all_goals repeat' constructor
    all_goals linarith only [hsum,hz]
  have h₃' := h₃
  conv at h₃' => lhs; rw [hre]
  obtain ⟨ha0,hc0⟩ := cone_law hq1 hp2 hq3 hp4 ha hc h₃'
  cases v
  simp only [Law.mk.injEq, flip]
  dsimp [a,c] at *
  repeat' constructor
  all_goals linarith only [hsum,hz,ha0,hc0]

/-- A zero-drift four-step law fair at the three smallest interval widths is symmetric. -/
theorem three_barriers_force_symmetry {v : Law} (hn : v.nonneg) (hm : v.mass=1)
    (hz : v.mean=0) (h₁ : v.FairAt 1) (h₂ : v.FairAt 2) (h₃ : v.FairAt 3) :
    v = v.flip := by
  by_cases ho : v.q₁ < v.p₁ ∨ (v.q₁=v.p₁ ∧ v.p₂ ≤ v.q₂)
  · exact rigidity_oriented hn hm hz h₁ h₂ h₃ ho
  · have hflip : v.flip.q₁ < v.flip.p₁ ∨ (v.flip.q₁=v.flip.p₁ ∧ v.flip.p₂ ≤ v.flip.q₂) := by
      simp only [flip]
      by_cases h : v.q₁=v.p₁
      · right; refine ⟨h.symm,?_⟩; by_contra! h'; exact ho (Or.inr ⟨h,le_of_lt h'⟩)
      · left; by_contra! h'; exact ho (Or.inl (lt_of_le_of_ne h' h))
    have he := rigidity_oriented (nonneg_flip hn) (by simpa) (by simpa [hz])
      (fair_flip h₁) (fair_flip h₂) (fair_flip h₃) hflip
    exact he.symm

end OMA.Walk4.Law
