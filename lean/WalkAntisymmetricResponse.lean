import WalkGreenResponse

namespace OMA.IntervalWalk
open Set MeasureTheory
open scoped BigOperators ENNReal

private theorem sym_band_succ (m : ℕ) :
    band (m+1) (m+1)=insert (-((m : ℤ)+1)) (insert ((m : ℤ)+1) (band m m)) := by
  ext i
  simp only [band,Finset.mem_Icc,Finset.mem_insert,Nat.cast_add,Nat.cast_one]
  omega

private theorem paired_sum (p : PMF ℤ) (f : ℤ → ℝ) (x : ℤ) (m : ℕ) :
    (∑ j ∈ band m m, (p j).toReal*(f (x+j)-f (x-j))) =
    ∑ i ∈ Finset.range m, ((p ((i : ℤ)+1)).toReal-(p (-((i : ℤ)+1))).toReal)*
      (f (x+((i : ℤ)+1))-f (x-((i : ℤ)+1))) := by
  induction m with
  | zero => simp [band]
  | succ m ih =>
    have h1 : -((m : ℤ)+1) ∉ insert ((m : ℤ)+1) (band m m) := by
      simp only [Finset.mem_insert,band,Finset.mem_Icc]; omega
    have h2 : (m : ℤ)+1 ∉ band m m := by simp only [band,Finset.mem_Icc]; omega
    rw [sym_band_succ,Finset.sum_insert h1,Finset.sum_insert h2,ih,Finset.sum_range_succ]
    simp only [sub_neg_eq_add,←sub_eq_add_neg]
    ring

/-- The exact response of signed first-exit probability to antisymmetric
increment masses. The weight vector in each row depends on the law. -/
theorem green_antisymmetric {p : PMF ℤ} {a b m n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (ha' : a ≤ m) (hb' : b ≤ m) :
    2*signed p n 0 = ∑ i ∈ Finset.range m,
      ((p ((i : ℤ)+1)).toReal-(p (-((i : ℤ)+1))).toReal) *
      greenAtZero hn hb hp hpb (fun x : OpenSite n =>
        -signed p n (-((x : ℤ)+((i : ℤ)+1)))+signed p n (-((x : ℤ)-((i : ℤ)+1)))) := by
  let f (z : ℤ) := -signed p n (-z)
  have hl (z : ℤ) (h : z ≤ -(n : ℤ)) : f z= -1 := by dsimp [f]; rw [signed_right hn p (by omega)]
  have hr (z : ℤ) (h : (n : ℤ) ≤ z) : f z=1 := by dsimp [f]; rw [signed_left hn p (by omega)]; ring
  have forward (x : OpenSite n) : f x=∑ j ∈ band a b, (p j).toReal*f ((x : ℤ)-j) := by
    have hx:=Finset.mem_Ioo.mp x.property
    have hh:=signed_step (n:=n) (x:=-(x : ℤ)) hp (by omega) (by omega)
    dsimp [f]
    rw [hh]
    simp only [neg_sub,mul_neg,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show -(x : ℤ)+j=j-x by ring]
  have wide (x : OpenSite n) : (∑ j ∈ band a b, (p j).toReal*(f ((x : ℤ)+j)-f (x-j))) =
      ∑ j ∈ band m m, (p j).toReal*(f ((x : ℤ)+j)-f (x-j)) := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro j hj
      have hh:=Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro j hj
      have he:=outside_support hp (Finset.mem_sdiff.mp hj).2
      simp [he]
    · intro j _; rfl
  let weight (i : ℕ) := (p ((i : ℤ)+1)).toReal-(p (-((i : ℤ)+1))).toReal
  let change (i : ℕ) (x : OpenSite n) := f ((x : ℤ)+((i : ℤ)+1))-f (x-((i : ℤ)+1))
  have row : (fun x : OpenSite n => (∑ j ∈ band a b, (p j).toReal*f ((x : ℤ)+j))-f x) =
      ∑ i ∈ Finset.range m, weight i • change i := by
    funext x
    rw [forward x,←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    rw [wide,paired_sum]
    simp [weight,change,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hG:=green_residual hn hb hp hpb f hl hr
  rw [row,map_sum] at hG
  simp only [map_smul,smul_eq_mul] at hG
  have hf0 : f 0 = -signed p n 0 := by simp [f]
  rw [hf0] at hG
  have hc (i : ℕ) : change i = (fun x : OpenSite n =>
        -signed p n (-((x : ℤ)+((i : ℤ)+1)))+signed p n (-((x : ℤ)-((i : ℤ)+1)))) := by
    funext x; dsimp [change,f]; ring
  simp_rw [hc] at hG
  change _ = ∑ i ∈ Finset.range m, weight i*_
  linarith only [hG]

end OMA.IntervalWalk
