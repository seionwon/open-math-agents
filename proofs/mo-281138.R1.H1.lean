import OMAReductions.R_mo_281138_R1
import Mathlib
namespace FormulaScales

open Filter Set
open scoped Topology

/-- If a dispersed positive random quantity has a tight logarithmic scale
with persistent upper tails, its raw value has no continuous affine limit. -/
theorem no_affine (D : ℕ → ℝ → ℝ) (mon : ∀ n,Monotone (D n))
    (below : ∀ n x, x<0 → D n x=0) (u : ℕ → ℝ) (ug : Tendsto u atTop atTop)
    (tight : ∀ ε : ℝ,0<ε → ∃ B : ℝ,0<B ∧
      ∀ᶠ n in atTop, 1-ε < D n (Real.exp (B*u n)))
    (tail : ∀ B : ℝ,0<B → ∃ δ : ℝ,0<δ ∧
      ∀ᶠ n in atTop, D n (Real.exp (B*u n)) ≤ 1-δ)
    (a b : ℕ → ℝ) (F : ℝ → ℝ) (aPos : ∀ n,0<a n) (mf : Monotone F)
    (cf : Continuous F) (atNeg : Tendsto F atBot (𝓝 0)) (atPos : Tendsto F atTop (𝓝 1))
    (conv : ∀ x : ℝ,Tendsto (fun n => D n (b n+a n*x)) atTop (𝓝 (F x))) : False := by
  obtain ⟨l,hl⟩ := (atNeg.eventually_lt_const (show (0:ℝ)<1/3 by norm_num)).exists
  obtain ⟨r,hr⟩ := (atPos.eventually_const_lt (show (2/3:ℝ)<1 by norm_num)).exists
  obtain ⟨x,hx⟩ := intermediate_value_univ l r cf
    (show (1/3:ℝ)∈Icc (F l) (F r) from ⟨hl.le,by linarith⟩)
  obtain ⟨y,hy⟩ := intermediate_value_univ l r cf
    (show (2/3:ℝ)∈Icc (F l) (F r) from ⟨by linarith,hr.le⟩)
  have xy : x<y := by
    by_contra! le
    have := mf le
    linarith
  obtain ⟨B,bPos,typical⟩ := tight (1/8) (by norm_num)
  obtain ⟨δ,delPos,residual⟩ := tail (B+1) (by linarith)
  have lower : ∀ᶠ n in atTop, 0 ≤ b n+a n*x := by
    filter_upwards [(conv x).eventually_const_lt (show 0<F x by rw [hx]; norm_num)] with n hn
    by_contra! neg
    rw [below n _ neg] at hn
    exact lt_irrefl _ hn
  have upper : ∀ᶠ n in atTop, b n+a n*y ≤ Real.exp (B*u n) := by
    filter_upwards [typical,(conv y).eventually_lt_const (show F y<7/8 by rw [hy]; norm_num)] with n ht hn
    by_contra! bad
    have hle := mon n bad.le
    linarith
  have cap (z : ℝ) : F z≤1-δ := by
    have gap : 0<y-x := sub_pos.mpr xy
    obtain ⟨c,hc⟩ := exists_nat_gt ((z-y)/(y-x))
    have hz : z-y ≤ (c:ℝ)*(y-x) := (div_le_iff₀ gap).mp hc.le
    have grows : ∀ᶠ n in atTop,(c:ℝ)+1 ≤ Real.exp (u n) :=
      (Real.tendsto_exp_atTop.comp ug).eventually_ge_atTop _
    apply le_of_tendsto (conv z)
    filter_upwards [lower,upper,grows,residual] with n hlow hu hg ht
    refine (mon n ?_).trans ht
    have E := Real.exp_pos (B*u n)
    have width : a n*(y-x) ≤ Real.exp (B*u n) := by linarith
    calc b n+a n*z = (b n+a n*y)+a n*(z-y) := by ring
      _ ≤ Real.exp (B*u n)+a n*((c:ℝ)*(y-x)) :=
        add_le_add hu (mul_le_mul_of_nonneg_left hz (aPos n).le)
      _ = Real.exp (B*u n)+(c:ℝ)*(a n*(y-x)) := by ring
      _ ≤ Real.exp (B*u n)+(c:ℝ)*Real.exp (B*u n) :=
        add_le_add_right (mul_le_mul_of_nonneg_left width (Nat.cast_nonneg c)) _
      _ = Real.exp (B*u n)*((c:ℝ)+1) := by ring
      _ ≤ Real.exp (B*u n)*Real.exp (u n) := mul_le_mul_of_nonneg_left hg E.le
      _ = Real.exp ((B+1)*u n) := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨z,hz⟩ := (atPos.eventually_const_lt (show 1-δ<1 by linarith)).exists
  exact (not_lt_of_ge (cap z)) hz

end FormulaScales

namespace FormulaScales
open OMA.S_mo_281138

theorem monotone_cdf (s : Finset Formula) (q : Formula → ℕ) : Monotone (cdf s q) := by
  classical
  intro x y le
  unfold cdf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hs,hx⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hs,le_trans hx le⟩

theorem below_cdf (s : Finset Formula) (q : Formula → ℕ) (x : ℝ) (hx : x<0) :
    cdf s q x=0 := by
  classical
  have no (t : Formula) : ¬ (q t : ℝ)≤x := not_le.mpr (hx.trans_le (Nat.cast_nonneg _))
  simp [cdf,no]

end FormulaScales

theorem OMA.solution : OMA.R_mo_281138_R1.H1 := by
  intro u ug typical tail limit
  obtain ⟨a,b,F,pa,mf,cf,atNeg,atPos,converges⟩ := limit
  exact FormulaScales.no_affine _ (fun _ => FormulaScales.monotone_cdf _ _) (fun _ => FormulaScales.below_cdf _ _)
    u ug typical tail a b F pa mf cf atNeg atPos converges
