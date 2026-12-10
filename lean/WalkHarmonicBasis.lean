import WalkCompanion
import WalkExitDirichlet

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped BigOperators ENNReal
open Companion

theorem sum_band_coords {a b : ℕ} (f : ℤ → ℝ) :
    (∑ i : Fin (a+b+1), f ((i.val : ℤ)-a))=∑ j ∈ band a b, f j := by
  apply Finset.sum_bij (fun i _ => (i.val : ℤ)-a)
  · intro i _
    have := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    let i : Fin (a+b+1) := ⟨(j+a).toNat,by omega⟩
    exact ⟨i,Finset.mem_univ _,by dsimp [i]; omega⟩
  · intros; rfl

noncomputable def stepCoeffs (p : PMF ℤ) (a b : ℕ) (i : Fin (a+b)) : ℝ :=
  ((if i.val=a then 1 else 0) - (p ((i.val : ℤ)-a)).toReal)/(p b).toReal

variable {a b : ℕ} [NeZero (a+b)]
theorem step_coeff_zero {p : PMF ℤ} (ha : 0<a) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0) :
    stepCoeffs p a b 0≠0 := by
  have hal : 0≠a := by omega
  simp only [stepCoeffs,Fin.val_zero,hal,↓reduceIte,Nat.cast_zero,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr (ENNReal.toReal_pos hpa (p.apply_ne_top _)).ne')
    (ENNReal.toReal_pos hpb (p.apply_ne_top _)).ne'

theorem eval_harmonic {p : PMF ℤ} (hb : 0<b) (hpb : p b≠0)
    (hc : stepCoeffs p a b 0≠0) (x : ℤ) (v : V (a+b)) :
    eval (stepCoeffs p a b) hc x v =
      ∑ j ∈ band a b, (p j).toReal*eval (stepCoeffs p a b) hc (x+j) v := by
  let H z := eval (stepCoeffs p a b) hc z v
  let idx (i : Fin (a+b)) := (i.val : ℤ)-a
  let w (j : ℤ) := (p j).toReal
  have hwb : w b≠0 := (ENNReal.toReal_pos hpb (p.apply_ne_top _)).ne'
  have hrec := eval_recurrence (stepCoeffs p a b) hc (x-a) v
  change H (x-a+(a+b : ℕ))=∑ i : Fin (a+b), stepCoeffs p a b i*H (x-a+i.val) at hrec
  have hx1 : x-a+(a+b : ℕ)=x+b := by omega
  rw [hx1] at hrec
  have heval : ∀ i : Fin (a+b), x-a+i.val=x+idx i := fun i => by dsimp [idx]; ring
  simp_rw [heval] at hrec
  let i₀ : Fin (a+b) := ⟨a,by omega⟩
  have hdelta : (∑ i : Fin (a+b), (if i.val=a then (1 : ℝ) else 0)*H (x+idx i)) = H x := by
    rw [Finset.sum_eq_single i₀]
    · simp [i₀,idx]
    · intro i _ hi
      have hne : i.val≠a := fun he => hi (Fin.ext he)
      simp [hne]
    · simp
  have hlast : w b*H (x+b) = H x-∑ i : Fin (a+b), w (idx i)*H (x+idx i) := by
    calc
      _ = ∑ i : Fin (a+b), ((if i.val=a then (1 : ℝ) else 0)-w (idx i))*H (x+idx i) := by
        rw [hrec,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change w b * ((((if i.val=a then (1 : ℝ) else 0)-w (idx i))/w b)*_) = _
        field_simp
      _ = _ := by simp only [sub_mul,Finset.sum_sub_distrib,hdelta]
  change H x=∑ j ∈ band a b, w j*H (x+j)
  rw [←sum_band_coords,Fin.sum_univ_castSucc]
  change H x=(∑ i : Fin (a+b), w (idx i)*H (x+idx i)) +
      w ((a+b : ℕ)- (a : ℤ))*H (x+((a+b : ℕ)-(a : ℤ)))
  have he : ((a+b : ℕ) : ℤ)-(a : ℤ)=b := by omega
  rw [he]; linarith only [hlast]

/-- Index the a left and b right rows without placing an interior row in either block. -/
def boundarySite (a : ℕ) (n : ℤ) {d : ℕ} (i : Fin d) : ℤ :=
  if i.val<a then 1-n-a+i.val else n+i.val-a
def boundarySign (a : ℕ) {d : ℕ} (i : Fin d) : ℝ :=
  if i.val<a then -1 else 1

omit [NeZero (a+b)] in
theorem boundary_iff {n : ℕ} (g : ℤ → ℝ) (l r : ℝ) :
    (∀ i : Fin (a+b), g (boundarySite a n i)=(if i.val<a then l else r)) ↔
      (∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), g x=l) ∧
      (∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), g x=r) := by
  constructor
  · intro h
    constructor
    · intro x hx
      let i : Fin (a+b) := ⟨(x-1+n+a).toNat,by have := hx.1; have := hx.2; omega⟩
      have hi : i.val<a := by dsimp [i]; have := hx.1; have := hx.2; omega
      have hh := h i
      simp only [boundarySite,hi,↓reduceIte] at hh
      convert hh using 2
      dsimp [i]; have := hx.1; omega
    · intro x hx
      let i : Fin (a+b) := ⟨(x-n+a).toNat,by have := hx.1; have := hx.2; omega⟩
      have hi : ¬i.val<a := by dsimp [i]; have := hx.1; omega
      have hh := h i
      simp only [boundarySite,hi,↓reduceIte] at hh
      convert hh using 2
      dsimp [i]; have := hx.1; omega
  · rintro ⟨hl,hr⟩ i
    have := i.isLt
    unfold boundarySite
    split_ifs with hi
    · exact hl _ ⟨by omega,by omega⟩
    · exact hr _ ⟨by omega,by omega⟩

end OMA.IntervalWalk
