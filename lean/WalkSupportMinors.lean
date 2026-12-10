import WalkSupportGaps

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open Companion

/-- Every odd principal Toeplitz block centred at the support imbalance, of
order strictly below its magnitude, is singular for an eventually fair walk. -/
theorem fair_odd_toeplitz_zero {a b q : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0))
    (hq : (2*(q : ℤ)+1) < |(b : ℤ)-a|) :
    Matrix.det (fun i j : Fin (2*q+1) => (p ((b : ℤ)-a+(j.val : ℤ)-i.val)).toReal)=0 := by
  classical
  obtain ⟨k,hk⟩ := fair_support_even ha hb hp hpa hpb h
  let _ : NeZero (a+b) := ⟨by omega⟩
  let m : ℤ := (b : ℤ)-k
  let z : ℤ := -(k : ℤ)-q
  let c := stepCoeffs p a b
  have hc : c 0≠0 := step_coeff_zero ha hpa hpb
  have hout : (q : ℤ) < m ∨ m < -(q : ℤ) := by
    dsimp [m]; cases abs_choice ((b : ℤ)-a) with
    | inl hh => rw [hh] at hq; omega
    | inr hh => rw [hh] at hq; omega
  have cov (x : ℤ) (hl : z≤x) (hr : x≤-z) (he : x < m-q ∨ m+q<x) :
      x∈Icc (1-z-a) (-z) ∨ x∈Icc z (z+b-1) := by
    simp only [mem_Icc]; dsimp [z,m] at *; omega
  have hd := eventual_det_all hb hp hpb hc h z
  obtain ⟨v,hv,hl,hr⟩ := singular_zero_bands c hc hd
    (cov 0 (by dsimp [z]; omega) (by dsimp [z]; omega) (by omega))
  let g (x : ℤ) := eval c hc x v
  let atGap (i : Fin (2*q+1)) : ℤ := m-q+i.val
  let u (i : Fin (2*q+1)) := g (atGap i)
  have hz (x : ℤ) (hle : z≤x) (hge : x≤-z) (he : x < m-q ∨ m+q<x) : g x=0 := by
    rcases cov x hle hge he with h'|h'
    · exact hl _ h'
    · exact hr _ h'
  have inside (x : ℤ) (hx : m-(q : ℤ)≤x) (hy : x ≤ m+q) : ∃ i, atGap i=x := by
    refine ⟨⟨(x-m+q).toNat,by omega⟩,?_⟩
    dsimp [atGap]; omega
  have hu : u≠0 := by
    intro he
    apply hv
    apply eval_block_zero (c:=c) (hc:=hc) z
    intro i
    change g _=0
    by_cases hwin : m-q≤z+i.val ∧ z+i.val ≤ m+q
    · obtain ⟨j,hj⟩ := inside _ hwin.1 hwin.2
      rw [←hj]
      exact congrFun he j
    · have := i.isLt
      exact hz _ (by omega) (by dsimp [z]; omega) (by omega)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨u,hu,?_⟩
  funext i
  let x : ℤ := -m-q+i.val
  have hi := i.isLt
  have wx (j : ℤ) (hj : j∈band a b) : z≤x+j ∧ x+j≤-z := by
    have hj' := Finset.mem_Icc.mp hj
    dsimp [x,z,m]; omega
  have hg0 : g x=0 := hz _ (by dsimp [x,z,m]; omega) (by dsimp [x,z,m]; omega) (by dsimp [x]; omega)
  have expand (j : ℤ) (hj : j∈band a b) :
      g (x+j)=∑ l : Fin (2*q+1), if atGap l=x+j then u l else 0 := by
    by_cases hwin : m-q≤x+j ∧ x+j ≤ m+q
    · obtain ⟨l,hl'⟩ := inside _ hwin.1 hwin.2
      rw [Finset.sum_eq_single l,if_pos hl']
      · exact congrArg g hl'.symm
      · intro y _ hy
        refine if_neg ?_
        intro he
        apply hy (Fin.ext ?_)
        dsimp [atGap] at he hl'; omega
      · simp
    · rw [hz _ (wx j hj).1 (wx j hj).2 (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro l _
      refine if_neg ?_
      have := l.isLt
      dsimp [atGap]; omega
  have localSum (l : Fin (2*q+1)) : (∑ j ∈ band a b,
      (p j).toReal * (if atGap l=x+j then u l else 0)) = (p (atGap l-x)).toReal*u l := by
    rw [Finset.sum_eq_single (atGap l-x),if_pos (by omega : atGap l=x+(atGap l-x))]
    · intro j _ hj; rw [if_neg (by omega : ¬atGap l=x+j),mul_zero]
    · intro hj
      have hp0 := outside_support hp hj
      simp [hp0]
  have hrec : g x=∑ j ∈ band a b, (p j).toReal*g (x+j) := eval_harmonic hb hpb hc x v
  change (∑ l : Fin (2*q+1), (p ((b : ℤ)-a+l.val-i.val)).toReal*u l)=0
  calc
    _ = ∑ l : Fin (2*q+1), (p (atGap l-x)).toReal*u l := by
      apply Finset.sum_congr rfl; intro l _
      have he : (b : ℤ)-a+l.val-i.val=atGap l-x := by dsimp [x,atGap,m]; omega
      rw [he]
    _ = ∑ l : Fin (2*q+1), ∑ j ∈ band a b,
        (p j).toReal * (if atGap l=x+j then u l else 0) := by simp_rw [localSum]
    _ = ∑ j ∈ band a b, (p j).toReal*g (x+j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [←Finset.mul_sum,←expand j hj]
    _ = 0 := hrec.symm.trans hg0

end OMA.IntervalWalk
