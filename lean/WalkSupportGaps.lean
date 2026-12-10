import WalkFiniteTests

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open Companion

private theorem boundary_values_int {a b : ℕ} {n : ℤ} {g : ℤ → ℝ} {l r : ℝ}
    (h : ∀ i : Fin (a+b), g (boundarySite a n i)=(if i.val<a then l else r)) :
    (∀ x ∈ Icc (1-n-a) (-n), g x=l) ∧ (∀ x ∈ Icc n (n+b-1), g x=r) := by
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

/-- A singular signed boundary system covering the origin has a nonzero harmonic
solution which vanishes on both boundary bands, including at negative indices. -/
theorem singular_zero_bands {a b : ℕ} [NeZero (a+b)] (c : V (a+b)) (hc : c 0≠0)
    {n : ℤ} (hd : (augMatrix a c hc n).det=0)
    (hcover : (0 : ℤ)∈Icc (1-n-a) (-n) ∨ (0 : ℤ)∈Icc n (n+b-1)) :
    ∃ v : V (a+b), v ≠ 0 ∧
      (∀ x ∈ Icc (1-n-a) (-n), eval c hc x v=0) ∧
      (∀ x ∈ Icc n (n+b-1), eval c hc x v=0) := by
  classical
  obtain ⟨w,hw,hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let v (i : Fin (a+b)) := w (some i)
  have hw0 : eval c hc 0 v=0 := (aug_none a c hc n w).symm.trans (congrFun hAw none)
  have he (i : Fin (a+b)) : eval c hc (boundarySite a n i) v =
      (if i.val<a then -(w none) else w none) := by
    have hh := congrFun hAw (some i)
    rw [aug_some] at hh
    change -boundarySign a i*w none+eval c hc (boundarySite a n i) v=0 at hh
    dsimp [boundarySign] at hh
    split_ifs at hh ⊢ <;> linarith
  obtain ⟨hl,hr⟩ := boundary_values_int (a:=a) (b:=b) (n:=n) (g:=fun z => eval c hc z v) he
  have ht : w none=0 := by
    rcases hcover with h|h
    · linarith only [hl 0 h,hw0]
    · linarith only [hr 0 h,hw0]
  refine ⟨v,?_,?_,?_⟩
  · intro hz
    apply hw
    funext k
    cases k with
    | none => exact ht
    | some i => exact congrFun hz i
  · simpa only [ht,neg_zero] using hl
  · simpa only [ht] using hr

theorem eval_block_zero {d : ℕ} [NeZero d] {c : V d} {hc : c 0≠0} {v : V d} (z : ℤ)
    (h : ∀ i : Fin d, eval c hc (z+i.val) v=0) : v=0 := by
  apply (transfer c hc ^ z).injective
  have he : (transfer c hc^z) v=0 := funext fun i => (eval_add c hc z i v).symm.trans (h i)
  simpa using he

/-- The extreme jump magnitudes of an eventually fair walk must have even sum. -/
theorem fair_support_even {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) :
    Even (a+b) := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  let k := (a+b)/2
  by_contra hodd
  have hk : a+b=2*k+1 := by dsimp [k]; rw [Nat.even_iff] at hodd; omega
  let c := stepCoeffs p a b
  have hc : c 0≠0 := step_coeff_zero ha hpa hpb
  have hd := eventual_det_all hb hp hpb hc h (-(k : ℤ))
  have cover (x : ℤ) (hx : -(k : ℤ)≤x) (hx' : x≤k) :
      x∈Icc (1-(-(k : ℤ))-a) (-(-(k : ℤ))) ∨ x∈Icc (-(k : ℤ)) (-(k : ℤ)+b-1) := by
    simp only [mem_Icc]; omega
  obtain ⟨v,hv,hl,hr⟩ := singular_zero_bands c hc hd (cover 0 (by omega) (by omega))
  apply hv
  apply eval_block_zero (-(k : ℤ))
  intro i
  have := i.isLt
  rcases cover (-(k : ℤ)+i.val) (by omega) (by omega) with hl'|hr'
  · exact hl _ hl'
  · exact hr _ hr'

/-- If the two extreme magnitudes differ, the jump equal to their signed
difference has zero probability. -/
theorem fair_support_missing_difference {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0))
    (hne : a≠b) : p ((b : ℤ)-a)=0 := by
  obtain ⟨k,hk⟩ := fair_support_even ha hb hp hpa hpb h
  let _ : NeZero (a+b) := ⟨by omega⟩
  let c := stepCoeffs p a b
  have hc : c 0≠0 := step_coeff_zero ha hpa hpb
  have hd := eventual_det_all hb hp hpb hc h (-(k : ℤ))
  let m : ℤ := (b : ℤ)-k
  have hm : m≠0 := by dsimp [m]; omega
  have cover (x : ℤ) (hx : -(k : ℤ)≤x) (hx' : x≤k) (hm' : x≠m) :
      x∈Icc (1-(-(k : ℤ))-a) (-(-(k : ℤ))) ∨ x∈Icc (-(k : ℤ)) (-(k : ℤ)+b-1) := by
    simp only [mem_Icc]; dsimp [m] at hm'; omega
  obtain ⟨v,hv,hl,hr⟩ := singular_zero_bands c hc hd (cover 0 (by omega) (by omega) (Ne.symm hm))
  let g (x : ℤ) := eval c hc x v
  have hz (x : ℤ) (hx : -(k : ℤ)≤x) (hx' : x≤k) (hm' : x≠m) : g x=0 := by
    rcases cover x hx hx' hm' with h'|h'
    · exact hl _ h'
    · exact hr _ h'
  by_contra hweight
  let j₀ : ℤ := (b : ℤ)-a
  have hw : (p j₀).toReal≠0 := (ENNReal.toReal_pos hweight (p.apply_ne_top _)).ne'
  have hrec : g (-m)=∑ j ∈ band a b, (p j).toReal*g (-m+j) := eval_harmonic hb hpb hc (-m) v
  have hcenter := hz (-m) (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega)
  have he : -m+j₀=m := by dsimp [j₀,m]; omega
  have hsingle : (∑ j ∈ band a b, (p j).toReal*g (-m+j)) = (p j₀).toReal*g m := by
    rw [Finset.sum_eq_single j₀,he]
    · intro j hj hne'
      have hj' := Finset.mem_Icc.mp hj
      have hjm := hz (-m+j) (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega)
      rw [hjm,mul_zero]
    · intro hj
      have hj' : j₀∈band a b := Finset.mem_Icc.mpr ⟨by dsimp [j₀]; omega,by dsimp [j₀]; omega⟩
      contradiction
  have hgm : g m=0 := (mul_eq_zero.mp (hsingle.symm.trans (hrec.symm.trans hcenter))).resolve_left hw
  apply hv
  apply eval_block_zero (-(k : ℤ))
  intro i
  have hi := i.isLt
  change g _=0
  by_cases him : -(k : ℤ)+i.val=m
  · simpa only [him] using hgm
  · exact hz _ (by omega) (by omega) him

end OMA.IntervalWalk
