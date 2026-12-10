import WalkTensorLaw

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped BigOperators ENNReal
open Companion

theorem finite_test {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∀ n : ℕ, 0<n → n≤(a+b+1)^(a+b) → harmonicTest p a b n) :
    ∀ n : ℕ, 0<n → harmonicTest p a b n := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  let c := stepCoeffs p a b
  have hc : c 0≠0 := step_coeff_zero ha hpa hpb
  have hl (j : ℕ) (hj : j<(a+b+1)^(a+b)) : (augMatrix a c hc (1+(j : ℤ)*1)).det=0 := by
    have h₀ := (det_iff_test (p:=p) (n:=j+1) (by omega) hb hp hpb hc).2
      (h (j+1) (by omega) (by omega))
    convert h₀ using 3; push_cast; ring
  have hprop := det_propagates a c hc 1 1 hl
  intro n hn
  apply (det_iff_test hn hb hp hpb hc).1
  convert hprop (n-1) using 3; omega

theorem eventual_det_all {a b : ℕ} [NeZero (a+b)] {p : PMF ℤ} (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (hc : stepCoeffs p a b 0≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) :
    ∀ x : ℤ, (augMatrix a (stepCoeffs p a b) hc x).det=0 := by
  obtain ⟨N,hN⟩ := h
  intro x
  let D := (a+b+1)^(a+b)
  let start := N+D+x.toNat+1
  let c := stepCoeffs p a b
  have hl (j : ℕ) (hj : j<D) : (augMatrix a c hc ((start : ℤ)+(j : ℤ)*(-1))).det=0 := by
    have hn : 0 < start-j := by dsimp [start]; omega
    have hge : N ≤ start-j := by dsimp [start]; omega
    have ht := (test_iff_fair hn hb hp hpb).2 (hN _ hge)
    have he := (det_iff_test hn hb hp hpb hc).2 ht
    have hsite : (start : ℤ)+(j : ℤ)*(-1)=(start-j : ℕ) := by omega
    rw [hsite]; exact he
  have he := det_propagates a c hc start (-1) hl ((start-x).toNat)
  have hsite : (start : ℤ)+(((start : ℤ)-x).toNat : ℤ)*(-1)=x := by dsimp [start]; omega
  rwa [hsite] at he

theorem eventual_fair_all {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) :
    ∀ n : ℕ, 0<n → law p (event n 1 0)=law p (event n (-1) 0) := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have hc := step_coeff_zero ha hpa hpb
  intro n hn
  apply (test_iff_fair hn hb hp hpb).1
  exact (det_iff_test hn hb hp hpb hc).1 (eventual_det_all hb hp hpb hc h _)

end OMA.IntervalWalk
