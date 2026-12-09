import Mathlib

/-!
# Probability interpretations of the Hasse–Weil interval
Source: https://mathoverflow.net/questions/165127
Credit: @seionwon

A fixed curve has a deterministic point count. Given its normalized Frobenius
phases, vary the extension degree uniformly through 0,…,N−1. The normalized
trace has an exact limiting mean and variance determined by phase multiplicity.

For a different ensemble take the uniform monic squarefree model of degree
2g+1 over a finite field of odd characteristic. Its smooth hyperelliptic
completion has one point at infinity. The identities below compute the exact
mean and finite-genus second moment of the error about q+1. The Weil norm
input for a fixed curve is the unit-norm hypothesis in the first assertion.
-/
open Finset Filter Polynomial
open scoped Topology Polynomial

namespace OMA.S_mo_165127

noncomputable def phaseTrace {m : ℕ} (z : Fin m → ℂ) (n : ℕ) := ∑ i,(z i)^n
noncomputable def fixedPhases {m : ℕ} (z : Fin m → ℂ) : ℕ := by
  classical
  exact (univ.filter (fun i => z i=1)).card
noncomputable def repetitions {m : ℕ} (z : Fin m → ℂ) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin m × Fin m => z p.1=z p.2 ∧ z p.1 ≠ 1)).card

abbrev Model (K : Type) [Field K] (n : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree=n}

noncomputable def modelEquiv (K : Type) [Field K] (n : ℕ) : Model K n ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

noncomputable instance modelFinite (K : Type) [Field K] [Fintype K] (n : ℕ) : Fintype (Model K n) :=
  Fintype.ofEquiv (Fin n → K) (modelEquiv K n).symm

noncomputable def smooth (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Model K n) := by
  classical
  exact univ.filter (fun f => Squarefree f.val)

noncomputable def countPoints {K : Type} [Field K] [Fintype K] (f : K[X]) : ℕ := by
  classical
  exact 1+∑ x : K,(univ.filter (fun y : K => y^2=f.eval x)).card

noncomputable def deviation {K : Type} [Field K] [Fintype K] (f : K[X]) : ℤ := by
  classical
  exact ∑ x : K,quadraticChar K (f.eval x)

theorem main :
    (∀ m (z : Fin m → ℂ), (∀ i, ‖z i‖=1) →
      (∀ n, ‖phaseTrace z n‖ ≤ (m:ℝ)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N,phaseTrace z n)/(N:ℂ)) atTop (𝓝 (fixedPhases z:ℂ)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N,‖phaseTrace z n-(fixedPhases z:ℂ)‖^2)/(N:ℝ))
        atTop (𝓝 (repetitions z:ℝ))) ∧
    (∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 → ∀ g : ℕ, 1 ≤ g →
      let q := Fintype.card K
      let d := 2*g+1
      (smooth K d).card=q^d-q^(d-1) ∧
      (∀ f ∈ smooth K d,(countPoints f.val:ℤ)=(q:ℤ)+1+deviation f.val) ∧
      (∑ f ∈ smooth K d,deviation f.val)=0 ∧
      ((q:ℤ)+1)*(∑ f ∈ smooth K d,(deviation f.val)^2)=
        (q:ℤ)*((q:ℤ)-1)*((q:ℤ)^d+1)+
        (q:ℤ)*((q:ℤ)-1)*((q:ℤ)+1)*(((q:ℤ)-1)*(g:ℤ)-1)) := by
  sorry

end OMA.S_mo_165127
