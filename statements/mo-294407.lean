import Mathlib

/-!
# Isometry group of an integer

Source: https://mathoverflow.net/questions/294407
Credit: @seionwon

A centered box in real Euclidean space has one axis per prime factor counted
with multiplicity. Its group consists of the ambient affine isometries carrying
the box onto itself. The question asks what the abstract group determines and
how many positive integers up to a given bound have that group.

For a realized group the estimate below uses the distinct-prime counting
constant of Eric Naslund, https://arxiv.org/abs/1203.2363. The integer 1 gives
the zero-dimensional box. Counts use integer cutoffs (the real cutoff counts
the same integers as its floor).
-/

namespace OMA.S_mo_294407

open Filter
open scoped Topology

abbrev Axes (n : ℕ) := Fin n.primeFactorsList.length

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Axes n)

noncomputable def radii (n : ℕ) (i : Axes n) : ℝ := (n.primeFactorsList.get i : ℝ) / 2

def box (n : ℕ) : Set (Ambient n) :=
  {x | ∀ i : Axes n, |x i| ≤ radii n i}

/-- The side lengths can repeat, and every ambient isometry must preserve the whole box. -/
def boxGroup (n : ℕ) : Subgroup (Ambient n ≃ᵃⁱ[ℝ] Ambient n) where
  carrier := {g | ∀ x, g x ∈ box n ↔ x ∈ box n}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hg hh x => (hg _).trans (hh x)
  inv_mem' := by
    intro g hg x
    simpa using (hg (g.symm x)).symm

namespace BoxAxes

variable {I : Type*}

/-- The two orientations of each coordinate axis. -/
def flip (a : I × Bool) : I × Bool := (a.1, !a.2)

def signedGroup (r : I → ℝ) : Subgroup (Equiv.Perm (I × Bool)) where
  carrier := {p | (∀ a, p (flip a) = flip (p a)) ∧ ∀ a, r (p a).1 = r a.1}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨pf,pr⟩ ⟨qf,qr⟩
    exact ⟨fun a => (congrArg p (qf a)).trans (pf (q a)), fun a => (pr (q a)).trans (qr a)⟩
  inv_mem' := by
    rintro p ⟨pf,pr⟩
    constructor
    · intro a
      apply p.injective
      simpa using (pf (p.symm a)).symm
    · intro a
      simpa using (pr (p.symm a)).symm

end BoxAxes

/-- The multiset of positive exponents in the prime factorization. -/
def signature (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

noncomputable def classCount (G : Type) [Group G] (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => Nonempty (↥(boxGroup n) ≃* G)).card

/-- The Dirichlet sum of the larger exponents. Only positive integers occur. -/
noncomputable def tailConstant (s : Multiset ℕ) (d : ℕ) : ℝ :=
  ∑' v : ℕ, if 0 < v ∧ signature v = s then (v : ℝ) ^ (-(d : ℝ)⁻¹) else 0

theorem main :
    (∀ n : ℕ, Nonempty (↥(boxGroup n) ≃* ↥(BoxAxes.signedGroup (radii n)))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      (Nonempty (↥(boxGroup m) ≃* ↥(boxGroup n)) ↔ signature m = signature n)) ∧
    (∀ (G : Type) [Group G], (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (↥(boxGroup n) ≃* G)) →
      ∀ N : ℕ, classCount G N = 0) ∧
    (∀ N : ℕ, 0 < N → classCount ↥(boxGroup 1) N = 1) ∧
    ∀ m : ℕ, 1 < m → ∀ d ∈ signature m, (∀ e ∈ signature m, d ≤ e) →
      let h := (signature m).count d
      Tendsto (fun N : ℕ =>
        (classCount ↥(boxGroup m) N : ℝ) * Real.log N /
          ((N : ℝ) ^ (d : ℝ)⁻¹ * (Real.log (Real.log N)) ^ (h - 1))) atTop
        (𝓝 ((d : ℝ) / ((h - 1).factorial : ℝ) *
          tailConstant ((signature m).filter (d < ·)) d)) := by
  sorry

end OMA.S_mo_294407
