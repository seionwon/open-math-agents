import Mathlib

/-!
# Spectrum of the chordal exponential kernel on a sphere
Source: https://mathoverflow.net/questions/391248
Credit: @seionwon

Use normalized surface area. Expand the kernel in powers of v=(1+⟪x,y⟫)/2.
The binomial coefficients of 1−(1−v)^p, their finite Cauchy products, and an
exponential series give a formula valid at every scale and exponent. The two
finite products in powerLevel are the eigenvalues of v^j at harmonic degree l.
The indicated number of orthonormal eigenfunctions gives each degree's multiplicity.
The ordering holds in particular for the Laplace and Gaussian cases. Above
exponent two a three-point quadratic form on the sphere can be negative.
-/

open MeasureTheory Finset Real
open scoped ENNReal RealInnerProductSpace BigOperators

namespace OMA.S_mo_391248

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0:E d) 1

noncomputable def uniform (d : ℕ) : Measure (Sphere d) :=
  let μ := (volume : Measure (E d)).toSphere
  (μ Set.univ)⁻¹ • μ

noncomputable def kernel {d : ℕ} (c β : ℝ) (x y : Sphere d) : ℝ :=
  exp (-c * dist (x:E d) (y:E d) ^ β)

noncomputable def halfKernel {d : ℕ} (x y : Sphere d) : ℝ :=
  (1+inner ℝ (x:E d) (y:E d))/2

/-- Homogeneous harmonic polynomials give the spherical harmonics upon restriction. -/
def harmonic {d : ℕ} (l : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  P.IsHomogeneous l ∧ ∑ i : Fin d, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0

noncomputable def restrictPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Sphere d) : ℝ :=
  MvPolynomial.eval (fun i => (x:E d) i) P

def multiplicity (d l : ℕ) := (d+l-2).choose l+
  if l=0 then 0 else (d+l-3).choose (l-1)

noncomputable def powerLevel (d j l : ℕ) : ℝ :=
  (∏ i∈range j, (((d-1:ℕ):ℝ)+2*(i:ℝ))/(2*(((d-1:ℕ):ℝ)+i))) *
  ∏ i∈range l, ((j-i:ℕ):ℝ)/(((d-1:ℕ):ℝ)+j+i)

/-- Remainder after truncating the binomial expansion of 1−(1−v)^p at v=1. -/
noncomputable def binomialRemainder (p : ℝ) (n : ℕ) : ℝ := (-1:ℝ)^n * Ring.choose (p-1) n

noncomputable def atom (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => binomialRemainder p n - binomialRemainder p (n+1)

noncomputable def powerCoeff (p : ℝ) : ℕ → ℕ → ℝ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => ∑ i∈range (n+1), atom p i*powerCoeff p k (n-i)

noncomputable def weight (c β : ℝ) (k j : ℕ) : ℝ :=
  let A := c*(2:ℝ)^β
  exp (-A) * (A^k/(Nat.factorial k:ℝ)) * powerCoeff (β/2) k j

noncomputable def eigen (d : ℕ) (c β : ℝ) (l : ℕ) : ℝ :=
  ∑' z : ℕ × ℕ, weight c β z.1 z.2 * powerLevel d z.2 l

abbrev Index (d : ℕ) := Σ l : ℕ, Fin (multiplicity d l)

def signs : Fin 3 → ℝ := ![1,-2,1]

theorem main : ∀ (d : ℕ), 2≤d → ∀ (c β : ℝ), 0<c → 1≤β →
    (∃ B : HilbertBasis (Index d) ℝ (Lp ℝ 2 (uniform d)), ∀ i,
      (∃ P, harmonic i.1 P ∧ ∀ᵐ x ∂uniform d, (B i) x = restrictPoly P x) ∧
      ∀ᵐ x ∂uniform d, (∫ y, kernel c β x y * (B i) y ∂uniform d) = eigen d c β i.1 * (B i) x) ∧
    HasSum (fun l => (multiplicity d l:ℝ) * eigen d c β l) 1 ∧
    Summable (fun l => (multiplicity d l:ℝ) * |eigen d c β l|) ∧
    (β≤2 → (∀ l, 0<eigen d c β l) ∧ StrictAnti (eigen d c β)) ∧
    (2<β → ∃ x : Fin 3 → Sphere d,
      (∑ i, ∑ j, signs i*signs j*kernel c β (x i) (x j))<0) := by
  sorry

end OMA.S_mo_391248
