import Mathlib

/-!
# An explicit orthonormal basis of symmetric harmonic polynomials

Source: https://mathoverflow.net/questions/468336
Credit: @seionwon

Work in each homogeneous degree, with real polynomials and probability measure on the
unit sphere. The spherical product on harmonics is the normalized Fischer product.
Its coefficient formula follows from the Fischer-spherical identity, for instance
Theorem 1 of https://biblio.ugent.be/publication/8530997/file/8530998.pdf .
The finite recipe symmetrizes monomials, eliminates the Laplacian coefficients,
and orthonormalizes the survivors. Any enumeration of the finite monomials works.
-/

namespace OMA.S_mo_468336

open Finset MvPolynomial InnerProductSpace

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def degrees (n d : ℕ) : Finset (Fin n →₀ ℕ) := Finset.univ.finsuppAntidiag d

noncomputable def laplacian (n : ℕ) : Poly n →ₗ[ℝ] Poly n :=
  ∑ i : Fin n, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

noncomputable def symmetrize (n : ℕ) : Poly n →ₗ[ℝ] Poly n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), (renameEquiv ℝ σ).toLinearEquiv.toLinearMap

noncomputable def symmetricSeeds (n d : ℕ) : List (Poly n) :=
  (degrees n d).toList.map (fun a => symmetrize n (monomial a 1))

/-- With a nonzero pivot, subtract a multiple of it to kill one linear constraint. -/
noncomputable def pivot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (v : V) : V →ₗ[ℝ] V :=
  LinearMap.id - (f v)⁻¹ • f.smulRight v

noncomputable def cut {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (xs : List V) : List V := by
  classical
  exact match xs.find? (fun x => decide (f x ≠ 0)) with
    | none => xs
    | some v => xs.map (pivot f v)

noncomputable def cutAll {V : Type*} [AddCommGroup V] [Module ℝ V]
    (forms : List (V →ₗ[ℝ] ℝ)) (xs : List V) : List V := forms.foldl (fun ys f => cut f ys) xs

/-- These are all possibly nonzero coefficients of the Laplacian on the seed span. -/
noncomputable def lapDegrees (n d : ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (symmetricSeeds n d).toFinset.biUnion (fun p => (laplacian n p).support)

noncomputable def candidates (n d : ℕ) : List (Poly n) :=
  cutAll ((lapDegrees n d).toList.map (fun a => (lcoeff ℝ a).comp (laplacian n))) (symmetricSeeds n d)

abbrev Coordinates (n d : ℕ) := EuclideanSpace ℝ (degrees n d)

/-- On homogeneous harmonics the normalized spherical inner product is the Fischer
inner product divided by n(n+2)...(n+2d-2). This is its square-root weight. -/
noncomputable def scale (n d : ℕ) (a : Fin n →₀ ℕ) : ℝ :=
  Real.sqrt ((∏ i : Fin n, ((a i).factorial : ℝ)) / ∏ j ∈ Finset.range d, ((n : ℝ) + 2*j))

noncomputable def encode (n d : ℕ) : Poly n →ₗ[ℝ] Coordinates n d :=
  { toFun := fun p => WithLp.toLp 2 (fun a => scale n d a.val * coeff a.val p)
    map_add' := by intro p q; ext a; simp [mul_add]
    map_smul' := by intro c p; ext a; simp [mul_left_comm] }

noncomputable def decode (n d : ℕ) : Coordinates n d →ₗ[ℝ] Poly n :=
  { toFun := fun x => ∑ a : degrees n d, monomial a.val (x a / scale n d a.val)
    map_add' := by intro x y; simp [add_div, Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.smul_sum, MvPolynomial.smul_monomial, mul_div_assoc] }

noncomputable def normalizedVectors (n d : ℕ) : Fin (candidates n d).length → Coordinates n d :=
  gramSchmidtNormed ℝ (fun i => encode n d ((candidates n d).get i))

abbrev BasisIndices (n d : ℕ) := {i : Fin (candidates n d).length // normalizedVectors n d i ≠ 0}

noncomputable def basisPolynomial (n d : ℕ) (i : BasisIndices n d) : Poly n :=
  decode n d (normalizedVectors n d i.val)

noncomputable def sphereProduct (n d : ℕ) (p q : Poly n) : ℝ := inner ℝ (encode n d p) (encode n d q)

theorem main : ∀ n d : ℕ, 0 < n →
    (∀ i j : BasisIndices n d, sphereProduct n d (basisPolynomial n d i) (basisPolynomial n d j) =
      if i = j then 1 else 0) ∧
    ∀ p : Poly n, p ∈ Submodule.span ℝ (Set.range (basisPolynomial n d)) ↔
      p.IsHomogeneous d ∧ p.IsSymmetric ∧ laplacian n p = 0 := by
  sorry

end OMA.S_mo_468336
