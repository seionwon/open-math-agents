import Mathlib

/-! Transfer of the Noetherian endomorphism index inequality to an arbitrary
matrix whose source is a direct summand of its target. The endomorphism
inequality is provided by SerreEndomorphism.kernel_length_le_cokernel_unconditional
in the project's checked complete-intersection proof by @Stefan2git. -/
open Function LinearMap

namespace SerreRectangular
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- The excess target summand gives a lower bound on the index of f. -/
theorem summand_bound
    (endo : ∀ g : Module.End R B, Module.length R g.ker ≤ Module.length R (B ⧸ g.range))
    (f : A →ₗ[R] B) (π : B →ₗ[R] A) (s : A →ₗ[R] B) (inv : LeftInverse π s) :
    Module.length R f.ker + Module.length R π.ker ≤ Module.length R (B ⧸ f.range) := by
  let g := f.comp π
  have sub : π.ker ≤ g.ker := by
    intro x hx
    change f (π x)=0
    rw [show π x=0 from hx,map_zero]
  let j := Submodule.inclusion sub
  let p : g.ker →ₗ[R] f.ker := (π.comp g.ker.subtype).codRestrict f.ker (by
    intro x
    exact x.property)
  have sur : Surjective p := by
    intro x
    refine ⟨⟨s x.val,?_⟩,?_⟩
    · change f (π (s x.val))=0
      rw [inv]; exact x.property
    · exact Subtype.ext (inv x.val)
  have ex : Function.Exact j p := by
    apply LinearMap.exact_iff.mpr
    ext x
    constructor
    · intro h
      have hz : π x.val=0 := congrArg Subtype.val (show p x=0 from h)
      exact ⟨⟨x.val,hz⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  have len := Module.length_eq_add_of_exact j p (Submodule.inclusion_injective sub) sur ex
  have ranges : g.range=f.range := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨π b,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨s a,by change f (π (s a))=f a; rw [inv]⟩
  have out := endo g
  rw [len,ranges,add_comm] at out
  exact out

/-- Finite cokernel forces finite kernel and finite excess summand. A
nonzero excess gives a strictly positive alternating length. -/
theorem positive_index
    (endo : ∀ g : Module.End R B, Module.length R g.ker ≤ Module.length R (B ⧸ g.range))
    (f : A →ₗ[R] B) (π : B →ₗ[R] A) (s : A →ₗ[R] B) (inv : LeftInverse π s)
    (finite : IsFiniteLength R (B ⧸ f.range)) (excess : 0 < Module.length R π.ker) :
    (Module.length R f.ker).toNat < (Module.length R (B ⧸ f.range)).toNat := by
  have b := summand_bound endo f π s inv
  have fc := Module.length_ne_top_iff.mpr finite
  have finSum := ne_top_of_le_ne_top fc b
  obtain ⟨hk,hp⟩ := WithTop.add_ne_top.mp finSum
  have ineq := ENat.toNat_le_toNat b fc
  rw [ENat.toNat_add hk hp] at ineq
  have ep : 0 < (Module.length R π.ker).toNat := ENat.toNat_pos excess.ne' hp
  omega

end SerreRectangular
#print axioms SerreRectangular.summand_bound
#print axioms SerreRectangular.positive_index
