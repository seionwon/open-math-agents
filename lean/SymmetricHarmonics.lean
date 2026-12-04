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

section Elimination
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def listSpan (xs : List V) : Submodule ℝ V := Submodule.span ℝ {v | v ∈ xs}

lemma listSpan_map (f : V →ₗ[ℝ] W) (xs : List V) : listSpan (xs.map f) = (listSpan xs).map f := by
  rw [listSpan,listSpan,Submodule.map_span]
  congr 1
  ext x
  simp [List.mem_map]

lemma mem_span_cut (f : V →ₗ[ℝ] ℝ) (xs : List V) (x : V) :
    x ∈ listSpan (cut f xs) ↔ x ∈ listSpan xs ∧ f x = 0 := by
  classical
  unfold cut
  split
  next no =>
    have h : listSpan xs ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro v hv
      have z := List.find?_eq_none.mp no v hv
      simpa using z
    exact ⟨fun hx => ⟨hx,h hx⟩,fun hx => hx.1⟩
  next v hv =>
    have vmem : v ∈ listSpan xs := Submodule.subset_span (List.mem_of_find?_eq_some hv)
    have nz : f v ≠ 0 := by simpa using List.find?_some hv
    have formula (y : V) : pivot f v y = y - ((f v)⁻¹ * f y) • v := by simp [pivot,smul_smul]
    rw [listSpan_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [formula]
      refine ⟨(listSpan xs).sub_mem hy ((listSpan xs).smul_mem _ vmem),?_⟩
      simp [map_sub,map_smul,mul_comm,nz]
    · rintro ⟨hx,zero⟩
      exact ⟨x,hx,by simp [formula,zero]⟩

lemma mem_span_cutAll (forms : List (V →ₗ[ℝ] ℝ)) (xs : List V) (x : V) :
    x ∈ listSpan (cutAll forms xs) ↔ x ∈ listSpan xs ∧ ∀ f ∈ forms, f x = 0 := by
  induction forms generalizing xs with
  | nil => simp [cutAll]
  | cons f fs ih =>
    change x ∈ listSpan (cutAll fs (cut f xs)) ↔ _
    rw [ih,mem_span_cut]
    simp only [List.mem_cons,forall_eq_or_imp]
    tauto

end Elimination

lemma mem_degrees_iff {n d : ℕ} (a : Fin n →₀ ℕ) : a ∈ degrees n d ↔ a.degree = d := by
  change a ∈ Finset.univ.finsuppAntidiag d ↔ a.degree = d
  rw [Finset.mem_finsuppAntidiag',Finsupp.degree_apply]
  simp [Finsupp.sum]

lemma support_degrees {n d : ℕ} {p : Poly n} (h : p.IsHomogeneous d) {a : Fin n →₀ ℕ} (ha : a ∈ p.support) :
    a ∈ degrees n d := (mem_degrees_iff a).2 ((Finsupp.degree_apply a).trans (h.degree_eq_sum_deg_support ha).symm)

noncomputable def monomialSeeds (n d : ℕ) : List (Poly n) := (degrees n d).toList.map (fun a => monomial a 1)

lemma span_monomialSeeds (n d : ℕ) : listSpan (monomialSeeds n d) = homogeneousSubmodule (Fin n) ℝ d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact isHomogeneous_monomial _ ((mem_degrees_iff a).mp (Finset.mem_toList.mp ha))
  · intro p hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro a ha
    have hin : monomial a (1:ℝ) ∈ listSpan (monomialSeeds n d) := by
      apply Submodule.subset_span
      exact List.mem_map.mpr ⟨a,Finset.mem_toList.mpr (support_degrees hp ha),rfl⟩
    simpa [smul_monomial] using (listSpan (monomialSeeds n d)).smul_mem (coeff a p) hin

lemma symmetrize_apply (n : ℕ) (p : Poly n) : symmetrize n p =
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), rename σ p := by
  simp [symmetrize,LinearMap.sum_apply,renameEquiv]

lemma symmetrize_symmetric (n : ℕ) (p : Poly n) : (symmetrize n p).IsSymmetric := by
  intro τ
  rw [symmetrize_apply,map_smul,map_sum]
  congr 1
  simp only [rename_rename]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => rename σ p)

lemma symmetrize_homogeneous {n d : ℕ} {p : Poly n} (h : p.IsHomogeneous d) :
    (symmetrize n p).IsHomogeneous d := by
  rw [symmetrize_apply]
  apply (homogeneousSubmodule (Fin n) ℝ d).smul_mem
  exact Submodule.sum_mem _ (fun σ _ => h.rename_isHomogeneous)

lemma symmetrize_fixed {n : ℕ} {p : Poly n} (h : p.IsSymmetric) : symmetrize n p = p := by
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [symmetrize_apply]
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), rename σ p = p from h]
  simp [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hn]

lemma mem_span_seeds {n d : ℕ} (p : Poly n) : p ∈ listSpan (symmetricSeeds n d) ↔ p.IsHomogeneous d ∧ p.IsSymmetric := by
  have same : symmetricSeeds n d = (monomialSeeds n d).map (symmetrize n) := by
    simp [symmetricSeeds,monomialSeeds,List.map_map,Function.comp_def]
  rw [same,listSpan_map,span_monomialSeeds,Submodule.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨symmetrize_homogeneous hq,symmetrize_symmetric _ _⟩
  · rintro ⟨hh,hs⟩
    exact ⟨p,hh,symmetrize_fixed hs⟩

lemma all_lap_coeff {n d : ℕ} {a : Fin n →₀ ℕ} (h : a ∉ lapDegrees n d) {p : Poly n}
    (hp : p ∈ listSpan (symmetricSeeds n d)) : coeff a (laplacian n p) = 0 := by
  have incl : listSpan (symmetricSeeds n d) ≤ LinearMap.ker ((lcoeff ℝ a).comp (laplacian n)) := by
    apply Submodule.span_le.mpr
    intro q hq
    change coeff a (laplacian n q) = 0
    by_contra nz
    apply h
    exact Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,mem_support_iff.mpr nz⟩
  exact incl hp

lemma mem_span_candidates {n d : ℕ} (p : Poly n) :
    p ∈ listSpan (candidates n d) ↔ p.IsHomogeneous d ∧ p.IsSymmetric ∧ laplacian n p = 0 := by
  rw [candidates,mem_span_cutAll]
  constructor
  · rintro ⟨h,zero⟩
    obtain ⟨hom,sym⟩ := (mem_span_seeds _).mp h
    refine ⟨hom,sym,?_⟩
    ext a
    rw [coeff_zero]
    by_cases ha : a ∈ lapDegrees n d
    · exact zero _ (List.mem_map.mpr ⟨a,Finset.mem_toList.mpr ha,rfl⟩)
    · exact all_lap_coeff ha h
  · rintro ⟨hom,sym,lap⟩
    refine ⟨(mem_span_seeds _).mpr ⟨hom,sym⟩,?_⟩
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    simp [lap]

lemma scale_pos {n : ℕ} (hn : 0 < n) (d : ℕ) (a : Fin n →₀ ℕ) : 0 < scale n d a := by
  apply Real.sqrt_pos.2
  apply div_pos
  · exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)
  · exact Finset.prod_pos fun j _ => by positivity

lemma coeff_decode {n d : ℕ} (x : Coordinates n d) (a : degrees n d) :
    coeff a.val (decode n d x) = x a / scale n d a.val := by
  classical
  change coeff a.val (∑ i : degrees n d, monomial i.val (x i / scale n d i.val)) = _
  rw [coeff_sum,Fintype.sum_eq_single a]
  · simp
  · intro b h
    simp [Subtype.coe_ne_coe.mpr h]

lemma coeff_decode_out {n d : ℕ} (x : Coordinates n d) (a : Fin n →₀ ℕ) (ha : a ∉ degrees n d) :
    coeff a (decode n d x) = 0 := by
  change coeff a (∑ i : degrees n d, monomial i.val (x i / scale n d i.val)) = 0
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_monomial,if_neg]
  intro h
  exact ha (h ▸ b.property)

lemma encode_decode {n d : ℕ} (hn : 0 < n) (x : Coordinates n d) : encode n d (decode n d x) = x := by
  ext a
  change scale n d a.val * coeff a.val (decode n d x) = x a
  rw [coeff_decode]
  field_simp [(scale_pos hn d a.val).ne']

lemma decode_encode {n d : ℕ} (hn : 0 < n) {p : Poly n} (hp : p.IsHomogeneous d) : decode n d (encode n d p) = p := by
  ext a
  by_cases ha : a ∈ degrees n d
  · let b : degrees n d := ⟨a,ha⟩
    rw [coeff_decode (encode n d p) b]
    change scale n d a * coeff a p / scale n d a = coeff a p
    field_simp [(scale_pos hn d a).ne']
  · rw [coeff_decode_out _ a ha]
    exact (notMem_support_iff.mp (fun mem => ha (support_degrees hp mem))).symm

lemma listSpan_get {V : Type*} [AddCommGroup V] [Module ℝ V] (xs : List V) :
    listSpan xs = Submodule.span ℝ (Set.range xs.get) := by
  unfold listSpan
  congr 1
  ext x
  exact List.mem_iff_get

lemma span_nonzero_vectors {E I : Type*} [AddCommGroup E] [Module ℝ E] (v : I → E) :
    Submodule.span ℝ (Set.range (fun i : {i // v i ≠ 0} => v i.val)) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    by_cases h : v i = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

lemma span_vectors (n d : ℕ) : Submodule.span ℝ (Set.range (fun i : BasisIndices n d => normalizedVectors n d i.val)) =
    (listSpan (candidates n d)).map (encode n d) := by
  rw [span_nonzero_vectors,normalizedVectors,span_gramSchmidtNormed_range,span_gramSchmidt,listSpan_get,Submodule.map_span]
  congr 1
  exact Set.range_comp (encode n d) (candidates n d).get

theorem explicit_symmetric_harmonic_basis : ∀ n d : ℕ, 0 < n →
    (∀ i j : BasisIndices n d, sphereProduct n d (basisPolynomial n d i) (basisPolynomial n d j) =
      if i = j then 1 else 0) ∧
    ∀ p : Poly n, p ∈ Submodule.span ℝ (Set.range (basisPolynomial n d)) ↔
      p.IsHomogeneous d ∧ p.IsSymmetric ∧ laplacian n p = 0 := by
  intro n d hn
  constructor
  · intro i j
    simp only [sphereProduct,basisPolynomial,encode_decode hn]
    exact orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) (fun a => encode n d ((candidates n d).get a))) i j
  · intro p
    rw [← mem_span_candidates]
    have img : Set.range (basisPolynomial n d) = (decode n d) ''
        (Set.range (fun i : BasisIndices n d => normalizedVectors n d i.val)) :=
      Set.range_comp (decode n d) _
    rw [img,← Submodule.map_span,span_vectors,Submodule.mem_map]
    constructor
    · rintro ⟨x,⟨q,hq,rfl⟩,rfl⟩
      rwa [decode_encode hn ((mem_span_candidates q).mp hq).1]
    · intro hp
      exact ⟨encode n d p,⟨p,hp,rfl⟩,decode_encode hn ((mem_span_candidates p).mp hp).1⟩

end OMA.S_mo_468336
