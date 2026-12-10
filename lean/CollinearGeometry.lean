import Mathlib

/-! Plane polynomial factorization with a prescribed squarefree restriction at infinity.
Supporting algebra for MathOverflow 332079. Credit: @seionwon. -/
namespace CollinearAlgebra
open MvPolynomial Finset

variable {σ K : Type*} [Field K]
abbrev Poly (σ K : Type*) [Field K] := MvPolynomial σ K
noncomputable def initial (f : Poly σ K) : Poly σ K := homogeneousComponent f.totalDegree f

@[simp] theorem initial_zero : initial (0 : Poly σ K) = 0 := by simp [initial]

@[simp] theorem initial_C (a : K) : initial (C a : Poly σ K) = C a := by simp [initial]

private theorem summed_degree {a b m : σ →₀ ℕ} (h : a+b=m) : a.degree+b.degree=m.degree := by
  rw [← h]
  exact (map_add Finsupp.degree a b).symm

/-- The highest-degree homogeneous part of a product is the product of the highest parts. -/
theorem initial_mul (f g : Poly σ K) : initial (f*g) = initial f * initial g := by
  classical
  by_cases hf : f=0
  · simp [hf]
  by_cases hg : g=0
  · simp [hg]
  ext1 m
  simp only [initial,totalDegree_mul_of_isDomain hf hg,coeff_homogeneousComponent,coeff_mul]
  by_cases total : m.degree=f.totalDegree+g.totalDegree
  · rw [if_pos total]
    refine sum_congr rfl (fun u hu => ?_)
    have deg := summed_degree (mem_antidiagonal.mp hu)
    by_cases a : coeff u.1 f=0
    · simp [a]
    by_cases b : coeff u.2 g=0
    · simp [b]
    have da : u.1.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr a)
    have db : u.2.degree ≤ g.totalDegree := le_totalDegree (mem_support_iff.mpr b)
    rw [if_pos (by omega),if_pos (by omega)]
  · rw [if_neg total]
    symm
    apply sum_eq_zero
    intro u hu
    have deg := summed_degree (mem_antidiagonal.mp hu)
    split_ifs <;> first | omega | simp

private theorem initial_degree {f : Poly σ K} (hf : f ≠ 0) : (initial f).totalDegree = f.totalDegree := by
  classical
  have nonempty : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup f.support nonempty (fun a : σ →₀ ℕ => a.degree)
  have hd' : d.degree=f.totalDegree := he.symm
  have hn : coeff d (initial f) ≠ 0 := by simpa [initial,coeff_homogeneousComponent,hd'] using (mem_support_iff.mp hd)
  apply (homogeneousComponent_isHomogeneous f.totalDegree f).totalDegree
  intro e
  change initial f=0 at e
  exact hn (by rw [e]; simp)

private theorem initial_ne_zero {f : Poly σ K} (hf : f ≠ 0) : initial f ≠ 0 := by
  by_contra hz
  have d := initial_degree hf
  rw [hz, totalDegree_zero] at d
  obtain ⟨c, hc⟩ : ∃ c, f = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp d.symm⟩
  rw [hc,initial_C] at hz
  exact hf (hc.trans hz)

private noncomputable def initialHom : Poly σ K →* Poly σ K where
  toFun := initial
  map_one' := by simpa using (initial_C (σ:=σ) (1:K))
  map_mul' := initial_mul

theorem initial_unit_iff (f : Poly σ K) : IsUnit (initial f) ↔ IsUnit f := by
  refine ⟨fun h => ?_, fun h => h.map initialHom⟩
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have d : f.totalDegree = 0 := (initial_degree hf).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp h).2
  have hc : f = C (coeff 0 f) := totalDegree_eq_zero_iff_eq_C.mp d
  have hk : coeff 0 f ≠ 0 := fun e => hf (by rw [hc,e]; simp)
  exact hc ▸ (isUnit_iff_ne_zero.mpr hk).map (C : K →+* Poly σ K)

theorem relPrime_of_initial {f g : Poly σ K} (h : IsRelPrime (initial f) (initial g)) :
    IsRelPrime f g := by
  intro c hcf hcg
  apply (initial_unit_iff c).mp
  obtain ⟨u,hu⟩ := hcf
  obtain ⟨v,hv⟩ := hcg
  exact h ⟨initial u, by rw [hu,initial_mul]⟩ ⟨initial v, by rw [hv,initial_mul]⟩

/-- A factorization with two fixed relatively prime leading forms is unique, before passing to associates. -/
theorem unique_pair {a b c d : Poly σ K} (ha : a ≠ 0) (hac : initial a = initial c)
    (hbd : initial b = initial d) (prime : IsRelPrime (initial a) (initial b))
    (prod : a*b=c*d) : a=c ∧ b=d := by
  have ad : IsRelPrime a d := relPrime_of_initial (hbd ▸ prime)
  have cb : IsRelPrime c b := relPrime_of_initial (hac ▸ prime)
  have ac : a ∣ c := ad.dvd_of_dvd_mul_right ⟨b,prod.symm⟩
  have ca : c ∣ a := cb.dvd_of_dvd_mul_right ⟨d,prod⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd ac ca
  obtain ⟨k, _, hk⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have coe : initial (u : Poly σ K) = (u : Poly σ K) := by rw [hk,initial_C]
  have e : initial a * (u : Poly σ K) = initial a * 1 := by rw [←coe, ←initial_mul,hu,hac,mul_one]
  have one : (u : Poly σ K) = 1 := mul_left_cancel₀ (initial_ne_zero ha) e
  rw [one,mul_one] at hu
  exact ⟨hu, mul_left_cancel₀ ha (hu ▸ prod)⟩

/-- Extending a field of coefficients commutes with taking the leading homogeneous form. -/
theorem initial_map {L : Type*} [Field L] (i : K →+* L) (f : Poly σ K) :
    initial (MvPolynomial.map i f) = MvPolynomial.map i (initial f) := by
  have deg : (MvPolynomial.map i f).totalDegree=f.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective f i.injective]
  ext1 m
  simp only [initial,deg,coeff_homogeneousComponent,coeff_map]
  split_ifs <;> simp

/-- Descent of a normalized factor with prescribed relatively prime leading forms.
If a coefficient automorphism fixes the product and both leading forms, it fixes both factors. -/
theorem fixed_factors (τ : K →+* K) {a b : Poly σ K} (ha : a ≠ 0)
    (prod : MvPolynomial.map τ (a*b)=a*b) (aa : MvPolynomial.map τ (initial a)=initial a)
    (bb : MvPolynomial.map τ (initial b)=initial b) (h : IsRelPrime (initial a) (initial b)) :
    MvPolynomial.map τ a=a ∧ MvPolynomial.map τ b=b := by
  have u := unique_pair (c:=MvPolynomial.map τ a) (d:=MvPolynomial.map τ b) ha
    ((initial_map _ _).trans aa).symm ((initial_map _ _).trans bb).symm h
    (by simpa only [map_mul] using prod.symm)
  exact ⟨u.1.symm,u.2.symm⟩

/-- A fixed polynomial descends to any subfield containing the fixed coefficients. -/
theorem descends_of_fixed {L : Type*} [Field L] (i : K →+* L) (τ : L →+* L)
    (fixed : ∀ z, τ z=z → z ∈ Set.range i) (f : Poly σ L) (hf : MvPolynomial.map τ f=f) :
    f ∈ Set.range (MvPolynomial.map (σ:=σ) i) := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro z hz
  obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hz
  apply fixed
  simpa only [coeff_map] using congrArg (coeff m) hf

open Polynomial in
/-- In any extension of F_q the roots of X^q-X are precisely the base field. -/
theorem pow_card_fixed {L : Type*} [Field L] [Fintype K] (i : K →+* L) {z : L}
    (hz : z^(Fintype.card K)=z) : z ∈ Set.range i := by
  let q := Fintype.card K
  let p : Polynomial K := Polynomial.X^q - Polynomial.X
  have roots : p.roots=Finset.univ.val := FiniteField.roots_X_pow_card_sub_X K
  have card : p.roots.card=p.natDegree := by
    rw [roots]
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq K (Fintype.one_lt_card (α:=K))).symm
  have eq := Polynomial.roots_map_of_injective_of_card_eq_natDegree i.injective card
  have hmap : p.map i = Polynomial.X^q-Polynomial.X := by simp [p]
  have mem : z ∈ (p.map i).roots := by
    rw [hmap, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L (Fintype.one_lt_card (α:=K)))]
    simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] using hz
  rw [←eq,roots] at mem
  obtain ⟨u,_,hu⟩ := Multiset.mem_map.mp mem
  exact ⟨u,hu⟩

/-- Both factors descend to the finite coefficient field when Frobenius fixes the
product and their relatively prime normalized leading forms. No degree bound on the extension. -/
theorem finite_field_factors_descend {L : Type*} [Field L] [Fintype K] [Algebra K L]
    {a b : Poly σ L} (ha : a ≠ 0)
    (p : MvPolynomial.map (FiniteField.frobeniusAlgHom K L).toRingHom (a*b)=a*b)
    (x : MvPolynomial.map (FiniteField.frobeniusAlgHom K L).toRingHom (initial a)=initial a)
    (y : MvPolynomial.map (FiniteField.frobeniusAlgHom K L).toRingHom (initial b)=initial b)
    (h : IsRelPrime (initial a) (initial b)) :
    a ∈ Set.range (MvPolynomial.map (σ:=σ) (algebraMap K L)) ∧
    b ∈ Set.range (MvPolynomial.map (σ:=σ) (algebraMap K L)) := by
  let τ := (FiniteField.frobeniusAlgHom K L).toRingHom
  have ff : ∀ z, τ z=z → z∈Set.range (algebraMap K L) := fun _ hz => pow_card_fixed _ hz
  obtain ⟨aa,bb⟩ := fixed_factors τ ha p x y h
  exact ⟨descends_of_fixed _ _ ff _ aa, descends_of_fixed _ _ ff _ bb⟩

/-- Principal-ideal counts determine every fiber of a map to a finite poset.
Applied to factor partitions and component partitions, this transfers the entire distribution. -/
theorem principal_counts_unique {P : Type*} [PartialOrder P] [Fintype P] [DecidableLE P]
    (a b : P → ℕ) (h : ∀ x, ∑ y ∈ (Finset.univ.filter (fun y => y ≤ x)), a y = ∑ y ∈ (Finset.univ.filter (fun y => y ≤ x)), b y) : a=b := by
  classical
  funext x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have inside : x ∈ (Finset.univ.filter (fun y => y ≤ x)) := by simp
    have ea := Finset.sum_erase_add ((Finset.univ.filter (fun y => y ≤ x))) a inside
    have eb := Finset.sum_erase_add ((Finset.univ.filter (fun y => y ≤ x))) b inside
    have es : ∑ y ∈ ((Finset.univ.filter (fun y => y ≤ x))).erase x, a y = ∑ y ∈ ((Finset.univ.filter (fun y => y ≤ x))).erase x, b y := by
      refine Finset.sum_congr rfl (fun y hy => ih y ?_)
      have yy := Finset.mem_erase.mp hy
      exact lt_of_le_of_ne ((Finset.mem_filter.mp yy.2).2) yy.1
    have eq := h x
    omega

end CollinearAlgebra


/-! The prescribed highest homogeneous part has a fiber of size q^{d(d+1)/2}.
All exponents are literal bivariate monomials. Credit: @seionwon (MathOverflow 332079). -/
namespace CollinearFibers
open MvPolynomial Finset
abbrev Exponent := Fin 2 →₀ ℕ
abbrev Low (d : ℕ) := {m : Exponent // m.degree < d}

private theorem degree_two (m : Exponent) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]

private noncomputable def coords (i j : ℕ) : Exponent := Finsupp.equivFunOnFinite.symm ![i,j]
@[simp] private theorem coords_zero (i j : ℕ) : coords i j 0 = i := by simp [coords]
@[simp] private theorem coords_one (i j : ℕ) : coords i j 1 = j := by simp [coords]

private noncomputable def triangle (d : ℕ) : Low d ≃ (Σ i : Fin d, Fin (i.val+1)) where
  toFun m := by
    have h := m.property
    rw [degree_two] at h
    exact ⟨⟨m.val 0 + m.val 1,h⟩,⟨m.val 0,by change m.val 0 < m.val 0 + m.val 1 + 1; omega⟩⟩
  invFun x := ⟨coords x.2.val (x.1.val - x.2.val), by
    rw [degree_two,coords_zero,coords_one]
    have h := x.2.isLt
    have hd := x.1.isLt
    omega⟩
  left_inv m := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    have h : j.val + (i.val - j.val)=i.val := by have t:=j.isLt;omega
    apply Sigma.ext
    · apply Fin.ext
      simp [h]
    · apply (Fin.heq_ext_iff ?_).mpr
      · simp
      · simp [h]

private noncomputable instance (d : ℕ) : Fintype (Low d) := Fintype.ofEquiv _ (triangle d).symm

theorem card_low (d : ℕ) : Fintype.card (Low d) = (d+1).choose 2 := by
  rw [Fintype.card_congr (triangle d), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, show (d+1+1).choose 2 = (d+1).choose 1 + (d+1).choose 2 from Nat.choose_succ_succ _ _, Nat.choose_one_right]
    omega

variable {K : Type*} [Field K]

/-- Coefficients from degree d upwards are fixed by H. For homogeneous H of degree d
this is the affine chart of plane equations normalized on the marked line. -/
abbrev Slice (d : ℕ) (H : MvPolynomial (Fin 2) K) :=
  {f : MvPolynomial (Fin 2) K // ∀ m : Exponent, d ≤ m.degree → coeff m f = coeff m H}

private noncomputable def lowerTerms (d : ℕ) (c : Low d → K) : MvPolynomial (Fin 2) K :=
  ∑ i : Low d, monomial i.val (c i)

private theorem lower_coeff (d : ℕ) (c : Low d → K) (m : Exponent) :
    coeff m (lowerTerms d c) = if hm : m.degree < d then c ⟨m,hm⟩ else 0 := by
  classical
  rw [lowerTerms,coeff_sum]
  by_cases hm : m.degree < d
  · rw [dif_pos hm, Finset.sum_eq_single (⟨m,hm⟩ : Low d)]
    · simp
    · intro j _ ne
      have h : j.val ≠ m := fun e => ne (Subtype.ext e)
      simp [coeff_monomial,h]
    · simp
  · rw [dif_neg hm]
    apply sum_eq_zero
    intro i _
    have h : i.val ≠ m := fun eq => hm (eq ▸ i.property)
    simp [coeff_monomial,h]

noncomputable def coefficientEquiv (d : ℕ) (H : MvPolynomial (Fin 2) K) :
    Slice d H ≃ (Low d → K) where
  toFun f i := coeff i.val f.val
  invFun c := ⟨H + lowerTerms d (fun i => c i - coeff i.val H), by
    intro m hm
    simp [coeff_add,lower_coeff,not_lt.mpr hm]⟩
  left_inv f := by
    apply Subtype.ext
    ext1 m
    by_cases h : m.degree < d
    · simp [coeff_add,lower_coeff,h]
    · simp [coeff_add,lower_coeff,h, f.property m (le_of_not_gt h)]
  right_inv c := by
    funext i
    simp [coeff_add,lower_coeff,i.property]

theorem card_slice [Fintype K] (d : ℕ) (H : MvPolynomial (Fin 2) K) :
    Nat.card (Slice d H) = (Fintype.card K) ^ ((d+1).choose 2) := by
  rw [Nat.card_congr (coefficientEquiv d H),Nat.card_eq_fintype_card,Fintype.card_fun,card_low]

end CollinearFibers
#print axioms CollinearFibers.card_slice

namespace CollinearEnumeration
open MvPolynomial Finset CollinearFibers CollinearAlgebra
variable {K : Type*} [Field K]

/-- Fixed nonzero homogeneous leading coefficients force both the degree and the leading form. -/
theorem slice_initial {d : ℕ} {H : MvPolynomial (Fin 2) K} (hh : H.IsHomogeneous d)
    (hn : H≠0) (f : Slice d H) : f.val.totalDegree=d ∧ initial f.val=H := by
  classical
  have upper : f.val.totalDegree ≤ d := by
    apply Finset.sup_le
    intro m hm
    by_contra! lt
    have hlt : d < m.degree := lt
    exact (mem_support_iff.mp hm) ((f.property m hlt.le).trans (hh.coeff_eq_zero hlt.ne'))
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero hn
  have md : m.degree=d := by by_contra ne; exact hm (hh.coeff_eq_zero ne)
  have non : coeff m f.val≠0 := by rw [f.property m md.ge]; exact hm
  have lower : m.degree≤f.val.totalDegree := le_totalDegree (mem_support_iff.mpr non)
  have degree := le_antisymm upper (md ▸ lower)
  refine ⟨degree,?_⟩
  ext1 x
  rw [initial,degree,coeff_homogeneousComponent]
  split_ifs with hx
  · exact f.property x hx.ge
  · exact (hh.coeff_eq_zero hx).symm

/-- Count equations admitting a split into two factors with prescribed coprime top forms.
Normalization eliminates scalar ambiguities, so this counts products, not presentations. -/
theorem two_factor_count [Fintype K] {i j : ℕ} {H J : MvPolynomial (Fin 2) K}
    (hH : H.IsHomogeneous i) (hJ : J.IsHomogeneous j) (hn : H≠0) (jn : J≠0)
    (rel : IsRelPrime H J) :
    Nat.card (Set.range (fun p : Slice i H × Slice j J => p.1.val*p.2.val)) =
      (Fintype.card K)^((i+1).choose 2 + (j+1).choose 2) := by
  let f := fun p : Slice i H × Slice j J => p.1.val*p.2.val
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have ta := (slice_initial hH hn a).2
    have tb := (slice_initial hJ jn b).2
    have nz : a.val≠0 := by intro hz; rw [hz,initial_zero] at ta; exact hn ta.symm
    have u := unique_pair nz (ta.trans (slice_initial hH hn c).2.symm)
      (tb.trans (slice_initial hJ jn d).2.symm) (by simpa only [ta,tb] using rel) h
    exact Prod.ext (Subtype.ext u.1) (Subtype.ext u.2)
  change Nat.card (Set.range f) = _
  rw [Nat.card_congr (Equiv.ofInjective f inj).symm,Nat.card_prod,card_slice,card_slice,pow_add]

end CollinearEnumeration
#print axioms CollinearEnumeration.two_factor_count
#print axioms CollinearAlgebra.finite_field_factors_descend
#print axioms CollinearAlgebra.principal_counts_unique

namespace CollinearEnumeration
open CollinearAlgebra CollinearFibers MvPolynomial Finset
variable {K I : Type*} [Field K] [Fintype I]

/-- For any prescribed factor blocks with pairwise relatively prime tops,
count all distinct products, with exactly one choice per normalized factor. -/
theorem factor_block_count [Fintype K] (n : I → ℕ) (H : I → MvPolynomial (Fin 2) K)
    (degree : ∀ i, (H i).IsHomogeneous (n i)) (nonzero : ∀ i, H i ≠ 0)
    (rel : Pairwise (fun i j => IsRelPrime (H i) (H j))) :
    Nat.card (Set.range (fun a : (∀ i, Slice (n i) (H i)) => ∏ i, (a i).val)) =
      (Fintype.card K)^(∑ i, (n i+1).choose 2) := by
  classical
  let mult := fun a : (∀ i, Slice (n i) (H i)) => ∏ i, (a i).val
  have lift (a : ∀ i, Slice (n i) (H i)) (i : I) := (slice_initial (degree i) (nonzero i) (a i)).2
  have prod_top (a : ∀ i, Slice (n i) (H i)) (T : Finset I) :
      initial (∏ i ∈ T, (a i).val) = ∏ i ∈ T, H i := by
    induction T using Finset.induction_on with
    | empty => simpa using (CollinearAlgebra.initial_C (σ:=Fin 2) (1:K))
    | insert j T hj ih => rw [prod_insert hj,prod_insert hj,initial_mul,lift,ih]
  have inj : Function.Injective mult := by
    intro a b eq
    funext i
    let T : Finset I := Finset.univ.erase i
    have ai : (a i).val≠0 := by intro z; have h:=lift a i; rw [z,initial_zero] at h;exact nonzero i h.symm
    have prime : IsRelPrime (H i) (∏ j ∈ T, H j) :=
      IsRelPrime.prod_right (fun j hj => rel (mem_erase.mp hj).1.symm)
    have split (c : ∀ j, Slice (n j) (H j)) : (c i).val * (∏ j ∈ T, (c j).val) = mult c :=
      Finset.mul_prod_erase Finset.univ (fun j => (c j).val) (mem_univ i)
    have pair := unique_pair ai ((lift a i).trans (lift b i).symm)
      ((prod_top a T).trans (prod_top b T).symm)
      (by simpa only [lift, prod_top] using prime) ((split a).trans (eq.trans (split b).symm))
    exact Subtype.ext pair.1
  change Nat.card (Set.range mult) = _
  rw [Nat.card_congr (Equiv.ofInjective mult inj).symm,Nat.card_pi]
  simp_rw [card_slice]
  rw [Finset.prod_pow_eq_pow_sum]

end CollinearEnumeration
#print axioms CollinearEnumeration.factor_block_count
