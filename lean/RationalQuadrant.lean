import Mathlib

/-! The open quadrant in the real plane cannot be described by a single
polynomial sign, even if an algebraic exceptional curve may be discarded. -/
namespace QuadrantSigns
open Polynomial Filter Set
open scoped Polynomial Topology

abbrev B := Polynomial (Polynomial ℝ)

noncomputable def value (p : B) (x y : ℝ) : ℝ :=
  (p.map (Polynomial.evalRingHom y)).eval x

@[simp] lemma value_zero (x y : ℝ) : value 0 x y=0 := by simp [value]
@[simp] lemma value_mul (p q : B) (x y : ℝ) :
    value (p*q) x y=value p x y*value q x y := by simp [value]
@[simp] lemma value_pow (p : B) (a : ℕ) (x y : ℝ) :
    value (p^a) x y=(value p x y)^a := by simp [value]
@[simp] lemma value_X (x y : ℝ) : value Polynomial.X x y=x := by simp [value]

lemma on_axis (p : B) (y : ℝ) : value p 0 y=(p.coeff 0).eval y := by
  simp [value,← Polynomial.coeff_zero_eq_eval_zero]

lemma pos_nonroot (p : Polynomial ℝ) (hp : p≠0) : ∃ x : ℝ, 0<x ∧ p.eval x≠0 := by
  classical
  obtain ⟨x,hx,hn⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset p.roots.toFinset
  exact ⟨x,hx,fun h => hn (by simpa [Polynomial.mem_roots hp] using h)⟩

lemma neg_nonroot (p : Polynomial ℝ) (hp : p≠0) : ∃ x : ℝ, x<0 ∧ p.eval x≠0 := by
  classical
  obtain ⟨x,hx,hn⟩ := (Set.Iio_infinite (0:ℝ)).exists_notMem_finset p.roots.toFinset
  exact ⟨x,hx,fun h => hn (by simpa [Polynomial.mem_roots hp] using h)⟩

/-- A nonzero polynomial is nonzero somewhere in the open quadrant. -/
theorem pos_point (p : B) (hp : p≠0) : ∃ x y : ℝ, 0<x ∧ 0<y ∧ value p x y≠0 := by
  have lead := Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨y,hy,h⟩ := pos_nonroot _ lead
  have spec : p.map (Polynomial.evalRingHom y) ≠ 0 := by
    intro bad
    have v := congrArg (fun r : Polynomial ℝ => r.coeff p.natDegree) bad
    apply h
    change (p.map (Polynomial.evalRingHom y)).coeff p.natDegree = (0 : Polynomial ℝ).coeff p.natDegree at v
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at v
    exact v
  obtain ⟨x,hx,nz⟩ := pos_nonroot _ spec
  exact ⟨x,y,hx,hy,nz⟩

lemma crossing_zero (f : ℝ → ℝ) (hf : Continuous f)
    (right : ∀ x, 0<x → 0≤f x) (left : ∀ x, x<0 → f x≤0) : f 0=0 := by
  have pos : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have neg : Tendsto f (𝓝[<] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_antisymm (le_of_tendsto neg ?_) (ge_of_tendsto pos ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx using left x hx
  · filter_upwards [self_mem_nhdsWithin] with x hx using right x hx

/-- Even weak quadrant signs force a polynomial to vanish identically. -/
theorem weak_sign_zero (p : B)
    (inside : ∀ x y, 0<x → 0<y → 0≤value p x y)
    (outside : ∀ x y, x≤0 ∨ y≤0 → value p x y≤0) : p=0 := by
  by_contra nz
  obtain ⟨q,hq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz 0
  let e := p.rootMultiplicity 0
  have fac : p=X^e*q := by simpa [e] using hq
  have cq : q.coeff 0≠0 := by simpa [Polynomial.X_dvd_iff] using nd
  have eq (x y : ℝ) : value p x y=x^e*value q x y := by rw [fac]; simp
  have cont (y : ℝ) : Continuous (fun x => value q x y) := (q.map (Polynomial.evalRingHom y)).continuous
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨y,hy,yn⟩ := pos_nonroot _ cq
    apply yn
    rw [← on_axis]
    apply crossing_zero _ (cont y)
    · intro x hx
      have hh := inside x y hx hy
      rw [eq] at hh
      exact nonneg_of_mul_nonneg_right hh (pow_pos hx e)
    · intro x hx
      have hh := outside x y (Or.inl hx.le)
      rw [eq] at hh
      exact nonpos_of_mul_nonpos_right hh (even.pow_pos (ne_of_lt hx))
  · obtain ⟨y,hy,yn⟩ := neg_nonroot _ cq
    apply yn
    rw [← on_axis]
    have zero := crossing_zero (fun x => -value q x y) (cont y).neg
    have z : -value q 0 y=0 := zero (by
      intro x hx
      have hh := outside x y (Or.inr hy.le)
      rw [eq] at hh
      exact neg_nonneg.mpr (nonpos_of_mul_nonpos_right hh (pow_pos hx e))) (by
      intro x hx
      have hh := outside x y (Or.inr hy.le)
      rw [eq] at hh
      exact neg_nonpos.mpr (nonneg_of_mul_nonpos_right hh (odd.pow_neg hx)))
    linarith

theorem no_generic_test (p exception : B) (he : exception≠0) :
    ¬ ∀ x y : ℝ, value exception x y≠0 → (0<value p x y ↔ 0<x ∧ 0<y) := by
  intro describes
  have normalize : p*exception^2=0 := by
    apply weak_sign_zero
    · intro x y hx hy
      by_cases hz : value exception x y=0
      · simp [hz]
      · simpa using mul_nonneg ((describes x y hz).mpr ⟨hx,hy⟩).le (sq_nonneg (value exception x y))
    · intro x y hout
      by_cases hz : value exception x y=0
      · simp [hz]
      · have hp : value p x y ≤0 := by
          by_contra! pos
          have h := (describes x y hz).mp pos
          rcases hout with a | b <;> linarith [h.1,h.2]
        simpa using mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (value exception x y))
  have zero := (mul_eq_zero.mp normalize).resolve_right (pow_ne_zero 2 he)
  obtain ⟨x,y,hx,hy,nz⟩ := pos_point exception he
  have hp := (describes x y nz).mpr ⟨hx,hy⟩
  simp [zero] at hp


abbrev P := ℝ × ℝ

def quadrant (z : P) : Prop := 0<z.1 ∧ 0<z.2

/-- Rational formulas with real coefficients in two coordinates. A quotient
of polynomials is represented by multiplication by the inverse. -/
inductive Expr where
  | x | y | const (c : ℝ) | add (a b : Expr) | mul (a b : Expr) | inv (a : Expr)

noncomputable def Expr.eval : Expr → P → ℝ
  | .x, z => z.1
  | .y, z => z.2
  | .const c, _ => c
  | .add a b, z => a.eval z+b.eval z
  | .mul a b, z => a.eval z*b.eval z
  | .inv a, z => (a.eval z)⁻¹

def Expr.reg : Expr → P → Prop
  | .x, _ | .y, _ | .const _, _ => True
  | .add a b, z | .mul a b, z => a.reg z ∧ b.reg z
  | .inv a, z => a.reg z ∧ a.eval z≠0

noncomputable def Expr.fraction : Expr → B × B
  | .x => (X,1)
  | .y => (C X,1)
  | .const c => (C (C c),1)
  | .add a b => (a.fraction.1*b.fraction.2+b.fraction.1*a.fraction.2,a.fraction.2*b.fraction.2)
  | .mul a b => (a.fraction.1*b.fraction.1,a.fraction.2*b.fraction.2)
  | .inv a => (a.fraction.2*a.fraction.2,a.fraction.2*a.fraction.1)

@[simp] lemma value_add (a b : B) (x y : ℝ) :
    value (a+b) x y=value a x y+value b x y := by simp [value]
@[simp] lemma value_sub (a b : B) (x y : ℝ) :
    value (a-b) x y=value a x y-value b x y := by simp [value]
@[simp] lemma value_one (x y : ℝ) : value 1 x y=1 := by simp [value]

theorem clearing (e : Expr) (z : P) :
    (e.reg z ↔ value e.fraction.2 z.1 z.2 ≠ 0) ∧
    (e.reg z → e.eval z = value e.fraction.1 z.1 z.2 / value e.fraction.2 z.1 z.2) := by
  induction e with
  | x => simp [Expr.eval,Expr.fraction,Expr.reg]
  | y => simp [Expr.eval,Expr.fraction,Expr.reg,value]
  | const c => simp [Expr.eval,Expr.fraction,Expr.reg,value]
  | add a b ia ib =>
    simp only [Expr.reg,Expr.eval,Expr.fraction,value_mul,value_add]
    refine ⟨by rw [ia.1,ib.1,mul_ne_zero_iff],?_⟩
    rintro ⟨h,k⟩
    rw [ia.2 h,ib.2 k]
    field_simp [ia.1.mp h,ib.1.mp k]
  | mul a b ia ib =>
    simp only [Expr.reg,Expr.eval,Expr.fraction,value_mul]
    refine ⟨by rw [ia.1,ib.1,mul_ne_zero_iff],?_⟩
    rintro ⟨h,k⟩
    rw [ia.2 h,ib.2 k,div_mul_div_comm]
  | inv a ih =>
    simp only [Expr.reg,Expr.eval,Expr.fraction,value_mul,mul_ne_zero_iff]
    constructor
    · constructor
      · rintro ⟨r,h⟩
        refine ⟨ih.1.mp r,?_⟩
        intro zro
        exact h (by rw [ih.2 r,zro,zero_div])
      · rintro ⟨d,n⟩
        have r := ih.1.mpr d
        exact ⟨r,by rw [ih.2 r]; exact div_ne_zero n d⟩
    · rintro ⟨r,h⟩
      rw [ih.2 r,inv_div]
      exact (mul_div_mul_left _ _ (ih.1.mp r)).symm

def Expr.subst (e u v : Expr) : Expr := match e with
  | .x => u
  | .y => v
  | .const c => .const c
  | .add a b => .add (a.subst u v) (b.subst u v)
  | .mul a b => .mul (a.subst u v) (b.subst u v)
  | .inv a => .inv (a.subst u v)

@[simp] theorem Expr.eval_subst (e u v : Expr) (z : P) :
    (e.subst u v).eval z=e.eval (u.eval z,v.eval z) := by
  induction e <;> simp_all [subst,eval]

theorem Expr.reg_subst (e u v : Expr) (z : P) (hu : u.reg z) (hv : v.reg z) :
    (e.subst u v).reg z ↔ e.reg (u.eval z,v.eval z) := by
  induction e <;> simp_all [subst,reg]

/-- Equality on the quadrant of two everywhere-defined-there formulas implies
equality at every other point where both formulas are defined. -/
theorem extend_id (a b : Expr) (agree : ∀ z, quadrant z → a.reg z ∧ b.reg z ∧ a.eval z=b.eval z)
    {z : P} (ha : a.reg z) (hb : b.reg z) : a.eval z=b.eval z := by
  let pol := a.fraction.1*b.fraction.2-b.fraction.1*a.fraction.2
  have van : pol=0 := by
    by_contra bad
    obtain ⟨x,y,hx,hy,hv⟩ := pos_point pol bad
    obtain ⟨ar,br,ab⟩ := agree (x,y) ⟨hx,hy⟩
    rw [(clearing a _).2 ar,(clearing b _).2 br] at ab
    have eq := (div_eq_div_iff ((clearing a _).1.mp ar) ((clearing b _).1.mp br)).mp ab
    apply hv
    simp only [pol,value_sub,value_mul,sub_eq_zero]
    exact eq
  rw [(clearing a _).2 ha,(clearing b _).2 hb]
  apply (div_eq_div_iff ((clearing a _).1.mp ha) ((clearing b _).1.mp hb)).mpr
  have ev := congrArg (fun p => value p z.1 z.2) van
  simpa only [pol,value_sub,value_mul,value_zero,sub_eq_zero] using ev

/-- No pair of rational maps can carry the quadrant bijectively to the
entire positivity locus of a single rational formula with rational inverse.
Only a left inverse on the quadrant and a map back into it are needed. -/
theorem no_principal_image (test u v a b : Expr)
    (forward : ∀ z, quadrant z →
      u.reg z ∧ v.reg z ∧ test.reg (u.eval z,v.eval z) ∧ 0<test.eval (u.eval z,v.eval z))
    (back : ∀ w, test.reg w → 0<test.eval w → a.reg w ∧ b.reg w ∧ quadrant (a.eval w,b.eval w))
    (leftInv : ∀ z, quadrant z → (a.eval (u.eval z,v.eval z),b.eval (u.eval z,v.eval z))=z) : False := by
  let test' := test.subst u v
  let a' := a.subst u v
  let b' := b.subst u v
  have onQ (z : P) (hz : quadrant z) :
      u.reg z ∧ v.reg z ∧ test'.reg z ∧ a'.reg z ∧ b'.reg z ∧
        a'.eval z=z.1 ∧ b'.eval z=z.2 := by
    obtain ⟨hu,hv,ht,pos⟩ := forward z hz
    obtain ⟨ha,hb,_⟩ := back _ ht pos
    have eq := leftInv z hz
    refine ⟨hu,hv,(test.reg_subst _ _ _ hu hv).mpr ht,(a.reg_subst _ _ _ hu hv).mpr ha,
      (b.reg_subst _ _ _ hu hv).mpr hb,?_,?_⟩
    · simpa only [a',Expr.eval_subst] using congrArg Prod.fst eq
    · simpa only [b',Expr.eval_subst] using congrArg Prod.snd eq
  let ex := u.fraction.2*v.fraction.2*test'.fraction.2*a'.fraction.2*b'.fraction.2
  have regular (z : P) : value ex z.1 z.2≠0 ↔ u.reg z ∧ v.reg z ∧ test'.reg z ∧ a'.reg z ∧ b'.reg z := by
    simp only [ex,value_mul,mul_ne_zero_iff,← (clearing _ z).1]
    tauto
  have good := onQ (1,1) (by constructor <;> norm_num)
  have exnz : ex≠0 := by
    have nz := (regular (1,1)).mpr ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2.1⟩
    rintro h; simp [h] at nz
  apply no_generic_test (test'.fraction.1*test'.fraction.2) ex exnz
  intro x y hz
  let z : P := (x,y)
  obtain ⟨hu,hv,ht,ha,hb⟩ := (regular z).mp hz
  have eqx := extend_id a' Expr.x (fun w h => ⟨(onQ w h).2.2.2.1,trivial,(onQ w h).2.2.2.2.2.1⟩) ha trivial
  have eqy := extend_id b' Expr.y (fun w h => ⟨(onQ w h).2.2.2.2.1,trivial,(onQ w h).2.2.2.2.2.2⟩) hb trivial
  have sign : 0<value (test'.fraction.1*test'.fraction.2) x y ↔ 0<test'.eval z := by
    rw [value_mul,(clearing test' z).2 ht]
    exact mul_pos_iff.trans div_pos_iff.symm
  rw [sign]
  change 0<(test.subst u v).eval z ↔ quadrant z
  rw [Expr.eval_subst]
  constructor
  · intro h
    obtain ⟨_,_,quad⟩ := back _ ((test.reg_subst _ _ _ hu hv).mp ht) h
    simp only [a',b',Expr.eval_subst,Expr.eval] at eqx eqy
    simpa only [eqx,eqy,Prod.mk.eta] using quad
  · exact fun h => (forward z h).2.2.2

/-- A rational diffeomorphism from the quadrant, with both coordinate
formulas and both inverse identities. Regular rational formulas are smooth
on their domains. -/
def HasChart (D : Set P) : Prop :=
  ∃ u v a b : Expr,
    (∀ z, quadrant z → u.reg z ∧ v.reg z ∧ (u.eval z,v.eval z)∈D) ∧
    (∀ w∈D, a.reg w ∧ b.reg w ∧ quadrant (a.eval w,b.eval w)) ∧
    (∀ z, quadrant z → (a.eval (u.eval z,v.eval z),b.eval (u.eval z,v.eval z))=z) ∧
    ∀ w∈D, (u.eval (a.eval w,b.eval w),v.eval (a.eval w,b.eval w))=w

theorem no_chart_principal (test : Expr) : ¬ HasChart {w | test.reg w ∧ 0<test.eval w} := by
  rintro ⟨u,v,a,b,f,g,inv,_⟩
  exact no_principal_image test u v a b f (fun w r h => g w ⟨r,h⟩) inv

theorem half_plane_has_no_chart : ¬ HasChart {z : P | 0<z.2} := by
  simpa [Expr.reg,Expr.eval] using no_chart_principal Expr.y

theorem disk_has_no_chart : ¬ HasChart {z : P | z.1^2+z.2^2 < 1} := by
  let test := Expr.add (.const 1) (.mul (.const (-1)) (.add (.mul .x .x) (.mul .y .y)))
  have sets : {w : P | test.reg w ∧ 0<test.eval w} = {z : P | z.1^2+z.2^2 < 1} := by
    ext w
    simp only [Set.mem_ofPred_eq,test,Expr.reg,Expr.eval,true_and,neg_one_mul]
    constructor <;> intro h <;> nlinarith
  rw [← sets]
  exact no_chart_principal test

namespace Strips

/-- Fractional linear coordinates on an open interval. -/
noncomputable def forward (a b x : ℝ) : ℝ := (x-a)/(b-x)
noncomputable def inverse (a b u : ℝ) : ℝ := (a+b*u)/(1+u)

lemma positive {a b x : ℝ} (ax : a<x) (xb : x<b) : 0<forward a b x :=
  div_pos (sub_pos.mpr ax) (sub_pos.mpr xb)

lemma within {a b u : ℝ} (ab : a<b) (hu : 0<u) : a < inverse a b u ∧ inverse a b u < b := by
  have den : 0<1+u := by linarith
  constructor
  · apply (lt_div_iff₀ den).mpr
    nlinarith [mul_pos (sub_pos.mpr ab) hu]
  · apply (div_lt_iff₀ den).mpr
    nlinarith

lemma inverse_forward {a b x : ℝ} (ax : a<x) (xb : x<b) :
    inverse a b (forward a b x)=x := by
  have d : b-x≠0 := by linarith
  have e : 1+forward a b x≠0 := by linarith [positive ax xb]
  unfold inverse
  apply (div_eq_iff e).mpr
  unfold forward
  field_simp [d]; ring

lemma forward_inverse {a b u : ℝ} (ab : a<b) (hu : 0<u) :
    forward a b (inverse a b u)=u := by
  have d : 1+u≠0 := by linarith
  have top := (within ab hu).2
  have e : b-inverse a b u≠0 := by linarith
  unfold forward
  apply (div_eq_iff e).mpr
  unfold inverse
  field_simp; ring

/-- The inverse formulas are rational when the two boundary functions are
rational and have no poles on the horizontal interval. -/
noncomputable def equivalence (a b : ℝ) (ab : a<b) (lo hi : ℝ → ℝ)
    (gap : ∀ x, a<x → x<b → lo x<hi x) :
    {z : P // a<z.1 ∧ z.1<b ∧ lo z.1<z.2 ∧ z.2<hi z.1} ≃ {z : P // quadrant z} where
  toFun z := ⟨(forward a b z.val.1,forward (lo z.val.1) (hi z.val.1) z.val.2),
    positive z.property.1 z.property.2.1,positive z.property.2.2.1 z.property.2.2.2⟩
  invFun z := by
    let x := inverse a b z.val.1
    have xh := within ab z.property.1
    have yh := within (gap x xh.1 xh.2) z.property.2
    exact ⟨(x,inverse (lo x) (hi x) z.val.2),xh.1,xh.2,yh.1,yh.2⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext (inverse_forward z.property.1 z.property.2.1) (by
      change inverse (lo (inverse a b (forward a b z.val.1))) (hi (inverse a b (forward a b z.val.1)))
        (forward (lo z.val.1) (hi z.val.1) z.val.2) = z.val.2
      rw [inverse_forward z.property.1 z.property.2.1, inverse_forward z.property.2.2.1 z.property.2.2.2])
  right_inv z := by
    apply Subtype.ext
    have xh := within ab z.property.1
    exact Prod.ext (forward_inverse ab z.property.1) (forward_inverse (gap _ xh.1 xh.2) z.property.2)
end Strips

end QuadrantSigns
#print axioms QuadrantSigns.no_principal_image
#print axioms QuadrantSigns.Strips.equivalence
#print axioms QuadrantSigns.disk_has_no_chart
