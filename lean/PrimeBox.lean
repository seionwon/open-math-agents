import Mathlib

/-!
# Symmetries of Euclidean rectangular boxes

The weights are arbitrary positive radii. Summing the weighted row bounds
forces equality between the one-norm and the two-norm of every column.
-/

namespace PrimeBox

open Finset

variable {I : Type*} [Fintype I]

/-- A nonnegative matrix with unit Euclidean columns which contracts a
positive box has exactly one entry 1 in every column and zeros elsewhere. -/
theorem columns_of_box_bound (r : I → ℝ) (hr : ∀ i, 0 < r i) (p : I → I → ℝ)
    (hn : ∀ j i, 0 ≤ p j i) (hu : ∀ i, ∑ j, p j i ^ 2 = 1)
    (hb : ∀ j, ∑ i, r i * p j i ≤ r j) :
    (∀ j i, p j i = 0 ∨ p j i = 1) ∧ (∀ i, ∃! j, p j i = 1) := by
  classical
  have upper (j i : I) : p j i ≤ 1 := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset I))
      (f := fun k => p k i ^ 2) (fun k _ => sq_nonneg (p k i)) (Finset.mem_univ j)
    rw [hu] at hs
    nlinarith [sq_nonneg (p j i - 1)]
  have square (j i : I) : p j i ^ 2 ≤ p j i := by
    nlinarith [mul_nonneg (hn j i) (sub_nonneg.mpr (upper j i))]
  have col (i : I) : 1 ≤ ∑ j, p j i := by
    rw [← hu i]
    exact Finset.sum_le_sum fun j _ => square j i
  have hweighted : ∑ i, (r i * ∑ j, p j i) ≤ ∑ i, r i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hb j
  have weighted_le (i : I) : r i ≤ r i * ∑ j, p j i :=
    le_mul_of_one_le_right (hr i).le (col i)
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => weighted_le i)).mp
    (le_antisymm (Finset.sum_le_sum (fun i _ => weighted_le i)) hweighted)
  have col_eq (i : I) : ∑ j, p j i = 1 := by
    have he := heq i (Finset.mem_univ i)
    nlinarith [hr i]
  have entries (j i : I) : p j i = 0 ∨ p j i = 1 := by
    have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun k _ => square k i)).mp
      ((hu i).trans (col_eq i).symm) j (Finset.mem_univ j)
    rcases mul_eq_zero.mp (show p j i * (p j i - 1) = 0 by nlinarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨entries, fun i => ?_⟩
  have he (j : I) : p j i = (if p j i = 1 then (1 : ℝ) else 0) := by
    rcases entries j i with z | o
    · simp [z]
    · simp [o]
  have card_real := col_eq i
  conv at card_real => enter [1,2,j]; rw [he j]
  rw [Finset.sum_boole] at card_real
  have card : (Finset.univ.filter fun j => p j i = 1).card = 1 := by exact_mod_cast card_real
  simpa using Finset.card_eq_one_iff_existsUnique.mp card

end PrimeBox

namespace PrimeBox

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Euc (I : Type*) [Fintype I] := EuclideanSpace ℝ I

def rect (r : I → ℝ) : Set (Euc I) := {x | ∀ i, |x i| ≤ r i}

omit [DecidableEq I] in
lemma neg_mem_rect {r : I → ℝ} {x : Euc I} (hx : x ∈ rect r) : -x ∈ rect r := by
  intro i
  simpa only [PiLp.neg_apply,abs_neg] using hx i

lemma axis_mem_rect {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (j : I) :
    EuclideanSpace.single j (r j) ∈ rect r := by
  intro k
  rw [PiLp.single_apply]
  split_ifs with e
  · subst k; simp [abs_of_nonneg (hr j)]
  · simpa using hr k

lemma affine_center (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (e : Euc I ≃ᵃⁱ[ℝ] Euc I) (he : ∀ x, e x ∈ rect r ↔ x ∈ rect r) : e 0 = 0 := by
  have expand (v : Euc I) : e v = e.linearIsometryEquiv v + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 v
  have reflection (x : Euc I) (j : I) :
      e (-x) j = 2 * e 0 j - e x j := by
    have ea := congrArg (fun z : Euc I => z j) (expand x)
    have eb := congrArg (fun z : Euc I => z j) (expand (-x))
    simp only [map_neg, PiLp.add_apply, PiLp.neg_apply] at ea eb
    linarith
  have bounds (z : Euc I) (hz : z ∈ rect r) (j : I) :
      |2 * e 0 j - z j| ≤ r j := by
    let x := e.symm z
    have ex : e x = z := e.apply_symm_apply z
    have hx : x ∈ rect r := (he x).mp (ex ▸ hz)
    have h := (he (-x)).mpr (neg_mem_rect hx) j
    rw [reflection, ex] at h
    exact h
  ext j
  let z := EuclideanSpace.single j (r j)
  have hz : z ∈ rect r := axis_mem_rect hr j
  have pos := (abs_le.mp (bounds z hz j)).1
  have neg := (abs_le.mp (bounds (-z) (neg_mem_rect hz) j)).2
  simp [z] at pos neg
  change e 0 j = 0
  linarith

noncomputable def coeff (L : Euc I ≃ₗᵢ[ℝ] Euc I) (j i : I) : ℝ :=
  (L (EuclideanSpace.single i (1:ℝ))) j

lemma expand_coeff (L : Euc I ≃ₗᵢ[ℝ] Euc I) (x : Euc I) (j : I) :
    L x j = ∑ i, x i * coeff L j i := by
  let b := EuclideanSpace.basisFun I ℝ
  have rep := b.sum_repr x
  have eqn := congrArg (fun v : Euc I => (EuclideanSpace.proj j) (L v)) rep
  simpa [b,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,coeff,map_sum,map_smul]
    using eqn.symm

lemma unit_columns (L : Euc I ≃ₗᵢ[ℝ] Euc I) (i : I) :
    ∑ j, |coeff L j i| ^ 2 = 1 := by
  simp only [sq_abs,coeff,← EuclideanSpace.real_norm_sq_eq,L.norm_map]
  simp

lemma row_bound (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (L : Euc I ≃ₗᵢ[ℝ] Euc I)
    (hL : ∀ x ∈ rect r, L x ∈ rect r) (j : I) :
    ∑ i, r i * |coeff L j i| ≤ r j := by
  let x : Euc I := WithLp.toLp 2 fun i => if 0 ≤ coeff L j i then r i else -r i
  have hx : x ∈ rect r := by
    intro i
    change |if 0 ≤ coeff L j i then r i else -r i| ≤ r i
    split_ifs <;> simp [abs_of_nonneg (hr i)]
  have h := le_trans (le_abs_self (L x j)) (hL x hx j)
  rw [expand_coeff] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  change r i * |coeff L j i| = (if 0 ≤ coeff L j i then r i else -r i) * coeff L j i
  split_ifs with hi
  · rw [abs_of_nonneg hi]
  · rw [abs_of_neg (lt_of_not_ge hi)]; ring

end PrimeBox

namespace PrimeBox

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every Euclidean isometry carrying a centered rectangular box onto itself
is a permutation of equal-length axes together with independent sign changes. -/
theorem signed_permutation (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (e : Euc I ≃ᵃⁱ[ℝ] Euc I) (he : ∀ x, e x ∈ rect r ↔ x ∈ rect r) :
    ∃ (σ : Equiv.Perm I) (s : I → ℝ), (∀ i, |s i| = 1) ∧
      (∀ i, r (σ i) = r i) ∧ ∀ x i, e x (σ i) = s i * x i := by
  classical
  let L := e.linearIsometryEquiv
  have center := affine_center r (fun i => (hr i).le) e he
  have linear (x : Euc I) : e x = L x := by
    simpa only [vadd_eq_add, add_zero, center] using e.map_vadd 0 x
  have hL (x : Euc I) (hx : x ∈ rect r) : L x ∈ rect r := linear x ▸ (he x).mpr hx
  have bound := row_bound r (fun i => (hr i).le) L hL
  obtain ⟨entries,columns⟩ := columns_of_box_bound r hr (fun j i => |coeff L j i|)
    (fun j i => abs_nonneg _) (unit_columns L) bound
  choose f hf huniq using columns
  have zero (j i : I) (hne : j ≠ f i) : coeff L j i = 0 := by
    rcases entries j i with z | o
    · exact abs_eq_zero.mp z
    · exact (hne (huniq i j o)).elim
  have surj : Function.Surjective f := by
    intro j
    by_contra! missing
    obtain ⟨x,hx⟩ := L.surjective (EuclideanSpace.single j (1:ℝ))
    have val := expand_coeff L x j
    simp_rw [fun i => zero j i (Ne.symm (missing i)),mul_zero,Finset.sum_const_zero] at val
    rw [hx] at val
    simp at val
  let σ := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  have hrad (i : I) : r i ≤ r (σ i) := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset I))
      (f := fun k => r k * |coeff L (f i) k|)
      (fun k _ => mul_nonneg (hr k).le (abs_nonneg _)) (Finset.mem_univ i)
    rw [hf, mul_one] at hs
    exact hs.trans (bound (f i))
  have allrad := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => hrad i)).mp (Equiv.sum_comp σ r).symm
  refine ⟨σ, fun i => coeff L (f i) i, hf, fun i => (allrad i (Finset.mem_univ i)).symm, ?_⟩
  intro x i
  rw [linear,expand_coeff]
  calc
    ∑ k, x k * coeff L (σ i) k = x i * coeff L (σ i) i := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        have hne : σ i ≠ f k := fun eq => hki (σ.injective eq).symm
        rw [zero _ _ hne, mul_zero]
      · simp
    _ = _ := mul_comm _ _

end PrimeBox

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

namespace BoxAxes

open PrimeBox

variable {I : Type*} {r : I → ℝ}

def axisOf (p : signedGroup r) (i : I) : I := (p.val (i,false)).1
def reversed (p : signedGroup r) (i : I) : Bool := (p.val (i,false)).2

lemma onDirection (p : signedGroup r) (i : I) (b : Bool) :
    p.val (i,b) = (axisOf p i, if b then !(reversed p i) else reversed p i) := by
  cases b
  · rfl
  · exact p.property.1 (i,false)

lemma first_apply (p : signedGroup r) (a : I × Bool) : (p.val a).1 = axisOf p a.1 := by
  rcases a with ⟨i,b⟩
  rw [onDirection]

lemma axis_mul (p q : signedGroup r) (i : I) :
    axisOf (p * q) i = axisOf p (axisOf q i) := by
  change (p.val (q.val (i,false))).1 = _
  rw [first_apply]
  rfl

def axisPerm (p : signedGroup r) : Equiv.Perm I where
  toFun := axisOf p
  invFun := axisOf p⁻¹
  left_inv i := by rw [← axis_mul,inv_mul_cancel]; rfl
  right_inv i := by rw [← axis_mul,mul_inv_cancel]; rfl

lemma radius_axis (p : signedGroup r) (i : I) : r (axisPerm p i) = r i :=
  p.property.2 (i,false)

def fromData (σ : Equiv.Perm I) (b : I → Bool) (hr : ∀ i, r (σ i) = r i) : signedGroup r := by
  let sw (i : I) (c : Bool) := if b i then !c else c
  have twice (i : I) (c : Bool) : sw i (sw i c) = c := by by_cases h : b i <;> simp [sw,h]
  let p : Equiv.Perm (I × Bool) :=
    { toFun := fun a => (σ a.1, sw a.1 a.2)
      invFun := fun a => (σ.symm a.1, sw (σ.symm a.1) a.2)
      left_inv := fun a => by simp [twice]
      right_inv := fun a => by simp [twice] }
  refine ⟨p,?_,fun a => hr a.1⟩
  rintro ⟨i,c⟩
  change (σ i, sw i (!c)) = (σ i, !sw i c)
  by_cases h : b i <;> simp [sw,h]

@[simp] lemma axis_fromData (σ : Equiv.Perm I) (b : I → Bool) (hr : ∀ i, r (σ i) = r i) (i : I) :
    axisPerm (fromData σ b hr) i = σ i := rfl

@[simp] lemma reversed_fromData (σ : Equiv.Perm I) (b : I → Bool) (hr : ∀ i, r (σ i) = r i) (i : I) :
    reversed (fromData σ b hr) i = b i := by
  change (if b i then !false else false) = b i
  cases b i <;> rfl

variable [Fintype I] [DecidableEq I]

noncomputable def realize (p : signedGroup r) : Euc I ≃ₗᵢ[ℝ] Euc I :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i : I =>
    if reversed p i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else .refl ℝ ℝ)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (axisPerm p))

omit [DecidableEq I] in
lemma realize_coord (p : signedGroup r) (x : Euc I) (i : I) :
    realize p x (axisPerm p i) = (if reversed p i then -(x i) else x i) := by
  change (if reversed p ((axisPerm p).symm (axisPerm p i)) then
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else .refl ℝ ℝ) (x ((axisPerm p).symm (axisPerm p i))) = _
  rw [Equiv.symm_apply_apply]
  cases reversed p i <;> rfl

omit [DecidableEq I] in
lemma match_box (p : signedGroup r) (x : Euc I) :
    realize p x ∈ rect r ↔ x ∈ rect r := by
  constructor
  · intro hx i
    have h := hx (axisPerm p i)
    rw [realize_coord,radius_axis p i] at h
    cases hflag : reversed p i <;> simpa [hflag] using h
  · intro hx j
    obtain ⟨i,rfl⟩ := (axisPerm p).surjective j
    rw [realize_coord,radius_axis p i]
    cases hflag : reversed p i <;> simpa using hx i

end BoxAxes

namespace BoxAxes

open PrimeBox

variable {I : Type*} [Fintype I] [DecidableEq I] {r : I → ℝ}

def symmetries (r : I → ℝ) : Subgroup (Euc I ≃ᵃⁱ[ℝ] Euc I) where
  carrier := {g | ∀ x, g x ∈ rect r ↔ x ∈ rect r}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hg hh x => (hg _).trans (hh x)
  inv_mem' := by
    intro g hg x
    simpa using (hg (g.symm x)).symm

noncomputable def direction (a : I × Bool) : Euc I :=
  EuclideanSpace.single a.1 (if a.2 then (-1 : ℝ) else 1)

lemma direction_injective : Function.Injective (direction (I := I)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ hij
  have h := congrArg (fun v : Euc I => v i) hij
  have eq : i = j := by
    by_contra hne
    cases b <;> simp [direction,hne] at h
  subst j
  have same : (if b then (-1:ℝ) else 1) = (if c then -1 else 1) := by simpa [direction] using h
  cases b <;> cases c <;> first | rfl | norm_num at same

lemma realize_direction (p : signedGroup r) (a : I × Bool) :
    realize p (direction a) = direction (p.val a) := by
  rcases a with ⟨i,b⟩
  ext j
  obtain ⟨k,rfl⟩ := (axisPerm p).surjective j
  rw [realize_coord,onDirection]
  change (if reversed p k then -(direction (i,b) k) else direction (i,b) k) =
    (EuclideanSpace.single (axisPerm p i) (if (if b then !(reversed p i) else reversed p i)
      then (-1:ℝ) else 1)) (axisPerm p k)
  by_cases h : k = i
  · subst k
    cases b <;> cases reversed p i <;> simp [direction]
  · have h' : axisPerm p k ≠ axisPerm p i := (axisPerm p).injective.ne h
    simp [direction,h,h']

omit [DecidableEq I] [Fintype I] in
lemma reversed_mul (p q : signedGroup r) (i : I) :
    reversed (p*q) i = if reversed q i then !(reversed p (axisPerm q i))
      else reversed p (axisPerm q i) := by
  change (p.val (q.val (i,false))).2 = _
  change (p.val (axisOf q i, reversed q i)).2 = _
  rw [onDirection]
  rfl

noncomputable def representation (r : I → ℝ) : signedGroup r →* symmetries r where
  toFun p := ⟨(realize p).toAffineIsometryEquiv, match_box p⟩
  map_one' := by
    apply Subtype.ext
    ext x j
    have h := realize_coord (1 : signedGroup r) x j
    exact h
  map_mul' p q := by
    apply Subtype.ext
    ext x j
    obtain ⟨i,rfl⟩ := (axisPerm (p*q)).surjective j
    change realize (p*q) x (axisPerm (p*q) i) =
      realize p (realize q x) (axisPerm (p*q) i)
    rw [realize_coord,show axisPerm (p*q) i = axisPerm p (axisPerm q i) from axis_mul p q i,
      realize_coord,realize_coord,reversed_mul]
    cases reversed p (axisPerm q i) <;> cases reversed q i <;> simp

lemma representation_inj : Function.Injective (representation r) := by
  intro p q he
  apply Subtype.ext
  apply Equiv.ext
  intro a
  apply direction_injective (I := I)
  rw [← realize_direction,← realize_direction]
  exact congrArg (fun g : symmetries r => g.val (direction a)) he

lemma representation_surj (hr : ∀ i, 0 < r i) : Function.Surjective (representation r) := by
  rintro ⟨e,he⟩
  obtain ⟨σ,s,hs,hrσ,hcoords⟩ := signed_permutation r hr e he
  let b : I → Bool := fun i => decide (s i = -1)
  let p := fromData σ b hrσ
  refine ⟨p, Subtype.ext ?_⟩
  ext x j
  obtain ⟨i,rfl⟩ := σ.surjective j
  change realize p x (axisPerm p i) = e x (σ i)
  rw [realize_coord,hcoords]
  change (if reversed (fromData σ b hrσ) i then -(x i) else x i) = s i * x i
  rw [reversed_fromData]
  have ab := hs i
  rcases le_or_gt 0 (s i) with hp | hn
  · rw [abs_of_nonneg hp] at ab
    norm_num [b,ab]
  · rw [abs_of_neg hn] at ab
    have eq : s i = -1 := by linarith
    simp [b,eq]

/-- An explicit finite group on the oriented axes is isomorphic to the full
ambient affine-isometry group of a rectangular box with positive radii. -/
noncomputable def boxEquivSigned (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    symmetries r ≃* signedGroup r :=
  (MulEquiv.ofBijective (representation r) ⟨representation_inj,representation_surj hr⟩).symm

end BoxAxes

namespace BoxAxes

variable {I : Type*} {r : I → ℝ}

abbrev Color (r : I → ℝ) := Set.range r
abbrev Fiber (r : I → ℝ) (c : Color r) := {i : I // r i = c.1}
abbrev Signed (A : Type*) := signedGroup (fun _ : A => (0 : ℝ))

/-- Forgetting the fiber tag identifies all the oriented fibers with the
oriented axes of the original box. -/
def forgetFiber (r : I → ℝ) : (Σ c : Color r, Fiber r c × Bool) ≃ (I × Bool) where
  toFun a := (a.2.1.1, a.2.2)
  invFun a := ⟨⟨r a.1, a.1, rfl⟩, ⟨a.1,rfl⟩, a.2⟩
  left_inv := by
    rintro ⟨⟨c,hc⟩,⟨i,hi⟩,b⟩
    dsimp at hi
    subst c
    rfl
  right_inv := fun _ => rfl

def liftFibers (f : ∀ c : Color r, Signed (Fiber r c)) : Equiv.Perm (I × Bool) :=
  (forgetFiber r).symm.trans ((Equiv.sigmaCongrRight fun c => (f c).val).trans (forgetFiber r))

lemma lift_at (f : ∀ c : Color r, Signed (Fiber r c)) (c : Color r) (a : Fiber r c × Bool) :
    liftFibers f (forgetFiber r ⟨c,a⟩) = forgetFiber r ⟨c,(f c).val a⟩ := by
  simp [liftFibers]

def assembleFibers (f : ∀ c : Color r, Signed (Fiber r c)) : signedGroup r := by
  refine ⟨liftFibers f, ?_, ?_⟩
  · intro a
    obtain ⟨⟨c,b⟩,rfl⟩ := (forgetFiber r).surjective a
    change liftFibers f (forgetFiber r ⟨c,flip b⟩) = flip (liftFibers f (forgetFiber r ⟨c,b⟩))
    rw [lift_at,lift_at,(f c).property.1]
    rfl
  · intro a
    obtain ⟨⟨c,b⟩,rfl⟩ := (forgetFiber r).surjective a
    rw [lift_at]
    exact ((f c).val b).1.2.trans b.1.2.symm

def restrictMap (p : signedGroup r) (c : Color r) (a : Fiber r c × Bool) : Fiber r c × Bool :=
  (⟨(p.val (a.1.1,a.2)).1, (p.property.2 _).trans a.1.2⟩, (p.val (a.1.1,a.2)).2)

lemma restrict_forget (p : signedGroup r) (c : Color r) (a : Fiber r c × Bool) :
    forgetFiber r ⟨c, restrictMap p c a⟩ = p.val (forgetFiber r ⟨c,a⟩) := rfl

lemma forget_inj (c : Color r) {a b : Fiber r c × Bool}
    (eq : forgetFiber r ⟨c,a⟩ = forgetFiber r ⟨c,b⟩) : a = b := by
  exact Sigma.mk.inj_iff.mp ((forgetFiber r).injective eq) |>.2 |> eq_of_heq

def restrictFiber (p : signedGroup r) (c : Color r) : Signed (Fiber r c) := by
  let e : Equiv.Perm (Fiber r c × Bool) :=
    { toFun := restrictMap p c
      invFun := restrictMap p⁻¹ c
      left_inv := by
        intro a
        apply forget_inj c
        rw [restrict_forget,restrict_forget]
        exact p.val.symm_apply_apply _
      right_inv := by
        intro a
        apply forget_inj c
        rw [restrict_forget,restrict_forget]
        exact p.val.apply_symm_apply _ }
  refine ⟨e,?_,fun _ => rfl⟩
  intro a
  apply forget_inj c
  change p.val (flip (forgetFiber r ⟨c,a⟩)) = flip (p.val (forgetFiber r ⟨c,a⟩))
  exact p.property.1 _

/-- The group of signed permutations preserving the axis labels is the
direct product of the full signed permutation groups of the fibers. -/
def fiberProduct (r : I → ℝ) : signedGroup r ≃* (∀ c : Color r, Signed (Fiber r c)) where
  toFun := restrictFiber
  invFun := assembleFibers
  left_inv := by
    intro p
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨⟨c,b⟩,rfl⟩ := (forgetFiber r).surjective a
    exact (lift_at (restrictFiber p) c b).trans (restrict_forget p c b)
  right_inv := by
    intro f
    funext c
    apply Subtype.ext
    apply Equiv.ext
    intro a
    apply forget_inj c
    exact lift_at f c a
  map_mul' p q := by
    funext c
    apply Subtype.ext
    apply Equiv.ext
    intro a
    apply forget_inj c
    rfl

end BoxAxes

namespace BoxAxes

variable {I J : Type*}

def fullParameters (I : Type*) : Signed I ≃ Equiv.Perm I × (I → Bool) where
  toFun p := (axisPerm p, reversed p)
  invFun a := fromData a.1 a.2 (fun _ => rfl)
  left_inv := by
    intro p
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,b⟩
    change (fromData (r := fun _ : I => (0:ℝ)) (axisPerm p) (reversed p) (fun _ => rfl)).val (i,b) = p.val (i,b)
    rw [onDirection,onDirection,reversed_fromData]
    rfl
  right_inv := by
    rintro ⟨σ,b⟩
    apply Prod.ext
    · apply Equiv.ext
      intro i
      rfl
    · funext i
      exact reversed_fromData (r := fun _ : I => (0:ℝ)) σ b (fun _ => rfl) i

theorem full_order (I : Type*) [Finite I] : Nat.card (Signed I) =
    (Nat.card I).factorial * 2 ^ Nat.card I := by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_congr (fullParameters I), Nat.card_prod, Nat.card_fun]
  simp [Nat.card_eq_fintype_card,Fintype.card_perm]

theorem order_by_fibers (r : I → ℝ) [Finite I] :
    letI := Fintype.ofFinite (Color r)
    Nat.card (signedGroup r) =
      ∏ c : Color r, (Nat.card (Fiber r c)).factorial * 2 ^ Nat.card (Fiber r c) := by
  classical
  let _ := Fintype.ofFinite (Color r)
  rw [Nat.card_congr (fiberProduct r).toEquiv,Nat.card_pi]
  exact Finset.prod_congr rfl fun c _ => full_order (Fiber r c)

def relabelPerm (e : I ≃ J) (p : Equiv.Perm (I × Bool)) : Equiv.Perm (J × Bool) :=
  (e.symm.prodCongr (Equiv.refl Bool)).trans (p.trans (e.prodCongr (Equiv.refl Bool)))

def relabel (e : I ≃ J) (p : Signed I) : Signed J := by
  refine ⟨relabelPerm e p.val, ?_, fun _ => rfl⟩
  rintro ⟨j,b⟩
  change (e.prodCongr (Equiv.refl Bool)) (p.val (flip (e.symm j,b))) =
    flip ((e.prodCongr (Equiv.refl Bool)) (p.val (e.symm j,b)))
  rw [p.property.1]
  rfl

lemma relabel_eval (e : I ≃ J) (p : Signed I) (a : J × Bool) :
    (relabel e p).val a =
      (e.prodCongr (Equiv.refl Bool)) (p.val ((e.symm.prodCongr (Equiv.refl Bool)) a)) := rfl

def fullCongr (e : I ≃ J) : Signed I ≃* Signed J where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv := by
    intro p
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,b⟩
    simp [relabel_eval,Prod.map]
  right_inv := by
    intro p
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j,b⟩
    simp [relabel_eval,Prod.map]
  map_mul' := by
    intro p q
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j,b⟩
    change (relabel e (p*q)).val (j,b) = (relabel e p).val ((relabel e q).val (j,b))
    simp [relabel_eval,Prod.map]

end BoxAxes

namespace BoxAxes

variable {A B : Type*}

def productPull {C : B → Type*} [∀ b, Mul (C b)] (e : A ≃ B) :
    (∀ b, C b) ≃* (∀ a, C (e a)) where
  toEquiv := (Equiv.piCongrLeft C e).symm
  map_mul' := by
    intro f g
    funext i
    change (Equiv.piCongrLeft C e).symm (f*g) i = (Equiv.piCongrLeft C e).symm f i * (Equiv.piCongrLeft C e).symm g i
    simp only [Equiv.piCongrLeft_symm_apply,Pi.mul_apply]

lemma univ_image_count [Fintype A] (f : A → ℕ) (k : ℕ) :
    ((Finset.univ : Finset A).val.map f).count k = Nat.card {a // f a = k} := by
  classical
  rw [Multiset.count_map,Nat.card_eq_fintype_card,Fintype.card_subtype]
  change (Finset.univ.filter fun a => k = f a).card = (Finset.univ.filter fun a => f a = k).card
  congr 1
  ext a
  simp [eq_comm]

lemma bijection_of_multiset [Fintype A] [Fintype B] (f : A → ℕ) (g : B → ℕ)
    (h : (Finset.univ : Finset A).val.map f = (Finset.univ : Finset B).val.map g) :
    ∃ e : A ≃ B, ∀ a, g (e a) = f a := by
  classical
  have matchSize (k : ℕ) : Fintype.card {a // f a = k} = Fintype.card {b // g b = k} := by
    simpa only [univ_image_count,Nat.card_eq_fintype_card] using congrArg (Multiset.count k) h
  let e (k : ℕ) := Classical.choice (Fintype.card_eq.mp (matchSize k))
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

/-- The multiset of fiber sizes of the axis-label map. -/
noncomputable def fiberSizes [Finite A] (r : A → ℝ) : Multiset ℕ := by
  classical
  let _ := Fintype.ofFinite (Color r)
  exact (Finset.univ : Finset (Color r)).val.map fun c => Nat.card (Fiber r c)

/-- Equal fiber-size multisets suffice for isomorphism, including boxes with
pairwise different numerical side lengths. -/
theorem iso_of_fiberSizes [Finite A] [Finite B] (r : A → ℝ) (s : B → ℝ)
    (h : fiberSizes r = fiberSizes s) : Nonempty (signedGroup r ≃* signedGroup s) := by
  classical
  let _ := Fintype.ofFinite (Color r)
  let _ := Fintype.ofFinite (Color s)
  obtain ⟨e,he⟩ := bijection_of_multiset (fun c : Color r => Nat.card (Fiber r c))
    (fun c : Color s => Nat.card (Fiber s c)) h
  let f (c : Color r) : Fiber r c ≃ Fiber s (e c) := by
    let _ := Fintype.ofFinite (Fiber r c)
    let _ := Fintype.ofFinite (Fiber s (e c))
    exact Classical.choice (Fintype.card_eq.mp (by simpa only [Nat.card_eq_fintype_card] using (he c).symm))
  let across := MulEquiv.piCongrRight fun c : Color r => fullCongr (f c)
  let reorder := productPull (C := fun c : Color s => Signed (Fiber s c)) e
  exact ⟨(((fiberProduct r).trans across).trans reorder.symm).trans (fiberProduct s).symm⟩

end BoxAxes

namespace BoxAxes

noncomputable def listRadii (l : List ℕ) (i : Fin l.length) : ℝ := (l.get i : ℝ) / 2

lemma half_injective : Function.Injective (fun n : ℕ => (n : ℝ) / 2) := by
  intro m n eq
  have h : (m : ℝ) = n := by linarith
  exact_mod_cast h

noncomputable def listColors (l : List ℕ) : ↥l.toFinset ≃ Color (listRadii l) := by
  let f : ↥l.toFinset → Color (listRadii l) := fun p =>
    ⟨(p.val : ℝ) / 2, by
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp p.property)
      exact ⟨i,congrArg (fun n : ℕ => (n : ℝ)/2) hi⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    exact Subtype.ext (half_injective (congrArg Subtype.val eq))
  · rintro ⟨c,i,rfl⟩
    exact ⟨⟨l.get i,List.mem_toFinset.mpr (l.get_mem i)⟩,rfl⟩

lemma listColors_val (l : List ℕ) (p : ↥l.toFinset) :
    ((listColors l p).val : ℝ) = (p.val : ℝ) / 2 := rfl

lemma listFiber_card (l : List ℕ) (p : ↥l.toFinset) :
    Nat.card (Fiber (listRadii l) (listColors l p)) = l.count p.val := by
  let e : Fiber (listRadii l) (listColors l p) ≃ {i : Fin l.length // l.get i = p.val} :=
    Equiv.subtypeEquivRight fun i => by
      change (l.get i : ℝ)/2 = (p.val : ℝ)/2 ↔ l.get i = p.val
      exact half_injective.eq_iff
  rw [Nat.card_congr e,← univ_image_count]
  simp

theorem fiberSizes_list (l : List ℕ) :
    fiberSizes (listRadii l) = l.toFinset.val.map (fun p => l.count p) := by
  classical
  let _ := Fintype.ofFinite (Color (listRadii l))
  change (Finset.univ : Finset (Color (listRadii l))).val.map _ = _
  rw [← Multiset.map_univ_val_equiv (listColors l),Multiset.map_map]
  change (Finset.univ : Finset ↥l.toFinset).val.map (fun p => Nat.card (Fiber _ (listColors l p))) = _
  simp_rw [listFiber_card]
  rw [Finset.univ_eq_attach,Finset.attach_val]
  exact Multiset.attach_map_val' l.toFinset.val (fun p => l.count p)

def primeSignature (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem prime_fiberSizes (n : ℕ) : fiberSizes (listRadii n.primeFactorsList) = primeSignature n := by
  rw [fiberSizes_list]
  simp only [Nat.toFinset_factors,Nat.primeFactorsList_count_eq,primeSignature]

theorem positive_prime_radii (n : ℕ) (i : Fin n.primeFactorsList.length) :
    0 < listRadii n.primeFactorsList i := by
  have h := Nat.pos_of_mem_primeFactorsList (n.primeFactorsList.get_mem i)
  change 0 < (n.primeFactorsList.get i : ℝ) / 2
  positivity

/-- The multiset of prime exponents determines the ambient affine symmetry
group of the associated rectangular box. -/
theorem primeBox_iso_of_signature {m n : ℕ} (h : primeSignature m = primeSignature n) :
    Nonempty (symmetries (listRadii m.primeFactorsList) ≃* symmetries (listRadii n.primeFactorsList)) := by
  obtain ⟨iso⟩ := iso_of_fiberSizes _ _ ((prime_fiberSizes m).trans (h.trans (prime_fiberSizes n).symm))
  exact ⟨((boxEquivSigned _ (positive_prime_radii m)).trans iso).trans
    (boxEquivSigned _ (positive_prime_radii n)).symm⟩

end BoxAxes
