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

namespace BoxAxes

variable {I : Type*}

def axisProjection (I : Type*) : Signed I →* Equiv.Perm I where
  toFun := axisPerm
  map_one' := rfl
  map_mul' p q := Equiv.ext (axis_mul p q)

def liftPerm (I : Type*) : Equiv.Perm I →* Signed I where
  toFun σ := fromData σ (fun _ => false) (fun _ => rfl)
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,b⟩
    rfl
  map_mul' := by
    intro p q
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,b⟩
    rfl

lemma square_of_axis_trivial (p : Signed I) (h : axisProjection I p = 1) : p ^ 2 = 1 := by
  have ha (i : I) : axisOf p i = i := DFunLike.congr_fun h i
  rw [pow_two]
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨i,b⟩
  change p.val (p.val (i,b)) = (i,b)
  rw [onDirection,ha,onDirection,ha]
  cases b <;> cases reversed p i <;> rfl

lemma injective_or_one {S T : Type*} [Group S] [IsSimpleGroup S] [Group T] (f : S →* T) :
    Function.Injective f ∨ f = 1 := by
  rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
  · exact Or.inl (f.ker_eq_bot_iff.mp h)
  · exact Or.inr (MonoidHom.ker_eq_top_iff.mp h)

abbrev Alt (k : ℕ) := alternatingGroup (Fin k)

lemma alt_has_non_square_one {k : ℕ} (hk : 3 ≤ k) : ∃ g : Alt k, g ^ 2 ≠ 1 := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have h3 := Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := a) (b := b) (c := c)
    (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
  let g : Alt k := ⟨_,h3.mem_alternatingGroup⟩
  refine ⟨g,fun h => ?_⟩
  have e : (Equiv.swap a b * Equiv.swap a c) ^ 2 = (1 : Equiv.Perm (Fin k)) :=
    congrArg Subtype.val h
  have hd := orderOf_dvd_of_pow_eq_one e
  rw [h3.orderOf] at hd
  norm_num at hd

theorem small_target_hom {k j : ℕ} (hk : 5 ≤ k) (hj : j < k) (f : Alt k →* Signed (Fin j)) :
    f = 1 := by
  let _ : IsSimpleGroup (Alt k) := alternatingGroup.isSimpleGroup (by simpa using hk)
  have hp : (axisProjection (Fin j)).comp f = 1 := by
    rcases injective_or_one ((axisProjection (Fin j)).comp f) with hinj | h
    · have le := Nat.card_le_card_of_injective _ hinj
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have card := two_mul_nat_card_alternatingGroup (α := Fin k)
      simp only [Nat.card_perm,Nat.card_fin] at le card
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have lt : 2 * l.factorial < (l+1) * l.factorial :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos l)
      have bound := Nat.mul_le_mul_left 2 (le.trans (Nat.factorial_le (show j ≤ l by omega)))
      exfalso
      apply (not_le_of_gt lt)
      simpa only [card,Nat.factorial_succ] using bound
    · exact h
  rcases injective_or_one f with hinj | hf
  · obtain ⟨g,hg⟩ := alt_has_non_square_one (k := k) (by omega)
    exfalso
    apply hg
    apply hinj
    rw [map_pow,map_one]
    exact square_of_axis_trivial _ (DFunLike.congr_fun hp g)
  · exact hf

def altLift (k : ℕ) : Alt k →* Signed (Fin k) :=
  (liftPerm (Fin k)).comp (alternatingGroup (Fin k)).subtype

lemma altLift_inj (k : ℕ) : Function.Injective (altLift k) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (axisProjection (Fin k)) h

lemma hom_finite (S T : Type*) [Group S] [Group T] [Finite S] [Finite T] : Finite (S →* T) :=
  Finite.of_injective (fun f : S →* T => (f : S → T)) DFunLike.coe_injective

noncomputable def homCount (S : Type*) [Group S] (j : ℕ) := Nat.card (S →* Signed (Fin j))

lemma homCount_pos (S : Type*) [Group S] [Finite S] (j : ℕ) : 0 < homCount S j := by
  let _ := hom_finite S (Signed (Fin j))
  exact Nat.card_pos

theorem small_homCount {k j : ℕ} (hk : 5 ≤ k) (hj : j < k) : homCount (Alt k) j = 1 := by
  let _ : Unique (Alt k →* Signed (Fin j)) :=
    { default := 1, uniq := fun f => small_target_hom hk hj f }
  exact Nat.card_unique

theorem diagonal_homCount {k : ℕ} (hk : 5 ≤ k) : 1 < homCount (Alt k) k := by
  let _ := hom_finite (Alt k) (Signed (Fin k))
  apply Finite.one_lt_card_iff_nontrivial.mpr
  refine ⟨1,altLift k,fun h => ?_⟩
  obtain ⟨g,hg⟩ := alt_has_non_square_one (k := k) (by omega)
  have hone : g = 1 := altLift_inj k (by rw [← h]; rfl)
  simp [hone] at hg

end BoxAxes

namespace BoxAxes

abbrev SquareRoots (G : Type*) [Group G] := {g : G // g*g = 1}

def squareEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) : SquareRoots G ≃ SquareRoots H :=
  e.toEquiv.subtypeEquiv fun g => by
    change g*g=1 ↔ e g * e g = 1
    rw [← map_mul,← e.map_one]
    exact e.injective.eq_iff.symm

def squareProduct {I : Type*} (G : I → Type*) [∀ i, Group (G i)] :
    SquareRoots (∀ i, G i) ≃ (∀ i, SquareRoots (G i)) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun f := ⟨fun i => (f i).val,funext fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma square_iff {I : Type*} (q : Signed I) : q*q=1 ↔
    ∀ i, axisPerm q (axisPerm q i) = i ∧ reversed q (axisPerm q i) = reversed q i := by
  constructor
  · intro h i
    constructor
    · have ha := congrArg (fun p : Signed I => axisOf p i) h
      rw [axis_mul] at ha
      exact ha
    · have hb := congrArg (fun p : Signed I => reversed p i) h
      rw [reversed_mul] at hb
      change (if reversed q i then !(reversed q (axisPerm q i)) else reversed q (axisPerm q i)) = false at hb
      cases h1 : reversed q i <;> cases h2 : reversed q (axisPerm q i) <;> simp_all
  · intro h
    apply (fullParameters I).injective
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact (axis_mul q q i).trans (h i).1
    · funext i
      change reversed (q*q) i = false
      rw [reversed_mul,(h i).2]
      cases reversed q i <;> rfl

abbrev SquareParameters (n : ℕ) := {a : (Fin n → Fin n) × (Fin n → Bool) //
  ∀ i, a.1 (a.1 i) = i ∧ a.2 (a.1 i) = a.2 i}

def squareFromParameters {n : ℕ} (a : SquareParameters n) : SquareRoots (Signed (Fin n)) := by
  let σ : Equiv.Perm (Fin n) := ⟨a.val.1,a.val.1,fun i => (a.property i).1,fun i => (a.property i).1⟩
  let p : Signed (Fin n) := fromData σ a.val.2 (fun _ => rfl)
  refine ⟨p,(square_iff p).mpr fun i => ⟨(a.property i).1,?_⟩⟩
  dsimp only [p]
  rw [axis_fromData,reversed_fromData,reversed_fromData]
  change a.val.2 (a.val.1 i) = a.val.2 i
  exact (a.property i).2

def squareParameters (n : ℕ) : SquareRoots (Signed (Fin n)) ≃ SquareParameters n where
  toFun q := ⟨(axisPerm q.val,reversed q.val),(square_iff q.val).mp q.property⟩
  invFun := squareFromParameters
  left_inv q := by
    apply Subtype.ext
    apply (fullParameters (Fin n)).injective
    apply Prod.ext
    · apply Equiv.ext
      intro i
      rfl
    · funext i
      simp only [fullParameters,Equiv.coe_fn_mk,squareFromParameters,reversed_fromData]
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      simp only [squareFromParameters,reversed_fromData]

noncomputable def squareCount (j : ℕ) := Nat.card (SquareRoots (Signed (Fin j)))

lemma squareCount_pos (j : ℕ) : 0 < squareCount j := by
  have : Nonempty (SquareRoots (Signed (Fin j))) := ⟨1,one_mul 1⟩
  exact Nat.card_pos

lemma squareCount_parameters (j : ℕ) : squareCount j = Fintype.card (SquareParameters j) :=
  (Nat.card_congr (squareParameters j)).trans Nat.card_eq_fintype_card

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem small_squareCounts : squareCount 0 = 1 ∧ squareCount 1 = 2 ∧
    squareCount 2 = 6 ∧ squareCount 3 = 20 ∧ squareCount 4 = 76 := by
  simp only [squareCount_parameters]
  decide

end BoxAxes

namespace BoxAxes

variable {I : Type*}

/-- Evaluate a multiplicative invariant on the blocks of a signature. -/
def signatureProduct (s : Multiset ℕ) (counts : ℕ → ℕ) := (s.map counts).prod

def homProduct (S : Type*) [Group S] (D : I → Type*) [∀ i, Group (D i)] :
    (S →* (∀ i, D i)) ≃ (∀ i, S →* D i) where
  toFun h i := (Pi.evalMonoidHom D i).comp h
  invFun h := MonoidHom.pi h
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def chooseFin (A : Type*) [Finite A] : A ≃ Fin (Nat.card A) := by
  let _ := Fintype.ofFinite A
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

lemma product_fiberSizes [Finite I] (r : I → ℝ) (f : ℕ → ℕ) :
    let _ := Fintype.ofFinite (Color r)
    (∏ c : Color r, f (Nat.card (Fiber r c))) = signatureProduct (fiberSizes r) f := by
  classical
  let _ := Fintype.ofFinite (Color r)
  change _ = (((Finset.univ : Finset (Color r)).val.map (fun c => Nat.card (Fiber r c))).map f).prod
  rw [Multiset.map_map]
  rfl

theorem hom_product_formula (S : Type*) [Group S] [Finite I] (r : I → ℝ) :
    Nat.card (S →* signedGroup r) = signatureProduct (fiberSizes r) (homCount S) := by
  classical
  let _ := Fintype.ofFinite (Color r)
  rw [Nat.card_congr ((fiberProduct r).monoidHomCongrRightEquiv (M := S)),
    Nat.card_congr (homProduct S (fun c : Color r => Signed (Fiber r c))),Nat.card_pi,
    ← product_fiberSizes]
  apply Finset.prod_congr rfl
  intro c _
  exact Nat.card_congr ((fullCongr (chooseFin (Fiber r c))).monoidHomCongrRightEquiv (M := S))

theorem square_product_formula [Finite I] (r : I → ℝ) :
    Nat.card (SquareRoots (signedGroup r)) = signatureProduct (fiberSizes r) squareCount := by
  classical
  let _ := Fintype.ofFinite (Color r)
  rw [Nat.card_congr (squareEquiv (fiberProduct r)),Nat.card_congr (squareProduct _),Nat.card_pi,
    ← product_fiberSizes]
  apply Finset.prod_congr rfl
  intro c _
  exact Nat.card_congr (squareEquiv (fullCongr (chooseFin (Fiber r c))))

end BoxAxes

namespace BoxAxes

lemma signatureProduct_expand (s : Multiset ℕ) (u : Finset ℕ) (hs : s.toFinset ⊆ u) (f : ℕ → ℕ) :
    signatureProduct s f = ∏ j ∈ u, f j ^ s.count j := by
  rw [signatureProduct,Finset.prod_multiset_map_count]
  apply Finset.prod_subset hs
  intro j _ hj
  have h : j ∉ s := fun hx => hj (Multiset.mem_toFinset.mpr hx)
  simp [Multiset.count_eq_zero_of_notMem h]

/-- Triangular multiplicative invariants distinguish finite multisets. A test
at the largest rank of disagreement eliminates every smaller rank. -/
theorem recover_counts {s t : Multiset ℕ} (hz : s.count 0 = t.count 0) (w : ℕ → ℕ → ℕ)
    (pos : ∀ k j, 0 < w k j) (low : ∀ k j, 0 < k → j < k → w k j = 1)
    (diag : ∀ k, 0 < k → 1 < w k k)
    (equal : ∀ k, 0 < k → signatureProduct s (w k) = signatureProduct t (w k)) : s = t := by
  classical
  by_contra hne
  let u := s.toFinset ∪ t.toFinset
  let bad := u.filter fun j => s.count j ≠ t.count j
  have ha : s.toFinset ⊆ u := Finset.subset_union_left
  have hb : t.toFinset ⊆ u := Finset.subset_union_right
  have hn : bad.Nonempty := by
    obtain ⟨j,hj⟩ : ∃ j, s.count j ≠ t.count j := by
      by_contra! he
      exact hne (Multiset.ext.mpr he)
    refine ⟨j,Finset.mem_filter.mpr ⟨?_,hj⟩⟩
    by_contra h
    have ns : j ∉ s := fun hs => h (ha (Multiset.mem_toFinset.mpr hs))
    have nt : j ∉ t := fun ht => h (hb (Multiset.mem_toFinset.mpr ht))
    exact hj ((Multiset.count_eq_zero_of_notMem ns).trans (Multiset.count_eq_zero_of_notMem nt).symm)
  let k := bad.max' hn
  have hk : k ∈ bad := bad.max'_mem hn
  obtain ⟨ku,diff⟩ := Finset.mem_filter.mp hk
  have kp : 0 < k := by
    by_contra! h
    have kz : k = 0 := by omega
    exact diff (kz ▸ hz)
  have rest : (∏ j ∈ u.erase k, w k j ^ s.count j) = ∏ j ∈ u.erase k, w k j ^ t.count j := by
    apply Finset.prod_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with lt | gt
    · simp [low k j kp lt]
    · have he : s.count j = t.count j := by
        by_contra h
        have hjb : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj,h⟩
        exact (not_le_of_gt gt) (bad.le_max' j hjb)
      rw [he]
  have eq := equal k kp
  rw [signatureProduct_expand s u ha,signatureProduct_expand t u hb,
    ← Finset.mul_prod_erase u (fun j => w k j ^ s.count j) ku,
    ← Finset.mul_prod_erase u (fun j => w k j ^ t.count j) ku,rest] at eq
  have nonzero : 0 < ∏ j ∈ u.erase k, w k j ^ t.count j :=
    Finset.prod_pos fun j _ => pow_pos (pos k j) _
  exact diff ((pow_right_strictMono₀ (diag k kp)).injective (Nat.eq_of_mul_eq_mul_right nonzero eq))

def testPrime : ℕ → ℕ
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 19
  | _ => 2

noncomputable def probe (k j : ℕ) : ℕ :=
  if 5 ≤ k then homCount (Alt k) j else 2 ^ (squareCount j).factorization (testPrime k)

lemma probe_pos (k j : ℕ) : 0 < probe k j := by
  unfold probe
  split
  · exact homCount_pos _ _
  · positivity

lemma probe_low {k j : ℕ} (hk : 0 < k) (hj : j < k) : probe k j = 1 := by
  by_cases large : 5 ≤ k
  · simpa only [probe,if_pos large] using small_homCount large hj
  · rw [probe,if_neg large]
    obtain ⟨h0,h1,h2,h3,h4⟩ := small_squareCounts
    have bound : k ≤ 4 := by omega
    interval_cases k <;> interval_cases j <;>
      simp only [h0,h1,h2,h3,testPrime] <;>
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide)] <;> decide

lemma probe_diag {k : ℕ} (hk : 0 < k) : 1 < probe k k := by
  by_cases large : 5 ≤ k
  · simpa only [probe,if_pos large] using diagonal_homCount large
  · rw [probe,if_neg large]
    obtain ⟨h0,h1,h2,h3,h4⟩ := small_squareCounts
    have bound : k ≤ 4 := by omega
    interval_cases k <;> simp only [h1,h2,h3,h4,testPrime] <;>
      apply one_lt_pow₀ (by decide : 1 < (2:ℕ)) <;>
      exact (Nat.Prime.factorization_pos_of_dvd (by decide) (by decide) (by decide)).ne'

lemma signatureProduct_cons (j : ℕ) (s : Multiset ℕ) (f : ℕ → ℕ) :
    signatureProduct (j ::ₘ s) f = f j * signatureProduct s f := by
  simp [signatureProduct]

lemma signatureProduct_pos (s : Multiset ℕ) (f : ℕ → ℕ) (hf : ∀ j, 0 < f j) :
    0 < signatureProduct s f := by
  induction s using Multiset.induction_on with
  | empty => simp [signatureProduct]
  | cons j s ih =>
    rw [signatureProduct_cons]
    exact Nat.mul_pos (hf j) ih

lemma valuation_product (s : Multiset ℕ) (f : ℕ → ℕ) (hf : ∀ j, 0 < f j) (p : ℕ) :
    signatureProduct s (fun j => 2 ^ (f j).factorization p) =
      2 ^ (signatureProduct s f).factorization p := by
  induction s using Multiset.induction_on with
  | empty => simp [signatureProduct]
  | cons j s ih =>
    rw [signatureProduct_cons,signatureProduct_cons]
    rw [ih,Nat.factorization_mul (hf j).ne' (signatureProduct_pos s f hf).ne',Finsupp.add_apply,pow_add]

theorem zero_not_fiberSizes {I : Type*} [Finite I] (r : I → ℝ) : 0 ∉ fiberSizes r := by
  classical
  let _ := Fintype.ofFinite (Color r)
  intro h
  obtain ⟨c,_,zero⟩ := Multiset.mem_map.mp h
  have witness : Nonempty (Fiber r c) := by
    obtain ⟨i,hi⟩ := c.property
    exact ⟨i,hi⟩
  exact (Nat.card_pos (α := Fiber r c)).ne' zero

/-- The abstract group of label-preserving signed permutations determines the
entire multiset of label multiplicities. -/
theorem fiberSizes_of_iso {I J : Type*} [Finite I] [Finite J] {r : I → ℝ} {s : J → ℝ}
    (e : signedGroup r ≃* signedGroup s) : fiberSizes r = fiberSizes s := by
  apply recover_counts _ probe probe_pos (fun _ _ => probe_low) (fun _ => probe_diag)
  · intro k _
    by_cases hk : 5 ≤ k
    · have test : probe k = homCount (Alt k) := funext fun j => by simp only [probe,if_pos hk]
      rw [test,← hom_product_formula,← hom_product_formula]
      exact Nat.card_congr (e.monoidHomCongrRightEquiv (M := Alt k))
    · have test : probe k = fun j => 2 ^ (squareCount j).factorization (testPrime k) :=
        funext fun j => by simp only [probe,if_neg hk]
      rw [test,valuation_product _ _ squareCount_pos,valuation_product _ _ squareCount_pos,
        ← square_product_formula,← square_product_formula]
      rw [Nat.card_congr (squareEquiv e)]
  · rw [Multiset.count_eq_zero_of_notMem (zero_not_fiberSizes r),
      Multiset.count_eq_zero_of_notMem (zero_not_fiberSizes s)]

end BoxAxes

namespace BoxAxes

/-- A complete classification, up to abstract group isomorphism, of the
ambient Euclidean symmetry groups of the boxes associated to positive integers. -/
theorem primeBox_iso_iff_signature (m n : ℕ) :
    Nonempty (symmetries (listRadii m.primeFactorsList) ≃* symmetries (listRadii n.primeFactorsList)) ↔
      primeSignature m = primeSignature n := by
  constructor
  · rintro ⟨e⟩
    let src := boxEquivSigned _ (positive_prime_radii m)
    let dst := boxEquivSigned _ (positive_prime_radii n)
    simpa only [prime_fiberSizes] using fiberSizes_of_iso ((src.symm.trans e).trans dst)
  · exact primeBox_iso_of_signature

end BoxAxes

namespace BoxAxes

abbrev Members (s : Multiset ℕ) := {v : ℕ // 0 < v ∧ primeSignature v = s}

/-- Removing the entire power of one prime erases its exponent from the
signature, even when a different prime has the same exponent. -/
lemma signature_ordCompl {v p : ℕ} (hp : p ∈ v.primeFactors) :
    primeSignature v = v.factorization p ::ₘ primeSignature (ordCompl[p] v) := by
  classical
  have rest : (ordCompl[p] v).primeFactors = v.primeFactors.erase p := by
    rw [← Nat.support_factorization,Nat.factorization_ordCompl,Finsupp.support_erase,Nat.support_factorization]
  have whole : v.primeFactors.val = p ::ₘ (v.primeFactors.erase p).val := by
    rw [Finset.erase_val,Multiset.cons_erase hp]
  unfold primeSignature
  rw [whole,Multiset.map_cons,rest,Nat.factorization_ordCompl]
  apply congrArg (Multiset.cons _)
  apply Multiset.map_congr rfl
  intro q hq
  change q ∈ v.primeFactors.erase p at hq
  exact (Finsupp.erase_ne (Finset.ne_of_mem_erase hq)).symm

lemma splitMember {s : Multiset ℕ} {e : ℕ} (v : Members (e ::ₘ s)) :
    ∃ a : ℕ × Members s, a.1.Prime ∧ v.val = a.1^e * a.2.val := by
  have he : e ∈ primeSignature v.val := by
    rw [v.property.2]
    exact Multiset.mem_cons_self _ _
  obtain ⟨p,hp,eq⟩ := Multiset.mem_map.mp he
  have rest : primeSignature (ordCompl[p] v.val) = s := by
    have h := (signature_ordCompl hp).symm.trans v.property.2
    simpa only [eq,Multiset.cons_inj_right] using h
  refine ⟨(p,⟨ordCompl[p] v.val,Nat.ordCompl_pos p v.property.1.ne',rest⟩),Nat.prime_of_mem_primeFactors hp,?_⟩
  change v.val = p^e * ordCompl[p] v.val
  exact (Nat.ordProj_mul_ordCompl_eq_self v.val p).symm.trans
    (congrArg (fun j : ℕ => p^j * ordCompl[p] v.val) eq)

noncomputable def dirichletWeight (σ : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-σ)

lemma weight_of_split {n p e w : ℕ} (h : n = p^e*w) (σ : ℝ) :
    dirichletWeight σ n = (p:ℝ)^(-((e:ℝ)*σ)) * dirichletWeight σ w := by
  rw [h]
  unfold dirichletWeight
  rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity)]
  ring_nf

/-- The Dirichlet series of a fixed exponent signature converges absolutely
whenever each of its exponents times the real argument exceeds one. -/
theorem summable_signature (s : Multiset ℕ) (σ : ℝ) (hσ : ∀ e ∈ s, 1 < (e:ℝ)*σ) :
    Summable (fun v : Members s => dirichletWeight σ v.val) := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    have one (v : Members 0) : v.val = 1 := by
      have h := v.property.2
      simpa [primeSignature,v.property.1.ne'] using h
    have : Subsingleton (Members 0) := ⟨fun x y => Subtype.ext ((one x).trans (one y).symm)⟩
    exact Summable.of_finite
  | cons e s ih =>
    have low : 1 < (e:ℝ)*σ := hσ e (Multiset.mem_cons_self _ _)
    have ps : Summable (fun p : ℕ => (p:ℝ)^(-((e:ℝ)*σ))) := Real.summable_nat_rpow.mpr (by linarith)
    have tail := ih (fun j hj => hσ j (Multiset.mem_cons_of_mem hj))
    let pick (v : Members (e ::ₘ s)) := Classical.choose (splitMember v)
    have fact (v : Members (e ::ₘ s)) : v.val = (pick v).1^e * (pick v).2.val :=
      (Classical.choose_spec (splitMember v)).2
    have inj : Function.Injective pick := by
      intro v w h
      apply Subtype.ext
      rw [fact v,fact w,h]
    have both := ps.mul_of_nonneg tail (fun _ => by positivity)
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply (both.comp_injective inj).congr
    intro v
    exact (weight_of_split (fact v) σ).symm

lemma signature_fresh_prime {p v e : ℕ} (hp : p.Prime) (hv : 0 < v) (he : 0 < e) (fresh : ¬ p ∣ v) :
    primeSignature (p^e*v) = e ::ₘ primeSignature v := by
  have hn : p^e*v ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hv.ne'
  have pe : (p^e*v).factorization p = e := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hv.ne',Finsupp.add_apply,
      hp.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd fresh,add_zero]
  have mem : p ∈ (p^e*v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _,hn⟩
  have cancel : ordCompl[p] (p^e*v) = v := by
    rw [pe,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [signature_ordCompl mem,cancel,pe]

theorem signature_realized (s : Multiset ℕ) (hs : ∀ e ∈ s, 0 < e) : Nonempty (Members s) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by decide,by simp [primeSignature]⟩
  | cons e s ih =>
    obtain ⟨v⟩ := ih fun j hj => hs j (Multiset.mem_cons_of_mem hj)
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (v.val+1)
    have fresh : ¬ p ∣ v.val := fun h => (not_le_of_gt hp) (Nat.le_of_dvd v.property.1 h)
    exact ⟨p^e*v.val,Nat.mul_pos (pow_pos hprime.pos _) v.property.1,
      (signature_fresh_prime hprime v.property.1 (hs e (Multiset.mem_cons_self _ _)) fresh).trans
        (congrArg (Multiset.cons e) v.property.2)⟩

noncomputable def weightFor (s : Multiset ℕ) (σ : ℝ) (v : ℕ) : ℝ :=
  if 0 < v ∧ primeSignature v = s then dirichletWeight σ v else 0

theorem summable_weightFor (s : Multiset ℕ) (σ : ℝ) (hσ : ∀ e ∈ s, 1 < (e:ℝ)*σ) :
    Summable (weightFor s σ) := by
  classical
  let A : Set ℕ := {n | 0 < n ∧ primeSignature n = s}
  have sub : Summable (fun v : A => dirichletWeight σ v.val) := summable_signature s σ hσ
  have whole : Summable (A.indicator (dirichletWeight σ)) := summable_subtype_iff_indicator.mp sub
  apply whole.congr
  intro n
  by_cases hn : 0 < n ∧ primeSignature n = s <;> simp [A,hn,weightFor]

theorem positive_signature_mass (s : Multiset ℕ) (σ : ℝ) (hs : ∀ e ∈ s, 0 < e)
    (hσ : ∀ e ∈ s, 1 < (e:ℝ)*σ) : 0 < ∑' v : ℕ, weightFor s σ v := by
  obtain ⟨v⟩ := signature_realized s hs
  apply (summable_weightFor s σ hσ).tsum_pos (fun n => ?_) v.val
  · rw [weightFor,if_pos v.property]
    exact Real.rpow_pos_of_pos (by exact_mod_cast v.property.1) _
  · unfold weightFor dirichletWeight
    split <;> positivity

/-- The larger exponents leave a positive convergence margin below 1/d.
This controls integers with large heavy part when counting a full signature. -/
theorem heavy_margin (s : Multiset ℕ) {d : ℕ} (hd : 0 < d) (hs : ∀ e ∈ s, d < e) :
    0 < ∑' v : ℕ, weightFor s (d:ℝ)⁻¹ v ∧
    ∃ σ : ℝ, 0 < σ ∧ σ < (d:ℝ)⁻¹ ∧ Summable (weightFor s σ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have bound (e : ℕ) (he : e ∈ s) : 1 < (e:ℝ)*(d:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,lt_div_iff₀ hd',one_mul]
    exact_mod_cast hs e he
  refine ⟨positive_signature_mass s _ (fun e he => hd.trans (hs e he)) bound,
    2/(2*(d:ℝ)+1),by positivity,?_,summable_weightFor s _ ?_⟩
  · rw [← one_div,div_lt_div_iff₀ (by positivity) hd']
    linarith
  · intro e he
    have step : (d:ℝ)+1 ≤ e := by exact_mod_cast Nat.succ_le_of_lt (hs e he)
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith

lemma weightFor_nonnegative (s : Multiset ℕ) (σ : ℝ) (v : ℕ) : 0 ≤ weightFor s σ v := by
  unfold weightFor dirichletWeight
  split <;> positivity

theorem dirichlet_tail_bound (s : Multiset ℕ) {α σ : ℝ} (hσ : ∀ e ∈ s, 1 < (e:ℝ)*σ)
    (hα : σ ≤ α) {B : ℕ} (hB : 0 < B) :
    (∑' v : ℕ, if B ≤ v then weightFor s α v else 0) ≤
      (B : ℝ)^(σ-α) * ∑' v : ℕ, weightFor s σ v := by
  have bd (v : ℕ) : (if B ≤ v then weightFor s α v else 0) ≤ (B : ℝ)^(σ-α) * weightFor s σ v := by
    by_cases h : B ≤ v
    · rw [if_pos h]
      by_cases hv : 0 < v ∧ primeSignature v = s
      · simp only [weightFor,if_pos hv,dirichletWeight]
        have pos : (0:ℝ) < v := by exact_mod_cast hv.1
        have dpos : (0:ℝ) < B := by exact_mod_cast hB
        calc
          (v:ℝ)^(-α) = (v:ℝ)^(σ-α) * (v:ℝ)^(-σ) := by
            rw [← Real.rpow_add pos]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos dpos (by exact_mod_cast h) (sub_nonpos.mpr hα))
            (Real.rpow_nonneg pos.le _)
      · simp [weightFor,hv]
    · simp only [if_neg h]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (weightFor_nonnegative _ _ _)
  have maj := (summable_weightFor s σ hσ).mul_left ((B:ℝ)^(σ-α))
  have small := Summable.of_nonneg_of_le (fun v : ℕ => ite_nonneg (weightFor_nonnegative s α v) le_rfl) bd maj
  simpa only [tsum_mul_left] using small.tsum_le_tsum bd maj

end BoxAxes
