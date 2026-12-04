import OMAReductions.R_mo_294407_R1
import Mathlib

-- Credit: @seionwon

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

namespace OMA.S_mo_294407.BoxAxes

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

end OMA.S_mo_294407.BoxAxes

namespace OMA.S_mo_294407.BoxAxes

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

end OMA.S_mo_294407.BoxAxes

theorem OMA.solution : OMA.R_mo_294407_R1.H1 := by
  intro n
  have hr (i : OMA.S_mo_294407.Axes n) : 0 < OMA.S_mo_294407.radii n i := by
    have h := (Nat.prime_of_mem_primeFactorsList (n.primeFactorsList.get_mem i)).pos
    unfold OMA.S_mo_294407.radii
    exact div_pos (by exact_mod_cast h) (by norm_num)
  exact ⟨OMA.S_mo_294407.BoxAxes.boxEquivSigned _ hr⟩
