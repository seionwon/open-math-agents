import Mathlib

/-! Recovering the distance-variable permutation of a symmetric Toeplitz permanent. -/
namespace ToeplitzOrbit
open Finset
open Equiv

def distance {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩

def hits {n : ℕ} (p : Perm (Fin n)) (j : Fin n) : ℕ :=
  ∑ i, if distance (p i) i = j then 1 else 0

private theorem single_fibre {n : ℕ} (a b i l : Fin n) :
    (∑ p : Perm (Fin n), if p a = b then 1 else 0 : ℕ) =
    ∑ p : Perm (Fin n), if p i = l then 1 else 0 := by
  let e : Perm (Fin n) ≃ Perm (Fin n) := {
    toFun := fun p => (swap a i).trans (p.trans (swap b l))
    invFun := fun p => (swap a i).trans (p.trans (swap b l))
    left_inv := by intro p; ext x; simp
    right_inv := by intro p; ext x; simp }
  apply Fintype.sum_equiv e
  intro p
  have h : (e p) i = l ↔ p a = b := by
    change (swap b l) (p ((swap a i) i)) = l ↔ _
    rw [swap_apply_right, swap_apply_eq_iff, swap_apply_right]
  simp_rw [h]

private theorem forward_count {n : ℕ} (j : Fin n) (hn : 0 < j.val) :
    (∑ i : Fin n, ∑ l : Fin n, if (l : ℕ) = i + j.val then 1 else 0 : ℕ) = n-j := by
  have inner (i : Fin n) : (∑ l : Fin n, if (l : ℕ) = i.val + j.val then 1 else 0 : ℕ) =
      if i.val + j.val < n then 1 else 0 := by
    by_cases h : i.val + j.val < n
    · let u : Fin n := ⟨i.val+j.val,h⟩
      have e (l : Fin n) : l.val = i.val+j.val ↔ l = u := by change l.val = u.val ↔ l = u; exact Fin.ext_iff.symm
      simp_rw [e]
      simp [h]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun l _ => if_neg (by have := l.isLt; omega)
  simp_rw [inner]
  let u : Fin n := ⟨n-j.val, by have := j.isLt; omega⟩
  have filt : (univ.filter fun i : Fin n => i.val + j.val < n) = Iio u := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    change _ ↔ i.val < n-j.val
    omega
  rw [Finset.sum_boole, filt, Fin.card_Iio]
  rfl

private theorem distance_count {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, ∑ l : Fin n, if distance l i = j then 1 else 0 : ℕ) =
      if j.val = 0 then n else 2*(n-j.val) := by
  by_cases zero : j.val = 0
  · have cond (i l : Fin n) : distance l i = j ↔ l = i := by
      simp only [Fin.ext_iff, distance]
      omega
    simp_rw [cond]
    simp [zero]
  · have cond (i l : Fin n) :
        (if distance l i = j then 1 else 0 : ℕ) =
          (if l.val = i.val+j.val then 1 else 0) + (if i.val = l.val+j.val then 1 else 0) := by
      simp only [Fin.ext_iff, distance]
      split_ifs <;> omega
    simp_rw [cond, Finset.sum_add_distrib]
    have fwd := forward_count j (Nat.pos_of_ne_zero zero)
    have rev : (∑ i : Fin n, ∑ l : Fin n, if i.val = l.val + j.val then 1 else 0 : ℕ) = n-j.val := by
      rw [Finset.sum_comm]
      exact fwd
    rw [fwd, rev, if_neg zero, two_mul]

/-- The first moment of a distance exponent counts all cells carrying that variable,
with the same positive multiplicity for every distance. -/
theorem aggregate_hits {n : ℕ} (a j : Fin n) :
    (∑ p : Perm (Fin n), hits p j) =
      (if j.val = 0 then n else 2*(n-j.val)) *
      (∑ p : Perm (Fin n), if p a = a then 1 else 0 : ℕ) := by
  let c := ∑ p : Perm (Fin n), if p a = a then 1 else 0
  have fibre (i l : Fin n) :
      (∑ p : Perm (Fin n), if p i = l then 1 else 0 : ℕ) = c := (single_fibre a a i l).symm
  have resolve (p : Perm (Fin n)) (i : Fin n) :
      (if distance (p i) i = j then 1 else 0 : ℕ) =
        ∑ l, (if distance l i = j then 1 else 0) * (if p i = l then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  change (∑ p : Perm (Fin n), ∑ i, if distance (p i) i = j then 1 else 0) = _ * c
  simp_rw [resolve]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin n, ∑ l : Fin n, (if distance l i = j then 1 else 0) * c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fibre]
    _ = _ := by
      simp_rw [← Finset.sum_mul]
      rw [distance_count]

theorem aggregate_positive {n : ℕ} (a : Fin n) :
    0 < (∑ p : Perm (Fin n), if p a = a then 1 else 0 : ℕ) := by
  have h := Finset.single_le_sum (s := (univ : Finset (Perm (Fin n))))
    (f := fun (p : Perm (Fin n)) => if p a = a then (1 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ (Equiv.refl (Fin n)))
  simpa using h

private theorem hit_exists {n : ℕ} (t : Perm (Fin n)) (j : Fin n) :
    0 < hits t j ↔ ∃ i, distance (t i) i = j := by
  simp [hits, Finset.sum_boole, Finset.card_pos, Finset.Nonempty]

/-- The symbolic exponent profiles of all permutation monomials distinguish every
arrangement of the distance variables from order three onward. -/
theorem profile_rigid {n : ℕ} (hn : 3 ≤ n) (g : Perm (Fin n))
    (e : Perm (Perm (Fin n))) (pres : ∀ p j, hits p j = hits (e p) (g j)) :
    ∀ j, g j = j := by
  let o : Fin n := ⟨0, by omega⟩
  let z : Fin n := ⟨n-1, by omega⟩
  have ov : o.val = 0 := rfl
  have zv : z.val = n-1 := rfl
  have oz : o ≠ z := fun h => by have := congrArg Fin.val h; omega
  have mult (j : Fin n) :
      (if j.val = 0 then n else 2*(n-j.val)) =
      (if (g j).val = 0 then n else 2*(n-(g j).val)) := by
    have eq := Fintype.sum_equiv e (fun p => hits p j) (fun p => hits p (g j))
      (fun p => pres p j)
    rw [aggregate_hits o j, aggregate_hits o (g j)] at eq
    exact Nat.eq_of_mul_eq_mul_right (aggregate_positive o) eq
  have branch (j : Fin n) : g j = j ∨
      (j.val = 0 ∧ 2*(g j).val = n) ∨ ((g j).val = 0 ∧ 2*j.val = n) := by
    have m := mult j
    have hj := j.isLt
    have hg := (g j).isLt
    by_cases j0 : j.val = 0 <;> by_cases g0 : (g j).val = 0 <;> simp [j0, g0] at m ⊢
    all_goals first | exact Or.inl (Fin.ext (by omega)) | omega
  have gz : g z = z := by
    rcases branch z with yes | h | h
    · exact yes
    · omega
    · omega
  have go : g o = o := by
    by_contra ne
    let u := g o
    have uv : 2*u.val = n := by
      rcases branch o with yes | h | h
      · contradiction
      · exact h.2
      · omega
    have uz : u ≠ z := fun same => by have := congrArg Fin.val same; omega
    let p := swap o z
    have endpoints (x y : Fin n) :
        distance y x = z ↔ (x = o ∧ y = z) ∨ (x = z ∧ y = o) := by
      have hx := x.isLt
      have hy := y.isLt
      simp only [Fin.ext_iff, distance, ov, zv]
      omega
    have support (x : Fin n) : distance (p x) x = o ∨ distance (p x) x = z := by
      by_cases h0 : x = o
      · subst x
        right
        exact (endpoints _ _).mpr (Or.inl ⟨rfl, swap_apply_left _ _⟩)
      by_cases h1 : x = z
      · subst x
        right
        exact (endpoints _ _).mpr (Or.inr ⟨rfl, swap_apply_right _ _⟩)
      left
      change distance ((swap o z) x) x = o
      rw [swap_apply_of_ne_of_ne h0 h1]
      exact Fin.ext (by simp [distance, ov])
    have fp : (univ.filter fun x => distance (p x) x = z) = {o,z} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        exact (endpoints x (p x)).mp hx |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      · rintro (rfl | rfl)
        · exact (endpoints _ _).mpr (Or.inl ⟨rfl,swap_apply_left _ _⟩)
        · exact (endpoints _ _).mpr (Or.inr ⟨rfl,swap_apply_right _ _⟩)
    let t := e p
    have same : hits t z = hits p z := by simpa only [gz] using (pres p z).symm
    have ft : (univ.filter fun x => distance (t x) x = z) = {o,z} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain h | h := (endpoints x (t x)).mp (mem_filter.mp hx).2
        · simp [h.1]
        · simp [h.1]
      · unfold hits at same
        simp only [Finset.sum_boole, Nat.cast_id, fp] at same
        exact same.ge
    have txz : t z = o := by
      have hz : z ∈ univ.filter (fun x => distance (t x) x = z) := by rw [ft]; simp
      rcases (endpoints z (t z)).mp (mem_filter.mp hz).2 with h | h
      · exact (oz h.1.symm).elim
      · exact h.2
    let j := g.symm (distance (t u) u)
    have gj : g j = distance (t u) u := g.apply_symm_apply _
    have posT := (hit_exists t (g j)).mpr ⟨u,gj.symm⟩
    have posP : 0 < hits p j := (pres p j).symm ▸ posT
    obtain ⟨w, hw⟩ := (hit_exists p j).mp posP
    have du : distance (t u) u = u := by
      rcases support w with h | h
      · have jo : j = o := hw.symm.trans h
        rw [← gj, jo]
      · have jz : j = z := hw.symm.trans h
        have dz : distance (t u) u = z := gj.symm.trans (jz ▸ gz)
        rcases (endpoints u (t u)).mp dz with same | same
        · have := congrArg Fin.val same.1
          omega
        · exact (uz same.1).elim
    have tu : t u = o := by
      have h := congrArg Fin.val du
      change (t u).val - u.val + (u.val - (t u).val) = u.val at h
      have ht := (t u).isLt
      exact Fin.ext (by omega)
    exact uz (t.injective (tu.trans txz.symm))
  intro j
  rcases branch j with h | h | h
  · exact h
  · have eq : j = o := Fin.ext (h.1.trans ov.symm)
    simpa [eq] using go
  · have eq : g j = o := Fin.ext (h.1.trans ov.symm)
    have jo := g.injective (eq.trans go.symm)
    simpa [jo] using go

/-- One monomial in the permanent expansion with prime distance labels. -/
def term {n : ℕ} (f : Fin n → ℕ) (s p : Perm (Fin n)) : ℕ :=
  ∏ i, f (s (distance (p i) i))

theorem term_exponent {n : ℕ} (f : Fin n → ℕ) (hp : ∀ i, Nat.Prime (f i))
    (fi : Function.Injective f) (s p : Perm (Fin n)) (j : Fin n) :
    (term f s p).factorization (f (s j)) = hits p j := by
  unfold term hits
  rw [Nat.factorization_prod_apply (fun i _ => (hp _).ne_zero)]
  apply sum_congr rfl
  intro i _
  rw [(hp _).factorization, Finsupp.single_apply]
  by_cases eq : distance (p i) i = j
  · simp [eq]
  · have diff : f (s (distance (p i) i)) ≠ f (s j) := fun h => eq (s.injective (fi h))
    simp [eq, diff]

/-- Prime factorization converts equality of monomial values into equality of
distance exponent profiles. -/
theorem prime_term_rigid {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℕ)
    (hp : ∀ i, Nat.Prime (f i)) (fi : Function.Injective f)
    (s t : Perm (Fin n)) (e : Perm (Perm (Fin n)))
    (he : ∀ p, term f s p = term f t (e p)) : s = t := by
  let g := s.trans t.symm
  have tg (j : Fin n) : t (g j) = s j := t.apply_symm_apply _
  have profile (p : Perm (Fin n)) (j : Fin n) : hits p j = hits (e p) (g j) := by
    rw [← term_exponent f hp fi s p j, ← term_exponent f hp fi t (e p) (g j), tg, he]
  have rigid := profile_rigid hn g e profile
  apply Equiv.ext
  intro j
  exact (tg j).symm.trans (congrArg t (rigid j))

/-- The entire multiset of products determines the assignment of distinct primes. -/
theorem prime_histogram_rigid {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℕ)
    (hp : ∀ i, Nat.Prime (f i)) (fi : Function.Injective f) (s t : Perm (Fin n))
    (h : ∀ w : ℕ, (univ.filter (fun p => term f s p = w)).card =
      (univ.filter (fun p => term f t p = w)).card) : s = t := by
  classical
  have fibers (w : ℕ) : {p // term f s p = w} ≃ {p // term f t p = w} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h w)
  exact prime_term_rigid hn f hp fi s t (Equiv.ofFiberEquiv fibers)
    (fun p => (Equiv.ofFiberEquiv_map fibers p).symm)

end ToeplitzOrbit


/-! A single sufficiently high power sum recovers a bounded multiset of positive integers. -/
namespace PowerMomentBound
open Finset

private theorem pow_gap (L m : ℕ) :
    L^m * (L+m) ≤ L * (L+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mul_le_mul_right (L+1) ih
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (L^m * (L+m))*(L+1) := by nlinarith only [Nat.zero_le (L^m * m)]
      _ ≤ _ := by simpa [Nat.mul_assoc] using h

private theorem dominates (L m K : ℕ) (hm : 0 < m) (large : K * (L+1) ≤ m) :
    K * L^m < (L+1)^m := by
  by_cases zero : L = 0
  · simp [zero, Nat.ne_of_gt hm]
  have hL : 0 < L := Nat.pos_of_ne_zero zero
  have scale : K*L < L+m := by
    rw [Nat.mul_add, Nat.mul_one] at large
    omega
  have h := Nat.mul_lt_mul_of_pos_left scale (show 0 < L^m from Nat.pow_pos hL)
  have bound := lt_of_lt_of_le h (pow_gap L m)
  have h' : L * (K*L^m) < L * (L+1)^m := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound
  exact Nat.lt_of_mul_lt_mul_left h'

private theorem equal_digits {a b P x y : ℕ} (hx : x < P) (hy : y < P)
    (eq : a*P+x = b*P+y) : a=b ∧ x=y := by
  have same : a=b := by
    by_contra ng
    rcases lt_or_gt_of_ne ng with h | h
    · have le := Nat.mul_le_mul_right P (show a+1≤b from h)
      rw [Nat.add_mul, one_mul] at le
      omega
    · have le := Nat.mul_le_mul_right P (show b+1≤a from h)
      rw [Nat.add_mul, one_mul] at le
      omega
  exact ⟨same, by subst b; omega⟩

/-- From equal m-th power sums on a common finite index set and m >= K*B,
the two input lists have equal positive-value multiplicities. Here K is the
number of indices and B an upper bound for every input value. -/
theorem recover {I : Type*} [Fintype I] (m B : ℕ) (hm : 0 < m)
    (large : Fintype.card I * B ≤ m) (f g : I → ℕ)
    (hf : ∀ i, f i ≤ B) (hg : ∀ i, g i ≤ B)
    (eq : (∑ i, (f i)^m) = ∑ i, (g i)^m) :
    ∀ w : ℕ, 0 < w →
      (univ.filter (fun i => f i = w)).card = (univ.filter (fun i => g i = w)).card := by
  classical
  induction B generalizing f g with
  | zero =>
    intro w hw
    have nof (i : I) : f i ≠ w := by have := hf i; omega
    have nog (i : I) : g i ≠ w := by have := hg i; omega
    simp [nof,nog]
  | succ L ih =>
    let clip (h : I → ℕ) (i : I) := if h i = L+1 then 0 else h i
    have lim (h : I → ℕ) (bound : ∀ i, h i ≤ L+1) (i : I) : clip h i ≤ L := by
      have := bound i
      simp only [clip]
      split_ifs <;> omega
    have split (h : I → ℕ) : (∑ i, (h i)^m) =
        (univ.filter (fun i => h i = L+1)).card * (L+1)^m + ∑ i, (clip h i)^m := by
      rw [Finset.card_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : h i = L+1 <;> simp [clip,hi, Nat.ne_of_gt hm]
    have rem (h : I → ℕ) (bound : ∀ i, h i ≤ L+1) : (∑ i, (clip h i)^m) < (L+1)^m := by
      have le := univ.sum_le_card_nsmul (fun i => (clip h i)^m) (L^m)
        (fun i _ => Nat.pow_le_pow_left (lim h bound i) m)
      exact lt_of_le_of_lt (by simpa using le) (dominates L m (Fintype.card I) hm large)
    have digits := equal_digits (rem f hf) (rem g hg) ((split f).symm.trans (eq.trans (split g)))
    have smaller : Fintype.card I * L ≤ m := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans large
    have other := ih smaller (clip f) (clip g) (lim f hf) (lim g hg) digits.2
    intro w hw
    by_cases top : w = L+1
    · exact top ▸ digits.1
    · have same (h : I → ℕ) : (univ.filter (fun i => clip h i = w)) = univ.filter (fun i => h i = w) := by
        ext i
        by_cases e : h i = L+1 <;> simp [clip, e, (Nat.ne_of_gt hw).symm, Ne.symm top]
      simpa only [same] using other w hw

end PowerMomentBound

namespace ToeplitzOrbit
open Finset Equiv

/-- All sufficiently large common powers separate every ordering of any fixed
distinct positive primes. The explicit threshold uses the maximum allowed label. -/
theorem prime_powers_injective {n : ℕ} (hn : 3 ≤ n) (q : Fin n → ℕ)
    (hp : ∀ i, Nat.Prime (q i)) (hi : Function.Injective q)
    (upper : ℕ) (hu : ∀ i, q i ≤ upper) (m : ℕ) (hm : 0 < m)
    (large : n.factorial * upper^n ≤ m) :
    Function.Injective (fun s : Perm (Fin n) =>
      (Matrix.of (fun i j : Fin n => (q (s (distance i j)))^m)).permanent) := by
  intro s t he
  have bound (a p : Perm (Fin n)) : term q a p ≤ upper^n := by
    unfold term
    have e := Finset.prod_le_prod (s := (univ : Finset (Fin n))) (f := fun i => q (a (distance (p i) i)))
      (g := fun _ => upper) (fun i _ => Nat.zero_le _) (fun i _ => hu _)
    simpa using e
  have nonzero (a p : Perm (Fin n)) : term q a p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (hp _).ne_zero
  have equality : (∑ p, (term q s p)^m) = ∑ p, (term q t p)^m := by
    simpa only [Matrix.permanent, Matrix.of_apply, term, Finset.prod_pow] using he
  have cardbound : Fintype.card (Perm (Fin n)) * upper^n ≤ m := by
    simpa [Fintype.card_perm] using large
  have recover := PowerMomentBound.recover m (upper^n) hm cardbound (term q s) (term q t)
    (bound s) (bound t) equality
  apply prime_histogram_rigid hn q hp hi s t
  intro w
  by_cases hz : w = 0
  · subst w
    simp [nonzero]
  · exact recover w (Nat.pos_of_ne_zero hz)

/-- Distinct primes alone do not ensure first-power numerical injectivity. -/
theorem nonconsecutive_prime_collision :
    let m (row : Fin 4 → ℕ) := (Matrix.of (fun i j => row (distance i j))).permanent
    m ![2, 7, 11, 13] = 82689 ∧ m ![13, 2, 7, 11] = 82689 := by
  decide +kernel

end ToeplitzOrbit
