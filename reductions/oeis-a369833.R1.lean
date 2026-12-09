import OMAStatements.S_oeis_a369833

/-! Prime Toeplitz permanents, orbit rigidity and the strict tail crossings that remain. -/
-- Credit: @seionwon
namespace OMA.R_oeis_a369833_R1
open Finset Equiv PowerSeries OMA.S_oeis_a369833

/-- The multiset of permutation-product terms determines the distance assignment. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ s t : Perm (Fin n),
    let value (a p : Perm (Fin n)) := ∏ i, ((toeplitz a) (p i) i).natAbs
    (∀ w : ℕ, (univ.filter (fun p => value s p = w)).card =
      (univ.filter (fun p => value t p = w)).card) → s = t

/-- Only crossing term distributions at orders at least five remain.
For each threshold, count product terms at least that large. The two finite
sums are the areas where one count strictly exceeds the other. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ s t : Perm (Fin n),
    let value (a p : Perm (Fin n)) := ∏ i, ((toeplitz a) (p i) i).natAbs
    let B := max (univ.sup (value s)) (univ.sup (value t))
    let tail (a : Perm (Fin n)) (v : ℕ) := (univ.filter (fun p => v ≤ value a p)).card
    (∃ v ∈ range (B+1), tail s v < tail t v) →
    (∃ v ∈ range (B+1), tail t v < tail s v) →
    (∑ v ∈ range (B+1), (tail s v - tail t v)) ≠
      ∑ v ∈ range (B+1), (tail t v - tail s v)

/-- The structural hypothesis is proved here. -/
theorem histogram_determines_order : H1 := by
  classical
  intro n nLarge s0 t0
  dsimp only
  intro h0
  let distance (i j : Fin n) : Fin n :=
    ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩

  let hits (p : Perm (Fin n)) (j : Fin n) : ℕ :=
    ∑ i, if distance (p i) i = j then 1 else 0

  have single_fibre (a b i l : Fin n) :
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

  have forward_count (j : Fin n) (hn : 0 < j.val) :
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

  have distance_count (j : Fin n) :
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

  /- The first moment of a distance exponent counts all cells carrying that variable,
  with the same positive multiplicity for every distance. -/
  have aggregate_hits (a j : Fin n) :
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

  have aggregate_positive (a : Fin n) :
      0 < (∑ p : Perm (Fin n), if p a = a then 1 else 0 : ℕ) := by
    have h := Finset.single_le_sum (s := (univ : Finset (Perm (Fin n))))
      (f := fun (p : Perm (Fin n)) => if p a = a then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (Equiv.refl (Fin n)))
    simpa using h

  have hit_exists (t : Perm (Fin n)) (j : Fin n) :
      0 < hits t j ↔ ∃ i, distance (t i) i = j := by
    simp [hits, Finset.sum_boole, Finset.card_pos, Finset.Nonempty]

  /- The symbolic exponent profiles of all permutation monomials distinguish every
  arrangement of the distance variables from order three onward. -/
  have profile_rigid (hn : 3 ≤ n) (g : Perm (Fin n))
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

  /- One monomial in the permanent expansion with prime distance labels. -/
  let term (f : Fin n → ℕ) (s p : Perm (Fin n)) : ℕ :=
    ∏ i, f (s (distance (p i) i))

  have term_exponent (f : Fin n → ℕ) (hp : ∀ i, Nat.Prime (f i))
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

  /- Prime factorization converts equality of monomial values into equality of
  distance exponent profiles. -/
  have prime_term_rigid (hn : 3 ≤ n) (f : Fin n → ℕ)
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

  /- The entire multiset of products determines the assignment of distinct primes. -/
  have prime_histogram_rigid (hn : 3 ≤ n) (f : Fin n → ℕ)
      (hp : ∀ i, Nat.Prime (f i)) (fi : Function.Injective f) (s t : Perm (Fin n))
      (h : ∀ w : ℕ, (univ.filter (fun p => term f s p = w)).card =
        (univ.filter (fun p => term f t p = w)).card) : s = t := by
    classical
    have fibers (w : ℕ) : {p // term f s p = w} ≃ {p // term f t p = w} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h w)
    exact prime_term_rigid hn f hp fi s t (Equiv.ofFiberEquiv fibers)
      (fun p => (Equiv.ofFiberEquiv_map fibers p).symm)
  let f0 (i : Fin n) := Nat.nth Nat.Prime i.val
  have pinj : Function.Injective f0 := fun _ _ ee =>
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime ee)
  exact prime_histogram_rigid nLarge f0 (fun i => Nat.prime_nth_prime i.val) pinj s0 t0 h0

private theorem tail_collision {I : Type*} [Fintype I] (bound : ℕ) (F G : I → ℕ)
    (hF : ∀ i, F i ≤ bound) (hG : ∀ i, G i ≤ bound) (e : (∑ i, F i) = ∑ i, G i) :
    let tail (h : I → ℕ) (v : ℕ) := (univ.filter fun i => v ≤ h i).card
    (∀ w, (univ.filter fun i => F i = w).card = (univ.filter fun i => G i = w).card) ∨
    ((∃ v ∈ range (bound+1), tail F v < tail G v) ∧
     (∃ v ∈ range (bound+1), tail G v < tail F v) ∧
     (∑ v ∈ range (bound+1), (tail F v - tail G v)) =
       ∑ v ∈ range (bound+1), (tail G v - tail F v)) := by
  classical
  let above (f : I → ℕ) (v : ℕ) := (univ.filter fun i => v ≤ f i).card
  let exactCount (f : I → ℕ) (v : ℕ) := (univ.filter fun i => f i = v).card
  have step (f : I → ℕ) (v : ℕ) :
      above f v = exactCount f v + above f (v+1) := by
    simp only [above, exactCount, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega

  have tail_sum (B : ℕ) (f : I → ℕ) (hf : ∀ i, f i ≤ B) :
      (∑ v ∈ range (B+1), above f v) = (∑ i, f i) + Fintype.card I := by
    have cells (i : I) : (range (B+1)).filter (fun v => v ≤ f i) = range (f i+1) := by
      ext x
      simp only [mem_filter, mem_range]; have := hf i; omega
    simp only [above, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole, cells, Finset.card_range, Nat.cast_id]
    simp [Finset.sum_add_distrib]

  /- An exact arithmetic obstruction to equality of finite sums. In the residual
  case the tail-count curves cross in both directions, and the two excess areas agree. -/
  have collision (B : ℕ) (f g : I → ℕ)
      (hf : ∀ i, f i ≤ B) (hg : ∀ i, g i ≤ B) (h : (∑ i, f i) = ∑ i, g i) :
      (∀ w, exactCount f w = exactCount g w) ∨
      ((∃ v ∈ range (B+1), above f v < above g v) ∧
       (∃ v ∈ range (B+1), above g v < above f v) ∧
       (∑ v ∈ range (B+1), (above f v - above g v)) =
         ∑ v ∈ range (B+1), (above g v - above f v)) := by
    have sumEq : (∑ v ∈ range (B+1), above f v) = ∑ v ∈ range (B+1), above g v := by
      rw [tail_sum _ f hf, tail_sum _ g hg, h]
    by_cases all : ∀ v ∈ range (B+1), above f v = above g v
    · left
      have entire (v : ℕ) : above f v = above g v := by
        by_cases inside : v ∈ range (B+1)
        · exact all v inside
        · have large := Nat.le_of_not_gt (show ¬v < B+1 from fun h => inside (mem_range.mpr h))
          have nof (i : I) : ¬v ≤ f i := by have := hf i; omega
          have nog (i : I) : ¬v ≤ g i := by have := hg i; omega
          simp [above, nof, nog]
      intro w
      have a := step f w
      have b := step g w
      rw [entire w,entire (w+1)] at a
      omega
    · right
      push Not at all
      obtain ⟨v, hv, ne⟩ := all
      have strict (a b : ℕ → ℕ) (sums : (∑ i ∈ range (B+1), a i) = ∑ i ∈ range (B+1), b i)
          (diff : a v ≠ b v) : ∃ i ∈ range (B+1), a i < b i := by
        by_contra! hn
        have less := Finset.sum_lt_sum hn ⟨v, hv, lt_of_le_of_ne (hn v hv) diff.symm⟩
        omega
      refine ⟨strict _ _ sumEq ne, strict _ _ sumEq.symm ne.symm, ?_⟩
      have eq : (∑ i ∈ range (B+1), (above f i + (above g i - above f i))) =
          ∑ i ∈ range (B+1), (above g i + (above f i - above g i)) := by
        apply sum_congr rfl
        intro i _
        omega
      simp only [Finset.sum_add_distrib] at eq
      rw [sumEq] at eq
      omega
  exact collision bound F G hF hG e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem small (n : ℕ) (hn : n ≤ 4) : a n = if n = 2 then 1 else n.factorial := by
  let num (j : ℕ) : ℤ := if j=0 then 2 else if j=1 then 3 else if j=2 then 5 else 7
  let M {m : ℕ} (s : Perm (Fin m)) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    num (s ⟨i.val-j.val+(j.val-i.val), by have := i.isLt; have := j.isLt; omega⟩).val
  have agree (s : Perm (Fin n)) : toeplitz s = M s := by
    ext i j
    let u : Fin n := ⟨i.val-j.val+(j.val-i.val), by have := i.isLt; have := j.isLt; omega⟩
    change (Nat.nth Nat.Prime (s u).val : ℤ) = num (s u).val
    have lim : (s u).val ≤ 3 := by have := (s u).isLt; omega
    interval_cases h : (s u).val <;> simp [num, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  have convert' : a n = (univ.image (fun s : Perm (Fin n) => (M s).permanent)).card := by
    unfold a
    apply congrArg Finset.card
    exact image_congr fun s _ => congrArg Matrix.permanent (agree s)
  rw [convert']
  dsimp only [M, num]
  interval_cases n <;> decide +kernel +revert

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369833.main := by
  classical
  intro symmetry area
  have inj (n : ℕ) (hn : 5 ≤ n) :
      Function.Injective (fun s : Perm (Fin n) => (toeplitz s).permanent) := by
    intro s t eq
    let value (a p : Perm (Fin n)) := ∏ i, ((toeplitz a) (p i) i).natAbs
    let B := max (univ.sup (value s)) (univ.sup (value t))
    have hsum (a : Perm (Fin n)) : ((∑ p, value a p : ℕ) : ℤ) = (toeplitz a).permanent := by
      simp [value, Matrix.permanent, toeplitz, Matrix.of_apply]
    have e : (∑ p, value s p) = ∑ p, value t p := by
      exact_mod_cast ((hsum s).trans (eq.trans (hsum t).symm))
    have hs (p : Perm (Fin n)) : value s p ≤ B :=
      (Finset.le_sup (f := value s) (mem_univ p)).trans (le_max_left _ _)
    have ht (p : Perm (Fin n)) : value t p ≤ B :=
      (Finset.le_sup (f := value t) (mem_univ p)).trans (le_max_right _ _)
    rcases tail_collision B (value s) (value t) hs ht e with all | ⟨neg,pos,areas⟩
    · exact symmetry n (by omega) s t all
    · exact (area n hn s t neg pos areas).elim
  have seq (n : ℕ) : a n = if n=2 then 1 else n.factorial := by
    by_cases hn : 5 ≤ n
    · have ne : n ≠ 2 := by omega
      simp only [if_neg ne]
      unfold a
      rw [card_image_of_injective _ (inj n hn), card_univ, Fintype.card_perm, Fintype.card_fin]
    · exact small n (by omega)
  have series : (2 : PowerSeries ℚ) * (mk fun n => (a n : ℚ)/(n.factorial : ℚ)) =
      2 * (mk 1 : PowerSeries ℚ) - X^2 := by
    ext n
    have c2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
    rw [c2]
    simp only [map_sub, coeff_C_mul, coeff_mk, coeff_X_pow, Pi.one_apply]
    by_cases hn : n = 2
    · subst n
      norm_num [seq, Nat.factorial]
    · simp [seq, hn, Nat.factorial_ne_zero]
  rw [series, sub_mul, mul_assoc, mk_one_mul_one_sub_eq_one]
  ring

end OMA.R_oeis_a369833_R1
