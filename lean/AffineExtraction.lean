import Mathlib

/-! Affine subset-sum extraction using the binary residue tree. -/
namespace Erdos963Certificates

open Finset

def AffineOn (f : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ U V : Finset ℕ, U ⊆ S → V ⊆ S → U.card = V.card →
    (∑ i ∈ U, f i) = ∑ i ∈ V, f i → U = V

private theorem affine_singleton (f : ℕ → ℕ) (i : ℕ) : AffineOn f {i} := by
  intro U V hu hv hc _
  rcases Finset.subset_singleton_iff.mp hu with h | h <;>
    rcases Finset.subset_singleton_iff.mp hv with j | j <;> simp_all

private theorem class_sum (f : ℕ → ℕ) (b : ℕ) (T : Finset ℕ)
    (h : ∀ i ∈ T, f i % 2 = b) :
    (∑ i ∈ T, f i) = 2 * (∑ i ∈ T, f i / 2) + T.card * b := by
  calc
    _ = ∑ i ∈ T, (2 * (f i / 2) + b) := Finset.sum_congr rfl fun i hi => by
      have := h i hi
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

private theorem affine_lift (f : ℕ → ℕ) (b : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, f i % 2 = b) (ha : AffineOn (fun i => f i / 2) S) :
    AffineOn f S := by
  intro U V hU hV hc hs
  have h1 := class_sum f b U (fun i hi => h i (hU hi))
  have h2 := class_sum f b V (fun i hi => h i (hV hi))
  rw [hc] at h1
  apply ha U V hU hV hc
  dsimp
  omega

private theorem affine_insert (f : ℕ → ℕ) (b y : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, f i % 2 = b) (hy : f y % 2 ≠ b)
    (ha : AffineOn (fun i => f i / 2) S) :
    AffineOn f (insert y S) := by
  have lift := affine_lift f b S h ha
  have eraseSubset (U : Finset ℕ) (hU : U ⊆ insert y S) : U.erase y ⊆ S := by
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    exact (Finset.mem_insert.mp (hU hmem)).resolve_left hne
  have subset (U : Finset ℕ) (hU : U ⊆ insert y S) (hyU : y ∉ U) : U ⊆ S := by
    simpa [Finset.erase_eq_of_notMem hyU] using eraseSubset U hU
  have different (U V : Finset ℕ) (hU : U ⊆ insert y S) (hV : V ⊆ insert y S)
      (hyU : y ∈ U) (hyV : y ∉ V) (hc : U.card = V.card)
      (hs : (∑ i ∈ U, f i) = ∑ i ∈ V, f i) : False := by
    have hu := class_sum f b (U.erase y) (fun i hi => h i (eraseSubset U hU hi))
    have hv := class_sum f b V (fun i hi => h i (subset V hV hyV hi))
    have hc' := Finset.card_erase_add_one hyU
    have hs' := Finset.sum_erase_add U f hyU
    have hb : b ≤ 1 := by
      by_contra! hn
      have : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := this
      have := h i (subset V hV hyV hi)
      omega
    interval_cases b <;> simp at hu hv hy <;> omega
  intro U V hU hV hc hs
  by_cases hyU : y ∈ U
  · by_cases hyV : y ∈ V
    · have eu := Finset.sum_erase_add U f hyU
      have ev := Finset.sum_erase_add V f hyV
      have cu := Finset.card_erase_add_one hyU
      have cv := Finset.card_erase_add_one hyV
      have e := lift (U.erase y) (V.erase y) (eraseSubset U hU) (eraseSubset V hV)
        (by omega) (by omega)
      simpa [Finset.insert_erase hyU, Finset.insert_erase hyV] using congrArg (insert y) e
    · exact (different U V hU hV hyU hyV hc hs).elim
  · by_cases hyV : y ∈ V
    · exact (different V U hV hU hyV hyU hc.symm hs.symm).elim
    · exact lift U V (subset U hU hyU) (subset V hV hyV) hc hs

private theorem affine_bounded (n : ℕ) :
    ∀ (k : ℕ) (f : ℕ → ℕ) (P : Finset ℕ), (∀ i ∈ P, f i ≤ n) →
      Set.InjOn f P → 2 ^ k ≤ P.card →
      ∃ S ⊆ P, S.card = k + 1 ∧ AffineOn f S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k f P hmax hinj hcard
    cases k with
    | zero =>
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by simpa using hcard)
      exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, affine_singleton f i⟩
    | succ k =>
      have htwo : 1 < P.card := by
        have positive : 0 < 2 ^ k := pow_pos (by decide) _
        rw [pow_succ] at hcard
        omega
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp htwo
      have hdiff : f i ≠ f j := fun h => hne (hinj hi hj h)
      have hn : 0 < n := by
        have := hmax i hi
        have := hmax j hj
        omega
      let E := P.filter fun x => f x % 2 = 0
      let O := P.filter fun x => f x % 2 ≠ 0
      have hp : E.card + O.card = P.card := Finset.card_filter_add_card_filter_not _
      have chooseClass :
          ∃ (b : ℕ) (C D : Finset ℕ), C ⊆ P ∧ D ⊆ P ∧ D.card ≤ C.card ∧
            C.card + D.card = P.card ∧ (∀ x ∈ C, f x % 2 = b) ∧
            (∀ x ∈ D, f x % 2 ≠ b) := by
        by_cases h : O.card ≤ E.card
        · exact ⟨0, E, O, Finset.filter_subset _ _, Finset.filter_subset _ _, h, hp,
            fun _ hx => (Finset.mem_filter.mp hx).2, fun _ hx => (Finset.mem_filter.mp hx).2⟩
        · refine ⟨1, O, E, Finset.filter_subset _ _, Finset.filter_subset _ _, by omega,
            by omega, ?_, ?_⟩
          · intro x hx
            have := (Finset.mem_filter.mp (show x ∈ O from hx)).2
            omega
          · intro x hx
            have := (Finset.mem_filter.mp (show x ∈ E from hx)).2
            omega
      obtain ⟨b, C, D, hC, hD, hmajor, hsum, hcb, hdb⟩ := chooseClass
      have hsmall : n / 2 < n := by omega
      have hbound (x : ℕ) (hx : x ∈ C) : f x / 2 ≤ n / 2 := by
        have := hmax x (hC hx)
        omega
      have hj : Set.InjOn (fun x => f x / 2) C := by
        intro x hx z hz he
        have h1 := hcb x hx
        have h2 := hcb z hz
        exact hinj (hC hx) (hC hz) (by dsimp at he; omega)
      by_cases hnon : D.Nonempty
      · obtain ⟨y, hy⟩ := hnon
        have hsize : 2 ^ k ≤ C.card := by rw [pow_succ] at hcard; omega
        obtain ⟨S, hS, hlen, hsep⟩ := ih (n / 2) hsmall k _ C hbound hj hsize
        have hyS : y ∉ S := fun hyS => hdb y hy (hcb y (hS hyS))
        refine ⟨insert y S, Finset.insert_subset (hD hy) (hS.trans hC), ?_,
          affine_insert f b y S (fun x hx => hcb x (hS hx)) (hdb y hy) hsep⟩
        rw [Finset.card_insert_of_notMem hyS, hlen]
      · have hzero : D.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnon)
        have hsize : 2 ^ (k + 1) ≤ C.card := by omega
        obtain ⟨S, hS, hlen, hsep⟩ := ih (n / 2) hsmall (k + 1) _ C hbound hj hsize
        exact ⟨S, hS.trans hC, hlen, affine_lift f b S (fun x hx => hcb x (hS hx)) hsep⟩

/-- Any finite set of at least 2^k naturals has k+1 elements with distinct equal-size sums. -/
theorem affine_extract (k : ℕ) (P : Finset ℕ) (h : 2 ^ k ≤ P.card) :
    ∃ S ⊆ P, S.card = k + 1 ∧ AffineOn id S :=
  affine_bounded (P.sup id) k id P (fun _ hi => Finset.le_sup hi) (fun _ _ _ _ e => e) h

private theorem class_gap {q r x y : ℕ} (hx : x ≡ r [MOD q]) (hy : y ≡ r [MOD q])
    (hlt : x < y) : x + q ≤ y := by
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (hx.trans hy.symm).dvd'
  omega

/-- The lower endpoint estimate includes the spacing between different members of a class. -/
theorem class_sum_lower (q r : ℕ) (T : Finset ℕ) (m : ℤ)
    (h : ∀ x ∈ T, m ≤ (x : ℤ)) (hr : ∀ x ∈ T, x ≡ r [MOD q]) :
    2 * m * T.card + (q : ℤ) * T.card * ((T.card : ℤ) - 1) ≤
      2 * ∑ x ∈ T, (x : ℤ) := by
  induction T using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert a T hlt ih =>
    have ha : a ∉ T := fun ha => lt_irrefl _ (hlt a ha)
    have ham := h a (Finset.mem_insert_self _ _)
    have har := hr a (Finset.mem_insert_self _ _)
    have hrr (x : ℕ) (hx : x ∈ T) := hr x (Finset.mem_insert_of_mem hx)
    have hstep (x : ℕ) (hx : x ∈ T) : m + q ≤ x := by
      have hg : (a : ℤ) + q ≤ x := by exact_mod_cast class_gap har (hrr x hx) (hlt x hx)
      omega
    have bound := ih (m + q) hstep hrr
    simp only [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
    linarith only [bound, ham]

/-- The corresponding upper endpoint estimate. -/
theorem class_sum_upper (q r : ℕ) (T : Finset ℕ) (M : ℤ)
    (h : ∀ x ∈ T, (x : ℤ) ≤ M) (hr : ∀ x ∈ T, x ≡ r [MOD q]) :
    2 * (∑ x ∈ T, (x : ℤ)) + (q : ℤ) * T.card * ((T.card : ℤ) - 1) ≤
      2 * M * T.card := by
  induction T using Finset.induction_on_max generalizing M with
  | empty => simp
  | insert a T hlt ih =>
    have ha : a ∉ T := fun ha => lt_irrefl _ (hlt a ha)
    have ham := h a (Finset.mem_insert_self _ _)
    have har := hr a (Finset.mem_insert_self _ _)
    have hrr (x : ℕ) (hx : x ∈ T) := hr x (Finset.mem_insert_of_mem hx)
    have hstep (x : ℕ) (hx : x ∈ T) : (x : ℤ) ≤ M - q := by
      have hg : (x : ℤ) + q ≤ a := by exact_mod_cast class_gap (hrr x hx) har (hlt x hx)
      omega
    have bound := ih (M - q) hstep hrr
    simp only [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
    linarith only [bound, ham]

private theorem split_eq {U V : Finset ℕ} (hs : (∑ x ∈ U, x) = ∑ x ∈ V, x) :
    (∑ x ∈ U \ V, x) = ∑ x ∈ V \ U, x := by
  have split (X Y : Finset ℕ) :
      (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have h1 := split U V
  have h2 := split V U
  rw [Finset.inter_comm V U] at h2
  omega

private theorem card_mod {q r : ℕ} (hq : 0 < q) (A B : Finset ℕ)
    (ha : ∀ x ∈ A, x ≡ r [MOD q]) (hb : ∀ x ∈ B, x ≡ r [MOD q])
    (hs : (∑ x ∈ A, x) = ∑ x ∈ B, x) :
    A.card ≡ B.card [MOD q / q.gcd r] := by
  have ea : (∑ x ∈ A, x) ≡ A.card * r [MOD q] := by simpa using Nat.ModEq.sum ha
  have eb : (∑ x ∈ B, x) ≡ B.card * r [MOD q] := by simpa using Nat.ModEq.sum hb
  rw [hs] at ea
  exact (ea.symm.trans eb).cancel_right_div_gcd hq

/-- A collision on an affine-dissociated certificate gives an ordered pair of
disjoint support sizes, with both an arithmetic and a packing restriction. -/
theorem collision_sizes (S : Finset ℕ) (haff : AffineOn id S) (q r m M : ℕ)
    (hq : 0 < q) (hr : ∀ x ∈ S, x ≡ r [MOD q])
    (hint : ∀ x ∈ S, m ≤ x ∧ x ≤ M) (U V : Finset ℕ)
    (hU : U ⊆ S) (hV : V ⊆ S) (hne : U ≠ V) (hs : (∑ x ∈ U, x) = ∑ x ∈ V, x) :
    ∃ u v : ℕ, v < u ∧ u + v ≤ S.card ∧ q / q.gcd r ∣ u - v ∧
      2 * (m : ℤ) * u +
          q * ((u : ℤ) * (u - 1) + (v : ℤ) * (v - 1)) ≤ 2 * (M : ℤ) * v := by
  have hcard : U.card ≠ V.card := fun he => hne (haff U V hU hV he hs)
  have dirs (X Y : Finset ℕ) (hx : X ⊆ S) (hy : Y ⊆ S)
      (hxy : Y.card < X.card) (he : (∑ x ∈ X, x) = ∑ x ∈ Y, x) :
      ∃ u v : ℕ, v < u ∧ u + v ≤ S.card ∧ q / q.gcd r ∣ u - v ∧
        2 * (m : ℤ) * u + q * ((u : ℤ) * (u - 1) + (v : ℤ) * (v - 1))
          ≤ 2 * (M : ℤ) * v := by
    let A := X \ Y
    let B := Y \ X
    have hA : A ⊆ S := Finset.sdiff_subset.trans hx
    have hB : B ⊆ S := Finset.sdiff_subset.trans hy
    have hclA (x : ℕ) (hh : x ∈ A) := hr x (hA hh)
    have hclB (x : ℕ) (hh : x ∈ B) := hr x (hB hh)
    have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)
    have hsize := Finset.card_le_card (Finset.union_subset hA hB)
    rw [Finset.card_union_of_disjoint hd] at hsize
    have hlt : B.card < A.card := by
      have ca := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter X Y)
      have cb := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Y X)
      rw [Finset.sdiff_union_inter] at ca cb
      rw [Finset.inter_comm Y X] at cb
      dsimp [A, B]
      omega
    have hsum : (∑ x ∈ A, x) = ∑ x ∈ B, x := split_eq he
    have hc := card_mod hq B A hclB hclA hsum.symm
    refine ⟨A.card, B.card, hlt, hsize, hc.dvd', ?_⟩
    have lo := class_sum_lower q r A m
      (fun x hh => by exact_mod_cast (hint x (hA hh)).1) hclA
    have up := class_sum_upper q r B M
      (fun x hh => by exact_mod_cast (hint x (hB hh)).2) hclB
    have he' : (∑ x ∈ A, (x : ℤ)) = ∑ x ∈ B, (x : ℤ) := by
      simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) hsum
    linarith only [lo, up, he']
  rcases lt_or_gt_of_ne hcard with h | h
  · exact dirs V U hV hU h hs.symm
  · exact dirs U V hU hV h hs

/-- A finite test on support sizes suffices for sharp extraction. -/
theorem packed_extract (k : ℕ) (P : Finset ℕ) (q r m M : ℕ)
    (hc : 2 ^ k ≤ P.card) (hq : 0 < q) (hr : ∀ x ∈ P, x ≡ r [MOD q])
    (hint : ∀ x ∈ P, m ≤ x ∧ x ≤ M)
    (test : ∀ u v : ℕ, v < u → u + v ≤ k + 1 → q / q.gcd r ∣ u - v →
      2 * (M : ℤ) * v < 2 * (m : ℤ) * u +
        q * ((u : ℤ) * (u - 1) + (v : ℤ) * (v - 1))) :
    ∃ S ⊆ P, S.card = k + 1 ∧
      ∀ U V : Finset ℕ, U ⊆ S → V ⊆ S → (∑ x ∈ U, x) = (∑ x ∈ V, x) → U = V := by
  obtain ⟨S, hS, hsize, haff⟩ := affine_extract k P hc
  refine ⟨S, hS, hsize, ?_⟩
  intro U V hU hV he
  by_contra hne
  obtain ⟨u, v, hlt, htotal, hdiv, hbad⟩ := collision_sizes S haff q r m M hq
    (fun x hx => hr x (hS hx)) (fun x hx => hint x (hS hx)) U V hU hV hne he
  rw [hsize] at htotal
  exact (not_lt_of_ge hbad) (test u v hlt htotal hdiv)

end Erdos963Certificates
