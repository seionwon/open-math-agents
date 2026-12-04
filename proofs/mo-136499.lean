import OMAStatements.S_mo_136499

open OMA.S_mo_136499
open scoped BigOperators

private noncomputable def permPart {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n :=
  { parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
    parts_pos := fun {k} hk => by
      rcases Multiset.mem_add.mp hk with h | h
      · exact lt_of_lt_of_le (by norm_num) (Equiv.Perm.two_le_of_mem_cycleType h)
      · rw [Multiset.eq_of_mem_replicate h]
        norm_num
    parts_sum := by
      rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul,
        mul_one, add_tsub_cancel_of_le]
      simpa using σ.support.card_le_univ }

private lemma multiset_prod_eq_prod_toFinset (m : Multiset ℕ) :
    m.prod = ∏ k ∈ m.toFinset, k ^ m.count k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih]
    by_cases ha : a ∈ s.toFinset
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext k
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun h1 => h1 ▸ Multiset.mem_toFinset.mp ha) id, Or.inr⟩
      rw [htf, ← Finset.mul_prod_erase s.toFinset (fun k => k ^ (a ::ₘ s).count k) ha,
        ← Finset.mul_prod_erase s.toFinset (fun k => k ^ s.count k) ha,
        Multiset.count_cons_self, pow_succ' a (s.count a), mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ a := (Finset.mem_erase.mp hk).1
      rw [Multiset.count_cons_of_ne hne]
    · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext k
        simp [Multiset.mem_toFinset]
      rw [htf, Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha), zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => ha (h ▸ hk)
      rw [Multiset.count_cons_of_ne hne]

private lemma partition_parts_split {n : ℕ} (p : Nat.Partition n) :
    p.parts = p.parts.filter (fun k => 2 ≤ k) + Multiset.replicate (p.parts.count 1) 1 := by
  ext k
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hk1 : k = 1
  · subst hk1
    simp
  · by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ∉ p.parts := fun h => absurd (p.parts_pos h) (by norm_num)
      simp [Multiset.count_eq_zero.mpr h0]
    · have h2 : 2 ≤ k := by omega
      simp [h2, Ne.symm hk1]

private lemma permPart_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Nat.Partition n) :
    permPart σ = p ↔ σ.cycleType = p.parts.filter (fun k => 2 ≤ k) := by
  constructor
  · intro h
    rw [← h]
    dsimp only [permPart]
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha)]
    have hnil : (Multiset.replicate (n - σ.support.card) 1).filter (fun k => 2 ≤ k) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; decide
    rw [hnil, add_zero]
  · intro h
    ext1
    dsimp only [permPart]
    have hsplit := partition_parts_split p
    have hsum := p.parts_sum
    rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, ← h,
      Equiv.Perm.sum_cycleType] at hsum
    have hc1 : p.parts.count 1 = n - σ.support.card := by omega
    rw [hsplit, ← h, hc1]

private lemma card_permPart_eq_weight {n : ℕ} (p : Nat.Partition n) :
    (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p).card : ℚ) /
      (n.factorial : ℚ)) = cycleTypeWeight p := by
  set m := p.parts.filter (fun k => 2 ≤ k)
  have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = m := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact permPart_eq_iff σ p
  rw [hfilter]
  have hm_sum : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← p.parts_sum]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le (fun k => 2 ≤ k) p.parts)
    rw [ht, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hm_two : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [if_pos ⟨hm_sum, hm_two⟩, Fintype.card_fin] at hmul
  have hz_eq : (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) =
      ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial := by
    have hsplit := partition_parts_split p
    have hsum := p.parts_sum
    rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    change m.sum + p.parts.count 1 = n at hsum
    have hc1 : n - m.sum = p.parts.count 1 := by omega
    rw [hc1, multiset_prod_eq_prod_toFinset m, mul_assoc, ← Finset.prod_mul_distrib]
    have hmtf : m.toFinset = p.parts.toFinset.erase 1 := by
      ext k
      simp only [m, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hk, h2⟩
        exact ⟨by omega, hk⟩
      · rintro ⟨h1, hk⟩
        have hpos := p.parts_pos hk
        exact ⟨hk, by omega⟩
    have hcongr : ∏ k ∈ m.toFinset, k ^ m.count k * (m.count k).factorial =
        ∏ k ∈ p.parts.toFinset.erase 1, k ^ p.parts.count k * (p.parts.count k).factorial := by
      rw [hmtf]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      have hkmem : k ∈ p.parts := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hk).2
      have h2 : 2 ≤ k := by have := p.parts_pos hkmem; omega
      have hcnt : m.count k = p.parts.count k := by
        simp [m, h2]
      rw [hcnt]
    rw [hcongr]
    by_cases h1 : (1 : ℕ) ∈ p.parts.toFinset
    · rw [← Finset.mul_prod_erase p.parts.toFinset
        (fun k => k ^ p.parts.count k * (p.parts.count k).factorial) h1, one_pow, one_mul]
    · have hc0 : p.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using h1)
      rw [hc0, Nat.factorial_zero, one_mul, Finset.erase_eq_of_notMem h1]
  rw [hz_eq] at hmul
  unfold cycleTypeWeight
  set z : ℕ := ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial
  have hz_pos : 0 < z := by
    refine Finset.prod_pos fun k hk => ?_
    have hkpos : 0 < k := p.parts_pos (Multiset.mem_toFinset.mp hk)
    exact mul_pos (pow_pos hkpos _) (Nat.factorial_pos _)
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hmulQ : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = m).card : ℚ) * (z : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hmul
  have hzQ : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hz_pos)
  have hfacQ : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hfac_pos)
  rw [div_eq_div_iff hfacQ hzQ, one_mul]
  exact hmulQ

private lemma exists_subfinset_map_eq {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    {b : Multiset ℕ} (hb : b ≤ S.1.map f) :
    ∃ T ⊆ S, T.1.map f = b := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    have hb0 : b = 0 := Multiset.le_zero.mp (by simpa using hb)
    exact ⟨∅, Finset.Subset.refl _, by simp [hb0]⟩
  | @insert x s hx ih =>
    have hmap : (insert x s).1.map f = f x ::ₘ s.1.map f := by
      simp [Finset.insert_val_of_notMem hx]
    rw [hmap] at hb
    by_cases hfx : f x ∈ b
    · have hle : b.erase (f x) ≤ s.1.map f := by
        rw [Multiset.le_iff_count] at hb ⊢
        intro y
        by_cases hy : y = f x
        · subst hy
          have h1 := hb (f x)
          rw [Multiset.count_cons_self] at h1
          rw [Multiset.count_erase_self]
          omega
        · have h1 := hb y
          rw [Multiset.count_cons_of_ne hy] at h1
          rw [Multiset.count_erase_of_ne hy]
          exact h1
      obtain ⟨T, hTs, hTm⟩ := ih hle
      have hxT : x ∉ T := fun h => hx (hTs h)
      refine ⟨insert x T, Finset.insert_subset_insert x hTs, ?_⟩
      rw [Finset.insert_val_of_notMem hxT, Multiset.map_cons, hTm, Multiset.cons_erase hfx]
    · have hle : b ≤ s.1.map f := by
        rw [Multiset.le_iff_count] at hb ⊢
        intro y
        by_cases hy : y = f x
        · subst hy
          rw [Multiset.count_eq_zero.mpr hfx]
          exact Nat.zero_le _
        · have h1 := hb y
          rw [Multiset.count_cons_of_ne hy] at h1
          exact h1
      obtain ⟨T, hTs, hTm⟩ := ih hle
      exact ⟨T, Finset.Subset.trans hTs (Finset.subset_insert x s), hTm⟩

private lemma exists_invariant_card_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    (∃ a : Finset (Fin n), a.image σ = a ∧ a.card = d) ↔
      (∃ b : Multiset ℕ, b ≤ (permPart σ).parts ∧ b.sum = d) := by
  constructor
  · rintro ⟨a, ha, hcard⟩
    have hpow : ∀ k : ℕ, ∀ x ∈ a, (σ ^ k) x ∈ a := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        have h1 : (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, ← ha]
        exact Finset.mem_image_of_mem σ (ih x hx)
    have hcyc_sub : ∀ c ∈ σ.cycleFactorsFinset, ∀ x ∈ c.support, x ∈ a → c.support ⊆ a := by
      intro c hc x hxc hxa y hyc
      have hci := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      have hsc : c.SameCycle x y := hci.1.sameCycle (Equiv.Perm.mem_support.mp hxc) (Equiv.Perm.mem_support.mp hyc)
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      have hcpow : ∀ m : ℕ, (c ^ m) x = (σ ^ m) x ∧ (c ^ m) x ∈ c.support := by
        intro m
        induction m with
        | zero => simpa using hxc
        | succ m ihm =>
          have hc1 : (c ^ (m + 1)) x = c ((c ^ m) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
          have hσ1 : (σ ^ (m + 1)) x = σ ((σ ^ m) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
          have hcm : c ((c ^ m) x) ∈ c.support := by
            rw [Equiv.Perm.mem_support]
            intro hfix
            exact Equiv.Perm.mem_support.mp ihm.2 (c.injective hfix)
          rw [hc1, hσ1, ← ihm.1]
          exact ⟨hci.2 _ ihm.2, hcm⟩
      rw [← hk, (hcpow k).1]
      exact hpow k x hxa
    let S := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ a)
    let F := a \ σ.support
    have hdisjS : (S : Set (Equiv.Perm (Fin n))).PairwiseDisjoint (fun c => c.support) := by
      intro c₁ hc₁ c₂ hc₂ hne
      have hd := σ.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc₁).1
        (Finset.mem_filter.mp hc₂).1 hne
      exact hd.disjoint_support
    have ha_eq : a = S.biUnion (fun c => c.support) ∪ F := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, S, F]
      constructor
      · intro hxa
        by_cases hx : x ∈ σ.support
        · left
          refine ⟨σ.cycleOf x, ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, ?_⟩, ?_⟩
          · have hxc : x ∈ (σ.cycleOf x).support :=
              Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩
            exact hcyc_sub (σ.cycleOf x) (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx) x hxc hxa
          · exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩
        · exact Or.inr ⟨hxa, hx⟩
      · rintro (⟨c, ⟨_, hsub⟩, hxc⟩ | ⟨hxa, _⟩)
        · exact hsub hxc
        · exact hxa
    have hdisjSF : Disjoint (S.biUnion (fun c => c.support)) F := by
      rw [Finset.disjoint_left]
      intro x hxS hxF
      obtain ⟨c, hcS, hxc⟩ := Finset.mem_biUnion.mp hxS
      have hsub := Equiv.Perm.mem_cycleFactorsFinset_support_le (Finset.mem_filter.mp hcS).1
      exact (Finset.mem_sdiff.mp hxF).2 (hsub hxc)
    let b : Multiset ℕ := S.1.map (Finset.card ∘ Equiv.Perm.support) + Multiset.replicate F.card 1
    refine ⟨b, ?_, ?_⟩
    · dsimp only [b, permPart]
      refine add_le_add ?_ ?_
      · rw [Equiv.Perm.cycleType_def]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _))
      · rw [Multiset.replicate_le_replicate]
        have hFsub : F ⊆ Finset.univ \ σ.support := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        calc F.card ≤ (Finset.univ \ σ.support).card := Finset.card_le_card hFsub
          _ = n - σ.support.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    · dsimp only [b]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, ← hcard, ha_eq,
        Finset.card_union_of_disjoint hdisjSF, Finset.card_biUnion hdisjS]
      rfl
  · rintro ⟨b, hb, hsum⟩
    let b₂ := b.filter (fun k => 2 ≤ k)
    let b₁ := b.filter (fun k => ¬ 2 ≤ k)
    have hb_split : b = b₂ + b₁ := (Multiset.filter_add_not (fun k => 2 ≤ k) b).symm
    have hb₂_le : b₂ ≤ σ.cycleType := by
      have h1 : b₂ ≤ (permPart σ).parts.filter (fun k => 2 ≤ k) := Multiset.filter_le_filter _ hb
      have h2 : (permPart σ).parts.filter (fun k => 2 ≤ k) = σ.cycleType :=
        (permPart_eq_iff σ (permPart σ)).mp rfl |>.symm
      exact h2 ▸ h1
    have hb₁_le : b₁ ≤ Multiset.replicate (n - σ.support.card) 1 := by
      have h1 : b₁ ≤ (permPart σ).parts.filter (fun k => ¬ 2 ≤ k) := Multiset.filter_le_filter _ hb
      have h2 : (permPart σ).parts.filter (fun k => ¬ 2 ≤ k) =
          Multiset.replicate (n - σ.support.card) 1 := by
        dsimp only [permPart]
        rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun a ha => not_not.mpr (Equiv.Perm.two_le_of_mem_cycleType ha)),
          zero_add,
          Multiset.filter_eq_self.mpr (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; decide)]
      exact h2 ▸ h1
    rw [Equiv.Perm.cycleType_def] at hb₂_le
    obtain ⟨S, hSsub, hSmap⟩ := exists_subfinset_map_eq σ.cycleFactorsFinset (Finset.card ∘ Equiv.Perm.support) hb₂_le
    have hb₁_rep : b₁ = Multiset.replicate (Multiset.card b₁) 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun k hk => Multiset.eq_of_mem_replicate (Multiset.mem_of_le hb₁_le hk)⟩
    have hr_le : Multiset.card b₁ ≤ (Finset.univ \ σ.support).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Multiset.card_le_card hb₁_le
      simpa using this
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hr_le
    let a := S.biUnion (fun c => c.support) ∪ F
    have hdisjS : (S : Set (Equiv.Perm (Fin n))).PairwiseDisjoint (fun c => c.support) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (σ.cycleFactorsFinset_pairwise_disjoint (hSsub hc₁) (hSsub hc₂) hne).disjoint_support
    have hdisjSF : Disjoint (S.biUnion (fun c => c.support)) F := by
      rw [Finset.disjoint_left]
      intro x hxS hxF
      obtain ⟨c, hcS, hxc⟩ := Finset.mem_biUnion.mp hxS
      have hsub := Equiv.Perm.mem_cycleFactorsFinset_support_le (hSsub hcS)
      exact (Finset.mem_sdiff.mp (hFsub hxF)).2 (hsub hxc)
    refine ⟨a, ?_, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hxa, rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_union.mp hxa with hxS | hxF
        · obtain ⟨c, hcS, hxc⟩ := Finset.mem_biUnion.mp hxS
          have hci := Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hSsub hcS)
          rw [← hci.2 x hxc]
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hcS, ?_⟩)
          rw [Equiv.Perm.mem_support]
          intro hfix
          exact Equiv.Perm.mem_support.mp hxc (c.injective (by simpa using hfix))
        · have hxfix : σ x = x :=
            Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp (hFsub hxF)).2
          rw [hxfix]
          exact Finset.mem_union_right _ hxF
      · rw [Finset.card_image_of_injective _ σ.injective]
    · dsimp only [a]
      rw [Finset.card_union_of_disjoint hdisjSF, Finset.card_biUnion hdisjS, hFcard,
        ← hsum, hb_split, Multiset.sum_add]
      have hs1 : ∑ c ∈ S, c.support.card = b₂.sum := by
        rw [← hSmap]
        rfl
      have hs2 : b₁.sum = Multiset.card b₁ := by
        conv_lhs => rw [hb₁_rep]
        simp
      rw [hs1, hs2]

private lemma shareFixedSize_iff_shareSubsum {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (permPart σ) (permPart τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, hpos, hlt, heq⟩
    obtain ⟨ma, hma, hmas⟩ := (exists_invariant_card_iff σ a.card).mp ⟨a, ha, rfl⟩
    obtain ⟨mb, hmb, hmbs⟩ := (exists_invariant_card_iff τ b.card).mp ⟨b, hb, rfl⟩
    exact ⟨ma, mb, hma, hmb, by omega, by omega, by omega⟩
  · rintro ⟨ma, mb, hma, hmb, hpos, hlt, heq⟩
    obtain ⟨a, ha, hac⟩ := (exists_invariant_card_iff σ ma.sum).mpr ⟨ma, hma, rfl⟩
    obtain ⟨b, hb, hbc⟩ := (exists_invariant_card_iff τ mb.sum).mpr ⟨mb, hmb, rfl⟩
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n _
  classical
  have hcard_eq :
      Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // ¬ ShareFixedSize pair.1 pair.2 } =
        ∑ p : Nat.Partition n, ∑ q : Nat.Partition n,
          if ShareSubsum p q then 0
          else (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p).card *
               (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => permPart τ = q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfib : (Finset.univ.filter fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        ¬ ShareFixedSize pair.1 pair.2).card =
        ∑ pq : Nat.Partition n × Nat.Partition n,
          ((Finset.univ.filter fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            ¬ ShareFixedSize pair.1 pair.2).filter fun pair =>
              (permPart pair.1, permPart pair.2) = pq).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext pair
        simp
      · intro pq₁ _ pq₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro pair h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hss : ShareSubsum p q
    · rw [if_pos hss, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro pair hpair hpq
      have h1 : permPart pair.1 = p := congrArg Prod.fst hpq
      have h2 : permPart pair.2 = q := congrArg Prod.snd hpq
      have hsf : ShareFixedSize pair.1 pair.2 :=
        (shareFixedSize_iff_shareSubsum pair.1 pair.2).mpr (h1.symm ▸ h2.symm ▸ hss)
      exact (Finset.mem_filter.mp hpair).2 hsf
    · rw [if_neg hss]
      have hprod : ((Finset.univ.filter fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            ¬ ShareFixedSize pair.1 pair.2).filter fun pair =>
              (permPart pair.1, permPart pair.2) = (p, q)) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPart σ = p) ×ˢ
          (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => permPart τ = q) := by
        ext ⟨σ, τ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          rw [shareFixedSize_iff_shareSubsum, h1, h2]
          exact hss
      rw [hprod, Finset.card_product]
  rw [hcard_eq]
  unfold partitionProbability
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp
  · rw [← card_permPart_eq_weight p, ← card_permPart_eq_weight q]
    ring
