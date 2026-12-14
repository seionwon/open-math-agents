import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @seionwon
-- H4 := ∀ F x, Valid F → Partner F x → Canonical F x → (x = (2, 3)) → False

/-! Proof of H4 via symmetry bounds on row parity and double counting of same-parity pairs. -/

section

open Finset

private abbrev Cell := Fin 10 × Fin 10
private abbrev Family := Fin 9 → Cell → Fin 10

private def M : Finset Cell :=
  {(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1),
   (0,2), (0,5), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5)}

private def rRot : Equiv.Perm (Fin 10) :=
  (Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))

private def cRot : Equiv.Perm (Fin 10) :=
  (Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 3))

private def rRefl : Equiv.Perm (Fin 10) := Equiv.swap 1 3

private def cRefl : Equiv.Perm (Fin 10) :=
  (Equiv.swap 2 5).trans (Equiv.swap 3 4)

private def cSwap : Equiv.Perm (Fin 10) := Equiv.swap 0 1

private def rPow : Fin 4 → Equiv.Perm (Fin 10)
  | 0 => Equiv.refl _
  | 1 => rRot
  | 2 => rRot.trans rRot
  | 3 => rRot.symm

private def cPow : Fin 4 → Equiv.Perm (Fin 10)
  | 0 => Equiv.refl _
  | 1 => cRot
  | 2 => cRot.trans cRot
  | 3 => cRot.symm

private def symR (k : Fin 4) (b : Bool) : Equiv.Perm (Fin 10) :=
  if b then rRefl.trans (rPow k) else rPow k

private def symC (k : Fin 4) (b a : Bool) : Equiv.Perm (Fin 10) :=
  let c0 := if a then cSwap else Equiv.refl _
  let c1 := if b then c0.trans cRefl else c0
  c1.trans (cPow k)

private def cidx (x : Cell) : ℕ := 10 * x.1.val + x.2.val

private lemma preserves_refl :
    ∀ x : Cell, (Equiv.refl (Fin 10) x.1, Equiv.refl (Fin 10) x.2) ∈ M ↔ x ∈ M :=
  fun _ => Iff.rfl

private lemma preserves_trans {r1 r2 c1 c2 : Equiv.Perm (Fin 10)}
    (h1 : ∀ x : Cell, (r1 x.1, c1 x.2) ∈ M ↔ x ∈ M)
    (h2 : ∀ x : Cell, (r2 x.1, c2 x.2) ∈ M ↔ x ∈ M) :
    ∀ x : Cell, ((r1.trans r2) x.1, (c1.trans c2) x.2) ∈ M ↔ x ∈ M :=
  fun x => (h2 (r1 x.1, c1 x.2)).trans (h1 x)

private lemma preserves_symm {r c : Equiv.Perm (Fin 10)}
    (h : ∀ x : Cell, (r x.1, c x.2) ∈ M ↔ x ∈ M) :
    ∀ x : Cell, (r.symm x.1, c.symm x.2) ∈ M ↔ x ∈ M := by
  intro x
  have hx := h (r.symm x.1, c.symm x.2)
  simpa using hx.symm

private lemma preserves_rot :
    ∀ x : Cell, (rRot x.1, cRot x.2) ∈ M ↔ x ∈ M := by
  rintro ⟨r, c⟩
  fin_cases r <;> revert c <;> decide

private lemma preserves_refl_sym :
    ∀ x : Cell, (rRefl x.1, cRefl x.2) ∈ M ↔ x ∈ M := by decide

private lemma preserves_cSwap :
    ∀ x : Cell, (Equiv.refl (Fin 10) x.1, cSwap x.2) ∈ M ↔ x ∈ M := by decide

private lemma preserves_pow (k : Fin 4) :
    ∀ x : Cell, (rPow k x.1, cPow k x.2) ∈ M ↔ x ∈ M := by
  fin_cases k
  · exact preserves_refl
  · exact preserves_rot
  · exact preserves_trans preserves_rot preserves_rot
  · exact preserves_symm preserves_rot

private lemma sym_preserves (k : Fin 4) (b a : Bool) :
    ∀ x : Cell, (symR k b x.1, symC k b a x.2) ∈ M ↔ x ∈ M := by
  have h0 : ∀ x : Cell, (Equiv.refl (Fin 10) x.1, (if a then cSwap else Equiv.refl _) x.2) ∈ M ↔ x ∈ M := by
    cases a
    · exact preserves_refl
    · exact preserves_cSwap
  have h1 : ∀ x : Cell, ((if b then rRefl else Equiv.refl _) x.1,
      (if b then (if a then cSwap else Equiv.refl _).trans cRefl else if a then cSwap else Equiv.refl _) x.2) ∈ M ↔ x ∈ M := by
    cases b
    · exact h0
    · exact preserves_trans h0 preserves_refl_sym
  have h2 := preserves_trans h1 (preserves_pow k)
  cases b <;> simpa [symR, symC] using h2

private lemma sym_origin (k : Fin 4) (b a : Bool) :
    (symR k b 0, symC k b a 0) = (⟨k.val, by omega⟩, if a then 1 else 0) := by
  decide +revert

private lemma sym_forces (k : Fin 4) (a : Bool) (v : Cell) :
    v ∈ M →
    v.1 ≠ ⟨k.val, by omega⟩ →
    v.2 ≠ (if a then 1 else 0) →
    23 ≤ cidx ((symR k false).symm v.1, (symC k false a).symm v.2) →
    23 ≤ cidx ((symR k true).symm v.1, (symC k true a).symm v.2) →
    v.1.val % 2 = k.val % 2 ∧ 2 ≤ v.2.val := by
  decide +revert

private def B : Finset (Cell × Cell) :=
  (M ×ˢ M).filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ p.1.1.val % 2 = p.2.1.val % 2

private lemma B_card : B.card = 56 := by decide

private def L : Finset Cell :=
  {(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1)}

private lemma L_card : L.card = 8 := by decide

private lemma L_decomp (u : Cell) (hu : u ∈ L) :
    ∃ (k : Fin 4) (a : Bool), u = (⟨k.val, by omega⟩, if a then 1 else 0) := by
  decide +revert

private lemma L_subset_M : L ⊆ M := by decide

private lemma L_col_lt_two (u : Cell) (hu : u ∈ L) : u.2.val < 2 := by
  decide +revert

private lemma exists_partner {F : Family}
    (hcard0 : ∀ c : Fin 10, (M.filter fun x => F 0 x = c).card = 0 ∨
      (M.filter fun x => F 0 x = c).card = 2)
    {u : Cell} (hu : u ∈ M) :
    ∃ v ∈ M, v ≠ u ∧ F 0 v = F 0 u := by
  let s := M.filter fun x => F 0 x = F 0 u
  have hmem : u ∈ s := mem_filter.mpr ⟨hu, rfl⟩
  have hcard : s.card = 2 := by
    have hpos : 0 < s.card := card_pos.mpr ⟨u, hmem⟩
    have hc : s.card = 0 ∨ s.card = 2 := hcard0 (F 0 u)
    omega
  by_contra h
  have hsub : s ⊆ {u} := by
    intro v hv
    rw [mem_singleton]
    by_contra hne
    have hf := mem_filter.mp hv
    exact h ⟨v, hf.1, hne, hf.2⟩
  have hc := card_le_card hsub
  simp [hcard] at hc

private lemma color_class_pairs {F : Family} (i : Fin 9) (c : Fin 10)
    (hc : (M.filter fun x => F i x = c).card = 1 ∨ (M.filter fun x => F i x = c).card = 3) :
    (M.filter fun x => F i x = c).card ≤
      ((M.filter fun x => F i x = c) ×ˢ (M.filter fun x => F i x = c) |>.filter fun p =>
        p.1 ≠ p.2 ∧ p.1.1.val % 2 = p.2.1.val % 2).card + 1 := by
  set S := M.filter fun x => F i x = c
  set Q := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ p.1.1.val % 2 = p.2.1.val % 2
  rcases hc with h1 | h3
  · omega
  · have hE_O : (S.filter fun x => x.1.val % 2 = 0).card +
        (S.filter fun x => ¬ x.1.val % 2 = 0).card = 3 := by
      rw [card_filter_add_card_filter_not, h3]
    have hpair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a.1.val % 2 = b.1.val % 2 := by
      by_cases hE : 1 < (S.filter fun x => x.1.val % 2 = 0).card
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hE
        rw [mem_filter] at ha hb
        exact ⟨a, ha.1, b, hb.1, hab, ha.2.trans hb.2.symm⟩
      · have hO : 1 < (S.filter fun x => ¬ x.1.val % 2 = 0).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hO
        rw [mem_filter] at ha hb
        exact ⟨a, ha.1, b, hb.1, hab, by omega⟩
    obtain ⟨a, ha, b, hb, hab, hpar⟩ := hpair
    have habQ : (a, b) ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab, hpar⟩
    have hbaQ : (b, a) ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hab.symm, hpar.symm⟩
    have hne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
    have hsub : ({(a, b), (b, a)} : Finset (Cell × Cell)) ⊆ Q := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have h2 : ({(a, b), (b, a)} : Finset (Cell × Cell)).card = 2 := card_pair hne
    have hle := card_le_card hsub
    omega

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro F x hV _hP hC hx
  subst hx
  rcases hV with ⟨hrow, hcol, horth, hcard⟩
  let P : Fin 9 → Finset (Cell × Cell) := fun i => B.filter fun p => F i p.1 = F i p.2
  have hP_sub : ∀ i : Fin 9, P i ⊆ B := fun i => filter_subset _ _
  have hP_disj : Set.PairwiseDisjoint (univ : Finset (Fin 9)) P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_filter] at hpi hpj
    have hne : p.1 ≠ p.2 := fun h => (mem_filter.mp hpi.1).2.1 (congrArg Prod.fst h)
    exact hne (horth i j hij (Prod.ext hpi.2 hpj.2))
  have hsum_le : ∑ i : Fin 9, (P i).card ≤ 56 := by
    calc ∑ i : Fin 9, (P i).card
        = (univ.biUnion P).card := (card_biUnion hP_disj).symm
      _ ≤ B.card := card_le_card (biUnion_subset.mpr fun i _ => hP_sub i)
      _ = 56 := B_card
  have hcard0 : ∀ c : Fin 10, (M.filter fun y => F 0 y = c).card = 0 ∨
      (M.filter fun y => F 0 y = c).card = 2 := fun c => by
    have hc := hcard 0 c
    dsimp only [Fin.val_zero, if_true] at hc
    exact hc
  have hsym_bound : ∀ (k : Fin 4) (b a : Bool) (v : Cell),
      v ∈ M → v ≠ (symR k b 0, symC k b a 0) →
      F 0 v = F 0 (symR k b 0, symC k b a 0) →
      23 ≤ cidx ((symR k b).symm v.1, (symC k b a).symm v.2) := by
    intro k b a v hv hne heq
    let r := symR k b
    let c := symC k b a
    let y : Cell := (r.symm v.1, c.symm v.2)
    have hpres : ∀ z : Cell, (r z.1, c z.2) ∈ M ↔ z ∈ M := sym_preserves k b a
    have hyM : y ∈ M := (hpres y).mp (by simpa [y] using hv)
    have hyne : y ≠ (0, 0) := by
      intro h0
      apply hne
      have h1 : r.symm v.1 = 0 := congrArg Prod.fst h0
      have h2 : c.symm v.2 = 0 := congrArg Prod.snd h0
      exact Prod.ext (by rw [← h1, Equiv.apply_symm_apply]) (by rw [← h2, Equiv.apply_symm_apply])
    have hyeq : F 0 (r y.1, c y.2) = F 0 (r 0, c 0) := by simpa [y] using heq
    exact (hC r c y hpres ⟨hyM, hyne, hyeq⟩).1
  have hL_partner : ∀ u ∈ L, ∃ v ∈ M, (u, v) ∈ P 0 ∧ (v, u) ∈ P 0 ∧ 2 ≤ v.2.val := by
    intro u hu
    obtain ⟨v, hvM, hvne, hveq⟩ := exists_partner hcard0 (L_subset_M hu)
    obtain ⟨k, a, rfl⟩ := L_decomp u hu
    have hne1 : v.1 ≠ ⟨k.val, by omega⟩ := fun h => hvne (hrow 0 (Prod.ext h hveq))
    have hne2 : v.2 ≠ (if a then 1 else 0) := fun h => hvne (hcol 0 (Prod.ext h hveq))
    have hb0 := hsym_bound k false a v hvM
      (by rwa [sym_origin]) (by rwa [sym_origin])
    have hb1 := hsym_bound k true a v hvM
      (by rwa [sym_origin]) (by rwa [sym_origin])
    obtain ⟨hpar, hcol2⟩ := sym_forces k a v hvM hne1 hne2 hb0 hb1
    have huvB : ((⟨k.val, by omega⟩, if a then 1 else 0), v) ∈ B :=
      mem_filter.mpr ⟨mem_product.mpr ⟨L_subset_M hu, hvM⟩, hne1.symm, hne2.symm, hpar.symm⟩
    have hvuB : (v, (⟨k.val, by omega⟩, if a then 1 else 0)) ∈ B :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hvM, L_subset_M hu⟩, hne1, hne2, hpar⟩
    exact ⟨v, hvM, mem_filter.mpr ⟨huvB, hveq.symm⟩, mem_filter.mpr ⟨hvuB, hveq⟩, hcol2⟩
  have hP0 : 16 ≤ (P 0).card := by
    let P0_lo := (P 0).filter fun p => p.1.2.val < 2
    let P0_hi := (P 0).filter fun p => ¬ p.1.2.val < 2
    have hsplit : P0_lo.card + P0_hi.card = (P 0).card :=
      card_filter_add_card_filter_not _
    have hlo : 8 ≤ P0_lo.card := by
      have hsub : L ⊆ P0_lo.image Prod.fst := by
        intro u hu
        obtain ⟨v, _, huv, _, _⟩ := hL_partner u hu
        exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨huv, L_col_lt_two u hu⟩, rfl⟩
      calc 8 = L.card := L_card.symm
        _ ≤ (P0_lo.image Prod.fst).card := card_le_card hsub
        _ ≤ P0_lo.card := card_image_le
    have hhi : 8 ≤ P0_hi.card := by
      have hsub : L ⊆ P0_hi.image Prod.snd := by
        intro u hu
        obtain ⟨v, _, _, hvu, hv2⟩ := hL_partner u hu
        exact mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨hvu, by dsimp only; omega⟩, rfl⟩
      calc 8 = L.card := L_card.symm
        _ ≤ (P0_hi.image Prod.snd).card := card_le_card hsub
        _ ≤ P0_hi.card := card_image_le
    omega
  have hPi : ∀ i : Fin 9, i ≠ 0 → 6 ≤ (P i).card := by
    intro i hi
    have hival : i.val ≠ 0 := fun h => hi (Fin.ext h)
    let S : Fin 10 → Finset Cell := fun c => M.filter fun y => F i y = c
    let Q : Fin 10 → Finset (Cell × Cell) := fun c =>
      (S c ×ˢ S c).filter fun p => p.1 ≠ p.2 ∧ p.1.1.val % 2 = p.2.1.val % 2
    have hQ_sub : ∀ c : Fin 10, Q c ⊆ P i := by
      intro c p hp
      rw [mem_filter, mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hpar⟩ := hp
      rw [mem_filter] at h1 h2
      have hfeq : F i p.1 = F i p.2 := h1.2.trans h2.2.symm
      have hr : p.1.1 ≠ p.2.1 := fun h => hne (hrow i (Prod.ext h hfeq))
      have hc : p.1.2 ≠ p.2.2 := fun h => hne (hcol i (Prod.ext h hfeq))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1.1, h2.1⟩, hr, hc, hpar⟩, hfeq⟩
    have hQ_disj : Set.PairwiseDisjoint (univ : Finset (Fin 10)) Q := by
      intro c1 _ c2 _ hc12
      change Disjoint (Q c1) (Q c2)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_filter, mem_product] at hp1 hp2
      exact hc12 ((mem_filter.mp hp1.1.1).2.symm.trans (mem_filter.mp hp2.1.1).2)
    have hsumQ : ∑ c : Fin 10, (Q c).card ≤ (P i).card := by
      calc ∑ c : Fin 10, (Q c).card
          = (univ.biUnion Q).card := (card_biUnion hQ_disj).symm
        _ ≤ (P i).card := card_le_card (biUnion_subset.mpr fun c _ => hQ_sub c)
    have hsumS : ∑ c : Fin 10, (S c).card = 16 := by
      have hdisjS : Set.PairwiseDisjoint (univ : Finset (Fin 10)) S := by
        intro c1 _ c2 _ hc12
        change Disjoint (S c1) (S c2)
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hc12 ((mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2)
      have hunion : univ.biUnion S = M := by
        ext y
        simp only [mem_biUnion, mem_univ, true_and, S, mem_filter]
        exact ⟨fun ⟨_, hy, _⟩ => hy, fun hy => ⟨F i y, hy, rfl⟩⟩
      calc ∑ c : Fin 10, (S c).card
          = (univ.biUnion S).card := (card_biUnion hdisjS).symm
        _ = M.card := by rw [hunion]
        _ = 16 := by decide
    have hterm : ∀ c : Fin 10, (S c).card ≤ (Q c).card + 1 := fun c => by
      have hci : (S c).card = 1 ∨ (S c).card = 3 := by
        have hc := hcard i c
        rw [if_neg hival] at hc
        exact hc
      exact color_class_pairs i c hci
    have hsum_le' : ∑ c : Fin 10, (S c).card ≤ ∑ c : Fin 10, ((Q c).card + 1) :=
      sum_le_sum fun c _ => hterm c
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le'
    omega
  have hsum_ge : 64 ≤ ∑ i : Fin 9, (P i).card := by
    have hrest : 48 ≤ ∑ i ∈ (univ : Finset (Fin 9)).erase 0, (P i).card := by
      calc 48 = ∑ _i ∈ (univ : Finset (Fin 9)).erase 0, (6 : ℕ) := by decide
        _ ≤ ∑ i ∈ (univ : Finset (Fin 9)).erase 0, (P i).card :=
            sum_le_sum fun i hi => hPi i (mem_erase.mp hi).1
    have hsplit : ∑ i : Fin 9, (P i).card =
        (P 0).card + ∑ i ∈ (univ : Finset (Fin 9)).erase 0, (P i).card :=
      (add_sum_erase univ (fun i => (P i).card) (mem_univ 0)).symm
    omega
  omega

end
