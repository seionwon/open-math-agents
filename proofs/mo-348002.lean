import OMAStatements.S_mo_348002

open MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf0 hf
  classical
  have : Finite σ := Finite.of_injective e e.injective
  let b : τ → MvPowerSeries σ R := fun t =>
    if ht : ∃ i, e i = t then X ht.choose else 0
  have hb_apply : ∀ i, b (e i) = X i := by
    intro i
    have h1 : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [b, dif_pos h1]
    rw [e.injective h1.choose_spec]
  have hb_zero : ∀ {t}, t ∉ Set.range e → b t = 0 := by
    intro t ht
    have ht' : ¬ ∃ i, e i = t := ht
    exact dif_neg ht'
  have hb : HasSubst b :=
    hasSubst_of_constantCoeff_zero fun t => by
      by_cases ht : ∃ i, e i = t
      · simp [b, dif_pos ht]
      · simp [b, dif_neg ht]
  have hprod_emb : ∀ m : σ →₀ ℕ,
      (Finsupp.embDomain e m).prod (fun t k => b t ^ k) = monomial m (1 : R) := by
    intro m
    rw [Finsupp.prod, Finsupp.support_embDomain, Finset.prod_map]
    have : ∏ i ∈ m.support, b (e i) ^ Finsupp.embDomain e m (e i) =
        m.prod (fun i k => (X i : MvPowerSeries σ R) ^ k) := by
      rw [Finsupp.prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hb_apply, Finsupp.embDomain_apply_self]
    rw [this, ← MvPowerSeries.monomial_one_eq]
  have hkill_eq_subst : ∀ p : MvPowerSeries τ R, killCompl e p = subst b p := by
    intro p
    ext m
    rw [coeff_killCompl, coeff_subst hb p m, finsum_eq_single _ (Finsupp.embDomain e m)]
    · rw [hprod_emb m, coeff_monomial_same, smul_eq_mul, mul_one]
    · intro d hd
      by_cases hmem : d ∈ Set.range (Finsupp.embDomain e)
      · obtain ⟨m', rfl⟩ := hmem
        have hm' : m' ≠ m := fun h' => hd (congrArg (Finsupp.embDomain e) h')
        rw [hprod_emb m', coeff_monomial_ne hm'.symm, smul_zero]
      · rw [Finsupp.mem_range_embDomain_iff, Set.not_subset] at hmem
        obtain ⟨t, ht_supp, ht_range⟩ := hmem
        have ht_mem : t ∈ d.support := ht_supp
        have hdt : d t ≠ 0 := Finsupp.mem_support_iff.mp ht_mem
        have hprod : d.prod (fun s k => b s ^ k) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero ht_mem (by rw [hb_zero ht_range, zero_pow hdt])
        rw [hprod, coeff_zero, smul_zero]
  have hf_subst : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  let reducedF : σ → MvPowerSeries σ R := fun i => killCompl e (f (e i))
  let reducedG : σ → MvPowerSeries σ R := fun i => killCompl e (g (e i))
  have hred_subst : HasSubst reducedF :=
    hasSubst_of_constantCoeff_zero fun i => by
      dsimp only [reducedF]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
        coeff_zero_eq_constantCoeff_apply, hf0]
  have hkill_f_zero : ∀ {t}, t ∉ Set.range e → killCompl e (f t) = 0 := by
    intro t ht
    rw [hf t, map_mul, killCompl_X_eq_zero ht, zero_mul]
  have hkey : ∀ p : MvPowerSeries τ R,
      killCompl e (subst f p) = subst reducedF (killCompl e p) := by
    intro p
    rw [hkill_eq_subst (subst f p), hkill_eq_subst p,
      subst_comp_subst_apply hf_subst hb p,
      subst_comp_subst_apply hb hred_subst p]
    congr 1
    funext t
    rw [← hkill_eq_subst (f t)]
    by_cases ht : ∃ i, e i = t
    · obtain ⟨i, rfl⟩ := ht
      rw [hb_apply, subst_X hred_subst i]
    · rw [hb_zero ht, hkill_f_zero ht, ← substAlgHom_apply hred_subst, map_zero]
  refine ⟨?_, ?_⟩
  · intro i
    dsimp only [reducedF, reducedG]
    rw [hf (e i), map_mul, killCompl_X, hkey (g (e i))]
  · rw [← coeff_killCompl, hkey h]
