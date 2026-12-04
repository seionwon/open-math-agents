import OMAStatements.S_mo_509327

open OMA.S_mo_509327
open scoped Cardinal Ordinal

private lemma exists_strictMono_real {β : Type*} [LinearOrder β] [Countable β] :
    ∃ φ : β → ℝ, StrictMono φ := by
  obtain ⟨enum, henum⟩ := exists_injective_nat β
  let term : β → β → ℝ := fun a b => if b < a then (1 / 2 : ℝ) ^ enum b else 0
  have hsum_all : Summable (fun b : β => (1 / 2 : ℝ) ^ enum b) :=
    summable_geometric_two.comp_injective henum
  have hsum : ∀ a : β, Summable (term a) := fun a =>
    Summable.of_nonneg_of_le (fun b => by dsimp only [term]; split_ifs <;> positivity)
      (fun b => by dsimp only [term]; split_ifs <;> [exact le_rfl; positivity])
      hsum_all
  refine ⟨fun a => ∑' b, term a b, fun a₁ a₂ hlt => ?_⟩
  refine Summable.tsum_lt_tsum (i := a₁) (fun b => ?_) ?_ (hsum a₁) (hsum a₂)
  · dsimp only [term]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_trans h1 hlt) h2
    · positivity
    · exact le_rfl
  · simp only [term, lt_irrefl, ↓reduceIte, hlt]
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  intro α hα
  let I := α.ToType
  let Ω := (Cardinal.aleph.{0} 1).ord.ToType
  have hcardI : #I = α.card := by
    have h1 : typeLT I = α := Ordinal.type_toType α
    rw [← h1, Ordinal.card_type]
  have hcardΩ : #Ω = Cardinal.aleph.{0} 1 := by
    calc #Ω = (typeLT Ω).card := (Ordinal.card_type _).symm
      _ = (Cardinal.aleph.{0} 1).ord.card := congrArg Ordinal.card (Ordinal.type_toType _)
      _ = Cardinal.aleph.{0} 1 := Cardinal.card_ord _
  have h_aleph1 : Cardinal.aleph.{0} 1 = Order.succ ℵ₀ := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  have h_aleph2 : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph.{0} 1) := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  have hI_le_Ω : #I ≤ #Ω := by
    rw [hcardI, hcardΩ]
    have hlt : α.card < Cardinal.aleph.{0} 2 := Cardinal.lt_ord.mp hα
    rw [h_aleph2, Order.lt_succ_iff] at hlt
    exact hlt
  have hΩ_le_R : #Ω ≤ #ℝ := by
    rw [hcardΩ, h_aleph1, Cardinal.mk_real]
    exact Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
  obtain ⟨ι⟩ : Nonempty (I ↪ Ω) := hI_le_Ω
  obtain ⟨x⟩ : Nonempty (Ω ↪ ℝ) := hΩ_le_R
  have hA_countable : ∀ γ : Ω, Countable {a : I // ι a ≤ γ} := by
    intro γ
    have hordΩ : (#Ω).ord = typeLT Ω := by
      rw [hcardΩ, Ordinal.type_toType]
    have hge0 : ℵ₀ ≤ #Ω := by
      rw [hcardΩ, h_aleph1]
      exact Order.le_succ ℵ₀
    have hlt : #(Set.Iic γ) < #Ω := Cardinal.mk_Iic_lt γ hordΩ hge0
    have hlt1 : #(Set.Iic γ) < Order.succ ℵ₀ := lt_of_lt_of_eq hlt (hcardΩ.trans h_aleph1)
    have hIic_count : Countable (Set.Iic γ) :=
      Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hlt1)
    have hinj : Function.Injective (fun a : {a : I // ι a ≤ γ} => (⟨ι a.1, a.2⟩ : Set.Iic γ)) := by
      intro a b hab
      ext
      exact ι.injective (congrArg Subtype.val hab)
    exact Function.Injective.countable hinj
  have hφ_exists : ∀ γ : Ω, ∃ φ : {a : I // ι a ≤ γ} → ℝ, StrictMono φ := fun γ =>
    @exists_strictMono_real _ _ (hA_countable γ)
  choose φ hφ using hφ_exists
  let C : I → Set (ℝ × ℝ) := fun a =>
    {p : ℝ × ℝ | ∃ (γ : Ω) (h : ι a ≤ γ), p = (x γ, φ γ ⟨a, h⟩)}
  let U : Set (Set (ℝ × ℝ)) := Set.range C
  have hCurve : ∀ a : I, IsCurve (C a) := by
    rintro a r y₁ y₂ ⟨γ₁, h₁, hp₁⟩ ⟨γ₂, h₂, hp₂⟩
    have hx : x γ₁ = x γ₂ := (Prod.mk.inj hp₁).1.symm.trans (Prod.mk.inj hp₂).1
    have hγ : γ₁ = γ₂ := x.injective hx
    subst hγ
    exact (Prod.mk.inj hp₁).2.trans (Prod.mk.inj hp₂).2.symm
  have hFst : ∀ a : I, Prod.fst '' C a = {r : ℝ | ∃ γ : Ω, ι a ≤ γ ∧ x γ = r} := by
    intro a
    ext r
    constructor
    · rintro ⟨⟨r', y⟩, ⟨γ, h, hp⟩, rfl⟩
      exact ⟨γ, h, (Prod.mk.inj hp).1.symm⟩
    · rintro ⟨γ, h, rfl⟩
      exact ⟨(x γ, φ γ ⟨a, h⟩), ⟨γ, h, rfl⟩, rfl⟩
  have hNested : ∀ a b : I, Prod.fst '' C a ⊆ Prod.fst '' C b ∨ Prod.fst '' C b ⊆ Prod.fst '' C a := by
    intro a b
    rw [hFst a, hFst b]
    rcases le_total (ι a) (ι b) with hab | hba
    · right
      rintro r ⟨γ, hγ, rfl⟩
      exact ⟨γ, le_trans hab hγ, rfl⟩
    · left
      rintro r ⟨γ, hγ, rfl⟩
      exact ⟨γ, le_trans hba hγ, rfl⟩
  have hLt : ∀ a b : I, a < b → CurveLt (C a) (C b) := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · rw [hFst a, hFst b]
      refine ⟨x (max (ι a) (ι b)), ?_, ?_⟩
      · exact ⟨max (ι a) (ι b), le_max_left _ _, rfl⟩
      · exact ⟨max (ι a) (ι b), le_max_right _ _, rfl⟩
    · rintro r y₁ y₂ ⟨γ₁, h₁, hp₁⟩ ⟨γ₂, h₂, hp₂⟩
      have hx : x γ₁ = x γ₂ := (Prod.mk.inj hp₁).1.symm.trans (Prod.mk.inj hp₂).1
      have hγ : γ₁ = γ₂ := x.injective hx
      subst hγ
      rw [(Prod.mk.inj hp₁).2, (Prod.mk.inj hp₂).2]
      exact hφ γ₁ hab
  have hIrrefl : ∀ D : Set (ℝ × ℝ), ¬ CurveLt D D := by
    rintro D ⟨⟨r, ⟨⟨r₁, y₁⟩, h₁, hr₁⟩, _⟩, hlt⟩
    dsimp only at hr₁
    subst hr₁
    exact lt_irrefl y₁ (hlt r₁ y₁ y₁ h₁ h₁)
  have hAsym : ∀ D₁ D₂ : Set (ℝ × ℝ), CurveLt D₁ D₂ → ¬ CurveLt D₂ D₁ := by
    rintro D₁ D₂ ⟨⟨r, ⟨⟨r₁, y₁⟩, h₁, hr₁⟩, ⟨⟨r₂, y₂⟩, h₂, hr₂⟩⟩, h12⟩ ⟨_, h21⟩
    dsimp only at hr₁ hr₂
    subst hr₁
    have h12' : y₁ < y₂ := h12 r₁ y₁ y₂ h₁ (by simpa [hr₂] using h₂)
    have h21' : y₂ < y₁ := h21 r₁ y₂ y₁ (by simpa [hr₂] using h₂) h₁
    exact lt_asymm h12' h21'
  have hInj : Function.Injective C := by
    intro a b hab
    rcases lt_trichotomy a b with h1 | rfl | h2
    · exact absurd (hab ▸ hLt a b h1) (hIrrefl (C b))
    · rfl
    · exact absurd (hab ▸ hLt b a h2) (hIrrefl (C b))
  have hIff : ∀ a b : I, CurveLt (C a) (C b) ↔ a < b := by
    intro a b
    refine ⟨fun h => ?_, hLt a b⟩
    rcases lt_trichotomy a b with h1 | rfl | h2
    · exact h1
    · exact absurd h (hIrrefl (C a))
    · exact absurd h (hAsym (C b) (C a) (hLt b a h2))
  let e : ((· < ·) : I → I → Prop) ≃r (fun u v : U => CurveLt u.1 v.1) :=
    { toEquiv := Equiv.ofBijective (fun a => ⟨C a, ⟨a, rfl⟩⟩)
        ⟨fun a b h => hInj (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
      map_rel_iff' := fun {a b} => hIff a b }
  have : Std.Trichotomous (fun u v : U => CurveLt u.1 v.1) :=
    ⟨fun u v h1 h2 => by
      rcases lt_trichotomy (e.symm u) (e.symm v) with h | h | h
      · exact absurd (e.symm.map_rel_iff.mp h) h1
      · exact e.symm.injective h
      · exact absurd (e.symm.map_rel_iff.mp h) h2⟩
  have : IsTrans U (fun u v : U => CurveLt u.1 v.1) :=
    ⟨fun u v w huv hvw =>
      e.symm.map_rel_iff.mp (lt_trans (e.symm.map_rel_iff.mpr huv) (e.symm.map_rel_iff.mpr hvw))⟩
  have : IsWellFounded U (fun u v : U => CurveLt u.1 v.1) :=
    ⟨Subrelation.wf (fun {u v} h => e.symm.map_rel_iff.mpr h)
      (InvImage.wf e.symm wellFounded_lt)⟩
  let hwo : IsWellOrder U (fun u v : U => CurveLt u.1 v.1) := {}
  refine ⟨U, ?_, ?_, ?_, hwo, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hCurve a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hNested a b
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (hLt a b h)
    · exact absurd rfl hne
    · exact Or.inr (hLt b a h)
  · exact (@RelIso.ordinalType_congr _ _ _ _ hwo _ e.symm).trans (Ordinal.type_toType α)
