import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

open OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R3

theorem decoratedRayModel {A D : Type*} (d : D) (G : SimpleGraph (A ⊕ (ℕ × D)))
    (spine : G.Adj (.inr (0,d)) (.inr (1,d)))
    (translate : ∀ (i j : ℕ) (x y : D), G.Adj (.inr (i,x)) (.inr (j,y)) →
      G.Adj (.inr (i+1,x)) (.inr (j+1,y)))
    (attach : ∀ a (i : ℕ) (x : D), G.Adj (.inl a) (.inr (i,x)) →
      (i = 0 ∧ x = d) ∨ G.Adj (.inl a) (.inr (i+1,x))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let step : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let s := (Function.Embedding.refl A).sumMap (step.prodMap (.refl D))
  let root : A ⊕ (ℕ × D) := .inr (0,d)
  have missing : root ∉ Set.range s := by
    rintro ⟨a | ⟨i,x⟩,h⟩
    · change Sum.inl a = Sum.inr (0,d) at h
      cases h
    · change Sum.inr (i+1,x) = Sum.inr (0,d) at h
      exact Nat.succ_ne_zero i (congrArg Prod.fst (Sum.inr.inj h))
  apply contract_model G s root root missing spine.symm
  rintro (a | ⟨i,x⟩) (b | ⟨j,y⟩) h
  · exact Or.inl h
  · rcases attach a j y h with ⟨rfl,rfl⟩ | h'
    · exact Or.inr (Or.inr ⟨rfl,h⟩)
    · exact Or.inl h'
  · rcases attach b i x h.symm with ⟨rfl,rfl⟩ | h'
    · exact Or.inr (Or.inl ⟨rfl,h⟩)
    · exact Or.inl h'.symm
  · exact Or.inl (translate i j x y h)

