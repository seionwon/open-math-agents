import Mathlib

/-! The coefficient of (q)_k counts the admissible partitions with k blocks.
Apply this to rook adjacency on a labelled rectangular board.
Credit: @seionwon. Source: https://mathoverflow.net/questions/19486 -/
open Function Finset
noncomputable section
namespace OMA.RookPartitions

variable {V A : Type*} (G : V → V → Prop)
abbrev Proper (A : Type*) := { f : V → A // ∀ x y, G x y → f x ≠ f y }
abbrev Admissible := { s : Setoid V // ∀ x y, G x y → ¬ s.r x y }

private def partition (f : Proper G A) : Admissible G := ⟨Setoid.ker f.val,f.property⟩

private def palette (s : Admissible G) :
    {f : Proper G A // partition G f = s} ≃ (Quotient s.val ↪ A) where
  toFun F := by
    have he : Setoid.ker F.val.val = s.val := congrArg Subtype.val F.property
    refine ⟨Quotient.lift F.val.val ?_,?_⟩
    · intro x y h; change (Setoid.ker F.val.val).r x y; rwa [he]
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      apply Quotient.sound
      rw [← he]
      exact h
  invFun u := by
    let f (v : V) := u (Quotient.mk s.val v)
    have proper : ∀ x y, G x y → f x ≠ f y := by
      intro x y h he
      exact s.property x y h (Quotient.exact (u.injective he))
    refine ⟨⟨f,proper⟩,Subtype.ext ?_⟩
    apply Setoid.ext
    intro x y
    change (u (Quotient.mk s.val x) = u (Quotient.mk s.val y)) ↔ s.val.r x y
    exact u.injective.eq_iff.trans Quotient.eq
  left_inv _ := by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv u := by
    apply Embedding.ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)

private instance finiteSetoids [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => s.r) (fun _ _ h => Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))

noncomputable local instance [Fintype V] : Fintype (Admissible G) := Fintype.ofFinite _

theorem fallingFactorialCount [Fintype V] [Fintype A] :
    Nat.card (Proper G A) =
      ∑ s : Admissible G, (Fintype.card A).descFactorial (Nat.card (Quotient s.val)) := by
  classical
  let _ : Fintype (Proper G A) := Fintype.ofFinite _
  let _ (s : Admissible G) : Fintype (Quotient s.val) := Fintype.ofFinite _
  let _ (s : Admissible G) : Fintype {f : Proper G A // partition G f = s} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,← Fintype.card_congr (Equiv.sigmaFiberEquiv (partition G (A:=A))),Fintype.card_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.card_congr (palette G s),Fintype.card_embedding_eq,Nat.card_eq_fintype_card]

def adjacent {r m : ℕ} (x y : Fin r × Fin m) := x ≠ y ∧ (x.1=y.1 ∨ x.2=y.2)

end OMA.RookPartitions
