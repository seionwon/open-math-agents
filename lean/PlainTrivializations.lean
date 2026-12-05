import Mathlib

/- Counting contiguous inverse-palindrome factorizations on a doubled word.
In a word of length 2N we put the odd-position letters on the left and
the inverses of the even-position letters on the right. -/
namespace PlainTrivializations
noncomputable section

variable {N : ℕ}

def reflection (c : Composition N) : Equiv.Perm (Fin N) :=
  c.blocksFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun i => @Fin.revPerm (c.blocksFun i))).trans c.blocksFinEquiv)

@[simp] theorem reflection_embedding (c : Composition N) (i : Fin c.length)
    (j : Fin (c.blocksFun i)) :
    reflection c (c.blocksFinEquiv ⟨i,j⟩) = c.blocksFinEquiv ⟨i,j.rev⟩ := by
  simp [reflection, Fin.revPerm]

@[simp] theorem reflection_twice (c : Composition N) (i : Fin N) :
    reflection c (reflection c i) = i := by
  obtain ⟨⟨s,t⟩, rfl⟩ := c.blocksFinEquiv.surjective i
  simp

abbrev Word (N : ℕ) (A : Type*) := Fin N ⊕ Fin N → A

def Accepts {A : Type*} (c : Composition N) (w : Word N A) : Prop :=
  ∀ i, w (.inl i) = w (.inr (reflection c i))

/-- Each encoded block is an inverse-palindrome exactly when its odd and
inverted even letters agree at reflected offsets. -/
theorem accepts_iff_blocks {A : Type*} (c : Composition N) (w : Word N A) :
    Accepts c w ↔ ∀ i (j : Fin (c.blocksFun i)),
      w (.inl (c.blocksFinEquiv ⟨i,j⟩)) = w (.inr (c.blocksFinEquiv ⟨i,j.rev⟩)) := by
  constructor
  · intro h i j
    simpa using h (c.blocksFinEquiv ⟨i,j⟩)
  · intro h x
    obtain ⟨⟨i,j⟩, rfl⟩ := c.blocksFinEquiv.surjective x
    simpa using h i j

/-- A fixed cut pattern admits one choice of letters per odd position. -/
def singleEquiv {A : Type*} (c : Composition N) :
    {w : Word N A // Accepts c w} ≃ (Fin N → A) where
  toFun w i := w.val (.inl i)
  invFun f := ⟨Sum.elim f (f ∘ (reflection c).symm), by intro i; simp⟩
  left_inv w := by
    apply Subtype.ext
    funext x
    cases x with
    | inl i => rfl
    | inr i => simpa using w.property ((reflection c).symm i)
  right_inv _ := rfl

def multiplicity {A : Type*} (w : Word N A) : ℕ :=
  Nat.card {c : Composition N // Accepts c w}

def edge {k : ℕ} (g : Fin k → Composition N) (x y : Fin N ⊕ Fin N) : Prop :=
  ∃ j i, x = .inl i ∧ y = .inr (reflection (g j) i)

def components {k : ℕ} (g : Fin k → Composition N) := Quot (edge g)

instance {k : ℕ} (g : Fin k → Composition N) : Finite (components g) :=
  Finite.of_surjective _ (Quot.mk_surjective (r := edge g))

/-- A coloring compatible with all cuts descends uniquely to the component set. -/
def coloringEquiv {A : Type*} {k : ℕ} (g : Fin k → Composition N) :
    {w : Word N A // ∀ j, Accepts (g j) w} ≃ (components g → A) where
  toFun w := Quot.lift w.val (by
    rintro x y ⟨j,i,rfl,rfl⟩
    exact w.property j i)
  invFun f := ⟨fun i => f (Quot.mk _ i), fun j i =>
    congrArg f (Quot.sound ⟨j,i,rfl,rfl⟩)⟩
  left_inv _ := rfl
  right_inv f := by funext x; exact Quot.inductionOn x (fun _ => rfl)

def exchange {A : Type*} (k : ℕ) :
    (Σ w : Word N A, Fin k → {c : Composition N // Accepts c w}) ≃
      Σ g : Fin k → Composition N, {w : Word N A // ∀ j, Accepts (g j) w} where
  toFun z := ⟨fun j => (z.2 j).1, ⟨z.1, fun j => (z.2 j).2⟩⟩
  invFun z := ⟨z.2.1, fun j => ⟨z.1 j,z.2.2 j⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All raw moments, including k=2 and the empty-word case. -/
theorem moment (A : Type*) [Fintype A] (N k : ℕ) :
    ∑ w : Word N A, multiplicity w ^ k =
      ∑ g : Fin k → Composition N, Fintype.card A ^ Nat.card (components g) := by
  classical
  let (g : Fin k → Composition N) := Fintype.ofFinite (components g)
  have hg (g : Fin k → Composition N) :
      Fintype.card {w : Word N A // ∀ j, Accepts (g j) w} =
        Fintype.card A ^ Nat.card (components g) := by
    rw [Fintype.card_congr (coloringEquiv (A := A) g), Fintype.card_fun, Nat.card_eq_fintype_card]
  have h := Fintype.card_congr (exchange (A := A) (N := N) k)
  simpa only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, hg, multiplicity,
    Nat.card_eq_fintype_card] using h

def injectiveExchange {A : Type*} (k : ℕ) :
    (Σ w : Word N A, Fin k ↪ {c : Composition N // Accepts c w}) ≃
      Σ g : Fin k ↪ Composition N, {w : Word N A // ∀ j, Accepts (g j) w} where
  toFun z := ⟨z.2.trans (Function.Embedding.subtype _),
    ⟨z.1, fun j => (z.2 j).2⟩⟩
  invFun z := ⟨z.2.1, ⟨fun j => ⟨z.1 j,z.2.2 j⟩,
    fun _ _ h => z.1.injective (congrArg Subtype.val h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Falling-factorial moments give the full finite multiplicity distribution. -/
theorem factorialMoment (A : Type*) [Fintype A] (N k : ℕ) :
    ∑ w : Word N A, (multiplicity w).descFactorial k =
      ∑ g : Fin k ↪ Composition N, Fintype.card A ^ Nat.card (components g) := by
  classical
  let (g : Fin k ↪ Composition N) := Fintype.ofFinite (components g)
  have hg (g : Fin k ↪ Composition N) :
      Fintype.card {w : Word N A // ∀ j, Accepts (g j) w} =
        Fintype.card A ^ Nat.card (components g) := by
    rw [Fintype.card_congr (coloringEquiv (A := A) g), Fintype.card_fun, Nat.card_eq_fintype_card]
  have h := Fintype.card_congr (injectiveExchange (A := A) (N := N) k)
  simpa only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin, hg,
    multiplicity, Nat.card_eq_fintype_card] using h

end
end PlainTrivializations
