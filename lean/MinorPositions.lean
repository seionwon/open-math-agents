import Mathlib

/- Promoting a lower set to the beginning of an arbitrary well-order
extension, then placing a specified element immediately after it. -/
namespace MinorPositions
noncomputable section
open Classical

variable {α : Type*}

def stage (D : Set α) (g x : α) : ℕ :=
  if x ∈ D then 0 else if x = g then 1 else 2

def promoted (D : Set α) (g : α) (r : α → α → Prop) :=
  (Prod.Lex (· < ·) r).onFun (fun x => (stage D g x, x))

instance (D : Set α) (g : α) (r : α → α → Prop) [IsWellOrder α r] :
    IsWellOrder α (promoted D g r) :=
  (show Function.Injective (fun x : α => (stage D g x, x)) from
    fun _ _ h => congrArg Prod.snd h).isWellOrder (Prod.Lex ((· < ·) : ℕ → ℕ → Prop) r)

theorem stage_mono {p : α → α → Prop} {D : Set α} {g x y : α}
    (down : ∀ {u v}, p u v → v ∈ D → u ∈ D)
    (pred : ∀ {u}, p u g → u ∈ D) (h : p x y) :
    stage D g x ≤ stage D g y := by
  by_cases hy : y ∈ D
  · simp [stage, hy, down h hy]
  by_cases hgy : y = g
  · subst y
    simp [stage, hy, pred h]
  · simp [stage, hy, hgy]
    by_cases hx : x ∈ D
    · simp only [if_pos hx]; decide
    · simp only [if_neg hx]
      split <;> decide

theorem extends_relation {p r : α → α → Prop} {D : Set α} {g : α}
    (down : ∀ {u v}, p u v → v ∈ D → u ∈ D)
    (pred : ∀ {u}, p u g → u ∈ D) (ext : ∀ {u v}, p u v → r u v)
    {x y : α} (h : p x y) : promoted D g r x y := by
  change Prod.Lex _ _ (_,_) (_,_)
  rw [Prod.lex_def]
  rcases (stage_mono down pred h).lt_or_eq with hs|hs
  · exact Or.inl hs
  · exact Or.inr ⟨hs, ext h⟩

theorem predecessors {D : Set α} {g : α} (hg : g ∉ D)
    (r : α → α → Prop) [IsWellOrder α r] (x : α) :
    promoted D g r x g ↔ x ∈ D := by
  change Prod.Lex _ _ (_,_) (_,_) ↔ _
  rw [Prod.lex_def]
  by_cases hx : x ∈ D
  · simp [stage, hx, hg]
  by_cases h : x = g
  · subst x
    simp [stage, hg, irrefl]
  · simp [stage, hx, hg, h]

theorem exact_rank {D : Set α} {g : α} (hg : g ∉ D)
    (r : α → α → Prop) [IsWellOrder α r] (hfin : D.Finite) :
    Ordinal.typein (promoted D g r) g = (D.ncard : Ordinal) := by
  let pred : Set α := {x | promoted D g r x g}
  have he : pred = D := Set.ext (predecessors hg r)
  have hf : pred.Finite := he ▸ hfin
  let := hf.fintype
  change Ordinal.type (Subrel (promoted D g r) (· ∈ pred)) = _
  rw [Ordinal.type_fintype]
  congr 1
  rw [← he, Set.ncard_eq_toFinset_card pred hf]
  simp

end
end MinorPositions
