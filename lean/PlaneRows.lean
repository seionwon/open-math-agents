import Mathlib

/-! Diagonal interlacing patterns for transpose-symmetric boxed plane partitions.
The two constructions explicitly read and write the entries of the square. -/
namespace PlaneRows

def Box (a c : ℕ) := {m : Fin a → Fin a → Fin (c+1) //
  (∀ i j, m i j = m j i) ∧ (∀ i, Antitone (m i)) ∧ (∀ j, Antitone fun i => m i j)}

def Pattern (a c : ℕ) := {h : ℕ → ℕ → Fin (c+1) //
  (∀ d i, a ≤ i+d → h d i = 0) ∧ ∀ d i, i+d+1<a →
    h (d+1) i ≤ h d i ∧ h d (i+1) ≤ h (d+1) i}

def diagonal {a c : ℕ} (m : Box a c) (d i : ℕ) : Fin (c+1) :=
  if h : i+d<a then m.val ⟨i,by omega⟩ ⟨i+d,h⟩ else 0

private theorem diagonal_inside {a c : ℕ} (m : Box a c) {i d : ℕ} (h : i+d<a) :
    diagonal m d i=m.val ⟨i,by omega⟩ ⟨i+d,h⟩ := dif_pos h

def patternOf {a c : ℕ} (m : Box a c) : Pattern a c := by
  refine ⟨diagonal m,?_,?_⟩
  · intro d i h
    exact dif_neg (by omega)
  · intro d i h
    rw [diagonal_inside m (show i+(d+1)<a by omega),
      diagonal_inside m (show i+d<a by omega),diagonal_inside m (show (i+1)+d<a by omega)]
    constructor
    · apply m.property.2.1
      change i+d ≤ i+(d+1)
      omega
    · have same : i+1+d=i+(d+1) := by omega
      simp only [same]
      apply m.property.2.2
      change i ≤ i+1
      omega

def cell {c : ℕ} (h : ℕ → ℕ → Fin (c+1)) (i j : ℕ) : Fin (c+1) :=
  if i≤j then h (j-i) i else h (i-j) j

private theorem cell_upper {c : ℕ} (h : ℕ → ℕ → Fin (c+1)) {i j : ℕ} (le : i≤j) :
    cell h i j = h (j-i) i := if_pos le

private theorem cell_lower {c : ℕ} (h : ℕ → ℕ → Fin (c+1)) {i j : ℕ} (le : j ≤ i) :
    cell h i j = h (i-j) j := by
  rcases le.eq_or_lt with eq|lt
  · subst j; simp [cell]
  · exact if_neg (by omega)

private theorem cell_symm {c : ℕ} (h : ℕ → ℕ → Fin (c+1)) (i j : ℕ) :
    cell h i j=cell h j i := by
  rcases le_total i j with le|le
  · rw [cell_upper h le,cell_lower h le]
  · rw [cell_lower h le,cell_upper h le]

private theorem cell_right {a c : ℕ} (h : Pattern a c) {i : ℕ} (inside : i<a) :
    Antitone (cell h.val i) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases upper : i≤j
  · rw [cell_upper h.val (show i≤j+1 by omega),cell_upper h.val upper]
    by_cases bound : j+1<a
    · have step := (h.property.2 (j-i) i (by omega)).1
      rw [show j+1-i=(j-i)+1 by omega]
      exact step
    · rw [h.property.1 (j+1-i) i (by omega)]
      exact Fin.zero_le _
  · have lower : j+1 ≤ i := by omega
    rw [cell_lower h.val lower,cell_lower h.val (show j ≤ i by omega)]
    have step := (h.property.2 (i-(j+1)) j (by omega)).2
    rw [show i-j=(i-(j+1))+1 by omega]
    exact step

def boxOf {a c : ℕ} (h : Pattern a c) : Box a c := by
  refine ⟨fun i j => cell h.val i.val j.val,?_,?_,?_⟩
  · exact fun i j => cell_symm _ _ _
  · exact fun i _ _ eq => cell_right h i.isLt eq
  · intro j i k eq
    change cell h.val k.val j.val ≤ cell h.val i.val j.val
    rw [cell_symm _ i.val j.val,cell_symm _ k.val j.val]
    exact cell_right h j.isLt eq

/-- Explicit transposition-symmetric reconstruction, including the empty box. -/
def equivalence (a c : ℕ) : Box a c ≃ Pattern a c where
  toFun := patternOf
  invFun := boxOf
  left_inv m := by
    apply Subtype.ext
    funext i j
    change cell (diagonal m) i.val j.val = m.val i j
    rcases le_total i.val j.val with le|le
    · rw [cell_upper _ le,diagonal_inside m (show i.val+(j.val-i.val)<a by omega)]
      apply congrArg (m.val i)
      exact Fin.ext (by dsimp; omega)
    · rw [cell_lower _ le,diagonal_inside m (show j.val+(i.val-j.val)<a by omega),m.property.1 i j]
      apply congrArg (m.val j)
      exact Fin.ext (by dsimp; omega)
  right_inv h := by
    apply Subtype.ext
    funext d i
    change diagonal (boxOf h) d i = h.val d i
    by_cases inside : i+d<a
    · rw [diagonal_inside _ inside]
      change cell h.val i (i+d) = h.val d i
      rw [cell_upper _ (by omega),Nat.add_sub_cancel_left]
    · rw [diagonal,dif_neg inside,h.property.1 d i (by omega)]

end PlaneRows
#print axioms PlaneRows.equivalence
