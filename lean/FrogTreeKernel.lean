import Mathlib

/-!
# Final delivery profiles in the rooted frog game

The written metric argument identifies the only possible one-, two-, and
three-vertex final deliveries in a tree of target eccentricity at most three.
This file classifies the resulting branch partitions for arbitrarily many
children, and checks the matching-capacity and leaf-trimming arithmetic.
-/
namespace FrogTreeKernel

def Ordinary (k : ℕ) : Prop := k = 1 ∨ k = 2

/-- Shapes of the one block using the depth-one hub. The other
depth-two vertices support a pair or a sibling triple. -/
inductive BranchTiling {ι : Type*} (b : ι → ℕ) : Prop
  | direct (ordinary : ∀ v, Ordinary (b v))
  | pair (i : ι) (empty : b i = 0) (rest : ∀ v, v ≠ i → Ordinary (b v))
  | sameTriple (i : ι) (leaf : b i = 1) (rest : ∀ v, v ≠ i → Ordinary (b v))
  | otherTriple (i j : ι) (different : i ≠ j) (empty : b i = 0)
      (leaves : b j = 2 ∨ b j = 3) (rest : ∀ v, v ≠ i → v ≠ j → Ordinary (b v))

/-- At most one empty and one triple child, and a triple child needs an empty child. -/
def Good {ι : Type*} (b : ι → ℕ) : Prop :=
  (∀ v, b v ≤ 3) ∧
  (∀ i j, b i = 0 → b j = 0 → i = j) ∧
  (∀ i j, b i = 3 → b j = 3 → i = j) ∧
  ((∃ j, b j = 3) → ∃ i, b i = 0)

theorem branch_iff {ι : Type*} (b : ι → ℕ) : BranchTiling b ↔ Good b := by
  classical
  constructor
  · intro cert
    cases cert with
    | direct all =>
      unfold Good
      have only (u : ι) := all u
      simp only [Ordinary] at only
      grind
    | pair i hi rest =>
      have cases' (v : ι) : (v = i ∧ b v = 0) ∨ b v = 1 ∨ b v = 2 := by
        by_cases h : v = i
        · exact Or.inl ⟨h,h ▸ hi⟩
        · exact Or.inr (rest v h)
      unfold Good
      grind
    | sameTriple i hi rest =>
      have cases' (v : ι) : b v = 1 ∨ b v = 2 := by
        by_cases h : v = i
        · exact Or.inl (h ▸ hi)
        · exact rest v h
      unfold Good
      grind
    | otherTriple i j ne hi hj rest =>
      have cases' (v : ι) : (v = i ∧ b v = 0) ∨ (v = j ∧ (b v = 2 ∨ b v = 3)) ∨
          b v = 1 ∨ b v = 2 := by
        by_cases h : v = i
        · exact Or.inl ⟨h,h ▸ hi⟩
        by_cases k : v = j
        · exact Or.inr (Or.inl ⟨k,k ▸ hj⟩)
        · exact Or.inr (Or.inr (rest v h k))
      have found : ∃ u, b u = 0 := ⟨i,hi⟩
      unfold Good
      grind
  · rintro ⟨cap,oneZero,oneThree,needsZero⟩
    by_cases ht : ∃ j, b j = 3
    · obtain ⟨i,hi⟩ := needsZero ht
      obtain ⟨j,hj⟩ := ht
      refine .otherTriple i j (by intro h; subst j; omega) hi (Or.inr hj) ?_
      intro v hvi hvj
      have a : b v ≠ 0 := fun h => hvi (oneZero _ _ h hi)
      have c : b v ≠ 3 := fun h => hvj (oneThree _ _ h hj)
      have := cap v
      unfold Ordinary
      omega
    · push Not at ht
      by_cases hz : ∃ i, b i = 0
      · obtain ⟨i,hi⟩ := hz
        refine .pair i hi ?_
        intro v hvi
        have a : b v ≠ 0 := fun h => hvi (oneZero _ _ h hi)
        have := cap v
        have := ht v
        unfold Ordinary
        omega
      · push Not at hz
        apply BranchTiling.direct
        intro v
        have := cap v
        have := ht v
        have := hz v
        unfold Ordinary
        omega

/-- Disjoint final blocks with different bases, each delivering its own
cardinality. A singleton can only originate next to the target. -/
theorem far_capacity {α β : Type*} [DecidableEq α] (blocks : Finset β)
    (group : β → Finset α) (far : Finset α) (e μ : ℕ)
    (cover : far ⊆ blocks.biUnion group)
    (sizes : ∀ b ∈ blocks, (group b).card ≤ e)
    (packing : blocks.card ≤ μ) : far.card ≤ μ * e := by
  calc
    far.card ≤ (blocks.biUnion group).card := Finset.card_le_card cover
    _ ≤ ∑ b ∈ blocks, (group b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ blocks, e := Finset.sum_le_sum sizes
    _ = blocks.card * e := by simp
    _ ≤ μ * e := Nat.mul_le_mul_right e packing

/-- A non-leaf neighbor has its own private far child. At most capacity-p
pendant neighbors can occur in the large delivery groups. -/
theorem kernel_size (p nonleaf leaves capacity e μ : ℕ) (farFits : p ≤ capacity)
    (injects : nonleaf ≤ p) (keep : leaves ≤ capacity-p)
    (bounded : capacity ≤ μ*e) (geodesic : e ≤ 2*μ+1) :
    1 + p + nonleaf + leaves ≤ 1 + 2*μ*(2*μ+1) := by
  have cap := bounded.trans (Nat.mul_le_mul_left μ geodesic)
  rw [Nat.mul_assoc 2 μ (2*μ+1)]
  omega

end FrogTreeKernel
