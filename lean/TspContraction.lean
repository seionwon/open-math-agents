import Mathlib

/-! Exact lifting costs for an edge in an undirected Hamiltonian tour.
The outside edge weights are kept when the edge is contracted. -/
namespace TspContraction

/-- Two possible orientations of the edge being contracted. -/
def liftCost (u v : ℕ → ℝ) (i j : ℕ) : ℝ := min (u i+v j) (v i+u j)

lemma lift_formula (u v : ℕ → ℝ) (i j : ℕ) :
    liftCost u v i j = v i+v j+min (u i-v i) (u j-v j) := by
  unfold liftCost
  rcases le_total (u i-v i) (u j-v j) with h | h
  · rw [min_eq_left h,min_eq_left (by linarith : u i+v j ≤ v i+u j)]
    ring
  · rw [min_eq_right h,min_eq_right (by linarith : v i+u j ≤ u i+v j)]
    ring

/-- After sorting the differences, the normalized lift cost of i<j is f i. -/
def OneStar (f : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ s : ℕ → ℝ, ∀ i j, i < j → j < d → s i+s j=f i

/-- The smallest and largest profile differences may vary freely. Every
interior difference must coincide, and that condition is sufficient. -/
theorem one_star_iff (f : ℕ → ℝ) (d : ℕ) :
    OneStar f d ↔ ∀ i, 1 ≤ i → i+1 < d → f i=f 1 := by
  constructor
  · rintro ⟨s,h⟩ i lo hi
    rcases eq_or_lt_of_le lo with same | above
    · rw [same]
    have x := h 0 1 (by omega) (by omega)
    have y := h i (i+1) (by omega) hi
    have z := h 0 i (by omega) (by omega)
    have t := h 1 (i+1) (by omega) hi
    linarith
  · intro middle
    refine ⟨fun i => if i=0 then f 0-f 1/2 else f 1/2,?_⟩
    intro i j ij jd
    have jpos : j ≠ 0 := by omega
    simp only [if_neg jpos]
    split_ifs with zero
    · subst i; ring
    · rw [middle i (by omega) (by omega)]; ring

/-- Sorted differences 0,1,2,3 obstruct one star on four outside vertices. -/
example : ¬ OneStar (fun i => (i:ℝ)) 4 := by
  intro h
  have no := (one_star_iff _ _).mp h 2 (by decide) (by decide)
  norm_num at no

/-- A collection of additive star costs dominates the lift cost if every
member is at least as expensive as the true normalized local cost. -/
def Dominates {B : Type*} (s : B → ℕ → ℝ) (f : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ b i j, i<j → j<d → f i ≤ s b i+s b j

/-- If the differences are strictly increasing, no dominating star can
attain the lift cost for two disjoint pairs with overlapping intervals. -/
lemma crossing_obstruction {B : Type*} {s : B → ℕ → ℝ} {f : ℕ → ℝ} {d : ℕ}
    (strict : StrictMono f) (dom : Dominates s f d) (b : B) {i j k h : ℕ}
    (ij : i<j) (jk : j<k) (kh : k<h) (hd : h<d)
    (first : s b i+s b k=f i) (second : s b j+s b h=f j) : False := by
  have lower₁ := dom b i j ij (by omega)
  have lower₂ := dom b k h kh hd
  have gap := strict jk
  linarith

/-- A minimum of ordinary stars that reproduces every pair needs at least
floor(d/2) branches on a strictly increasing difference profile. -/
theorem branch_lower_bound {B : Type*} [Fintype B] (s : B → ℕ → ℝ) (f : ℕ → ℝ) (d : ℕ)
    (strict : StrictMono f) (dom : Dominates s f d)
    (attained : ∀ i j, i<j → j<d → ∃ b, s b i+s b j=f i) :
    d/2 ≤ Fintype.card B := by
  classical
  let branch (i : Fin (d/2)) := Classical.choose (attained i (d/2+i) (by omega) (by omega))
  have eq (i : Fin (d/2)) : s (branch i) i+s (branch i) (d/2+i)=f i :=
    Classical.choose_spec (attained i (d/2+i) (by omega) (by omega))
  have neq (i j : Fin (d/2)) (lt : i<j) : branch i ≠ branch j := by
    intro same
    have e := eq j
    rw [← same] at e
    exact crossing_obstruction strict dom (branch i) lt (by omega) (by omega) (by omega) (eq i) e
  have inj : Function.Injective branch := by
    intro i j h
    rcases lt_trichotomy i j with lt | same | gt
    · exact (neq i j lt h).elim
    · exact same
    · exact (neq j i gt h.symm).elim
  simpa using Fintype.card_le_of_injective branch inj

/-- A star for each possible distinguished neighbor recovers every lift cost
by taking the least value over the stars. -/
noncomputable def star (f : ℕ → ℝ) (C : ℝ) (w i : ℕ) : ℝ :=
  if i=w then f i-C/2 else C/2

theorem star_envelope (f : ℕ → ℝ) (C : ℝ) (d : ℕ) (bound : ∀ i<d, f i≤C)
    {i j : ℕ} (ne : i≠j) (hi : i<d) (hj : j<d) :
    IsLeast {x : ℝ | ∃ w<d, x=star f C w i+star f C w j} (min (f i) (f j)) := by
  constructor
  · rcases le_total (f i) (f j) with h | h
    · exact ⟨i,hi,by simp [star,ne.symm,min_eq_left h]⟩
    · refine ⟨j,hj,?_⟩
      simp [star,ne,min_eq_right h]
  · rintro x ⟨w,_,rfl⟩
    by_cases iw : i=w
    · subst w; simp [star,ne.symm]
    by_cases jw : j=w
    · subst w
      simp [star,ne]
    simp only [star,if_neg iw,if_neg jw]
    exact (min_le_left (f i) (f j)).trans (by linarith [bound i hi])

end TspContraction
#print axioms TspContraction.one_star_iff
#print axioms TspContraction.branch_lower_bound
#print axioms TspContraction.star_envelope
