import Mathlib

/-!
# Exactly uniform samples from a partition of a language slice

`m w` is the number of parse trees for the word w in a chosen grammar.
A deterministic automaton partitions the spellings into cells. Inside each
cell the sampler uses either all spellings or all parses. Every word with
m w>0 contributes exactly one unit of accepted weight.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace GrammarTickets

variable {W I : Type*} [Fintype W] [Fintype I] [DecidableEq I]

def fiber (cell : W → I) (i : I) : Finset W := univ.filter (fun w => cell w=i)

def parses (cell : W → I) (m : W → ℕ) (i : I) : ℕ := ∑ w ∈ fiber cell i,m w

def spell (cell : W → I) (m : W → ℕ) (i : I) : Prop := (fiber cell i).card ≤ parses cell m i

instance (cell : W → I) (m : W → ℕ) (i : I) : Decidable (spell cell m i) :=
  inferInstanceAs (Decidable ((fiber cell i).card ≤ parses cell m i))

def tickets (cell : W → I) (m : W → ℕ) (w : W) : ℕ := if spell cell m (cell w) then 1 else m w

def budget (cell : W → I) (m : W → ℕ) : ℕ :=
  ∑ i : I,min (fiber cell i).card (parses cell m i)

def size (m : W → ℕ) : ℕ := (univ.filter fun w => 0 < m w).card

omit [Fintype I] in
theorem inside_cell (cell : W → I) (m : W → ℕ) (i : I) :
    ∑ w ∈ fiber cell i,tickets cell m w = min (fiber cell i).card (parses cell m i) := by
  classical
  by_cases h : spell cell m i
  · rw [min_eq_left h]
    calc
      ∑ w ∈ fiber cell i,tickets cell m w = ∑ w ∈ fiber cell i,(1 : ℕ) := by
        apply sum_congr rfl
        intro w hw
        have eq : cell w=i := (mem_filter.mp hw).2
        simp [tickets,eq,h]
      _ = _ := by simp
  · rw [min_eq_right (le_of_not_ge h)]
    apply sum_congr rfl
    intro w hw
    have eq : cell w=i := (mem_filter.mp hw).2
    simp [tickets,eq,h]

theorem budget_eq (cell : W → I) (m : W → ℕ) : budget cell m=∑ w,tickets cell m w := by
  classical
  unfold budget
  calc (∑ i : I,min (fiber cell i).card (parses cell m i)) =
      ∑ i : I, ∑ w ∈ fiber cell i,tickets cell m w := sum_congr rfl (fun i _ => (inside_cell cell m i).symm)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun w (_ : w ∈ (univ : Finset W)) => mem_univ (cell w)) (tickets cell m)

omit [Fintype I] in
theorem ticket_pos (cell : W → I) (m : W → ℕ) {w : W} (h : 0 < m w) :
    0<tickets cell m w := by
  unfold tickets
  split <;> omega

theorem size_le_budget (cell : W → I) (m : W → ℕ) : size m ≤ budget cell m := by
  classical
  rw [budget_eq]
  calc size m = ∑ w : W,if 0 < m w then 1 else (0 : ℕ) := by simp [size,sum_boole]
    _ ≤ _ := by
      apply sum_le_sum
      intro w _
      split
      next h => exact ticket_pos cell m h
      next => exact Nat.zero_le _

def emit (cell : W → I) (m : W → ℕ) (w : W) : ℝ :=
  ((tickets cell m w : ℕ) : ℝ)/(budget cell m) *
    (if m w=0 then 0 else ((tickets cell m w : ℕ) : ℝ)⁻¹)

theorem emission (cell : W → I) (m : W → ℕ) (w : W) :
    emit cell m w = if 0 < m w then ((budget cell m : ℕ) : ℝ)⁻¹ else 0 := by
  by_cases pos : 0 < m w
  · have h : (tickets cell m w : ℝ)≠0 := by exact_mod_cast (ticket_pos cell m pos).ne'
    simp only [emit,if_pos pos,if_neg pos.ne',div_eq_mul_inv]
    rw [mul_right_comm, mul_inv_cancel₀ h, one_mul]
  · have zero : m w=0 := by omega
    simp [emit,zero]

theorem success (cell : W → I) (m : W → ℕ) :
    ∑ w,emit cell m w=(size m : ℝ)/(budget cell m : ℕ) := by
  classical
  simp only [emission]
  rw [← Finset.sum_filter]
  simp [size,div_eq_mul_inv]

theorem conditional_uniform (cell : W → I) (m : W → ℕ) (nonempty : 0 < size m) (w : W) :
    emit cell m w / (∑ v,emit cell m v) = if 0 < m w then ((size m : ℕ):ℝ)⁻¹ else 0 := by
  have budgetPos : 0<budget cell m := nonempty.trans_le (size_le_budget cell m)
  have bn : (budget cell m : ℝ)≠0 := by exact_mod_cast budgetPos.ne'
  rw [success,emission]
  by_cases yes : 0 < m w
  · simp [yes,div_eq_mul_inv,bn]
  · simp [yes]

theorem expected_trials (cell : W → I) (m : W → ℕ) (nonempty : 0 < size m) :
    ∑' k : ℕ,(1-(∑ w,emit cell m w))^k = (budget cell m : ℝ)/(size m : ℕ) := by
  have bounded : (size m : ℝ) ≤ budget cell m := by exact_mod_cast size_le_budget cell m
  have sp : 0<(size m : ℝ) := by exact_mod_cast nonempty
  have bp : 0<(budget cell m : ℝ) := sp.trans_le bounded
  rw [success,tsum_geometric_of_lt_one (sub_nonneg.mpr ((div_le_one bp).mpr bounded))
    (sub_lt_self _ (div_pos sp bp))]
  rw [sub_sub_cancel,inv_div]

/-- Summing cellwise minima never costs more tickets than either global
proposal. The same calculation within each old cell gives monotonicity
under refinement. -/
theorem sum_min_le {J : Type*} (S : Finset J) (a b : J → ℕ) :
    (∑ j ∈ S,min (a j) (b j)) ≤ min (∑ j ∈ S,a j) (∑ j ∈ S,b j) := by
  exact le_min (sum_le_sum fun j _ => min_le_left _ _) (sum_le_sum fun j _ => min_le_right _ _)

theorem budget_le_global (cell : W → I) (m : W → ℕ) :
    budget cell m ≤ min (Fintype.card W) (∑ w,m w) := by
  classical
  have mass : ∀ f : W → ℕ, (∑ i : I, ∑ w ∈ fiber cell i,f w) = ∑ w,f w :=
    fun f => Finset.sum_fiberwise_of_maps_to (fun w (_ : w ∈ (univ : Finset W)) => mem_univ (cell w)) f
  have words : (∑ i : I,(fiber cell i).card)=Fintype.card W := by simpa using mass (fun _ => 1)
  simpa only [budget,words,parses,mass] using sum_min_le univ (fun i => (fiber cell i).card) (parses cell m)

#print axioms conditional_uniform
#print axioms expected_trials
#print axioms budget_le_global
end GrammarTickets
