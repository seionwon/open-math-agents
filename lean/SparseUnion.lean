import OMAStatements.S_mo_243757

/-!
# The small-subset obstruction for sparse binary sampling
Source: https://mathoverflow.net/questions/243757
Credit: @seionwon

Every representation of a coordinate vector as the sum of bounded-weight
rows occupies at most half the total number of incidences, rounded up.
The finite lemmas give the combinatorial witness used in the first-moment
bound for slowly diverging Hamming radii.
-/

namespace OMA.SparseUnion
open Finset Submodule
open scoped BigOperators

abbrev K := ZMod 2

theorem zero_or_one (x : K) : x=0 ∨ x=1 := by decide +revert

theorem mem_span_iff_subset {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module K V]
    (v : ι→V) (x : V) :
    x ∈ span K (Set.range v) ↔ ∃ J : Finset ι, ∑ i ∈ J,v i = x := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨univ.filter fun i => c i=1,?_⟩
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rcases zero_or_one (c i) with e|e <;> simp [e]
  · rintro ⟨J,h⟩
    refine ⟨fun i => if i∈J then 1 else 0,?_⟩
    calc
      _ = ∑ i, if i∈J then v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hc : i∈J <;> simp [hc]
      _ = _ := by simpa using h

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

def support (v : κ → K) : Finset κ := univ.filter fun a => v a ≠ 0

def incident (v : ι → κ → K) (J : Finset ι) (a : κ) := (J.filter fun i => v i a ≠ 0).card

omit [Fintype κ] [DecidableEq κ] in
theorem incidence_cast (v : ι → κ → K) (J : Finset ι) (a : κ) :
    (incident v J a : K) = ∑ i ∈ J, v i a := by
  classical
  rw [incident,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases zero_or_one (v i a) with e|e <;> simp [e]

omit [DecidableEq κ] in
theorem total_incidence (v : ι → κ → K) (J : Finset ι) :
    ∑ a, incident v J a = ∑ i ∈ J, (support (v i)).card := by
  classical
  simp only [incident,support,Finset.card_filter]
  exact Finset.sum_comm

def unit (z : κ) (a : κ) : K := if a=z then 1 else 0

theorem support_twice (v : ι → κ → K) (J : Finset ι) (z : κ)
    (he : ∑ i ∈ J, v i = unit z) :
    2*(J.biUnion fun i => support (v i)).card ≤ (∑ i ∈ J, (support (v i)).card)+1 := by
  classical
  let S := J.biUnion fun i => support (v i)
  have hi (a : κ) : a∈S ↔ 0 < incident v J a := by
    simp [S,support,incident,Finset.card_pos,Finset.Nonempty]
  have parity (a : κ) : (incident v J a : K) = unit z a := by
    rw [incidence_cast]
    simpa using congrFun he a
  have bound (a : κ) :
      (if a∈S then 2 else 0) ≤ incident v J a + (if a=z then 1 else 0) := by
    by_cases h : a∈S
    · have hp := (hi a).mp h
      rw [if_pos h]
      by_cases ha : a=z
      · rw [if_pos ha];omega
      · rw [if_neg ha,add_zero]
        have hc : (incident v J a : K)=0 := by simpa [unit,ha] using parity a
        have even := (ZMod.natCast_eq_zero_iff _ _).mp hc
        omega
    · simp [h]
  have sum := Finset.sum_le_sum (s:=univ) fun a _ => bound a
  rw [Finset.sum_add_distrib,total_incidence] at sum
  have hsum : (∑ a : κ, if a∈S then (2:ℕ) else 0) = 2*S.card := by
    rw [← Finset.sum_filter]
    have eq : univ.filter (fun a : κ => a∈S) = S := by ext a;simp
    simp [eq,Nat.mul_comm]
  rw [hsum] at sum
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using sum

theorem witness {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → κ → K) (z : κ) (k : ℕ) (weights : ∀ i,(support (v i)).card≤k)
    (h : unit z ∈ span K (Set.range v)) :
    ∃ J : Finset ι, J.Nonempty ∧ ∑ i ∈ J,v i = unit z ∧
      (J.biUnion fun i => support (v i)).card ≤ (k*J.card+1)/2 := by
  classical
  obtain ⟨J,hJ⟩ := (mem_span_iff_subset v (unit z)).mp h
  have nonempty : J.Nonempty := by
    by_contra! empty
    subst J
    have hz := congrFun hJ z
    simp [unit] at hz
  have total := Finset.sum_le_sum (s:=J) fun i _ => weights i
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have pair := support_twice v J z hJ
  refine ⟨J,nonempty,hJ,?_⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0<2),Nat.mul_comm _ 2,Nat.mul_comm k J.card]
  exact pair.trans (Nat.add_le_add_right total 1)

noncomputable def tuples {κ : Type*} [DecidableEq κ] {j : ℕ}
    (u : Finset κ) (l : Fin j → ℕ) : Finset (Fin j → Finset κ) :=
  Fintype.piFinset fun i => u.powersetCard (l i)

def indicator {κ : Type*} [DecidableEq κ] (u : Finset κ) (a : κ) : K := if a∈u then 1 else 0

theorem support_indicator (u : Finset κ) : support (indicator u) = u := by
  ext a
  by_cases h : a∈u <;> simp [support,indicator,h]

omit [Fintype κ] in
theorem tuples_card {j : ℕ} (u : Finset κ) (l : Fin j → ℕ) :
    (tuples u l).card = ∏ i, u.card.choose (l i) := by simp [tuples,Finset.card_powersetCard]

noncomputable def hittingTuples {κ : Type*} [Fintype κ] [DecidableEq κ] {j : ℕ}
    (l : Fin j → ℕ) (z : κ) : Finset (Fin j → Finset κ) := by
  classical
  exact (tuples univ l).filter fun f => ∑ i, indicator (f i) = unit z

theorem hittingTuples_card_le {j k h : ℕ} (l : Fin j → ℕ) (z : κ)
    (hw : ∀ i,l i≤k) (hs : (k*j+1)/2≤h) (hn : h≤Fintype.card κ) :
    (hittingTuples l z).card ≤ (Fintype.card κ).choose h * ∏ i, h.choose (l i) := by
  classical
  let O := (univ : Finset κ).powersetCard h
  have cover : hittingTuples l z ⊆ O.biUnion (fun u => tuples u l) := by
    intro f hf
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hf
    have ws (i : Fin j) : (f i).card=l i :=
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp ha) i)).2
    let S := (univ : Finset (Fin j)).biUnion f
    have bound := support_twice (fun i => indicator (f i)) univ z he
    simp only [support_indicator] at bound
    have total := Finset.sum_le_sum (s:=univ) fun (i:Fin j) _ => (ws i).le.trans (hw i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    have ub : S.card ≤ (k*j+1)/2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<2),Nat.mul_comm _ 2,Nat.mul_comm k j]
      exact bound.trans (Nat.add_le_add_right total 1)
    obtain ⟨u,sub,hc⟩ := Finset.exists_superset_card_eq (ub.trans hs) hn
    refine Finset.mem_biUnion.mpr ⟨u,Finset.mem_powersetCard.mpr ⟨u.subset_univ,hc⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_powersetCard.mpr ⟨fun a ha => sub (Finset.mem_biUnion.mpr ⟨i,mem_univ _,ha⟩),ws i⟩
  calc
    _ ≤ (O.biUnion fun u => tuples u l).card := Finset.card_le_card cover
    _ ≤ ∑ u ∈ O, (tuples u l).card := Finset.card_biUnion_le
    _ = ∑ _u ∈ O, ∏ i, h.choose (l i) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [tuples_card,(Finset.mem_powersetCard.mp hu).2]
    _ = _ := by simp [O,Finset.card_powersetCard]

theorem choose_dilution {h n : ℕ} (hn : h≤n) (l : ℕ) :
    h.choose l * n^l ≤ n.choose l * h^l := by
  have drop (i : ℕ) : (h-i)*n ≤ (n-i)*h := by
    by_cases hi : i≤h
    · have hin := hi.trans hn
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm h n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hn) _
    · simp [Nat.sub_eq_zero_of_le (show h ≤ i by omega)]
  have falling : h.descFactorial l * n^l ≤ n.descFactorial l * h^l := by
    induction l with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
      calc
        _ = ((h-i)*n)*(h.descFactorial i*n^i) := by ring
        _ ≤ ((n-i)*h)*(n.descFactorial i*h^i) := Nat.mul_le_mul (drop i) ih
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.mul_assoc,Nat.mul_assoc] at falling
  exact (Nat.le_of_mul_le_mul_left falling (Nat.factorial_pos l))

end OMA.SparseUnion
