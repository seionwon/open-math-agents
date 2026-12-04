import OMAReductions.R_oeis_a354255_R1
import Mathlib

-- Reduction oeis-a354255.R1.H2.R1 of step oeis-a354255.R1.H2
-- Credit: @seionwon

namespace OMA.R_oeis_a354255_R1_H2_R1
open OMA.S_oeis_a354255

/-- At an even term's release, the immediately preceding value bounds a still-unused
positive power of two. This concerns only the prefix through position 2*i. -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2 ∣ b i → ∃ a : ℕ, 0 < a ∧ 2^a ≤ b (2*i) ∧
    ∀ j, 1 ≤ j → j ≤ 2*i → b j ≠ 2^a

/-- Only an odd candidate sharing a factor with the departing even value needs a new
comparison. An unused candidate below the previous term and coprime to the retained
window has a smaller admissible even competitor. -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2 ∣ b i → ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → m < b (2*i) →
    ¬ Nat.Coprime m (b i) → (∀ j, 1 ≤ j → j ≤ 2*i → b j ≠ m) →
    (∀ j, i < j → j ≤ 2*i → Nat.Coprime m (b j)) →
    ∃ e : ℕ, 0 < e ∧ 2 ∣ e ∧ e < m ∧ (∀ j, 1 ≤ j → j ≤ 2*i → b j ≠ e) ∧
      ∀ j, i < j → j ≤ 2*i → Nat.Coprime e (b j)

lemma prefix_map (n : ℕ) :
    terms n = (List.range n).map (fun j => OMA.S_oeis_a354255.next (terms j)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.range_succ, List.map_append, ← ih]; rfl

lemma prefix_length (n : ℕ) : (terms n).length = n := by rw [prefix_map,List.length_map,List.length_range]

lemma term_succ (i : ℕ) : b (i+1) = OMA.S_oeis_a354255.next (terms i) := by
  simp only [b,terms,Nat.add_sub_cancel,List.getD_append_right _ _ _ _ (by rw [prefix_length]),
    prefix_length,Nat.sub_self]
  rfl

lemma prefix_indexed (n : ℕ) : terms n = (List.range n).map (fun j => b (j+1)) := by
  simpa only [term_succ] using prefix_map n

lemma prefix_mem {n x : ℕ} : x ∈ terms n ↔ ∃ i < n, b (i+1) = x := by
  simp [prefix_indexed]

lemma window_mem {n x : ℕ} :
    x ∈ (terms n).drop (n/2) ↔ ∃ i, n/2 ≤ i ∧ i < n ∧ b (i+1) = x := by
  rw [prefix_indexed, List.mem_drop_iff_getElem]
  simp only [List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨n/2+j,by omega,by omega,e⟩
  · rintro ⟨i,lo,hi,e⟩
    exact ⟨i-n/2,by omega,by simpa only [Nat.add_sub_of_le lo] using e⟩

lemma least_on_list (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length-(L.length+1)/2), Nat.Coprime m x} (OMA.S_oeis_a354255.next L) := by
  classical
  let M := L.toFinset.sup id
  obtain ⟨p,lp,hp⟩ := Nat.exists_infinite_primes (M+1)
  have bound (x) (hx : x ∈ L) : x ≤ M := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hx)
  have exists_ : ∃ m : ℕ, 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length-(L.length+1)/2), Nat.Coprime m x := by
    refine ⟨p,hp.pos,fun hpL => ?_,?_⟩
    · have := bound p hpL
      omega
    · intro x hx
      have hx' := List.mem_of_mem_drop hx
      apply hp.coprime_iff_not_dvd.mpr
      intro divides
      have := Nat.le_of_dvd (pos x hx') divides
      have := bound x hx'
      omega
  exact ⟨Nat.sInf_mem exists_,fun _ h => Nat.sInf_le h⟩

lemma terms_pos (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp only [List.mem_singleton] at hx
      exact hx ▸ (least_on_list (terms n) ih).1.1

lemma greedy_min (n : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j ≤ n → b j ≠ m) ∧
      ∀ j, n/2 < j → j ≤ n → Nat.Coprime m (b j)} (b (n+1)) := by
  have least := least_on_list (terms n) (terms_pos n)
  have cut : n-(n+1)/2=n/2 := by omega
  simp only [prefix_length,cut,← term_succ] at least
  have equiv (m : ℕ) :
      (0 < m ∧ m ∉ terms n ∧ ∀ x ∈ (terms n).drop (n/2), Nat.Coprime m x) ↔
       0 < m ∧ (∀ j, 1 ≤ j → j ≤ n → b j ≠ m) ∧
        ∀ j, n/2 < j → j ≤ n → Nat.Coprime m (b j) := by
    constructor
    · rintro ⟨pos,fresh,cop⟩
      refine ⟨pos,?_,?_⟩
      · intro j jpos jle eq
        exact fresh (prefix_mem.mpr ⟨j-1,by omega,by rwa [Nat.sub_add_cancel jpos]⟩)
      · intro j lo hi
        apply cop
        exact window_mem.mpr ⟨j-1,by omega,by omega,by rw [Nat.sub_add_cancel (by omega)]⟩
    · rintro ⟨pos,fresh,cop⟩
      refine ⟨pos,?_,?_⟩
      · intro used
        obtain ⟨i,hi,eq⟩ := prefix_mem.mp used
        exact fresh (i+1) (by omega) (by omega) eq
      · intro x hx
        obtain ⟨i,lo,hi,rfl⟩ := window_mem.mp hx
        exact cop (i+1) (by omega) (by omega)
  exact ⟨(equiv _).mp least.1,fun m hm => least.2 ((equiv m).mpr hm)⟩

lemma even_gap {i j : ℕ} (pos : 1 ≤ i) (ij : i < j) (h₁ : 2 ∣ b i) (h₂ : 2 ∣ b j) :
    2*i+1 ≤ j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  by_contra! early
  have cop := (greedy_min n).1.2.2 i (by omega) (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h₂,h₁⟩) cop

lemma even_returns (prev : H1) (freed : H2) {i : ℕ} (pos : 1 ≤ i) (hit : 2 ∣ b i) :
    2 ∣ b (2*i+1) := by
  by_contra odd
  let m := b (2*i+1)
  obtain ⟨a,apos,bound,unused⟩ := prev i pos hit
  have retained (j : ℕ) (lo : i<j) (hi : j≤2*i) : ¬ 2 ∣ b j := by
    intro h
    have := even_gap pos lo hit h
    omega
  have smallest := greedy_min (2*i)
  have powBound : m ≤ 2^a := smallest.2 ⟨by positivity,unused,fun j lo hi =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (retained j (by omega) hi)).pow_left a⟩
  change ¬ 2 ∣ m at odd
  have different : m ≠ 2^a := fun eq => odd (by rw [eq]; exact dvd_pow_self 2 (by omega : a ≠ 0))
  have below : m < b (2*i) := (lt_of_le_of_ne powBound different).trans_le bound
  have curr := smallest.1
  change 0 < m ∧ (∀ j,1 ≤ j → j ≤ 2*i → b j ≠ m) ∧
    (∀ j,(2*i)/2 < j → j ≤ 2*i → Nat.Coprime m (b j)) at curr
  have clash : ¬ Nat.Coprime m (b i) := by
    intro assumed
    have former := greedy_min (2*i-1)
    rw [Nat.sub_add_cancel (by omega)] at former
    apply (not_le_of_gt below) (former.2 ⟨curr.1,fun j hj upper =>
      curr.2.1 j hj (by omega),?_⟩)
    intro j lo hi
    by_cases same : j=i
    · rwa [same]
    · exact curr.2.2 j (by omega) (by omega)
  obtain ⟨e,ep,_,less,nused,co⟩ := freed i pos hit m curr.1 odd below clash curr.2.1
    (fun j lo hi => curr.2.2 j (by omega) hi)
  have le : m ≤ e := smallest.2 ⟨ep,nused,fun j lo hi => co j (by omega) hi⟩
  omega

theorem main : H1 → H2 → OMA.R_oeis_a354255_R1.H2 := by
  intro previous freed i pos hit
  exact even_iff_two_dvd.mpr (even_returns previous freed pos (even_iff_two_dvd.mp hit))

end OMA.R_oeis_a354255_R1_H2_R1
