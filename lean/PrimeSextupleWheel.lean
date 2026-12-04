import OMAReductions.R_oeis_a333122_R1
namespace SextupleObstruction

open OMA.R_oeis_a333122_R1

/-- Every sextuple away from the exceptional first one occupies one residue modulo seven. -/
lemma wheel {k : ℕ} (hk : 0 < k)
    (hp : ∀ r ∈ ([7,11,13,17,19,23] : List ℕ), Nat.Prime (30*k+r)) :
    k % 7 = 3 := by
  have clean (r : ℕ) (hr : r ∈ ([7,11,13,17,19,23] : List ℕ)) :
      ¬ 7 ∣ 30*k+r := by
    have hr' : 7 ≤ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    intro h
    have eq := (hp r hr).eq_one_or_self_of_dvd 7 h
    omega
  have table : ∀ a : Fin 7, ([7,11,13,17,19,23] : List ℕ).all
      (fun r => decide (¬ 7 ∣ 30*(a:ℕ)+r)) = true → (a:ℕ) = 3 := by decide
  apply table ⟨k%7, Nat.mod_lt _ (by decide)⟩
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  intro h
  apply clean r hr
  exact ((((Nat.mod_modEq k 7).mul_left 30).add_right r).dvd_iff (dvd_refl 7)).mp h

/-- Together the two dyadic bounds force unbounded pairs of twins in a single progression,
with two further flanking primes. -/
theorem unbounded_sextuple (h₁ : H1) (h₂ : H2) (B : ℕ) :
    ∃ m ≥ B, ∀ d ∈ ([97,101,103,107,109,113] : List ℕ), Nat.Prime (210*m+d) := by
  obtain ⟨T,hT⟩ := h₂
  obtain ⟨t,ht,hcount⟩ := h₁ (max T (7*B+7))
  have hTt : T ≤ t := (le_max_left ..).trans ht
  obtain ⟨k,hgood,hskip⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card ((hT t hTt).trans_lt hcount)
  obtain ⟨hblock,hpow⟩ := Finset.mem_filter.mp hgood
  have htk := (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans (Finset.mem_Icc.mp hblock).1
  have hB := (le_max_right T (7*B+7)).trans ht
  have hp (r : ℕ) (hr : r ∈ ([7,11,13,17,19,23] : List ℕ)) : Nat.Prime (30*k+r) := by
    by_contra hn
    exact hskip (Finset.mem_filter.mpr ⟨hblock,r,hr,hpow r hr,hn⟩)
  have hk := wheel (by omega : 0 < k) hp
  refine ⟨k/7,by omega,?_⟩
  intro d hd
  have hr : d-90 ∈ ([7,11,13,17,19,23] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    omega
  have eq : 210*(k/7)+d = 30*k+(d-90) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  exact eq ▸ hp (d-90) hr

end SextupleObstruction
