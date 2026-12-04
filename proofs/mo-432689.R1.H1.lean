import OMAReductions.R_mo_432689_R1

/-! Cardinality of the occupied set drops by exactly one per move. -/
namespace FrogGameLength
open OMA.S_mo_432689

def occupied {n : ℕ} (f : State n) : Finset (Fin n) :=
  Finset.univ.filter fun v => 0 < f v

lemma erase_source {n : ℕ} {G : SimpleGraph (Fin n)} {f : State n} {p : Move n}
    (h : legal G f p) : occupied (afterMove f p) = (occupied f).erase p.1 := by
  rcases p with ⟨u,v⟩
  rcases h with ⟨ne,hu,hv,_⟩
  dsimp only [Prod.fst,Prod.snd] at ne hu hv ⊢
  apply Finset.ext
  intro x
  simp only [occupied,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases xu : x = u
  · subst x; simp [afterMove,ne,Function.update_of_ne]
  by_cases xv : x = v
  · subst x; simp [afterMove,hu,hv,ne.symm,Function.update_of_ne]
  · simp [afterMove,xu,xv,Function.update_of_ne]

lemma telescopes {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Move n)) (f : State n)
    (h : legalWord G f w) :
    (occupied (w.foldl afterMove f)).card + w.length = (occupied f).card := by
  induction w generalizing f with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨legal,rest⟩ := h
    have next := ih (afterMove f p) rest
    have mem : p.1 ∈ occupied f := by simpa [occupied] using legal.2.1
    have drop := Finset.card_erase_add_one mem
    rw [← erase_source legal] at drop
    simp only [List.foldl_cons,List.length_cons]
    omega

lemma last_occupied {n : ℕ} (r : Fin n) : occupied (goal r) = {r} := by
  apply Finset.ext
  intro v
  simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  have positive : 0 < n := Nat.zero_lt_of_lt r.isLt
  by_cases e : v = r <;> simp [goal,e,positive]

lemma cert_length {n : ℕ} (w : List (Move n)) : (certificate w).length ≤ 2*n*w.length := by
  induction w with
  | nil => simp [certificate]
  | cons p ps ih =>
    have a := p.1.isLt
    have b := p.2.isLt
    change (unary p.1.val ++ unary p.2.val ++ certificate ps).length ≤ _
    simp only [unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      Nat.mul_add,Nat.mul_one]
    omega

end FrogGameLength

theorem OMA.solution : OMA.R_mo_432689_R1.H1 := by
  intro n G r w win
  obtain ⟨valid,final⟩ := win
  have size := FrogGameLength.telescopes G w (fun _ => 1) valid
  rw [final,FrogGameLength.last_occupied] at size
  simp [FrogGameLength.occupied] at size
  have len : w.length = n-1 := by omega
  refine ⟨len,(FrogGameLength.cert_length w).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n (by omega))
