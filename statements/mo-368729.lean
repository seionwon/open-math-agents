import Mathlib

/-!
# Spectrum of the adjacent-transposition Cayley graph
Source: https://mathoverflow.net/questions/368729
Credit: @seionwon

Regard the n+1 letters as residues modulo n+1, ordered by their standard
representatives. Right multiplication swaps neighboring positions in a word.
All cyclic shifts of the values give the same anchored word. The explicit
Fourier blocks below compute every eigenvalue, including algebraic
multiplicity, using n+1 matrices of order n! in place of one of order (n+1)!.
-/

open Finset Matrix
namespace OMA.S_mo_368729

abbrev Letter (n : ℕ) := ZMod (n+1)
abbrev Word (n : ℕ) := Equiv.Perm (Letter n)
abbrev Anchored (n : ℕ) := {r : Word n // r 0=0}

def neighbor {n : ℕ} (p : Word n) (i : Fin n) : Word n :=
  (Equiv.swap (i.castSucc : Fin (n+1)) i.succ).trans p

noncomputable def anchor {n : ℕ} (p : Word n) : Anchored n :=
  ⟨p.trans (Equiv.subRight (p 0)),by simp⟩

noncomputable def adjacency (n : ℕ) : Matrix (Word n) (Word n) ℂ :=
  fun p q => ∑ i : Fin n, if neighbor p i=q then 1 else 0

noncomputable def phase {n : ℕ} (k b : Letter n) : ℂ := ZMod.stdAddChar (-(k*b))

noncomputable def fourierBlock {n : ℕ} (k : Letter n) : Matrix (Anchored n) (Anchored n) ℂ :=
  fun r t => ∑ i : Fin n,
    if anchor (neighbor r.val i)=t then phase k (neighbor r.val i 0) else 0

theorem main : ∀ n : ℕ,
    Fintype.card (Anchored n)=n.factorial ∧
    (adjacency n).charpoly = ∏ k : Letter n, (fourierBlock k).charpoly ∧
    ∀ z : ℂ, Module.End.HasEigenvalue (adjacency n).toLin' z ↔
      ∃ k : Letter n, Module.End.HasEigenvalue (fourierBlock k).toLin' z := by
  sorry

end OMA.S_mo_368729
