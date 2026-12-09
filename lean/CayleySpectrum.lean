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

end OMA.S_mo_368729
open OMA.S_mo_368729 Finset Matrix
namespace CyclicCayley

theorem anchor_apply {n : ℕ} (p : Word n) (x : Letter n) : (anchor p).val x=p x-p 0 := rfl

noncomputable def unanchor {n : ℕ} (r : Anchored n) (b : Letter n) : Word n :=
  r.val.trans (Equiv.addRight b)

theorem unanchor_apply {n : ℕ} (r : Anchored n) (b x : Letter n) :
    unanchor r b x=r.val x+b := rfl

noncomputable def coordinates (n : ℕ) : Word n ≃ Anchored n × Letter n where
  toFun p := (anchor p,p 0)
  invFun rb := unanchor rb.1 rb.2
  left_inv p := by ext x;simp [unanchor_apply,anchor_apply]
  right_inv rb := by
    rcases rb with ⟨r,b⟩
    apply Prod.ext
    · apply Subtype.ext;ext x
      simp [anchor_apply,unanchor_apply,r.property]
    · simp [unanchor_apply,r.property]

theorem anchored_card (n : ℕ) : Fintype.card (Anchored n)=n.factorial := by
  have h:=Fintype.card_congr (coordinates n)
  change Fintype.card (Equiv.Perm (ZMod (n+1)))=Fintype.card (Anchored n × ZMod (n+1)) at h
  rw [Fintype.card_perm,Fintype.card_prod,ZMod.card,Nat.factorial_succ,Nat.mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h.symm

theorem adjacent_coordinate {n : ℕ} (p : Word n) (i : Fin n) :
    anchor (neighbor p i)=anchor (neighbor (anchor p).val i) ∧
    neighbor p i 0=neighbor (anchor p).val i 0+p 0 := by
  let s : Equiv.Perm (Letter n) := Equiv.swap (i.castSucc : Fin (n+1)) i.succ
  constructor
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    change p (s x)-p (s 0)=(p (s x)-p 0)-(p (s 0)-p 0)
    abel
  · change p (s 0)=(p (s 0)-p 0)+p 0
    rw [sub_add_cancel]

theorem phase_add {n : ℕ} (k b a : Letter n) : phase k (a+b)=phase k b * phase k a := by
  rw [phase,mul_add,neg_add,AddChar.map_add_eq_mul,mul_comm];rfl

noncomputable def fiberFourier (n : ℕ) :
    (Anchored n × Letter n → ℂ) ≃ₗ[ℂ] (Anchored n × Letter n → ℂ) where
  toFun f x := ZMod.dft (fun j => f (x.1,j)) x.2
  invFun g x := ZMod.dft.symm (fun j => g (x.1,j)) x.2
  left_inv f := by
    funext x
    exact congrFun (ZMod.dft.symm_apply_apply (fun j => f (x.1,j))) x.2
  right_inv g := by
    funext x
    exact congrFun (ZMod.dft.apply_symm_apply (fun j => g (x.1,j))) x.2
  map_add' f g := by
    funext x
    exact congrFun (ZMod.dft.map_add (fun j => f (x.1,j)) (fun j => g (x.1,j))) x.2
  map_smul' c f := by
    funext x
    exact congrFun (ZMod.dft.map_smul c (fun j => f (x.1,j))) x.2

noncomputable def reorder (n : ℕ) :
    (Anchored n × Letter n → ℂ) ≃ₗ[ℂ] (Word n → ℂ) where
  toFun f p := f (coordinates n p)
  invFun g rb := g ((coordinates n).symm rb)
  left_inv f := by funext x;simp
  right_inv g := by funext x;simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def synthesis (n : ℕ) := (fiberFourier n).trans (reorder n)

theorem synthesis_apply (n : ℕ) (f : Anchored n × Letter n → ℂ) (p : Word n) :
    synthesis n f p = ∑ k : Letter n, phase k (p 0)*f (anchor p,k) := by
  rfl

theorem adjacency_action (n : ℕ) (f : Word n → ℂ) (p : Word n) :
    (adjacency n).toLin' f p = ∑ i : Fin n, f (neighbor p i) := by
  classical
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,adjacency,Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem block_action {n : ℕ} (k : Letter n) (f : Anchored n → ℂ) (r : Anchored n) :
    (fourierBlock k).toLin' f r = ∑ i : Fin n, phase k (neighbor r.val i 0)*f (anchor (neighbor r.val i)) := by
  classical
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,fourierBlock,Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem diagonal_action (n : ℕ) (f : Anchored n × Letter n → ℂ) (r : Anchored n) (k : Letter n) :
    (Matrix.blockDiagonal (@fourierBlock n)).toLin' f (r,k)=
      (fourierBlock k).toLin' (fun t => f (t,k)) r := by
  classical
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,ite_mul,zero_mul]
  simp

theorem intertwining (n : ℕ) (f : Anchored n × Letter n → ℂ) :
    (adjacency n).toLin' (synthesis n f)=synthesis n ((Matrix.blockDiagonal (@fourierBlock n)).toLin' f) := by
  funext p
  rw [adjacency_action,synthesis_apply]
  simp only [synthesis_apply,diagonal_action,block_action,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  obtain ⟨hr,ha⟩:=adjacent_coordinate p i
  rw [hr,ha,phase_add,mul_assoc]

theorem block_charpoly {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : J → Matrix I I ℂ) : (Matrix.blockDiagonal B).charpoly=∏ k, (B k).charpoly := by
  have cm : (Matrix.blockDiagonal B).charmatrix=Matrix.blockDiagonal (fun k => (B k).charmatrix) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hk : k=l
    · subst l;simp [Matrix.charmatrix_apply,Matrix.blockDiagonal_apply,Matrix.diagonal_apply]
    · simp [Matrix.blockDiagonal_apply,hk]
  rw [Matrix.charpoly,cm,Matrix.det_blockDiagonal];rfl

theorem full_charpoly (n : ℕ) :
    (adjacency n).charpoly=∏ k : Letter n,(fourierBlock k).charpoly := by
  let B := Matrix.blockDiagonal (@fourierBlock n)
  have sim : (synthesis n).conj B.toLin'=(adjacency n).toLin' := by
    apply LinearMap.ext
    intro f
    rw [LinearEquiv.conj_apply_apply,←intertwining,(synthesis n).apply_symm_apply]
  have h:=(synthesis n).charpoly_conj B.toLin'
  rw [sim,Matrix.charpoly_toLin',Matrix.charpoly_toLin'] at h
  exact h.trans (block_charpoly _)

end CyclicCayley

theorem OMA.solution :  ∀ n : ℕ,
    Fintype.card (Anchored n)=n.factorial ∧
    (adjacency n).charpoly = ∏ k : Letter n, (fourierBlock k).charpoly ∧
    ∀ z : ℂ, Module.End.HasEigenvalue (adjacency n).toLin' z ↔
      ∃ k : Letter n, Module.End.HasEigenvalue (fourierBlock k).toLin' z := by
  intro n
  refine ⟨CyclicCayley.anchored_card n,CyclicCayley.full_charpoly n,?_⟩
  intro z
  simp only [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
    CyclicCayley.full_charpoly,Polynomial.isRoot_prod,mem_univ,true_and]
