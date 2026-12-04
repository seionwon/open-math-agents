import OMAStatements.S_mo_294407
import Mathlib

-- Credit: @seionwon
-- uses note #1137588

namespace OMA.R_mo_294407_R1

open OMA.S_mo_294407 Filter
open scoped Topology

/-- The ambient box symmetries act on the two orientations of each axis. -/
def H1 : Prop := ∀ n : ℕ, Nonempty (↥(boxGroup n) ≃* ↥(BoxAxes.signedGroup (radii n)))

/-- The abstract finite groups of length-preserving signed permutations determine
exactly the multiplicities of prime exponents. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
  (Nonempty (↥(BoxAxes.signedGroup (radii m)) ≃* ↥(BoxAxes.signedGroup (radii n))) ↔
    signature m = signature n)

/-- The fixed-signature counting problem is independent of the geometry and of
finite-group recognition. Naslund treats this distinct-prime asymptotic. -/
def H3 : Prop := ∀ m : ℕ, 1 < m → ∀ d ∈ signature m, (∀ e ∈ signature m, d ≤ e) →
  let h := (signature m).count d
  Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter fun n => signature n = signature m).card : ℝ) * Real.log N /
      ((N : ℝ) ^ (d : ℝ)⁻¹ * (Real.log (Real.log N)) ^ (h - 1))) atTop
    (𝓝 ((d : ℝ) / ((h - 1).factorial : ℝ) * tailConstant ((signature m).filter (d < ·)) d))

lemma signature_eq_zero {n : ℕ} (hn : 0 < n) : signature n = 0 ↔ n = 1 := by
  simp [signature, Nat.ne_of_gt hn]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_294407.main := by
  classical
  intro geom alg analytic
  have classify (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      Nonempty (↥(boxGroup m) ≃* ↥(boxGroup n)) ↔ signature m = signature n := by
    obtain ⟨em⟩ := geom m
    obtain ⟨en⟩ := geom n
    constructor
    · rintro ⟨e⟩
      exact (alg m n hm hn).mp ⟨(em.symm.trans e).trans en⟩
    · intro sig
      obtain ⟨e⟩ := (alg m n hm hn).mpr sig
      exact ⟨(em.trans e).trans en.symm⟩
  have transfer (m : ℕ) (hm : 0 < m) (N : ℕ) :
      classCount ↥(boxGroup m) N = ((Finset.Icc 1 N).filter fun n => signature n = signature m).card := by
    unfold classCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro n hn
    exact classify n m (Finset.mem_Icc.mp hn).1 hm
  refine ⟨geom, classify, ?_, ?_, ?_⟩
  · intro G _ hg N
    unfold classCount
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro n hn h
    exact hg ⟨n,(Finset.mem_Icc.mp hn).1,h⟩
  · intro N hN
    rw [transfer 1 (by decide)]
    apply Finset.card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn,_⟩,eq⟩
      apply (signature_eq_zero hn).mp
      simpa [signature] using eq
    · rintro rfl
      exact ⟨⟨le_rfl,hN⟩,rfl⟩
  · intro m hm d hd hmin
    simpa only [transfer m (by omega)] using analytic m hm d hd hmin

end OMA.R_mo_294407_R1
