import Mathlib

/- Finite bipartite spectral identities relevant to MathOverflow 352230. -/
namespace LayeredSpectra
open Matrix
noncomputable section

variable {u v w : Type*} [Fintype u] [Fintype v] [DecidableEq u] [DecidableEq v]
variable {K : Type*} [CommRing K]

def dilation (B : Matrix u v K) : Matrix (u ⊕ v) (u ⊕ v) K :=
  fromBlocks 0 B B.transpose 0

theorem square (B : Matrix u v K) :
    dilation B ^ 2 = fromBlocks (B * B.transpose) 0 0 (B.transpose * B) := by
  simp [dilation,pow_two,fromBlocks_multiply]

theorem even (B : Matrix u v K) (k : ℕ) : dilation B ^ (2*k) =
    fromBlocks ((B * B.transpose)^k) 0 0 ((B.transpose * B)^k) := by
  rw [pow_mul,square,fromBlocks_diagonal_pow]

omit [DecidableEq u] [DecidableEq v] in
private theorem trace_blocks (A : Matrix u u K) (B : Matrix u v K)
    (C : Matrix v u K) (D : Matrix v v K) :
    (fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace,diag,Fintype.sum_sum_type]

theorem even_trace (B : Matrix u v K) (k : ℕ) :
    (dilation B^(2*k)).trace = ((B*B.transpose)^k).trace+((B.transpose*B)^k).trace := by
  rw [even,trace_blocks]

theorem odd_trace (B : Matrix u v K) (k : ℕ) : (dilation B^(2*k+1)).trace = 0 := by
  rw [pow_succ,even,dilation,fromBlocks_multiply,trace_blocks]
  simp

omit [DecidableEq u] [DecidableEq v] in
theorem vector_pair (B : Matrix u v K) (x : u → K) (y : v → K) (s : K)
    (h₁ : B *ᵥ y = s • x) (h₂ : B.transpose *ᵥ x = s • y) :
    dilation B *ᵥ Sum.elim x y = s • Sum.elim x y := by
  rw [dilation,fromBlocks_mulVec]
  ext i
  cases i <;> simp_all [Function.comp_def]

/-- Any square orthogonal block has the same dilation square as identity. -/
theorem orthogonal_square (B : Matrix u u K)
    (h₁ : B * B.transpose = 1) (h₂ : B.transpose * B = 1) :
    dilation B ^ 2 = 1 := by
  rw [square,h₁,h₂]
  exact Matrix.fromBlocks_one

/-- The actual alignment, in addition to both lists of singular values,
affects the spectrum already on three layers of sizes 1,2,1. -/
def same : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,0; 1,0,0,1; 1,0,0,1; 0,1,1,0]
def perpendicular : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,0; 1,0,0,1; 1,0,0,-1; 0,1,-1,0]

theorem alignment : same.det = 0 ∧ perpendicular.det = 4 := by decide +kernel

end
end LayeredSpectra
