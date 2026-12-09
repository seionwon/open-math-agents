import Mathlib

/-!
# Tutte polynomials of square grids

Source: https://mathoverflow.net/questions/476344
Credit: @seionwon

The graph has n by n vertices and open boundaries. Its individual edge subsets
define the usual rank-nullity expansion. The proposed independent construction
uses row-to-row Potts spin transfers and interpolation in the number of colors.
The coefficient identity gives every coefficient at the requested sizes and the
evaluation identity includes all the author's integer specializations.
-/
open Finset Polynomial
open scoped Polynomial
namespace OMA.S_mo_476344

abbrev Vertex (w h : ℕ) := Fin (h+1) × Fin (w+1)
abbrev Edge (w h : ℕ) := (Fin (h+1) × Fin w) ⊕ (Fin h × Fin (w+1))
abbrev Row (w q : ℕ) := Fin (w+1) → Fin q

def ends {w h : ℕ} : Edge w h → Vertex w h × Vertex w h
  | .inl (i,j) => ((i,j.castSucc),(i,j.succ))
  | .inr (i,j) => ((i.castSucc,j),(i.succ,j))

def relation {w h : ℕ} (s : Finset (Edge w h)) (a b : Vertex w h) :=
  ∃ e ∈ s, (ends e).1=a ∧ (ends e).2=b

noncomputable def components {w h : ℕ} (s : Finset (Edge w h)) := Nat.card (Quot (relation s))

noncomputable def tutte (w h : ℕ) (x y : ℚ) : ℚ :=
  ∑ s ∈ (univ : Finset (Edge w h)).powerset,
    (x-1)^(components s-1)*(y-1)^(s.card+components s-(w+1)*(h+1))

noncomputable def spinFactor {q : ℕ} (a b : Fin q) : ℚ[X] := 1+if a=b then X else 0

noncomputable def horiz {w q : ℕ} (a : Row w q) : ℚ[X] :=
  ∏ j : Fin w,spinFactor (a j.castSucc) (a j.succ)

noncomputable def vert {w q : ℕ} (a b : Row w q) : ℚ[X] :=
  ∏ j : Fin (w+1),spinFactor (a j) (b j)

noncomputable def transfer {w q : ℕ} : ℕ → Row w q → ℚ[X]
  | 0,a => horiz a
  | h+1,a => horiz a * ∑ b : Row w q,vert a b * transfer h b

noncomputable def countPoly (w h d : ℕ) : ℚ[X] :=
  Lagrange.interpolate (univ : Finset (Fin ((w+1)*(h+1)+1))) (fun j => (j.val:ℚ))
    (fun j => (∑ a : Row w j.val,transfer h a).coeff d)

noncomputable def fromRows (w h : ℕ) (x y : ℚ) : ℚ :=
  ∑ d ∈ range ((h+1)*w+h*(w+1)+1), ∑ k ∈ range ((w+1)*(h+1)+1),
    (countPoly w h d).coeff k*(x-1)^(k-1)*(y-1)^(d+k-(w+1)*(h+1))

theorem main :
    (∀ w h d k : ℕ, (countPoly w h d).coeff k =
      (((univ : Finset (Edge w h)).powerset.filter
        (fun s => s.card=d ∧ components s=k)).card:ℚ)) ∧
    (∀ w h (x y : ℚ), fromRows w h x y=tutte w h x y) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 16 → ∀ x y : ℤ,
      fromRows (n-1) (n-1) x y=tutte (n-1) (n-1) x y) := by
  sorry

end OMA.S_mo_476344
