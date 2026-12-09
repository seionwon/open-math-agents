import Mathlib

/-!
# Path distance for planar semidefinite tensors and the cubic flat metric

Source: https://mathoverflow.net/questions/488780
Credit: @seionwon

A continuous tensor is expressed by its three real entries. Path lengths are
integrals along finite concatenations of C¹ arcs, allowing corners and zero
speeds at isolated singular points. Increasing dyadic grids give a general
approximation. For the displayed cubic the answer is the minimum of five
routes. The four-vertex route description is due to the earlier project
analysis by @davidNbreslauer. Here visibility is an explicit semialgebraic
test on six closed regions, so no continuation of roots is part of the input.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace OMA.S_mo_488780

structure Tensor where
  xx : ℂ → ℝ
  xy : ℂ → ℝ
  yy : ℂ → ℝ

def form (g : Tensor) (z v : ℂ) : ℝ :=
  g.xx z*v.re^2 + 2*g.xy z*v.re*v.im + g.yy z*v.im^2

def regularOffFinite (g : Tensor) : Prop :=
  Continuous g.xx ∧ Continuous g.xy ∧ Continuous g.yy ∧
  ∃ S : Finset ℂ, (∀ z ∈ S, ∀ v, form g z v = 0) ∧
    ∀ z ∉ S, ∀ v : ℂ, v ≠ 0 → 0 < form g z v

noncomputable def tensorSpeed (g : Tensor) (z v : ℂ) : ℝ := √(form g z v)

noncomputable def arcCost (speed : ℂ → ℂ → ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ t in (0:ℝ)..1, speed (γ t) (deriv γ t))

inductive PathCost (speed : ℂ → ℂ → ℝ) : ℂ → ℂ → ℝ≥0∞ → Prop
  | nil (p : ℂ) : PathCost speed p p 0
  | cons {q : ℂ} {c : ℝ≥0∞} (γ : ℝ → ℂ) (smooth : ContDiff ℝ 1 γ)
      (rest : PathCost speed (γ 1) q c) : PathCost speed (γ 0) q (arcCost speed γ + c)

noncomputable def pathDistance (speed : ℂ → ℂ → ℝ) (p q : ℂ) : ℝ≥0∞ :=
  sInf {c | PathCost speed p q c}

def chord (p q : ℂ) (t : ℝ) : ℂ := p + (t:ℂ)*(q-p)

def gridPoint (k : ℕ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, |a| ≤ ((k:ℤ)+1)*2^k ∧ |b| ≤ ((k:ℤ)+1)*2^k ∧
    z.re = (a:ℝ)/2^k ∧ z.im = (b:ℝ)/2^k

noncomputable def routeCost (edge : ℂ → ℂ → ℝ≥0∞) : ℂ → List ℂ → ℂ → ℝ≥0∞
  | p, [], q => edge p q
  | p, h::t, q => edge p h + routeCost edge h t q

noncomputable def gridDistance (g : Tensor) (k : ℕ) (p q : ℂ) : ℝ≥0∞ :=
  ⨅ points : {xs : List ℂ // ∀ z ∈ xs, gridPoint k z},
    routeCost (fun u v => arcCost (tensorSpeed g) (chord u v)) p points.val q

noncomputable def F (z : ℂ) : ℂ := z^3/3 - z
noncomputable def cubicSpeed (z v : ℂ) : ℝ := ‖z^2-1‖ * ‖v‖

/-- The lobes are left, central, right (0,1,2). The Boolean selects a closed
    upper or lower half of the source plane. Boundary points can have several labels. -/
def inFace (i : Fin 3) (upper : Bool) (z : ℂ) : Prop :=
  (if upper then 0 ≤ z.im else z.im ≤ 0) ∧
  (if i = 0 then z.re ≤ 0 ∧ 3+z.im^2 ≤ 3*z.re^2
   else if i = 1 then 3*z.re^2 ≤ 3+z.im^2
   else 0 ≤ z.re ∧ 3+z.im^2 ≤ 3*z.re^2)

/-- Developed real interval shared by two distinct closed faces. -/
def interface (i : Fin 3) (upper : Bool) (j : Fin 3) (other : Bool) (x : ℝ) : Prop :=
  if i = j then upper ≠ other ∧
    (if i = 0 then x ≤ 2/3 else if i = 1 then -(2/3) ≤ x ∧ x ≤ 2/3 else -(2/3) ≤ x)
  else if i.val+j.val = 1 then (if upper = other then 2/3 ≤ x else x = 2/3)
  else if i.val+j.val = 3 then (if upper = other then x ≤ -(2/3) else x = -(2/3))
  else False

def visible (p q : ℂ) : Prop :=
  ∃ (i j : Fin 3) (u v : Bool), inFace i u p ∧ inFace j v q ∧
    ((i = j ∧ u = v) ∨ ∃ t ∈ Icc (0:ℝ) 1, (chord (F p) (F q) t).im = 0 ∧
      interface i u j v (chord (F p) (F q) t).re)

noncomputable def edge (p q : ℂ) : ℝ≥0∞ := if visible p q then edist (F p) (F q) else ∞

noncomputable def cubicAnswer (p q : ℂ) : ℝ≥0∞ :=
  min (routeCost edge p [] q)
    (min (routeCost edge p [-1] q)
      (min (routeCost edge p [1] q)
        (min (routeCost edge p [-1,1] q) (routeCost edge p [1,-1] q))))

theorem main :
    (∀ g : Tensor, regularOffFinite g → ∀ p q : ℂ,
      Antitone (fun k => gridDistance g k p q) ∧
      Tendsto (fun k => gridDistance g k p q) atTop (𝓝 (pathDistance (tensorSpeed g) p q))) ∧
    (∀ p q : ℂ, pathDistance cubicSpeed p q = cubicAnswer p q) := by
  sorry

end OMA.S_mo_488780
