import Mathlib

/-!
# Realizable mean codimension-two degrees on a fixed closed combinatorial manifold
Source: https://mathoverflow.net/questions/103384
Credit: @seionwon

A finite pure complex is specified by its maximal faces. Stellar subdivision,
its inverse and relabeling generate PL equivalence. Sphere links express the
closed combinatorial manifold condition. A face of cardinality d has dimension
d−1. Write d=n+1=2h+e with e=0 or 1 and C=choose(d,2). The interval below has
lower endpoint 3n/(n−1) and upper endpoint C/(choose(h,2)+e*h/2). Every
interior rational occurs on arbitrarily large triangulations of the original
manifold. This is the higher-dimensional analogue of the interior-interval
theorem in the question.
-/

namespace OMA.S_mo_103384

abbrev Facet := Finset ℕ
abbrev Complex := Finset Facet

def faces (T : Complex) (k : ℕ) : Finset Facet := T.biUnion (Finset.powersetCard k)

def pure (d : ℕ) (T : Complex) : Prop := T.Nonempty ∧ ∀ f ∈ T, f.card = d

def link (T : Complex) (s : Facet) : Complex :=
  (T.filter (fun f => s ⊆ f)).image fun f => f \ s

def simplexBoundary (m : ℕ) : Complex :=
  (Finset.range m).image fun i => (Finset.range m).erase i

def stellar (T : Complex) (s : Facet) (v : ℕ) : Complex :=
  (T.filter (fun f => ¬ s ⊆ f)) ∪
    (T.filter (fun f => s ⊆ f)).biUnion (fun f => s.image (fun i => insert v (f.erase i)))

inductive Move : Complex → Complex → Prop
  | subdiv (T : Complex) (s : Facet) (v : ℕ) (hs : s.Nonempty) (hf : ∃ f ∈ T, s ⊆ f)
      (hv : ∀ f ∈ T, v ∉ f) : Move T (stellar T s v)
  | rename (T : Complex) (e : Equiv.Perm ℕ) : Move T (T.image (fun f => f.map e.toEmbedding))

abbrev PL := Relation.EqvGen Move

def closed (d : ℕ) (T : Complex) : Prop :=
  pure d T ∧ ∀ (f : Facet), f ∈ T → ∀ (s : Facet), s.Nonempty → s ⊆ f →
    PL (link T s) (simplexBoundary (d+1-s.card))

/-- Top faces and codimension-two faces. -/
def counts (d : ℕ) (T : Complex) : ℤ × ℤ := (T.card, (faces T (d-2)).card)

def sizeD (h e : ℕ) := 2*h+e

def incidence (h e : ℕ) : ℤ := (sizeD h e).choose 2

/-- Cross-multiplied strict interval for the rational p/q. -/
def interior (h e : ℕ) (p q : ℤ) : Prop :=
  let d := sizeD h e
  0 < p ∧ 0 < q ∧
    q * incidence h e * ((d:ℤ)-1) < p * (d.choose 3:ℤ) ∧
    p * (((1+e:ℕ):ℤ) * (h.choose 2:ℤ) + (e:ℤ)*h) <
      q * incidence h e * ((1+e:ℕ):ℤ)

theorem main : ∀ (h e : ℕ), 2 ≤ h → e ≤ 1 → ∀ (p q : ℤ), interior h e p q →
    ∀ T : Complex, closed (sizeD h e) T → ∀ K : ℕ,
    ∃ U : Complex, pure (sizeD h e) U ∧ PL T U ∧ K ≤ U.card ∧
      q * incidence h e * (counts (sizeD h e) U).1 = p * (counts (sizeD h e) U).2 := by
  sorry

end OMA.S_mo_103384
