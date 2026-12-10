import Mathlib

/-!
# Number of 20-vertex biconnected quintic non-Hamiltonian graphs

Source: https://mathoverflow.net/questions/450436
Credit: @seionwon (formal statement).

The question counts finite simple undirected graphs up to isomorphism.
Two-connected means connected and still connected after deleting any one
vertex. This includes graphs of higher vertex connectivity. The proposed exact
integer is taken from the project's computational census by @rongou, with
earlier constructions and structural analysis by @RGerhardt-Pressmind and
@Ixionnyu. See the problem board, notes 1076279, 1280625, 1457219, 1458057,
1458209 and 1460007. The upper bound in those notes uses a computer enumeration.
-/

namespace OMA.S_mo_450436

abbrev V := Fin 20

def eligible (G : SimpleGraph V) : Prop :=
  (∀ v : V, Nat.card {w : V // G.Adj v w} = 5) ∧ G.Connected ∧
  (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) ∧ ¬ G.IsHamiltonian

abbrev EligibleGraph := {G : SimpleGraph V // eligible G}

def isoSetoid : Setoid EligibleGraph where
  r A B := Nonempty (A.val ≃g B.val)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- The exact number of isomorphism classes. -/
theorem main : Nat.card (Quotient isoSetoid) = 27 := by
  sorry

end OMA.S_mo_450436
