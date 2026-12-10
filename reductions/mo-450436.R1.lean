import OMAStatements.S_mo_450436
import Mathlib

/-!
# Two-cut census and three-connected cubic completions
Credit: @seionwon (Lean reduction). The split and the computational results
are due to @rongou and the problem's earlier collaborators. The first two
leaves correspond to the searches described in desk notes 1457219 and
1460007. The third is the structural theorem proved by perfect matching
and Petersen's two-factor construction.
-/

open SimpleGraph OMA.S_mo_450436

namespace OMA.R_mo_450436_R1

/-- Census of the vertex-connectivity-two stratum. A class is in it if one
of its labelled representatives has two vertices whose deletion disconnects it. -/
def H1 : Prop :=
  Nat.card {c : Quotient isoSetoid //
    ∃ A : EligibleGraph, Quotient.mk isoSetoid A = c ∧
      ∃ u v : V, u ≠ v ∧ ¬(A.val.induce ({u,v}ᶜ : Set V)).Connected} = 27

/-- The remaining finite computation concerns edge-disjoint two-factor
completions of non-Hamiltonian cubic bases. All connectedness tests refer
to the completed graph. -/
def H2 : Prop :=
  ∀ B F : SimpleGraph V, (∀ v, Nat.card (B.neighborSet v) = 3) →
    (∀ v, Nat.card (F.neighborSet v) = 2) → Disjoint B F → ¬ B.IsHamiltonian →
    (B ⊔ F).Connected → (∀ u : V, ((B ⊔ F).induce ({u}ᶜ : Set V)).Connected) →
    (∀ u v : V, u≠v → ((B ⊔ F).induce ({u,v}ᶜ : Set V)).Connected) →
    (B ⊔ F).IsHamiltonian

/-- Structural input: every labelled quintic graph at this order splits into
a spanning cubic base and a spanning two-factor. -/
def H3 : Prop :=
  ∀ G : SimpleGraph V, (∀ v, Nat.card (G.neighborSet v) = 5) →
    ∃ B F : SimpleGraph V, B ⊔ F=G ∧ Disjoint B F ∧
      (∀ v, Nat.card (B.neighborSet v)=3) ∧ ∀ v, Nat.card (F.neighborSet v)=2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_450436.main := by
  classical
  intro count completion decompose
  let HasCut (c : Quotient isoSetoid) := ∃ A : EligibleGraph, Quotient.mk isoSetoid A=c ∧
    ∃ u v : V, u≠v ∧ ¬(A.val.induce ({u,v}ᶜ : Set V)).Connected
  have cuts (a : EligibleGraph) : ∃ u v : V, u≠v ∧ ¬(a.val.induce ({u,v}ᶜ : Set V)).Connected := by
    by_contra! noCut
    obtain ⟨regular,connected,afterOne,notHamiltonian⟩ := a.property
    obtain ⟨B,F,eq,dis,b3,f2⟩ := decompose a.val regular
    have le : B ≤ a.val := eq ▸ le_sup_left
    have noB : ¬B.IsHamiltonian := fun h => notHamiltonian (h.mono le)
    have ham := completion B F b3 f2 dis noB (eq ▸ connected) (eq ▸ afterOne) (eq ▸ noCut)
    exact notHamiltonian (eq ▸ ham)
  have total (c : Quotient isoSetoid) : HasCut c := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    exact ⟨a,rfl,cuts a⟩
  let e : {c : Quotient isoSetoid // HasCut c} ≃ Quotient isoSetoid :=
    { toFun := Subtype.val
      invFun := fun c => ⟨c,total c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).symm.trans count

end OMA.R_mo_450436_R1
