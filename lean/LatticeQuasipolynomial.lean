import Mathlib

/-! Residue decomposition of the weighted multiplicity counts occurring in
Burnside's formula for lattice polytopes of fixed normalized volume.
Credit: @seionwon, MathOverflow 394854. -/

open Finset
open scoped BigOperators
noncomputable section
namespace LatticeQuasipolynomial

abbrev Hist (m : ℕ) := Fin (m+1) → ℕ
def total {m : ℕ} (a x : Hist m) := ∑ i, a i*x i

variable {m : ℕ} (a b : Hist m) (L : ℕ) (hb : ∀ i, 0<b i) (hdiv : ∀ i, a i*b i=L)

include hdiv in
private theorem decompose (r : ∀ i, Fin (b i)) (y : Hist m) :
    total a (fun i => (r i).val+b i*y i) =
    total a (fun i => (r i).val) + L*∑ i,y i := by
  simp only [total,mul_add,← mul_assoc,hdiv,Finset.sum_add_distrib,Finset.mul_sum]

def residueEquiv (N : ℕ) : {x : Hist m // total a x = N} ≃
    (Σ r : (∀ i, Fin (b i)), {y : Hist m // total a (fun i => (r i).val)+L*(∑ i,y i)=N}) where
  toFun x :=
    let r (i) : Fin (b i) := ⟨x.val i % b i,Nat.mod_lt _ (hb i)⟩
    ⟨r,⟨fun i => x.val i/b i,by
      rw [← decompose a b L hdiv]
      simpa [r,Nat.mod_add_div] using x.property⟩⟩
  invFun v := ⟨fun i => (v.1 i).val+b i*v.2.val i,by rw [decompose a b L hdiv];exact v.2.property⟩
  left_inv x := Subtype.ext <| funext fun i => Nat.mod_add_div _ _
  right_inv := by
    rintro ⟨r,y⟩
    have hmod : (fun i => (⟨((r i).val + b i * y.val i) % b i,Nat.mod_lt _ (hb i)⟩ : Fin (b i))) = r := by
      funext i
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (r i).isLt]
    apply Sigma.ext hmod
    apply (Subtype.heq_iff_coe_eq (fun x => by
      dsimp only
      simp [Nat.mod_eq_of_lt (r _).isLt])).mpr
    funext i
    simp [Nat.add_mul_div_left _ _ (hb i),Nat.div_eq_of_lt (r i).isLt]

private theorem weak_card (N : ℕ) :
    Nat.card {u : Hist m // ∑ i,u i = N} = (N+m).choose m := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (m+1)) N),Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show m+1+N-1=N+m by omega,Nat.choose_symm_add]

private theorem fiber_card (s L N : ℕ) (hL : 0<L) :
    Nat.card {u : Hist m // s+L*(∑ i,u i)=N} =
      if s≤N ∧ L ∣ (N-s) then ((N-s)/L+m).choose m else 0 := by
  split_ifs with h
  · have he (x : Hist m) : s+L*(∑ i,x i)=N ↔ (∑ i,x i)=(N-s)/L := by
      constructor
      · intro hx
        have hz : N-s=L*(∑ i,x i) := by omega
        rw [hz,Nat.mul_div_cancel_left _ hL]
      · intro hx
        rw [hx,Nat.mul_div_cancel' h.2]
        omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight he),weak_card]
  · have : IsEmpty {u : Hist m // s+L*(∑ i,u i)=N} := ⟨fun u => by
        have hx := u.property
        exact h ⟨by omega,⟨_,show N-s=L*(∑ i,u.val i) by omega⟩⟩⟩
    exact Nat.card_of_isEmpty

include hb hdiv in
/-- Clearing denominators leaves an explicit binomial polynomial on each
residue class above the finitely many possible initial offsets. -/
theorem weighted_count (hL : 0<L) (N : ℕ) :
    Nat.card {x : Hist m // total a x = N} = ∑ r : (∀ i, Fin (b i)),
      let s := total a (fun i => (r i).val)
      if s≤N ∧ L ∣ (N-s) then ((N-s)/L+m).choose m else 0 := by
  classical
  have hf (r : ∀ i, Fin (b i)) :
      Finite {y : Hist m // total a (fun i => (r i).val)+L*(∑ i,y i)=N} := by
    let e (y : {y : Hist m // total a (fun i => (r i).val)+L*(∑ i,y i)=N}) (i : Fin (m+1)) : Fin (N+1) :=
      ⟨y.val i,by
        have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (y.val j))
          (Finset.mem_univ i)
        have H := y.property
        have hm := Nat.le_mul_of_pos_left (∑ j,y.val j) hL
        omega⟩
    exact Finite.of_injective e (fun y z h => Subtype.ext <| funext fun i =>
      congrArg Fin.val (congrFun h i))
  rw [Nat.card_congr (residueEquiv a b L hb hdiv N),Nat.card_sigma]
  exact Finset.sum_congr rfl fun r _ => fiber_card _ _ _ hL

end LatticeQuasipolynomial
