import OMAStatements.S_mo_480604

namespace OMA.Crossing
open Finset Set OMA.S_mo_480604

/-- Low values on the left increasing arm and the right decreasing arm are
strictly separated from the other two arms by a single value cut. -/
theorem separated {n : ℕ} {σ : Equiv.Perm (Fin n)} {I D : Finset (Fin n)}
    (hI : StrictMonoOn σ (I : Set _)) (hD : StrictAntiOn σ (D : Set _)) (hID : Disjoint I D) :
    ∃ k c : ℕ, k ≤ n ∧ c ≤ n ∧
      (∀ x ∈ I, (x.val < k ↔ (σ x).val < c)) ∧
      (∀ x ∈ D, (x.val < k ↔ c ≤ (σ x).val)) := by
  classical
  let T (k : ℕ) := ∀ d ∈ D, ∀ i ∈ I, k ≤ d.val → k ≤ i.val → σ d < σ i
  have hT : ∃ k, T k := ⟨n,by
    intro d _ i _ hd; exact False.elim (Nat.not_le.mpr d.isLt hd)⟩
  let k:=Nat.find hT
  have htn : k≤n := Nat.find_min' hT (by
    intro d _ i _ hd; exact False.elim (Nat.not_le.mpr d.isLt hd))
  have ht : T k:=Nat.find_spec hT
  have ht₀ : ∀ i ∈ I, ∀ d ∈ D, i.val<k → d.val<k → σ i<σ d := by
    intro i hi d hd hik hdk
    have hk : k-1<k := by omega
    have hprev : ¬ T (k-1) := Nat.find_min hT hk
    dsimp only [T] at hprev
    push Not at hprev
    obtain ⟨e,he,j,hj,hek,hjk,hval⟩:=hprev
    have hne : σ j ≠ σ e := by
      intro h
      have hu:=σ.injective h
      exact Finset.disjoint_left.mp hID hj (hu ▸ he)
    have hstrict : σ j<σ e:=lt_of_le_of_ne hval hne
    have hij : i≤j := by change i.val≤j.val; omega
    have hde : d≤e := by change d.val≤e.val; omega
    exact (hI.monotoneOn hi hj hij).trans_lt (hstrict.trans_le (hD.antitoneOn hd he hde))
  let low := (I.filter (fun i => i.val<k)) ∪ (D.filter (fun d => k ≤ d.val))
  let high := (D.filter (fun d => d.val<k)) ∪ (I.filter (fun i => k ≤ i.val))
  have sep (x : Fin n) (hx : x∈low) (y : Fin n) (hy : y∈high) : σ x<σ y := by
    simp only [low,high,Finset.mem_union,Finset.mem_filter] at hx hy
    rcases hx with ⟨hx,hkx⟩|⟨hx,hkx⟩ <;> rcases hy with ⟨hy,hky⟩|⟨hy,hky⟩
    · exact ht₀ x hx y hy hkx hky
    · exact hI hx hy (show x.val<y.val by omega)
    · exact hD hy hx (show y.val<x.val by omega)
    · exact ht x hx y hy hkx hky
  let c := low.sup (fun i => (σ i).val+1)
  have hcn : c≤n := Finset.sup_le fun i _ => (σ i).isLt
  have hlow (x : Fin n) (hx : x∈low) : (σ x).val<c := Finset.le_sup (f:=fun i => (σ i).val+1) hx
  have hhigh (y : Fin n) (hy : y∈high) : c≤(σ y).val := by
    apply Finset.sup_le
    intro x hx
    exact sep x hx y hy
  refine ⟨k,c,htn,hcn,?_,?_⟩
  · intro x hx
    constructor
    · intro h; exact hlow _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    · intro h; by_contra e
      exact h.not_ge (hhigh _ (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
  · intro x hx
    constructor
    · intro h; exact hhigh _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    · intro h; by_contra e
      exact h.not_gt (hlow _ (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))

end OMA.Crossing
