import CrossingRanks

namespace OMA.Crossing
open Set OMA.S_mo_480604

private theorem ie {n : ℕ} (σ : Equiv.Perm (Fin n)) : inc σ ∅ := by intro x hx; simp at hx
private theorem de {n : ℕ} (σ : Equiv.Perm (Fin n)) : dec σ ∅ := by intro x hx; simp at hx

private theorem cut_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) (k c : ℕ) :
    incAt σ k c ≤ rankIn Finset.univ (inc σ) ∧ decAt σ k c ≤ rankIn Finset.univ (dec σ) := by
  obtain ⟨I,D,_,pi,pd,ei,ed⟩ := @OMA.Crossing.witnesses n σ k c
  exact ⟨ei ▸ rank_lower (Finset.subset_univ I) pi, ed ▸ rank_lower (Finset.subset_univ D) pd⟩

/-- At any fixed position cut, the increasing optimum is the maximum over horizontal cuts. -/
theorem increasing_at_cut {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∃ c ≤ n, incAt σ k c=rankIn Finset.univ (inc σ) := by
  classical
  obtain ⟨I,_,hi,hm⟩ := rank_attained Finset.univ (ie σ)
  let left := I.filter fun x => x.val<k
  let right := I.filter fun x => ¬ x.val<k
  let c := left.sup fun x => (σ x).val+1
  have hc : c≤n := Finset.sup_le fun i _ => (σ i).isLt
  have h₁ : left ⊆ quadrant σ k c true true := by
    intro x hx
    have h:=(Finset.mem_filter.mp hx).2
    have hlow : (σ x).val<c := Finset.le_sup (f:=fun x => (σ x).val+1) hx
    simpa [quadrant] using And.intro h hlow
  have h₂ : right ⊆ quadrant σ k c false false := by
    intro x hx
    obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
    have hhigh : c≤(σ x).val := by
      apply Finset.sup_le
      intro y hy
      obtain ⟨hy,hy'⟩:=Finset.mem_filter.mp hy
      exact hi hy hx (show y.val<x.val by omega)
    simp [quadrant]; exact ⟨by omega,hhigh⟩
  have b₁:=rank_lower (P:=inc σ) h₁ (hi.mono (Finset.filter_subset _ _))
  have b₂:=rank_lower (P:=inc σ) h₂ (hi.mono (Finset.filter_subset _ _))
  have hs : left.card+right.card=I.card := Finset.card_filter_add_card_filter_not _
  refine ⟨c,hc,le_antisymm (cut_upper σ k c).1 ?_⟩
  unfold incAt;omega

/-- At the same fixed position cut, the decreasing optimum is also a one-axis maximum. -/
theorem decreasing_at_cut {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∃ c ≤ n, decAt σ k c=rankIn Finset.univ (dec σ) := by
  classical
  obtain ⟨D,_,hd,hm⟩ := rank_attained Finset.univ (de σ)
  let left := D.filter fun x => x.val<k
  let right := D.filter fun x => ¬ x.val<k
  let c := right.sup fun x => (σ x).val+1
  have hc : c≤n := Finset.sup_le fun i _ => (σ i).isLt
  have h₁ : left ⊆ quadrant σ k c true false := by
    intro x hx
    obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
    have hhigh : c≤(σ x).val := by
      apply Finset.sup_le
      intro y hy
      obtain ⟨hy,hy'⟩:=Finset.mem_filter.mp hy
      exact hd hx hy (show x.val<y.val by omega)
    simpa [quadrant] using And.intro hk hhigh
  have h₂ : right ⊆ quadrant σ k c false true := by
    intro x hx
    have h:=(Finset.mem_filter.mp hx).2
    have hlow : (σ x).val<c := Finset.le_sup (f:=fun x => (σ x).val+1) hx
    simp [quadrant];exact ⟨by omega,hlow⟩
  have b₁:=rank_lower (P:=dec σ) h₁ (hd.mono (Finset.filter_subset _ _))
  have b₂:=rank_lower (P:=dec σ) h₂ (hd.mono (Finset.filter_subset _ _))
  have hs : left.card+right.card=D.card := Finset.card_filter_add_card_filter_not _
  refine ⟨c,hc,le_antisymm (cut_upper σ k c).2 ?_⟩
  unfold decAt;omega

/-- The two-sided transfer can test a cut using only the four local rank profiles. -/
theorem local_test {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hasDisjointLongest σ ↔ ∃ k c : ℕ, k≤n ∧ c≤n ∧
      (∀ z ≤ n, incAt σ k z ≤ incAt σ k c) ∧
      (∀ z ≤ n, decAt σ k z ≤ decAt σ k c) := by
  rw [crossing_iff]
  constructor
  · rintro ⟨k,c,hk,hc,hi,hd⟩
    exact ⟨k,c,hk,hc,fun z _ => hi ▸ (cut_upper σ k z).1,
      fun z _ => hd ▸ (cut_upper σ k z).2⟩
  · rintro ⟨k,c,hk,hc,hI,hD⟩
    obtain ⟨a,ha,ea⟩:=increasing_at_cut σ k
    obtain ⟨b,hb,eb⟩:=decreasing_at_cut σ k
    exact ⟨k,c,hk,hc,le_antisymm (cut_upper σ k c).1 (ea ▸ hI a ha),
      le_antisymm (cut_upper σ k c).2 (eb ▸ hD b hb)⟩

end OMA.Crossing
