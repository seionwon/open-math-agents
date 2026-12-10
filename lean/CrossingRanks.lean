import CrossingSeparation

namespace OMA.Crossing
open Set OMA.S_mo_480604

noncomputable def rankIn {n : ℕ} (s : Finset (Fin n)) (P : Finset (Fin n) → Prop) : ℕ := by
  classical
  exact (s.powerset.filter P).sup Finset.card

theorem rank_lower {n : ℕ} {s t : Finset (Fin n)} {P : Finset (Fin n) → Prop}
    (ht : t⊆s) (hP : P t) : t.card≤rankIn s P := by
  classical
  exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hP⟩)

theorem rank_attained {n : ℕ} (s : Finset (Fin n)) {P : Finset (Fin n) → Prop} (hP : P ∅) :
    ∃ t ⊆ s, P t ∧ t.card=rankIn s P := by
  classical
  have h : (s.powerset.filter P).Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),hP⟩⟩
  obtain ⟨t,ht,he⟩:=Finset.exists_mem_eq_sup _ h Finset.card
  obtain ⟨ht,hp⟩:=Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_powerset.mp ht,hp,he.symm⟩

def inc {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) := StrictMonoOn σ (s : Set _)
def dec {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) := StrictAntiOn σ (s : Set _)

def quadrant {n : ℕ} (σ : Equiv.Perm (Fin n)) (k c : ℕ) (left low : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun x =>
    (if left then x.val<k else k ≤ x.val) ∧ (if low then (σ x).val<c else c ≤ (σ x).val)

private theorem inc_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) : inc σ ∅ := by intro x hx; simp at hx
private theorem dec_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) : dec σ ∅ := by intro x hx; simp at hx

private theorem combine_inc {n : ℕ} {σ : Equiv.Perm (Fin n)} {k c : ℕ} {a b : Finset (Fin n)}
    (ha : a⊆quadrant σ k c true true) (hb : b⊆quadrant σ k c false false)
    (hia : inc σ a) (hib : inc σ b) : inc σ (a∪b) ∧ Disjoint a b := by
  have h₁ {x} (h : x∈a) : x.val<k ∧ (σ x).val<c := by simpa [quadrant] using ha h
  have h₂ {x} (h : x∈b) : k ≤ x.val ∧ c ≤ (σ x).val := by simpa [quadrant] using hb h
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hia hx hy hxy
    · exact (h₁ hx).2.trans_le (h₂ hy).2
    · exact False.elim ((not_lt.mpr ((h₁ hy).1.le.trans (h₂ hx).1)) hxy)
    · exact hib hx hy hxy
  · exact Finset.disjoint_left.mpr fun _ h h' => (h₁ h).1.not_ge (h₂ h').1

private theorem combine_dec {n : ℕ} {σ : Equiv.Perm (Fin n)} {k c : ℕ} {a b : Finset (Fin n)}
    (ha : a⊆quadrant σ k c true false) (hb : b⊆quadrant σ k c false true)
    (hia : dec σ a) (hib : dec σ b) : dec σ (a∪b) ∧ Disjoint a b := by
  have h₁ {x} (h : x∈a) : x.val<k ∧ c ≤ (σ x).val := by simpa [quadrant] using ha h
  have h₂ {x} (h : x∈b) : k ≤ x.val ∧ (σ x).val<c := by simpa [quadrant] using hb h
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hia hx hy hxy
    · exact (h₂ hy).2.trans_le (h₁ hx).2
    · exact False.elim ((not_lt.mpr ((h₁ hy).1.le.trans (h₂ hx).1)) hxy)
    · exact hib hx hy hxy
  · exact Finset.disjoint_left.mpr fun _ h h' => (h₁ h).1.not_ge (h₂ h').1

noncomputable def incAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k c : ℕ) :=
  rankIn (quadrant σ k c true true) (inc σ) + rankIn (quadrant σ k c false false) (inc σ)
noncomputable def decAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k c : ℕ) :=
  rankIn (quadrant σ k c true false) (dec σ) + rankIn (quadrant σ k c false true) (dec σ)

private theorem witnesses {n : ℕ} (σ : Equiv.Perm (Fin n)) (k c : ℕ) :
    ∃ I D : Finset (Fin n), Disjoint I D ∧ inc σ I ∧ dec σ D ∧ I.card=incAt σ k c ∧ D.card=decAt σ k c := by
  classical
  obtain ⟨a,ha,hIa,he₁⟩:=rank_attained (quadrant σ k c true true) (inc_empty σ)
  obtain ⟨b,hb,hIb,he₂⟩:=rank_attained (quadrant σ k c false false) (inc_empty σ)
  obtain ⟨d,hd,hDd,he₃⟩:=rank_attained (quadrant σ k c true false) (dec_empty σ)
  obtain ⟨e,he,hDe,he₄⟩:=rank_attained (quadrant σ k c false true) (dec_empty σ)
  obtain ⟨hI,hId⟩:=combine_inc ha hb hIa hIb
  obtain ⟨hD,hDd'⟩:=combine_dec hd he hDd hDe
  refine ⟨a∪b,d∪e,?_,hI,hD,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · have p:=ha hx; have q:=hd hy; simp [quadrant] at p q; omega
    · have p:=ha hx; have q:=he hy; simp [quadrant] at p q; omega
    · have p:=hb hx; have q:=hd hy; simp [quadrant] at p q; omega
    · have p:=hb hx; have q:=he hy; simp [quadrant] at p q; omega
  · rw [Finset.card_union_of_disjoint hId,he₁,he₂];rfl
  · rw [Finset.card_union_of_disjoint hDd',he₃,he₄];rfl

/-- Two disjoint optimal subsequences exist precisely when one position/value cut
preserves both opposite pairs of unrestricted ranks. -/
theorem crossing_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hasDisjointLongest σ ↔ ∃ k c : ℕ, k≤n ∧ c≤n ∧
      incAt σ k c=rankIn Finset.univ (inc σ) ∧ decAt σ k c=rankIn Finset.univ (dec σ) := by
  classical
  constructor
  · rintro ⟨I,D,hID,hI,hD,mI,mD⟩
    obtain ⟨k,c,hkn,hcn,ic,dc⟩:=separated hI hD hID
    obtain ⟨i,d,_,pi,pd,ei,ed⟩:=witnesses σ k c
    obtain ⟨imax,_,hi,hi'⟩:=rank_attained Finset.univ (inc_empty σ)
    obtain ⟨dmax,_,hd,hd'⟩:=rank_attained Finset.univ (dec_empty σ)
    have hmaxI:=mI imax hi
    have hmaxD:=mD dmax hd
    have topI:=rank_lower (Finset.subset_univ i) pi
    have topD:=rank_lower (Finset.subset_univ d) pd
    let cut (x : Fin n) := x.val<k
    have splitI:=Finset.card_filter_add_card_filter_not (s:=I) cut
    have splitD:=Finset.card_filter_add_card_filter_not (s:=D) cut
    have subI₁ : I.filter cut⊆quadrant σ k c true true := by
      intro x hx; obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
      simpa [quadrant] using And.intro hk ((ic x hx).mp hk)
    have subI₂ : I.filter (fun x => ¬ cut x)⊆quadrant σ k c false false := by
      intro x hx; obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
      simp only [cut] at hk
      simp [quadrant]; constructor <;> first | omega | exact Nat.le_of_not_gt (fun v => hk ((ic x hx).mpr v))
    have subD₁ : D.filter cut⊆quadrant σ k c true false := by
      intro x hx; obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
      simpa [quadrant] using And.intro hk ((dc x hx).mp hk)
    have subD₂ : D.filter (fun x => ¬ cut x)⊆quadrant σ k c false true := by
      intro x hx; obtain ⟨hx,hk⟩:=Finset.mem_filter.mp hx
      simp only [cut] at hk
      simp [quadrant]; constructor <;> first | omega | exact Nat.lt_of_not_ge (fun v => hk ((dc x hx).mpr v))
    have li₁:=rank_lower (P:=inc σ) subI₁ (hI.mono (Finset.filter_subset _ _))
    have li₂:=rank_lower (P:=inc σ) subI₂ (hI.mono (Finset.filter_subset _ _))
    have ld₁:=rank_lower (P:=dec σ) subD₁ (hD.mono (Finset.filter_subset _ _))
    have ld₂:=rank_lower (P:=dec σ) subD₂ (hD.mono (Finset.filter_subset _ _))
    refine ⟨k,c,hkn,hcn,?_,?_⟩
    · dsimp only [incAt] at ei ⊢; omega
    · dsimp only [decAt] at ed ⊢; omega
  · rintro ⟨k,c,_,_,hi,hd⟩
    obtain ⟨I,D,hID,hI,hD,ei,ed⟩:=witnesses σ k c
    refine ⟨I,D,hID,hI,hD,?_,?_⟩
    · intro s hs; rw [ei,hi];exact rank_lower (Finset.subset_univ _) hs
    · intro s hs; rw [ed,hd];exact rank_lower (Finset.subset_univ _) hs

end OMA.Crossing
