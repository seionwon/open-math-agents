import OMAReductions.R_mo_510614_R1_H2_R1

/-! An injection recording the order of a pair of ranks and the two letters
they prepend to a permutation. Both new letters can precede an old LIS. -/

namespace OMA.LISPrefixes
open OMA.S_mo_510614
open scoped BigOperators

private noncomputable def prep {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1) → Fin (n+1) := Fin.cons p (fun i => p.succAbove (σ i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [f,Fin.ne_succAbove]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [f,Fin.succAbove_ne]
      | succ j =>
        intro h
        have h' : p.succAbove (σ i) = p.succAbove (σ j) := h
        rw [σ.injective ((Fin.strictMono_succAbove p).injective h')]))

@[simp] private lemma prep_zero {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    prep p σ 0 = p := rfl

@[simp] private lemma prep_succ {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    prep p σ i.succ = p.succAbove (σ i) := rfl

private lemma prep_recovers {n} {p q : Fin (n+1)} {σ τ : Equiv.Perm (Fin n)}
    (h : prep p σ = prep q τ) : p=q ∧ σ=τ := by
  have h0 := DFunLike.congr_fun h 0
  simp only [prep_zero] at h0
  subst q
  refine ⟨rfl,Equiv.ext fun i => (Fin.strictMono_succAbove p).injective ?_⟩
  exact DFunLike.congr_fun h i.succ

private lemma inc_sizes_bounded {n} (σ : Equiv.Perm (Fin n)) :
    BddAbove {k : ℕ | ∃ S, IsInc σ S ∧ S.card=k} := by
  refine ⟨n,?_⟩
  rintro _ ⟨S,_,rfl⟩
  simpa using S.card_le_univ

private lemma length_le {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : IsInc σ S) : S.card ≤ lis σ :=
  le_csSup (inc_sizes_bounded σ) ⟨S,h,rfl⟩

private lemma has_lis {n} (σ : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), IsInc σ S ∧ S.card=lis σ := by
  apply Nat.sSup_mem _ (inc_sizes_bounded σ)
  exact ⟨0,∅,by simp [IsInc],rfl⟩

private lemma has_start {n : ℕ} (σ : Equiv.Perm (Fin n)) (hM : 0 < firstMin σ) :
    ∃ S : Finset (Fin n), ∃ h : S.Nonempty, IsInc σ S ∧ S.card=lis σ ∧
      firstMin σ = (σ (S.min' h) : ℕ)+1 := by
  let V : Set ℕ := {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
    IsInc σ S ∧ S.card=lis σ ∧ v=(σ (S.min' h):ℕ)+1}
  change sInf V ∈ V
  apply Nat.sInf_mem
  by_contra h
  change 0 < sInf V at hM
  rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hM
  omega

private def shift {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
  S.map (Fin.succEmb n)

private def strip {n : ℕ} (T : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ T

@[simp] private lemma mem_shift {n} (S : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ shift S ↔ i ∈ S := by simp [shift,Finset.mem_map]

@[simp] private lemma zero_not_shift {n} (S : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ shift S := by simp [shift,Finset.mem_map]

@[simp] private lemma card_shift {n} (S : Finset (Fin n)) :
    (shift S).card=S.card := Finset.card_map _

@[simp] private lemma mem_strip {n} (T : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ strip T ↔ i.succ ∈ T := by simp [strip]

private lemma rebuild {n} (T : Finset (Fin (n+1))) (h0 : (0 : Fin (n+1)) ∉ T) :
    shift (strip T) = T := by
  ext x
  induction x using Fin.cases with
  | zero => simp [h0]
  | succ i => simp

private lemma card_strip_bound {n} (T : Finset (Fin (n+1))) : T.card ≤ (strip T).card+1 := by
  have h : T ⊆ insert 0 (shift (strip T)) := by
    intro x
    induction x using Fin.cases with
    | zero => simp
    | succ i => simp
  exact (Finset.card_le_card h).trans_eq (by simp)

private lemma inc_shift {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (p : Fin (n+1)) (h : IsInc σ S) : IsInc (prep p σ) (shift S) := by
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
  exact Fin.strictMono_succAbove _ (h a ha b hb (Fin.succ_lt_succ_iff.mp hij))

private lemma inc_strip {n} {σ : Equiv.Perm (Fin n)} {T : Finset (Fin (n+1))}
    {p : Fin (n+1)} (h : IsInc (prep p σ) T) : IsInc σ (strip T) := by
  intro i hi j hj hij
  exact (Fin.strictMono_succAbove p).lt_iff_lt.mp
    (h i.succ ((mem_strip _ _).mp hi) j.succ ((mem_strip _ _).mp hj) (Fin.succ_lt_succ_iff.mpr hij))

private lemma prep_length_le {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    lis (prep p σ) ≤ lis σ + 1 := by
  obtain ⟨T,hT,hc⟩ := has_lis (prep p σ)
  rw [← hc]
  exact (card_strip_bound T).trans (Nat.add_le_add_right (length_le (inc_strip hT)) 1)

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i ∈ T, 2 ≤ i.val) ∧ T.card=k}

private lemma afterTwo_prep {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2)) :
    afterTwo (prep q (prep p σ)) = lis σ := by
  let τ := prep q (prep p σ)
  let V : Set ℕ := {k | ∃ T : Finset (Fin (n+2)), IsInc τ T ∧ (∀ i : Fin (n+2), i ∈ T → (2 : ℕ) ≤ i.val) ∧ T.card=k}
  change sSup V = lis σ
  have hd : BddAbove V := by
    refine ⟨n+2,?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    simpa using T.card_le_univ
  have hx : V.Nonempty := ⟨0,∅,by simp [IsInc],by simp,rfl⟩
  apply le_antisymm
  · apply csSup_le hx
    rintro _ ⟨T,hT,hpos,rfl⟩
    have h0 : (0 : Fin (n+2)) ∉ T := by
      intro hm
      exact (by decide : ¬2 ≤ 0) (hpos 0 hm)
    have h1 : (0 : Fin (n+1)) ∉ strip T := by
      intro hm
      exact (by decide : ¬2 ≤ 1) (hpos _ ((mem_strip _ _).mp hm))
    have he : shift (shift (strip (strip T)))=T := by rw [rebuild _ h1,rebuild _ h0]
    have hc := congrArg Finset.card he
    simp only [card_shift] at hc
    rw [←hc]
    exact length_le (inc_strip (inc_strip hT))
  · apply le_csSup hd
    obtain ⟨S,hS,hc⟩ := has_lis σ
    refine ⟨shift (shift S),inc_shift q (inc_shift p hS),?_,by simp [hc]⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hj
    change 2 ≤ a.val+1+1
    omega

private lemma add_prefix {n} (p : Fin (n+1)) {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsInc σ S) (hp : ∀ i∈S, p.val ≤ (σ i).val) :
    IsInc (prep p σ) (insert 0 (shift S)) := by
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (lt_irrefl _ hij).elim
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
      change p < p.succAbove (σ b)
      have he := Fin.succAbove_of_le_castSucc p (σ b) (hp b hb)
      rw [he]
      change p.val < (σ b).val+1
      exact Nat.lt_succ_of_le (hp b hb)
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (not_lt_of_ge (Fin.zero_le i) hij).elim
    · exact inc_shift p hS i hi j hj hij

private lemma prep_event {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2))
    (hqp : q.val ≤ p.val) (hp : p.val < firstMin σ) :
    afterTwo (prep q (prep p σ))+2 = lis (prep q (prep p σ)) := by
  rw [afterTwo_prep]
  apply le_antisymm
  · obtain ⟨S,hs,hinc,hc,hstart⟩ := has_start σ (by omega)
    have hval (i) (hi : i∈S) : p.val ≤ (σ i).val := by
      have hm := S.min'_le i hi
      rcases hm.eq_or_lt with he|he
      · rw [←he]
        omega
      · have h := hinc _ (S.min'_mem hs) i hi he
        change (σ (S.min' hs)).val < (σ i).val at h
        omega
    have hval' (j) (hj : j ∈ insert 0 (shift S)) : q.val ≤ ((prep p σ) j).val := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hqp
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
        change q.val ≤ (p.succAbove (σ b)).val
        rw [Fin.succAbove_of_le_castSucc p (σ b) (hval b hb)]
        exact hqp.trans ((hval b hb).trans (Nat.le_succ _))
    have hlen := length_le (add_prefix q (add_prefix p hinc hval) hval')
    simp [hc] at hlen
    omega
  · have h1 := prep_length_le p σ
    have h2 := prep_length_le q (prep p σ)
    omega

private lemma rank_lt {n} {σ : Equiv.Perm (Fin n)} (u : Fin (firstMin σ)) : u.val < n := by
  obtain ⟨S,h,_,_,hs⟩ := has_start σ (Nat.zero_lt_of_lt u.isLt)
  have hi := (σ (S.min' h)).isLt
  have hu := u.isLt
  omega

private def outer {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+2) :=
  ⟨min u.val v.val,by have h:=rank_lt u;omega⟩

private def inner {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+1) :=
  ⟨max u.val v.val,by have h:=rank_lt u;have h':=rank_lt v;omega⟩

private abbrev Domain (n : ℕ) :=
  Σ σ : Equiv.Perm (Fin n), Fin (firstMin σ) × Fin (firstMin σ)

private abbrev Event (n : ℕ) :=
  {τ : Equiv.Perm (Fin (n+2)) // afterTwo τ+2=lis τ}

private noncomputable def encode {n} (x : Domain n) : Event n × Bool :=
  let σ := x.1
  let u := x.2.1
  let v := x.2.2
  (⟨prep (outer u v) (prep (inner u v) σ),
    prep_event _ _ _ ((min_le_left _ _).trans (le_max_left _ _)) (max_lt u.isLt v.isLt)⟩,
    decide (u.val ≤ v.val))

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  rintro ⟨σ,u,v⟩ ⟨τ,a,b⟩ h
  have hπ := congrArg (fun z : Event n × Bool => z.1.val) h
  obtain ⟨ho,hi⟩ := prep_recovers hπ
  obtain ⟨hi,hστ⟩ := prep_recovers hi
  change σ=τ at hστ
  subst τ
  have hmin : min u.val v.val = min a.val b.val := congrArg Fin.val ho
  have hmax : max u.val v.val = max a.val b.val := congrArg Fin.val hi
  have hbit : decide (u.val≤v.val) = decide (a.val≤b.val) := congrArg Prod.snd h
  have eqs : u.val=a.val ∧ v.val=b.val := by
    by_cases h₁ : u.val≤v.val <;> by_cases h₂ : a.val≤b.val <;>
      simp [h₁,h₂] at hbit <;> omega
  have hu : u=a := Fin.ext eqs.1
  have hv : v=b := Fin.ext eqs.2
  cases hu
  cases hv
  rfl

theorem pairs_bound : OMA.R_mo_510614_R1_H2_R1.H1 := by
  classical
  intro n
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  have he : Fintype.card (Event n) = (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)).card :=
    Fintype.card_of_subtype _ (by intro τ; simp)
  rw [Fintype.card_prod,he] at h
  let G := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)
  have hh : (∑ σ : Equiv.Perm (Fin n), (firstMin σ)^2) ≤ 2*G.card := by
    simpa [Domain,G,Fintype.card_sigma,Fintype.card_prod,pow_two,Nat.mul_comm] using h
  apply hh.trans_eq
  congr 2

end OMA.LISPrefixes

theorem OMA.solution : OMA.R_mo_510614_R1_H2_R1.H1 := OMA.LISPrefixes.pairs_bound
