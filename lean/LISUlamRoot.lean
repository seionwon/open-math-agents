import LISFromUlam

/-!
# The normalized mean of the smallest LIS start from Ulam's mean law

The finite bound is shared with the submitted proof of mo-510614.R1.H2.
The concluding layer-cake argument adapts the proof in the upstream
reduction reductions/mo-510614.R1.lean (davidNbreslauer), making its
implicit limiting constant explicit as a Lebesgue integral.
-/

namespace OMA.LISFiniteBound
open OMA.S_mo_510614 MeasureTheory Real Set
open scoped BigOperators

/-- Sort a pair of ranks below the smallest possible starting value. The
resulting two-letter extension together with the order bit records that pair. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    (∑ perm : Equiv.Perm (Fin n), (firstMin perm)^2) ≤ 2*N

/-- Two consecutive first-row additions in Plancherel growth. By RSK the
event count is the inner product of the two standard-tableau dimension
vectors indexed by λ and by λ with two additional first-row cells. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    N^2 ≤ n.factorial*(n+2).factorial

theorem main : H1 → H2 → OMA.R_mo_510614_R1.H2 := by
  classical
  intro h₁ h₂
  refine ⟨fun t : ℝ => 7/(1+t^2),?_,?_⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (7:ℝ)
  intro n t
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.sqrt_zero,div_zero,Ioo_self,indicator_empty,
      Finset.sum_const_zero,zero_div]
    positivity
  let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
    IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
  let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
  have hsum : (∑ perm : Equiv.Perm (Fin n), ((firstMin perm : ℝ)^2)) ≤ 2*(N:ℝ) := by
    exact_mod_cast h₁ n
  have fac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have sz : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one sz
  have hcard : (N:ℝ)^2 ≤ (n.factorial:ℝ)*((n:ℝ)+2)*(n+1)*(n.factorial:ℝ) := by
    have h : N^2 ≤ n.factorial*(n+2).factorial := h₂ n
    rw [Nat.factorial_succ,Nat.factorial_succ] at h
    exact_mod_cast (show N^2≤n.factorial*(n+2)*(n+1)*n.factorial by simpa only [Nat.mul_assoc] using h)
  have inc : ((n:ℝ)+2)*(n+1)≤(3*n)^2 := by
    have t1 : (n:ℝ)+2≤3*n := by linarith
    have t2 : (n:ℝ)+1≤3*n := by linarith
    simpa only [pow_two] using mul_le_mul t1 t2 (by positivity) (by positivity)
  have nc : (N:ℝ)≤3*(n:ℝ)*n.factorial := by
    by_contra! bad
    have p := mul_self_lt_mul_self (show 0≤3*(n:ℝ)*n.factorial by positivity) bad
    have e := mul_le_mul_of_nonneg_right inc (sq_nonneg (n.factorial:ℝ))
    nlinarith only [p,hcard,e]
  let X := fun perm : Equiv.Perm (Fin n) => (firstMin perm : ℝ)/sqrt n
  let W := fun perm : Equiv.Perm (Fin n) => (Ioo 0 (X perm)).indicator (fun _ => (1:ℝ)) t
  have w_one (perm : Equiv.Perm (Fin n)) : W perm ≤ 1 := by
    by_cases h : t∈Ioo 0 (X perm) <;> simp [W,h]
  have w_two (perm : Equiv.Perm (Fin n)) : t^2*W perm ≤ (X perm)^2 := by
    by_cases h : t∈Ioo 0 (X perm)
    · simp only [W,indicator_of_mem h,mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (show 0≤X perm+t by linarith [h.1,h.2])]
    · simp only [W,indicator_of_notMem h,mul_zero];exact sq_nonneg _
  have total₁ : (∑ perm, W perm) ≤ (n.factorial:ℝ) := by
    simpa [Fintype.card_perm] using (Finset.sum_le_sum (fun perm (_ : perm∈Finset.univ) => w_one perm))
  have total₂ : t^2*(∑ perm, W perm) ≤ 6*(n.factorial:ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun perm _ => w_two perm)).trans ?_
    simp only [X,div_pow,Real.sq_sqrt hn'.le,←Finset.sum_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [hsum,nc]
  change (∑ perm, W perm)/(n.factorial:ℝ) ≤ 7/(1+t^2)
  apply (div_le_div_iff₀ fac (by positivity)).mpr
  linarith only [total₁,total₂]

end OMA.LISFiniteBound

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

theorem pairs_bound : OMA.LISFiniteBound.H1 := by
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

namespace OMA.LISFinitePivot.RankWord
def zeros {n} (w : BW n) : BW (n+2) :=
  ⟨0::0::w.val,by simp [w.property.1],⟨⟨w.property.2,Or.inl rfl⟩,Or.inl rfl⟩⟩

theorem zeros_count {n} (w : BW n) (k : ℕ) :
    (zeros w).val.count k=w.val.count k+(if k=0 then 2 else 0) := by
  by_cases hk : k=0
  · subst k
    simp [zeros]
  · simp [zeros,hk,Ne.symm hk]

def growShape {n} (s : Shape n) : Shape (n+2) :=
  ⟨fun k => s.val k + (if k=0 then 2 else 0),by
    obtain ⟨w,hw⟩ := s.property
    refine ⟨zeros w,funext fun k => ?_⟩
    have hval : w.val.count k=s.val k := congrFun hw k
    rw [← hval]
    exact zeros_count w k⟩

theorem growShape_inj {n} : Function.Injective (@growShape n) := by
  intro s t h
  apply Subtype.ext
  funext k
  exact Nat.add_right_cancel (congrArg (fun z : Shape (n+2) => z.val k) h)

@[simp] theorem shape_zeros {n} (w : BW n) : shapeOf (zeros w)=growShape (shapeOf w) := by
  apply Subtype.ext
  funext k
  exact zeros_count w k

abbrev GrowthPairs (n : ℕ) := Σ s : Shape n, Fiber s × Fiber (growShape s)

theorem growth_card_bound (n : ℕ) :
    (Fintype.card (GrowthPairs n))^2 ≤ n.factorial*(n+2).factorial := by
  classical
  let f := fun s : Shape n => Fintype.card (Fiber s)
  let g := fun s : Shape n => Fintype.card (Fiber (growShape s))
  have he : Fintype.card (GrowthPairs n)=∑ s : Shape n, f s*g s := by
    rw [Fintype.card_sigma]
    simp only [f,g,Fintype.card_prod]
  have hs : (∑ s : Shape n, g s^2)≤(n+2).factorial := by
    rw [←squared_dimensions (n+2)]
    let e : Shape n ↪ Shape (n+2) := ⟨growShape,growShape_inj⟩
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun s : Shape (n+2) => Fintype.card (Fiber s)^2) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_map] at hi
    exact hi
  rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
  change (∑ s : Shape n, Fintype.card (Fiber s)^2)*_≤_
  rw [squared_dimensions]
  exact Nat.mul_le_mul_left _ hs
end OMA.LISFinitePivot.RankWord

namespace OMA.LISRankGrowth
open OMA.S_mo_510614 OMA.LISFinitePivot.RankWord
open scoped BigOperators

private abbrev flipVal {n} (π : Equiv.Perm (Fin n)) (i : Fin n) := (π i).rev.val

private lemma chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) :
    (l.map (flipVal π)).Pairwise (· > ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hab : a<b := by
      rcases lt_trichotomy a b with h|h|h
      · exact h
      · cases h
        exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) b a h)).elim
    exact Fin.rev_lt_rev.mp (List.pairwise_iff_get.mp h a b hab)
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hab
    exact Fin.rev_lt_rev.mpr (h a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab)

private noncomputable def score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n)) :=
  sSup {k : ℕ | ∃ T : Finset (Fin n), IsInc π T ∧ (∀ i∈T, i∈l) ∧ T.card=k}

private lemma row_score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) : (raw (l.map (flipVal π))).1.count 0=score π l := by
  classical
  let w := l.map (flipVal π)
  have hall (x : ℕ) (hx : x∈w) : x<n := by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
    exact (π i).rev.isLt
  change (raw w).1.count 0=_
  rw [← full_row hall]
  have hn : l.Nodup := hl.imp (fun h => ne_of_lt h)
  unfold score
  apply le_antisymm
  · obtain ⟨s,hs,hinc,_,hlen⟩:=longest_attained w n
    apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t.toFinset,(chain_iff π t (hl.sublist ht)).mp hinc,
      fun i hi => ht.subset (List.mem_toFinset.mp hi),
      (List.toFinset_card_of_nodup (ht.nodup hn)).trans (by simpa using hlen)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],by simp,rfl⟩
    rintro _ ⟨T,hT,hsub,rfl⟩
    let t := l.filter (fun i => decide (i∈T))
    have ht : t.Sublist l := List.filter_sublist
    have he : t.toFinset=T := by
      ext i
      simp only [t,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨hsub i hi,hi⟩⟩
    have hmap : (t.map (flipVal π)).Sublist w := ht.map _
    apply le_longest (w:=w) (t:=n)
    exact ⟨_,hmap,(chain_iff π t (hl.sublist ht)).mpr (he.symm ▸ hT),
      fun x hx => hall x (hmap.subset hx),by
        rw [List.length_map,←List.toFinset_card_of_nodup (ht.nodup hn),he]⟩

private def tailPos (n : ℕ) := (List.finRange n).map (fun i => i.succ.succ)

private lemma all_eq (n : ℕ) :
    List.finRange (n+2) = 0::(0 : Fin (n+1)).succ::tailPos n := by
  unfold tailPos
  rw [@List.finRange_succ (n+1), @List.finRange_succ n]
  simp [List.map_map,Function.comp_def]

private lemma mem_tail {n} (i : Fin (n+2)) : i∈tailPos n ↔ 2 ≤ i.val := by
  induction i using Fin.cases with
  | zero => simp [tailPos]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [tailPos,List.mem_map,List.mem_finRange,true_and,
        Fin.val_succ,Fin.val_zero,Nat.zero_add,Nat.reduceLeDiff,iff_false,not_exists]
      intro x he
      have hv := congrArg Fin.val he
      simp at hv
    | succ j => simp [tailPos]

private def word {n} (π : Equiv.Perm (Fin (n+2))) := (List.finRange (n+2)).map (flipVal π)
private def small {n} (π : Equiv.Perm (Fin (n+2))) := (tailPos n).map (flipVal π)

private lemma word_split {n} (π : Equiv.Perm (Fin (n+2))) :
    word π = flipVal π 0::flipVal π (0 : Fin (n+1)).succ::small π := by
  simp [word,small,all_eq]

private lemma small_length {n} (π : Equiv.Perm (Fin (n+2))) : (small π).length=n := by
  simp [small,tailPos]

private lemma word_length {n} (π : Equiv.Perm (Fin (n+2))) : (word π).length=n+2 := by
  simp [word]

private lemma row_full {n} (π : Equiv.Perm (Fin (n+2))) : (raw (word π)).1.count 0=lis π := by
  rw [word,row_score _ _ (List.pairwise_lt_finRange _)]
  simp [score,lis]

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i∈T, 2 ≤ i.val) ∧ T.card=k}

private lemma row_small {n} (π : Equiv.Perm (Fin (n+2))) :
    (raw (small π)).1.count 0=afterTwo π := by
  have hmono : (tailPos n).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_lt_finRange n).imp (fun h =>
      Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
  rw [small,row_score _ _ hmono]
  simp only [score,afterTwo,mem_tail]

private lemma word_perm {n} (π : Equiv.Perm (Fin (n+2))) : (word π).Perm (List.range (n+2)) := by
  have hi : Function.Injective (flipVal π) := fun i j h =>
    π.injective (Fin.rev_involutive.injective (Fin.ext h))
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hi) List.nodup_range).mpr
  intro z
  simp only [List.mem_map,List.mem_finRange,true_and,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (π i).rev.isLt
  · intro hz
    let i : Fin (n+2) := ⟨z,hz⟩
    exact ⟨π.symm i.rev,by simp [flipVal,i]⟩

private lemma word_inj {n} : Function.Injective (@word n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  have h : flipVal π i=flipVal σ i := List.map_inj_left.mp he i (List.mem_finRange i)
  exact Fin.rev_involutive.injective (Fin.ext h)

private def label (x : ℕ) (u : List ℕ) := (insert (raw u).1 (below u x)).2

private lemma row_succ (x : ℕ) (u : List ℕ) :
    (raw (x::u)).1.count 0=(raw u).1.count 0+(if label x u=0 then 1 else 0) := by
  have h := (insert_spec (raw u).1 (below u x) ((raw_valid u).1.symm ▸ below_le u x)).counts 0
  change (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).1.count 0=
    (raw u).1.count 0+(if (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).2=0 then 1 else 0)
  by_cases hz : (OMA.LISFinitePivot.RankWord.insert (raw u).1 (below u x)).2=0
  · rw [if_pos hz]
    rwa [if_pos hz.symm] at h
  · rw [if_neg hz]
    rwa [if_neg (Ne.symm hz)] at h

private lemma double_growth {a b : ℕ} {u : List ℕ}
    (h : (raw (a::b::u)).1.count 0=(raw u).1.count 0+2) :
    (raw (a::b::u)).2=0::0::(raw u).2 := by
  rw [row_succ,row_succ] at h
  change label a (b::u)::label b u::(raw u).2 = _
  by_cases h1 : label a (b::u)=0 <;> by_cases h2 : label b u=0 <;> simp_all

private abbrev Event (n : ℕ) := {π : Equiv.Perm (Fin (n+2)) // afterTwo π+2=lis π}

private lemma event_record {n} (x : Event n) :
    (raw (word x.val)).2=0::0::(raw (small x.val)).2 := by
  have he : (raw (word x.val)).1.count 0 = (raw (small x.val)).1.count 0+2 := by
    rw [row_full,row_small]
    exact x.property.symm
  rw [word_split] at he ⊢
  exact double_growth he

private def encode {n} (x : Event n) : GrowthPairs n :=
  let old := raw (small x.val)
  let full := raw (word x.val)
  let h₁ := raw_valid (small x.val)
  let h₂ := raw_valid (word x.val)
  let q : BW n := ⟨old.2,h₁.2.1.trans (small_length _),h₁.2.2.2.1⟩
  let p : BW (n+2) := ⟨full.1,h₂.1.trans (word_length _),h₂.2.2.1⟩
  have hs : shapeOf p = growShape (shapeOf q) := by
    rw [← shape_zeros]
    apply Subtype.ext
    funext k
    change full.1.count k=(0::0::old.2).count k
    rw [h₂.2.2.2.2 k,event_record x]
  ⟨shapeOf q,⟨q,rfl⟩,⟨p,hs⟩⟩

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  intro x y he
  have hq : (raw (small x.val)).2=(raw (small y.val)).2 :=
    congrArg (fun z : GrowthPairs n => z.2.1.val.val) he
  have hp : (raw (word x.val)).1=(raw (word y.val)).1 :=
    congrArg (fun z : GrowthPairs n => z.2.2.val.val) he
  have hq' : (raw (word x.val)).2=(raw (word y.val)).2 := by rw [event_record x,event_record y,hq]
  exact Subtype.ext (word_inj (raw_inj_perm ((word_perm x.val).trans (word_perm y.val).symm) (Prod.ext hp hq')))

theorem tableaux_bound : OMA.LISFiniteBound.H2 := by
  classical
  intro n
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin (n+2)) => afterTwo π+2=lis π)
  have he : Fintype.card (Event n)=G.card := Fintype.card_of_subtype G (by intro π; simp [G])
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  rw [he] at h
  have hd := (Nat.pow_le_pow_left h 2).trans (growth_card_bound n)
  apply le_trans _ hd
  apply Nat.le_of_eq
  congr 3

end OMA.LISRankGrowth

namespace OMA.LISFinitePivot
open Filter MeasureTheory Set
open scoped BigOperators Topology

theorem tail_domination : OMA.R_mo_510614_R1.H2 :=
  OMA.LISFiniteBound.main OMA.LISPrefixes.pairs_bound OMA.LISRankGrowth.tableaux_bound

theorem exact_mean_from_ulam
    (meanLaw : Tendsto (fun n => RankWord.meanWidth n / Real.sqrt n) atTop (𝓝 2)) :
    0 < (∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t)) ∧
      Tendsto (fun n : ℕ => S_mo_510614.expected n / Real.sqrt n) atTop
        (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t))) := by
  classical
  have law:=pointwise_from_ulam meanLaw
  have dom:=tail_domination

  obtain ⟨g, hg, bound⟩ := dom
  let X (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ := (S_mo_510614.firstMin π : ℝ) / Real.sqrt n
  let T (n : ℕ) (t : ℝ) : ℝ :=
    (∑ π : Equiv.Perm (Fin n), (Ioo 0 (X n π)).indicator (fun _ => (1:ℝ)) t) / (n.factorial:ℝ)
  let F : ℝ → ℝ := (Ioi 0).indicator (fun t : ℝ => Real.exp (-t) / (1+t))
  have hX (n : ℕ) (π : Equiv.Perm (Fin n)) : 0 ≤ X n π :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hI (x : ℝ) : Integrable ((Ioo 0 x).indicator (fun _ : ℝ => (1:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hT (n : ℕ) : Integrable (T n) :=
    (integrable_finsetSum Finset.univ (fun π _ => hI (X n π))).div_const _
  have hT0 (n : ℕ) (t : ℝ) : 0 ≤ T n t := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro π _
    by_cases ht : t ∈ Ioo 0 (X n π) <;> simp [ht]
  have hpoint (t : ℝ) : Tendsto (fun n => T n t) atTop (𝓝 (F t)) := by
    by_cases ht : 0 < t
    · simpa only [F,Set.indicator_of_mem (Set.mem_Ioi.mpr ht)] using law t ht
    · have hz (n : ℕ) : T n t = 0 := by
        have hn (π : Equiv.Perm (Fin n)) : t ∉ Ioo 0 (X n π) := fun mem => ht mem.1
        simp [T,hn]
      simpa only [hz,F,Set.indicator_of_notMem (show t ∉ Ioi 0 from ht)]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hnF (t : ℝ) : 0 ≤ F t :=
    ge_of_tendsto' (hpoint t) (fun n => hT0 n t)
  have hmeas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hT n).aestronglyMeasurable)
      (Eventually.of_forall hpoint)
  have fi : Integrable F := hg.mono' hmeas (Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hnF t)]
    exact le_of_tendsto' (hpoint t) (fun n => bound n t)))
  have hsupp : Function.support F = Ioi 0 := by
    ext t
    by_cases ht : 0<t
    · have hden : (1:ℝ)+t ≠ 0 := ne_of_gt (add_pos zero_lt_one ht)
      simp [F,Function.mem_support,ht,Real.exp_ne_zero,hden]
    · simp [F,Function.mem_support,ht]
  have pos : 0 < ∫ t, F t := by
    apply (integral_pos_iff_support_of_nonneg hnF fi).mpr
    rw [hsupp,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have htlim := tendsto_integral_of_dominated_convergence g (fun n => (hT n).aestronglyMeasurable)
    hg (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hT0 n t)]
      exact bound n t)) (Eventually.of_forall hpoint)
  have slice (x : ℝ) (hx : 0≤x) :
      (∫ t, (Ioo 0 x).indicator (fun _ => (1:ℝ)) t) = x := by
    change (∫ t, (Ioo 0 x).indicator (1 : ℝ → ℝ) t) = x
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo_of_le hx,sub_zero]
  have area (n : ℕ) : (∫ t, T n t) = S_mo_510614.expected n / Real.sqrt n := by
    simp only [T,integral_div]
    rw [integral_finsetSum Finset.univ (fun π _ => hI (X n π))]
    have hs (π : Equiv.Perm (Fin n)) := slice (X n π) (hX n π)
    simp only [hs,X,← Finset.sum_div,S_mo_510614.expected,div_div,mul_comm]

  have value : (∫ t, F t)=(∫ t in Ioi (0:ℝ), Real.exp (-t)/(1+t)) := by
    simp only [F,integral_indicator measurableSet_Ioi]
  rw [←value]
  exact ⟨pos,by simpa only [area] using htlim⟩

theorem original_from_ulam
    (meanLaw : Tendsto (fun n => RankWord.meanWidth n / Real.sqrt n) atTop (𝓝 2)) :
    type_of% @S_mo_510614.main :=
  ⟨_,exact_mean_from_ulam meanLaw⟩

end OMA.LISFinitePivot
