import OMAReductions.R_mo_510614_R1_H1_R1

/-!
# The finite pivot identity for longest increasing subsequences

Reflect the permutation in the antidiagonal. A unique pivot is the
smallest ending value of a longest subsequence in the prefix. It gives
an empty upper-right rectangle and two one-sided extensions of a central
permutation. Each admissible extension is encoded by its insertion ranks.

We prove the finite RSK correspondence by reversible rank insertion,
and prove its inversion symmetry from a local symmetric growth rule.
One extension avoids row one for its entire length. The other adds to
row one once and then avoids it. Conditional on the central shape, the
ordinary integer counts multiply. The Plancherel dimensions, the
factorial expression for the empty rectangle, and the averaged LIS
increment identify this count with the proposed finite stochastic model.
-/

namespace OMA.LISFinitePivot

/-!
# Rank insertion on pairs of lattice words

Lists are written in reverse growth order. Inserting a new ranked letter
puts a zero just above its smaller predecessors. A carried row number
increases exactly when it meets its own number in a larger position.
The two outgoing words record the rows by value and by time respectively.
-/

namespace RankWord

/-- A lattice word. On appending a row label, the preceding row must
have more cells, except for the first row. -/
def Ballot : List ℕ → Prop
  | [] => True
  | x::w => Ballot w ∧ (x=0 ∨ w.count x < w.count (x-1))

def Corner (w : List ℕ) (c : ℕ) := w.count (c+1) < w.count c

def Same (a b : List ℕ) := ∀ k : ℕ, a.count k = b.count k

/-- Insert at rank p, starting from the small end. Unmatched row labels
pass through. A match replaces both labels by their successor. -/
inductive Bump : List ℕ → List ℕ → ℕ → ℕ → Prop
  | start (a : List ℕ) : Bump a (0::a) a.length 0
  | pass {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) (x : ℕ) (hne : x ≠ c) :
      Bump (x::a) (x::b) p c
  | hit {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) : Bump (c::a) ((c+1)::b) p (c+1)

theorem partition {w : List ℕ} (h : Ballot w) (j : ℕ) : w.count (j+1) ≤ w.count j := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hold := ih h.1
    by_cases hx : x=j+1
    · subst x
      have hi := h.2.resolve_left (Nat.succ_ne_zero j)
      simpa [List.count_cons] using hi
    · simp [List.count_cons,hx]
      split <;> omega

theorem Bump.bounds {a b p c} (h : Bump a b p c) : p≤a.length ∧ b.length=a.length+1 := by
  induction h with
  | start => simp
  | pass h _ _ ih => simp only [List.length_cons];omega
  | hit h ih => simp only [List.length_cons];omega

theorem Bump.counts {a b p c} (h : Bump a b p c) (k : ℕ) :
    b.count k=a.count k+(if k=c then 1 else 0) := by
  induction h with
  | start a =>
    by_cases h : k=0 <;> simp_all [eq_comm]
  | pass h x hne ih =>
    simp only [List.count_cons]
    omega
  | @hit a b p c h ih =>
    by_cases h1 : k=c <;> by_cases h2 : k=c+1 <;> simp_all [eq_comm]

theorem Bump.ballot {a b p c} (h : Bump a b p c) (ha : Ballot a) : Ballot b := by
  induction h with
  | start a => exact ⟨ha,Or.inl rfl⟩
  | @pass a b p c h x hne ih =>
    refine ⟨ih ha.1,ha.2.imp_right fun hx => ?_⟩
    rw [h.counts x,h.counts (x-1)]
    simp only [if_neg hne,Nat.add_zero]
    split <;> omega
  | @hit a b p c h ih =>
    refine ⟨ih ha.1,Or.inr ?_⟩
    have hp := partition ha.1 c
    simp [h.counts]
    omega

/-- Deterministic forward pass on row labels. -/
def insert : List ℕ → ℕ → List ℕ × ℕ
  | [], _ => ([0],0)
  | x::a,p =>
    if p=a.length+1 then (0::x::a,0)
    else let (b,c) := insert a p
         if x=c then ((c+1)::b,c+1) else (x::b,c)

theorem insert_spec (a : List ℕ) (p : ℕ) (hp : p≤a.length) :
    Bump a (insert a p).1 p (insert a p).2 := by
  induction a with
  | nil =>
    obtain rfl : p=0 := by simpa using hp
    exact Bump.start []
  | cons x a ih =>
    by_cases top : p=a.length+1
    · subst p
      simpa [insert] using Bump.start (x::a)
    · have hp' : p≤a.length := by simp only [List.length_cons] at hp;omega
      have h := ih hp'
      rcases e : insert a p with ⟨b,c⟩
      rw [e] at h
      by_cases he : x=c
      · subst x
        simpa [insert,top,e] using Bump.hit h
      · simpa [insert,top,e,he] using Bump.pass h x he

theorem Bump.forward {a b p c} (h : Bump a b p c) : insert a p=(b,c) := by
  induction h with
  | start a => cases a <;> simp [insert]
  | pass h x hne ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih,hne]
  | hit h ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih]

/-- Reverse the last insertion, recovering the previous value word and
the rank of the removed letter. -/
def undo : List ℕ → ℕ → Option (List ℕ × ℕ)
  | [],_ => none
  | x::b,c =>
    if x=c then
      match c with
      | 0 => some (b,b.length)
      | d+1 => (undo b d).map (fun z => (d::z.1,z.2))
    else (undo b c).map (fun z => (x::z.1,z.2))

theorem Bump.backward {a b p c} (h : Bump a b p c) : undo b c=some (a,p) := by
  induction h with
  | start a => simp [undo]
  | pass h x hne ih => simp [undo,hne,ih]
  | hit h ih => simp [undo,ih]

theorem unbump (b : List ℕ) (c : ℕ) (hb : Ballot b) (hc : Corner b c) :
    ∃ a p, Ballot a ∧ Bump a b p c := by
  induction b generalizing c with
  | nil => simp [Corner] at hc
  | cons x b ih =>
    by_cases he : x=c
    · subst x
      cases c with
      | zero => exact ⟨b,b.length,hb.1,Bump.start _⟩
      | succ d =>
        have hd : Corner b d := by
          simpa [Corner] using hb.2.resolve_left (Nat.succ_ne_zero _)
        obtain ⟨a,p,ha,h⟩ := ih d hb.1 hd
        refine ⟨d::a,p,⟨ha,?_⟩,Bump.hit h⟩
        cases d with
        | zero => exact Or.inl rfl
        | succ j =>
          right
          have hi := partition hb.1 j
          rw [h.counts (j+1),h.counts j] at hi
          simpa using hi
    · have hc' : Corner b c := by
        unfold Corner at hc ⊢
        simp only [List.count_cons,beq_iff_eq,he,if_false,Nat.add_zero] at hc
        split at hc <;> omega
      obtain ⟨a,p,ha,h⟩ := ih c hb.1 hc'
      refine ⟨x::a,p,⟨ha,?_⟩,Bump.pass h x he⟩
      rcases hb.2 with hx|hx
      · exact Or.inl hx
      · right
        by_cases hx0 : x=0
        · simp [hx0] at hx
        by_cases hadj : x=c+1
        · subst x
          unfold Corner at hc
          simp [h.counts] at hc
          simpa using hc
        · have hpred : x-1≠c := by omega
          simpa [h.counts,he,hpred] using hx

theorem bound_of_mem {w : List ℕ} (h : Ballot w) {x : ℕ} (hx : x∈w) : x<w.length := by
  induction w generalizing x with
  | nil => simp at hx
  | cons y w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · cases x with
      | zero => simp
      | succ j =>
        have hj := h.2.resolve_left (Nat.succ_ne_zero j)
        have hp : 0<w.count j := by
          simp only [Nat.succ_sub_one] at hj
          omega
        have hi := ih h.1 (List.count_pos_iff.mp hp)
        simp only [List.length_cons]
        omega
    · exact (ih h.1 hx).trans (by simp)

theorem Bump.record_ballot {a b p c q} (h : Bump a b p c) (hb : Ballot b)
    (hq : Ballot q) (hs : Same a q) : Ballot (c::q) := by
  refine ⟨hq,?_⟩
  cases c with
  | zero => exact Or.inl rfl
  | succ d =>
    right
    have hi := partition hb d
    simp [h.counts] at hi
    simpa only [Nat.succ_sub_one,← hs (d+1),← hs d] using hi

theorem Bump.record_same {a b p c q} (h : Bump a b p c) (hs : Same a q) : Same b (c::q) := by
  intro k
  by_cases hk : c=k <;> simp_all [h.counts,Same,eq_comm]

theorem Bump.remove_same {a b p c q} (h : Bump a b p c) (hs : Same b (c::q)) :
    Same a q := by
  intro k
  have he := hs k
  rw [h.counts] at he
  by_cases hk : c=k <;> simpa [List.count_cons,hk,eq_comm] using he

abbrev BW (n : ℕ) := {w : List ℕ // w.length=n ∧ Ballot w}

private def bv {n} (w : BW n) (i : Fin n) : Fin n :=
  let k := w.val[i.val]'(w.property.1.symm ▸ i.isLt)
  ⟨k,w.property.1 ▸ bound_of_mem w.property.2 (List.getElem_mem _)⟩

noncomputable instance bwFintype (n : ℕ) : Fintype (BW n) :=
  Fintype.ofInjective (@bv n) (by
    intro w v he
    apply Subtype.ext
    apply List.ext_getElem (w.property.1.trans v.property.1.symm)
    intro i hi _
    let j : Fin n := ⟨i,w.property.1 ▸ hi⟩
    exact congrArg (fun f : Fin n→Fin n => (f j).val) he)

abbrev Table (n : ℕ) := {z : BW n × BW n // Same z.1.val z.2.val}

noncomputable instance tableFintype (n : ℕ) : Fintype (Table n) := by
  classical
  unfold Table
  infer_instance

def addTable {n} (z : Table n) (p : Fin (n+1)) : Table (n+1) :=
  let a := z.val.1.val
  let q := z.val.2.val
  have hp : p.val≤a.length := by rw [show a.length=n from z.val.1.property.1];exact Nat.le_of_lt_succ p.isLt
  let h := insert_spec a p.val hp
  let b := (insert a p.val).1
  let c := (insert a p.val).2
  have hb : Ballot b := h.ballot z.val.1.property.2
  ⟨(⟨b,h.bounds.2.trans (congrArg (·+1) z.val.1.property.1),hb⟩,
    ⟨c::q,congrArg (·+1) z.val.2.property.1,h.record_ballot hb z.val.2.property.2 z.property⟩),
    h.record_same z.property⟩

theorem addTable_inj {n} {u v : Table n} {p q : Fin (n+1)}
    (he : addTable u p=addTable v q) : u=v ∧ p=q := by
  have hA := congrArg (fun z : Table (n+1) => z.val.1.val) he
  have hR := congrArg (fun z : Table (n+1) => z.val.2.val) he
  change (insert u.val.1.val p.val).1 = (insert v.val.1.val q.val).1 at hA
  change (insert u.val.1.val p.val).2 :: u.val.2.val = (insert v.val.1.val q.val).2 :: v.val.2.val at hR
  obtain ⟨hC,hQ⟩ := List.cons.inj hR
  have hPu := (insert_spec u.val.1.val p.val (u.val.1.property.1.symm ▸ Nat.le_of_lt_succ p.isLt)).backward
  have hPv := (insert_spec v.val.1.val q.val (v.val.1.property.1.symm ▸ Nat.le_of_lt_succ q.isLt)).backward
  rw [hA,hC,hPv] at hPu
  obtain ⟨hP,hp⟩ := Prod.mk.inj (Option.some.inj hPu)
  exact ⟨Subtype.ext (Prod.ext (Subtype.ext hP.symm) (Subtype.ext hQ)),Fin.ext hp.symm⟩

theorem addTable_surj {n} (z : Table (n+1)) : ∃ a p, addTable a p=z := by
  obtain ⟨⟨⟨b,hb,bb⟩,⟨r,hr,br⟩⟩,hs⟩ := z
  cases r with
  | nil => simp at hr
  | cons c q =>
    have hq : q.length=n := by simpa using hr
    have hc : Corner b c := by
      change Same b (c::q) at hs
      unfold Corner
      rw [hs,hs]
      have hi := partition br.1 c
      simp
      omega
    obtain ⟨a,p,ba,h⟩ := unbump b c bb hc
    have la : a.length=n := by have hlen:=h.bounds.2;omega
    let old : Table n := ⟨(⟨a,la,ba⟩,⟨q,hq,br.1⟩),h.remove_same hs⟩
    let j : Fin (n+1) := ⟨p,by have hv:=h.bounds.1;omega⟩
    refine ⟨old,j,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change (insert a p).1=b
      rw [h.forward]
    · change (insert a p).2::q=c::q
      rw [h.forward]

theorem table_card (n : ℕ) : Fintype.card (Table n)=n.factorial := by
  induction n with
  | zero =>
    let t : Table 0 := ⟨(⟨[],rfl,trivial⟩,⟨[],rfl,trivial⟩),fun _ => rfl⟩
    have hu (x : Table 0) : x=t := Subtype.ext (Prod.ext
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.1.property.1))
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.2.property.1)))
    exact Fintype.card_eq_one_iff.mpr ⟨t,hu⟩
  | succ n ih =>
    let e : Table n × Fin (n+1) ≃ Table (n+1) :=
      Equiv.ofBijective (fun z => addTable z.1 z.2) ⟨by
        rintro ⟨u,p⟩ ⟨v,q⟩ h
        exact Prod.ext (addTable_inj h).1 (addTable_inj h).2,by
        intro z
        obtain ⟨a,p,he⟩ := addTable_surj z
        exact ⟨(a,p),he⟩⟩
    rw [←Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,ih,Nat.factorial_succ,Nat.mul_comm]

end RankWord

namespace RankWord

/-- Number of first-row labels among the k smallest ranks. -/
def low (w : List ℕ) (k : ℕ) := (w.drop (w.length-k)).count 0

@[simp] theorem low_full (w : List ℕ) : low w w.length=w.count 0 := by simp [low]

theorem low_le_all (w : List ℕ) (k : ℕ) : low w k≤w.count 0 := by
  have he:=congrArg (List.count 0) (List.take_append_drop (w.length-k) w)
  simp only [List.count_append] at he
  unfold low
  omega

theorem low_cons (x : ℕ) (w : List ℕ) {k : ℕ} (hk : k≤w.length) : low (x::w) k=low w k := by
  unfold low
  have he : (x::w).length-k=(w.length-k)+1 := by simp only [List.length_cons];omega
  rw [he]
  rfl

theorem Bump.zero_iff {a b p c} (h : Bump a b p c) : c=0 ↔ low a p=a.count 0 := by
  induction h with
  | start a => simp
  | @pass a b p c h x hne ih =>
    rw [low_cons _ _ h.bounds.1]
    by_cases hx : x=0
    · subst x
      have hc := Ne.symm hne
      have hl := low_le_all a p
      simp [hc]
      omega
    · simpa [List.count_cons,hx] using ih
  | @hit a b p c h ih =>
    rw [low_cons _ _ h.bounds.1]
    have hl:=low_le_all a p
    by_cases hc : c=0
    · subst c
      simp
      omega
    · have ne := mt ih.mpr hc
      simp [hc,ne]

theorem Bump.total_row {a b p c} (h : Bump a b p c) :
    b.count 0=max (a.count 0) (low a p+1) := by
  rw [h.counts]
  have hz:=h.zero_iff
  have hl:=low_le_all a p
  split <;> omega

private theorem profile_full {a b p c} (h : Bump a b p c) :
    low b b.length = if b.length≤p then low a b.length
                      else max (low a (b.length-1)) (low a p+1) := by
  have hp:=h.bounds.1
  rw [low_full,h.bounds.2,if_neg (by omega),Nat.add_sub_cancel,low_full,h.total_row]

private theorem profile_extend {a b p c x y d} (h : Bump a b p c)
    (hh : Bump (x::a) (y::b) p d)
    (ih : ∀ k, k≤b.length → low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1))
    (k : ℕ) (hk : k≤(y::b).length) :
    low (y::b) k=if k≤p then low (x::a) k else max (low (x::a) (k-1)) (low (x::a) p+1) := by
  by_cases htop : k=(y::b).length
  · exact htop ▸ profile_full hh
  have hsmall : k≤b.length := by simp only [List.length_cons] at hk htop;omega
  rw [low_cons _ _ hsmall,ih k hsmall]
  have hp:=h.bounds.1
  have hb:=h.bounds.2
  by_cases hkp : k≤p
  · simp only [if_pos hkp,low_cons x a (hkp.trans hp)]
  · simp only [if_neg hkp,low_cons x a hp,low_cons x a (show k-1≤a.length by omega)]

theorem Bump.profile {a b p c} (h : Bump a b p c) (k : ℕ) (hk : k≤b.length) :
    low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1) := by
  induction h generalizing k with
  | start a =>
    by_cases hp : k≤a.length
    · simp only [if_pos hp,low_cons _ _ hp]
    · have he : k=(0::a).length := by simp only [List.length_cons] at hk ⊢;omega
      exact he ▸ profile_full (Bump.start a)
  | pass h x he ih => exact profile_extend h (Bump.pass h x he) ih k hk
  | hit h ih => exact profile_extend h (Bump.hit h) ih k hk

/-- Number of letters strictly below a threshold. -/
def below (w : List ℕ) (t : ℕ) := (w.filter (fun x => decide (x<t))).length

theorem below_le (w : List ℕ) (t : ℕ) : below w t≤w.length := List.length_filter_le _ _

theorem below_mono (w : List ℕ) {x y : ℕ} (h : x≤y) : below w x≤below w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hx : a<x <;> by_cases hy : a<y <;> simp_all [below] <;> omega

theorem below_strict (w : List ℕ) {x y : ℕ} (hx : x ∈ w) (h : x<y) : below w x<below w y := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · have hle := below_mono w h.le
      simpa [below,h] using (Nat.lt_succ_of_le hle)
    · have hi:=ih hx
      by_cases hax : a<x <;> by_cases hay : a<y <;> simp_all [below] <;> omega

theorem below_perm {w v : List ℕ} (he : w.Perm v) (t : ℕ) : below w t=below v t :=
  (he.filter _).length_eq

/-- The pair of words associated to values arriving in reverse list order. -/
def raw : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | x::u =>
    let (p,q) := raw u
    let (b,c) := insert p (below u x)
    (b,c::q)

theorem raw_valid (w : List ℕ) :
    (raw w).1.length=w.length ∧ (raw w).2.length=w.length ∧
      Ballot (raw w).1 ∧ Ballot (raw w).2 ∧ Same (raw w).1 (raw w).2 := by
  induction w with
  | nil => exact ⟨rfl,rfl,trivial,trivial,fun _ => rfl⟩
  | cons x u ih =>
    obtain ⟨hp,hq,bp,bq,hs⟩:=ih
    have h := insert_spec (raw u).1 (below u x) (hp.symm ▸ below_le u x)
    have hb:=h.ballot bp
    exact ⟨h.bounds.2.trans (congrArg (·+1) hp),congrArg (·+1) hq,hb,h.record_ballot hb bq hs,h.record_same hs⟩

theorem raw_inj_perm {w v : List ℕ} (perm : w.Perm v) (he : raw w=raw v) : w=v := by
  induction w generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using perm.length_eq.symm)).symm
  | cons x u ih =>
    cases v with
    | nil => simp at perm
    | cons y v =>
      let xP := (raw u).1
      let yP := (raw v).1
      let xp := below u x
      let yp := below v y
      have hc : (insert xP xp).2 :: (raw u).2 = (insert yP yp).2 :: (raw v).2 := congrArg Prod.snd he
      obtain ⟨hk,hq⟩:=List.cons.inj hc
      have hp : (insert xP xp).1=(insert yP yp).1 := congrArg (fun z : List ℕ × List ℕ => z.1) he
      have hx := (insert_spec xP xp ((raw_valid u).1.symm ▸ below_le u x)).backward
      have hy := (insert_spec yP yp ((raw_valid v).1.symm ▸ below_le v y)).backward
      rw [hp,hk,hy] at hx
      obtain ⟨hP,hp'⟩:=Prod.mk.inj (Option.some.inj hx)
      have hr : below (x::u) x=below (x::u) y := by
        rw [below_perm perm y]
        simpa [xp,yp,below] using hp'.symm
      have hxy : x=y := by
        rcases lt_trichotomy x y with hh|hh|hh
        · exact ((below_strict _ (List.mem_cons_self) hh).ne hr).elim
        · exact hh
        · exact ((below_strict _ (perm.symm.subset List.mem_cons_self) hh).ne hr.symm).elim
      subst y
      rw [ih (List.Perm.cons_inv perm) (Prod.ext hP.symm hq)]

end RankWord

namespace RankWord

/-- A decreasing sublist of a time-reversed word using values below t. -/
def Sizes (w : List ℕ) (t : ℕ) : Set ℕ :=
  {k | ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ (∀ x ∈ s, x<t) ∧ s.length=k}

noncomputable def longest (w : List ℕ) (t : ℕ) := sSup (Sizes w t)

private theorem sizes_nonempty (w : List ℕ) (t : ℕ) : (Sizes w t).Nonempty :=
  ⟨0,[],List.nil_sublist _,List.Pairwise.nil,by simp,rfl⟩

private theorem sizes_bounded (w : List ℕ) (t : ℕ) : BddAbove (Sizes w t) := by
  refine ⟨w.length,?_⟩
  rintro _ ⟨s,hs,_,_,rfl⟩
  exact hs.length_le

theorem longest_attained (w : List ℕ) (t : ℕ) : longest w t ∈ Sizes w t :=
  Nat.sSup_mem (sizes_nonempty _ _) (sizes_bounded _ _)

theorem le_longest {w : List ℕ} {t k : ℕ} (h : k∈Sizes w t) : k≤longest w t :=
  le_csSup (sizes_bounded _ _) h

private theorem old_le_head (u : List ℕ) (x t : ℕ) : longest u t≤longest (x::u) t := by
  obtain ⟨s,hs,pw,hb,he⟩:=longest_attained u t
  exact le_longest ⟨s,hs.cons x,pw,hb,he⟩

theorem longest_step (u : List ℕ) (x t : ℕ) :
    longest (x::u) t = if x<t then max (longest u t) (longest u x+1) else longest u t := by
  apply le_antisymm
  · obtain ⟨s,hs,pw,hb,he⟩:=longest_attained (x::u) t
    rcases List.sublist_cons_iff.mp hs with h|⟨v,rfl,h⟩
    · have hL := le_longest (w:=u) (t:=t) ⟨s,h,pw,hb,he⟩
      split <;> omega
    · have hx := hb x List.mem_cons_self
      rw [if_pos hx]
      have hP := List.pairwise_cons.mp pw
      have hv := le_longest (w:=u) (t:=x) ⟨v,h,hP.2,hP.1,rfl⟩
      simp only [List.length_cons] at he
      omega
  · have hold:=old_le_head u x t
    split_ifs with hx
    · refine max_le hold ?_
      obtain ⟨v,hv,pw,hb,he⟩:=longest_attained u x
      refine le_longest ⟨x::v,hv.cons_cons x,List.pairwise_cons.mpr ⟨hb,pw⟩,?_,by simp [he]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hx
      · exact (hb _ ha).trans hx
    · exact hold

theorem longest_counts (w : List ℕ) (t : ℕ) :
    longest w t = low (raw w).1 (below w t) := by
  induction w generalizing t with
  | nil =>
    obtain ⟨s,hs,_,_,he⟩:=longest_attained [] t
    have hl:=hs.length_le
    simpa [raw,below,low] using (show longest [] t=0 by simp only [List.length_nil] at hl;omega)
  | cons x u ih =>
    have a := (raw_valid u).1
    have spec:=insert_spec (raw u).1 (below u x) (a.symm ▸ below_le u x)
    have hh : below (x::u) t≤(insert (raw u).1 (below u x)).1.length := by
      rw [spec.bounds.2,a]
      exact below_le _ _
    have profile:=spec.profile _ hh
    change longest (x::u) t=low (insert (raw u).1 (below u x)).1 (below (x::u) t)
    rw [profile,longest_step,ih t,ih x]
    by_cases h : x<t
    · have hle := below_mono u h.le
      have hv : below (x::u) t=below u t+1 := by simp [below,h]
      simp [h,hv,show ¬below u t+1≤below u x by omega]
    · have hle := below_mono u (le_of_not_gt h)
      have hv : below (x::u) t=below u t := by simp [below,h]
      simp [h,hv,hle]

theorem full_row {w : List ℕ} {t : ℕ} (hall : ∀ x ∈ w, x<t) :
    longest w t = (raw w).1.count 0 := by
  rw [longest_counts]
  have he : below w t=w.length := by
    unfold below
    rw [List.filter_eq_self.mpr (by intro x hx; exact decide_eq_true (hall x hx))]
  rw [he,← (raw_valid w).1,low_full]

end RankWord

namespace RankWord

/-- Only row counts arising from lattice words of the prescribed size. -/
def Shape (n : ℕ) := Set.range (fun w : BW n => fun k : ℕ => w.val.count k)

def shapeOf {n} (w : BW n) : Shape n := ⟨fun k => w.val.count k,⟨w,rfl⟩⟩

noncomputable instance shapesFinite (n : ℕ) : Fintype (Shape n) := by
  have hs : Function.Surjective (@shapeOf n) := by
    rintro ⟨_,w,rfl⟩
    exact ⟨w,rfl⟩
  letI : Finite (Shape n) := Finite.of_surjective _ hs
  exact Fintype.ofFinite _

abbrev Fiber {n : ℕ} (s : Shape n) := { w : BW n // shapeOf w=s }

noncomputable instance fiberFinite {n} (s : Shape n) : Fintype (Fiber s) := by
  classical
  unfold Fiber
  infer_instance

private def pairFibers (n : ℕ) : Table n ≃ Σ s : Shape n, Fiber s × Fiber s where
  toFun z := ⟨shapeOf z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,Subtype.ext (funext fun k => (z.property k).symm)⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),fun k =>
    congrArg (fun s : Shape n => s.val k) (z.2.1.property.trans z.2.2.property.symm)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,⟨u,hu⟩,⟨v,hv⟩⟩
    subst s
    rfl

theorem squared_dimensions (n : ℕ) :
    (∑ s : Shape n, (Fintype.card (Fiber s))^2)=n.factorial := by
  have h := Fintype.card_congr (pairFibers n)
  rw [table_card,Fintype.card_sigma] at h
  simpa only [Fintype.card_prod,pow_two] using h.symm


end RankWord

namespace RankWord
open scoped BigOperators

noncomputable instance shapeEq (n : ℕ) : DecidableEq (Shape n) := Classical.decEq _

noncomputable def seed {n} (s : Shape n) : BW n := s.property.choose

@[simp] theorem seed_shape {n} (s : Shape n) : shapeOf (seed s)=s :=
  Subtype.ext s.property.choose_spec

theorem seed_counts {n} (s : Shape n) (k : ℕ) : (seed s).val.count k=s.val k :=
  congrArg (fun u : Shape n => u.val k) (seed_shape s)

def Step {n} (s : Shape n) (t : Shape (n+1)) : Prop :=
  ∃ c : ℕ, ∀ k, t.val k=s.val k+(if k=c then 1 else 0)

noncomputable instance stepDecidable {n} (s : Shape n) (t : Shape (n+1)) :
    Decidable (Step s t) := Classical.propDecidable _

private lemma cardIncrement_unique {s t : ℕ→ℕ} {c d : ℕ}
    (hc : ∀ k, t k=s k+(if k=c then 1 else 0))
    (hd : ∀ k, t k=s k+(if k=d then 1 else 0)) : c=d := by
  by_contra hn
  have h1:=hc c
  have h2:=hd c
  simp [hn] at h1 h2
  omega

noncomputable def dim {n} (s : Shape n) := Fintype.card (Fiber s)

theorem dim_pos {n} (s : Shape n) : 0<dim s :=
  Fintype.card_pos_iff.mpr ⟨⟨seed s,seed_shape s⟩⟩

private theorem shape_partition {n} (s : Shape n) (k : ℕ) : s.val (k+1) ≤ s.val k := by
  rw [←seed_counts s,←seed_counts s]
  exact partition (seed s).property.2 k

private theorem add_label_valid {n} {s : Shape n} {t : Shape (n+1)} (w : BW n)
    (hw : shapeOf w=s) (c : ℕ) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) :
    Ballot (c::w.val) := by
  refine ⟨w.property.2,?_⟩
  cases c with
  | zero => exact Or.inl rfl
  | succ j =>
    right
    have h:=shape_partition t j
    rw [hc (j+1),hc j] at h
    have eqk (k : ℕ) : w.val.count k=s.val k := congrArg (fun u : Shape n => u.val k) hw
    simpa [eqk] using h

private def growWord {n} {s : Shape n} {t : Shape (n+1)} (w : BW n) (hw : shapeOf w=s)
    (c) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) : BW (n+1) :=
  ⟨c::w.val,congrArg (·+1) w.property.1,add_label_valid w hw c hc⟩

private lemma grown_shape {n} {s : Shape n} {t : Shape (n+1)} (w : BW n) (hw : shapeOf w=s)
    (c) (hc : ∀ k, t.val k=s.val k+(if k=c then 1 else 0)) :
    shapeOf (growWord w hw c hc)=t := by
  apply Subtype.ext
  funext k
  have he : w.val.count k=s.val k := congrArg (fun u : Shape n => u.val k) hw
  change (c::w.val).count k = _
  rw [hc k]
  by_cases h : c=k <;> simp_all [eq_comm]

abbrev Above {n} (s : Shape n) := Σ t : {t : Shape (n+1) // Step s t}, Fiber t.val

private lemma above_ext {n} {s : Shape n} {a b : Above s} (he : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨⟨u,hu⟩,⟨p,hp⟩⟩
  rcases b with ⟨⟨v,hv⟩,⟨q,hq⟩⟩
  change p=q at he
  subst q
  change shapeOf p=u at hp
  change shapeOf p=v at hq
  subst u
  subst v
  rfl

private noncomputable def pin {n} {s : Shape n} (p : Fiber s) : Table n :=
  ⟨(p.val,seed s),fun k => congrArg (fun z : Shape n => z.val k) (p.property.trans (seed_shape s).symm)⟩

private theorem inserted_increment {n} {s : Shape n} (p : Fiber s) (r : Fin (n+1)) (k : ℕ) :
    let c := (insert p.val.val r.val).2
    let w := (addTable (pin p) r).val.1
    (shapeOf w).val k=s.val k+(if k=c then 1 else 0) := by
  have he : p.val.val.count k = s.val k := congrArg (fun z : Shape n => z.val k) p.property
  have h := (insert_spec p.val.val r.val (p.val.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)).counts k
  exact he ▸ h

private noncomputable def advance {n} {s : Shape n} (x : Fiber s × Fin (n+1)) : Above s :=
  let w := (addTable (pin x.1) x.2).val.1
  ⟨⟨shapeOf w,⟨(insert x.1.val.val x.2.val).2,inserted_increment x.1 x.2⟩⟩,⟨w,rfl⟩⟩

private lemma advance_inj {n} (s : Shape n) : Function.Injective (@advance n s) := by
  rintro ⟨p,r⟩ ⟨q,u⟩ h
  have he : (addTable (pin p) r).val.1=(addTable (pin q) u).val.1 :=
    congrArg (fun z : Above s => z.2.val) h
  have he' := congrArg shapeOf he
  have hc := cardIncrement_unique (inserted_increment p r) (by rw [he'];exact inserted_increment q u)
  have hfull : addTable (pin p) r=addTable (pin q) u :=
    Subtype.ext (Prod.ext he (Subtype.ext (congrArg (fun c => c::(seed s).val) hc)))
  obtain ⟨hp,hr⟩:=addTable_inj hfull
  exact Prod.ext (Subtype.ext (congrArg (fun z : Table n => z.val.1) hp)) hr

private lemma advance_surj {n} (s : Shape n) : Function.Surjective (@advance n s) := by
  rintro ⟨⟨t,ht⟩,p⟩
  obtain ⟨c,hc⟩:=ht
  let qw := growWord (seed s) (seed_shape s) c hc
  have qe : shapeOf qw=t := grown_shape _ _ _ hc
  let z : Table (n+1) := ⟨(p.val,qw),fun k =>
    congrArg (fun g : Shape (n+1) => g.val k) (p.property.trans qe.symm)⟩
  obtain ⟨a,r,he⟩:=addTable_surj z
  have eqQ:=congrArg (fun v : Table (n+1) => v.val.2.val) he
  change _::a.val.2.val=c::(seed s).val at eqQ
  have qold : a.val.2=seed s := Subtype.ext (List.cons.inj eqQ).2
  have pold : shapeOf a.val.1=s := by
    rw [←seed_shape s,←qold]
    exact Subtype.ext (funext a.property)
  let old : Fiber s := ⟨a.val.1,pold⟩
  have same : pin old=a := Subtype.ext (Prod.ext rfl qold.symm)
  refine ⟨(old,r),above_ext ?_⟩
  change (addTable (pin old) r).val.1=p.val
  rw [same,he]

theorem up_dimensions {n} (s : Shape n) :
    (∑ t : {t : Shape (n+1) // Step s t}, dim t.val) = (n+1)*dim s := by
  classical
  let e := Equiv.ofBijective (@advance n s) ⟨advance_inj s,advance_surj s⟩
  have h:=Fintype.card_congr e
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] at h
  simpa only [dim,Nat.mul_comm] using h.symm

abbrev Below {n} (t : Shape (n+1)) := Σ s : {s : Shape n // Step s t}, Fiber s.val

private lemma below_ext {n} {t : Shape (n+1)} {a b : Below t} (he : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨⟨u,hu⟩,⟨p,hp⟩⟩
  rcases b with ⟨⟨v,hv⟩,⟨q,hq⟩⟩
  change p=q at he
  subst q
  change shapeOf p=u at hp
  change shapeOf p=v at hq
  subst u
  subst v
  rfl

private noncomputable def liftWord {n} {t : Shape (n+1)} (x : Below t) : Fiber t :=
  let step := x.1.property
  ⟨growWord x.2.val x.2.property step.choose step.choose_spec,
    grown_shape _ _ _ step.choose_spec⟩

private lemma lift_inj {n} {t : Shape (n+1)} : Function.Injective (@liftWord n t) := by
  intro x y he
  apply below_ext
  apply Subtype.ext
  exact congrArg (fun w : Fiber t => w.val.val.tail) he

private lemma lift_surj {n} (t : Shape (n+1)) : Function.Surjective (@liftWord n t) := by
  rintro ⟨⟨v,hv,bv⟩,hs⟩
  cases v with
  | nil => simp at hv
  | cons c u =>
    have hv' : u.length=n := by simpa using hv
    let w : BW n := ⟨u,hv',bv.1⟩
    let s := shapeOf w
    have hc (k : ℕ) : t.val k=s.val k+(if k=c then 1 else 0) := by
      have h : (c::u).count k=t.val k := congrArg (fun z : Shape (n+1) => z.val k) hs
      rw [←h]
      change _=u.count k+_
      by_cases hk : c=k <;> simp_all [eq_comm]
    let he : Step s t := ⟨c,hc⟩
    let src : Below t := ⟨⟨s,he⟩,⟨w,rfl⟩⟩
    refine ⟨src,Subtype.ext (Subtype.ext ?_)⟩
    change he.choose::u=c::u
    rw [cardIncrement_unique he.choose_spec hc]

theorem down_dimensions {n} (t : Shape (n+1)) :
    (∑ s : {s : Shape n // Step s t}, dim s.val)=dim t := by
  let e := Equiv.ofBijective (@liftWord n t) ⟨lift_inj,lift_surj t⟩
  simpa only [dim,Fintype.card_sigma] using Fintype.card_congr e

private def oneZero {n} (w : BW n) : BW (n+1) := ⟨0::w.val,congrArg (·+1) w.property.1,⟨w.property.2,Or.inl rfl⟩⟩

noncomputable def top {n} (s : Shape n) := shapeOf (oneZero (seed s))

theorem top_counts {n} (s : Shape n) (k : ℕ) :
    (top s).val k=s.val k+(if k=0 then 1 else 0) := by
  change (0::(seed s).val).count k=_
  rw [←seed_counts s]
  by_cases hk : k=0 <;> simp [hk,Ne.symm]

theorem step_top {n} (s : Shape n) : Step s (top s) := ⟨0,top_counts s⟩

theorem top_inj {n} : Function.Injective (@top n) := by
  intro s t h
  apply Subtype.ext
  funext k
  have hd:=congrArg (fun z : Shape (n+1) => z.val k) h
  rw [top_counts,top_counts] at hd
  omega

noncomputable def mu {n} (s : Shape n) : ℝ := (dim s:ℝ)^2/n.factorial
noncomputable def kernel {n} (s : Shape n) (t : Shape (n+1)) : ℝ :=
  if Step s t then (dim t:ℝ)/(((n:ℝ)+1)*dim s) else 0
noncomputable def spike {n} (s : Shape n) := kernel s (top s)

noncomputable def avoid : (h : ℕ) → {n : ℕ} → Shape n → ℝ
  | 0, _, _ => 1
  | h+1, _, s => ∑ t, if t=top s then 0 else kernel s t*avoid h t

noncomputable def fork (m k h : ℕ) : ℝ :=
  ∑ s : Shape m, mu s * avoid k s * spike s * avoid h (top s)


/-- Insert one finite rank into an insertion word. -/
def nextWord {n} (w : BW n) (r : Fin (n+1)) : BW (n+1) :=
  let h:=insert_spec w.val r.val (w.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)
  ⟨(insert w.val r.val).1,h.bounds.2.trans (congrArg (·+1) w.property.1),h.ballot w.property.2⟩

def rowLabel {n} (w : BW n) (r : Fin (n+1)) := (insert w.val r.val).2

noncomputable def advanceEquiv {n} (s : Shape n) : Fiber s × Fin (n+1) ≃ Above s :=
  Equiv.ofBijective _ ⟨advance_inj s,advance_surj s⟩

theorem advance_next {n} (s : Shape n) (p : Fiber s) (r : Fin (n+1)) :
    (advanceEquiv s (p,r)).2.val=nextWord p.val r := rfl

theorem label_top {n} (s : Shape n) (p : Fiber s) (r : Fin (n+1)) :
    rowLabel p.val r=0 ↔ (advanceEquiv s (p,r)).1.val=top s := by
  let t:=(advanceEquiv s (p,r)).1.val
  have hc (k : ℕ) : t.val k=s.val k+(if k=rowLabel p.val r then 1 else 0) := inserted_increment p r k
  constructor
  · intro h
    apply Subtype.ext
    funext k
    exact (hc k).trans (by rw [h,top_counts])
  · intro h
    have e:=hc 0
    change t=top s at h
    rw [h,top_counts] at e
    by_contra hn
    simp [Ne.symm hn] at e

end RankWord

namespace LISPivot
open Real
noncomputable def scale (n : ℕ) := Real.sqrt n
noncomputable def gap (n k j : ℕ) : ℝ := ∏ i∈Finset.range j, (1-(k:ℝ)/((n:ℝ)-i))
theorem scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
end LISPivot

namespace RankWord
open Real Filter Set LISPivot
open scoped BigOperators Topology

noncomputable def avg {n} (f : Shape n→ℝ) := ∑ s, mu s*f s

private lemma sum_if_subtype {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    [Fintype {i // p i}] (f : ι→ℝ) :
    (∑ i, if p i then f i else 0) = ∑ i : {i // p i}, f i.val := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by intro x; simp) _

theorem mu_nonneg {n} (s : Shape n) : 0 ≤ mu s := by unfold mu;positivity

theorem mu_sum (n : ℕ) : (∑ s : Shape n, mu s)=1 := by
  have he : (∑ s : Shape n, (dim s:ℝ)^2)=(n.factorial:ℝ) := by exact_mod_cast squared_dimensions n
  have hn : (n.factorial:ℝ) ≠0 := by exact_mod_cast n.factorial_ne_zero
  simp only [mu,← Finset.sum_div,he,div_self hn]

theorem kernel_nonneg {n} (s : Shape n) (t : Shape (n+1)) : 0 ≤ kernel s t := by
  unfold kernel
  split_ifs <;> positivity

theorem kernel_sum {n} (s : Shape n) : (∑ t, kernel s t)=1 := by
  let den := ((n:ℝ)+1)*(dim s:ℝ)
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  have hden : 0<den := by dsimp [den];positivity
  have id' (t : Shape (n+1)) : kernel s t=(if Step s t then (dim t:ℝ) else 0)/den := by
    unfold kernel
    by_cases h : Step s t <;> simp [h,den]
  simp only [id',← Finset.sum_div,sum_if_subtype]
  apply (div_eq_one_iff_eq hden.ne').mpr
  dsimp [den]
  exact_mod_cast up_dimensions s

theorem transport_point {n} (s : Shape n) (t : Shape (n+1)) :
    mu s*kernel s t =
      (if Step s t then (dim s:ℝ) else 0)*(dim t:ℝ)/((n+1).factorial:ℝ) := by
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  by_cases h : Step s t
  · simp only [mu,kernel,if_pos h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [hd.ne']
  · simp [kernel,h]

theorem transport {n} (t : Shape (n+1)) : (∑ s, mu s*kernel s t)=mu t := by
  simp only [transport_point,←Finset.sum_div,←Finset.sum_mul,sum_if_subtype]
  unfold mu
  have he : (∑ s : {s : Shape n // Step s t}, (dim s.val:ℝ))=dim t := by exact_mod_cast down_dimensions t
  rw [he,pow_two]

theorem stationarity {n} (f : Shape (n+1)→ℝ) :
    avg (fun s : Shape n => ∑ t, kernel s t*f t)=avg f := by
  unfold avg
  simp only [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,transport]

theorem spike_sq_point {n} (s : Shape n) :
    mu s*(scale (n+1)*spike s)^2=(dim (top s):ℝ)^2/((n+1).factorial:ℝ) := by
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  rw [spike,kernel,if_pos (step_top s),mu,mul_pow,scale_sq,Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hd.ne',hn]

end RankWord

namespace RankWord
theorem avg_add {n} (f g : Shape n→ℝ) : avg (fun s => f s+g s)=avg f+avg g := by
  simp [avg,mul_add,Finset.sum_add_distrib]
end RankWord

namespace LISPivot
noncomputable def mass (a : ℕ→ℕ→ℕ→ℝ) (n k h : ℕ) :=
  if k+h+1 ≤ n then gap n k (h+1) * a (n-k-h-1) k h else 0
end LISPivot

namespace RankWord
open LISPivot
open scoped BigOperators

/-- Integer count of an h-step shape path avoiding the top row, with a
standard tableau of its final shape. -/
noncomputable def pathCount : ℕ → {m : ℕ} → Shape m → ℕ
  | 0,_,s => dim s
  | h+1,_,s => ∑ t, if Step s t ∧ t≠top s then pathCount h t else 0

theorem avoid_exact (h : ℕ) {m : ℕ} (s : Shape m) :
    avoid h s=(pathCount h s:ℝ)*m.factorial / (((m+h).factorial:ℝ)*(dim s:ℝ)) := by
  induction h generalizing m with
  | zero =>
    simp only [avoid,pathCount,Nat.add_zero]
    have d : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
    have f : (m.factorial:ℝ)≠0 := by positivity
    field_simp
  | succ h ih =>
    let c:=(m.factorial:ℝ)/(((m+(h+1)).factorial:ℝ)*(dim s:ℝ))
    have term (t : Shape (m+1)) :
        (if t=top s then 0 else kernel s t*avoid h t) =
        (if Step s t ∧ t≠top s then (pathCount h t:ℝ) else 0)*c := by
      by_cases et : t=top s
      · simp [et]
      by_cases st : Step s t
      · have d : (dim t:ℝ)≠0 := by exact_mod_cast (dim_pos t).ne'
        have ds : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
        have nn : (m:ℝ)+1≠0 := by positivity
        have f : (((m+1)+h).factorial:ℝ)≠0 := by positivity
        simp only [if_pos (show Step s t ∧ t≠top s from ⟨st,et⟩),if_neg et,kernel,if_pos st,ih,c]
        rw [show m+(h+1)=(m+1)+h by omega,Nat.factorial_succ m]
        push_cast
        field_simp
      · simp [kernel,et,st]
    change (∑ t, if t=top s then 0 else kernel s t*avoid h t)=_
    simp only [term,← Finset.sum_mul,pathCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    dsimp [c]
    ring

noncomputable def pivotCount (m k h : ℕ) := ∑ s : Shape m, pathCount k s*pathCount h (top s)

theorem fork_exact (m k h : ℕ) :
    fork m k h=(pivotCount m k h:ℝ)*m.factorial /
      (((m+k).factorial:ℝ)*((m+1+h).factorial:ℝ)) := by
  let c:=(m.factorial:ℝ)/(((m+k).factorial:ℝ)*((m+1+h).factorial:ℝ))
  have eqn (s : Shape m) : mu s*avoid k s*spike s*avoid h (top s) =
      ((pathCount k s:ℝ)*(pathCount h (top s):ℝ))*c := by
    rw [mu,avoid_exact,avoid_exact,spike,kernel,if_pos (step_top s)]
    have d : (dim s:ℝ)≠0 := by exact_mod_cast (dim_pos s).ne'
    have d' : (dim (top s):ℝ)≠0 := by exact_mod_cast (dim_pos (top s)).ne'
    have nn : (m:ℝ)+1≠0 := by positivity
    have f : (m.factorial:ℝ)≠0 := by positivity
    have fk : ((m+k).factorial:ℝ)≠0 := by positivity
    have fh : ((m+1+h).factorial:ℝ)≠0 := by positivity
    rw [Nat.factorial_succ m]
    push_cast
    dsimp [c]
    field_simp
  unfold fork pivotCount
  simp only [eqn,←Finset.sum_mul,Nat.cast_sum,Nat.cast_mul]
  dsimp [c]
  ring

theorem gap_exact (m k j : ℕ) :
    gap (m+k+j) k j =
      ((m+k).factorial:ℝ)*(m+j).factorial/((m.factorial:ℝ)*(m+k+j).factorial) := by
  induction j generalizing m with
  | zero =>
    simp only [gap,Finset.prod_range_zero,Nat.add_zero]
    have f : (m.factorial:ℝ)≠0 := by positivity
    have g : ((m+k).factorial:ℝ)≠0 := by positivity
    field_simp
  | succ j ih =>
    rw [gap,Finset.prod_range_succ]
    change gap (m+k+(j+1)) k j*(1-(k:ℝ)/(((m+k+(j+1):ℕ):ℝ)-j))=_
    have n : m+k+(j+1)=(m+1)+k+j := by omega
    have e : (m+1)+k=(m+k)+1 := by omega
    have e' : (m+1)+j=(m+j)+1 := by omega
    have e'' : m+(j+1)=(m+j)+1 := by omega
    rw [n,ih (m+1),e',e'',e,Nat.factorial_succ (m+k),Nat.factorial_succ m]
    have den : (m:ℝ)+(k:ℝ)+1≠0 := by positivity
    have frac : ((((m+k+1+j:ℕ):ℝ)-(j:ℝ)))=(m:ℝ)+(k:ℝ)+1 := by push_cast;ring
    rw [frac]
    push_cast
    have a : (m.factorial:ℝ)≠0 := by positivity
    have b : ((m+k+1+j).factorial:ℝ)≠0 := by positivity
    field_simp
    ring

theorem mass_exact (n k h : ℕ) :
    mass fork n k h =
      (if k+h+1 ≤ n then (pivotCount (n-k-h-1) k h:ℝ) else 0)/(n.factorial:ℝ) := by
  unfold mass
  by_cases live : k+h+1 ≤ n
  · rw [if_pos live,if_pos live]
    let m:=n-k-h-1
    have nm : m+k+(h+1)=n := by dsimp [m];omega
    have a : m+(h+1)=m+1+h := by omega
    change gap n k (h+1)*fork m k h=_
    rw [←nm,gap_exact,a,fork_exact,nm]
    have f : (m.factorial:ℝ)≠0 := by positivity
    have g : ((m+k).factorial:ℝ)≠0 := by positivity
    have z : ((m+1+h).factorial:ℝ)≠0 := by positivity
    change _=(pivotCount m k h:ℝ)/_
    field_simp
  · simp [live]

end RankWord

namespace RankWord
open OMA.S_mo_510614
open scoped BigOperators

/-- Decreasing position order, as rank insertion consumes its input from the tail. -/
def permWord {n} (π : Equiv.Perm (Fin n)) :=
  (List.finRange n).reverse.map (fun i => (π i).val)

theorem permWord_perm {n} (π : Equiv.Perm (Fin n)) : (permWord π).Perm (List.range n) := by
  have inj : Function.Injective (fun i => (π i).val) := fun _ _ h => π.injective (Fin.ext h)
  have hn : (List.finRange n).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
  apply (List.perm_ext_iff_of_nodup (hn.map inj) List.nodup_range).mpr
  intro z
  simp only [List.mem_map,List.mem_reverse,List.mem_finRange,true_and,List.mem_range]
  exact ⟨fun ⟨i,h⟩ => h ▸ (π i).isLt, fun hz => ⟨π.symm ⟨z,hz⟩,by simp⟩⟩

theorem permWord_inj {n} : Function.Injective (@permWord n) := by
  intro π σ h
  apply Equiv.ext
  intro i
  exact Fin.ext (List.map_inj_left.mp h i (by simp))

theorem desc_chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· > ·)) : (l.map (fun i => (π i).val)).Pairwise (· > ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hab : b<a := by
      rcases lt_trichotomy b a with e|e|e
      · exact e
      · cases e
        exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) a b e)).elim
    exact List.pairwise_iff_get.mp h b a hab
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hab
    exact h b (List.mem_toFinset.mpr hb) a (List.mem_toFinset.mpr ha) hab

theorem permWord_row {n} (π : Equiv.Perm (Fin n)) : (raw (permWord π)).1.count 0=lis π := by
  classical
  let l := (List.finRange n).reverse
  have hl : l.Pairwise (· > ·) := List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)
  have hn : l.Nodup := hl.imp (fun h => ne_of_gt h)
  have hall (x : ℕ) (hx : x∈permWord π) : x<n := List.mem_range.mp ((permWord_perm π).subset hx)
  rw [←full_row hall]
  unfold lis
  apply le_antisymm
  · obtain ⟨v,hv,hi,_,he⟩:=longest_attained (permWord π) n
    apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨u,hu,rfl⟩:=List.sublist_map_iff.mp hv
    exact ⟨u.toFinset,(desc_chain_iff π u (hl.sublist hu)).mp hi,
      (List.toFinset_card_of_nodup (hu.nodup hn)).trans (by simpa using he)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],rfl⟩
    rintro _ ⟨T,hT,rfl⟩
    let u:=l.filter (fun i => decide (i∈T))
    have hu : u.Sublist l := List.filter_sublist
    have he : u.toFinset=T := by ext i;simp [u,l]
    have hv : (u.map (fun i => (π i).val)).Sublist (permWord π) := hu.map _
    exact le_longest ⟨_,hv,(desc_chain_iff π u (hl.sublist hu)).mpr (he.symm ▸ hT),
      fun x hx => hall x (hv.subset hx),by rw [List.length_map,←List.toFinset_card_of_nodup (hu.nodup hn),he]⟩

def permTable {n} (π : Equiv.Perm (Fin n)) : Table n :=
  let s:=raw (permWord π)
  let h:=raw_valid (permWord π)
  have hl : (permWord π).length=n := by simp [permWord]
  ⟨(⟨s.1,h.1.trans hl,h.2.2.1⟩,⟨s.2,h.2.1.trans hl,h.2.2.2.1⟩),h.2.2.2.2⟩

theorem permTable_inj {n} : Function.Injective (@permTable n) := by
  intro π σ he
  apply permWord_inj
  apply raw_inj_perm ((permWord_perm π).trans (permWord_perm σ).symm)
  exact Prod.ext (congrArg (fun z : Table n => z.val.1.val) he)
    (congrArg (fun z : Table n => z.val.2.val) he)

noncomputable def tableOfPerm (n : ℕ) : Equiv.Perm (Fin n) ≃ Table n :=
  Equiv.ofBijective permTable ((Fintype.bijective_iff_injective_and_card _).mpr ⟨permTable_inj,
    by rw [Fintype.card_perm,Fintype.card_fin,table_card]⟩)

private def byShape (n : ℕ) : Table n ≃ Σ s : Shape n, Fiber s × Fiber s where
  toFun z := ⟨shapeOf z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,Subtype.ext (funext fun k => (z.property k).symm)⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),fun k =>
    congrArg (fun s : Shape n => s.val k) (z.2.1.property.trans z.2.2.property.symm)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,⟨u,hu⟩,⟨v,hv⟩⟩
    subst s
    rfl

theorem shape_expectation (n : ℕ) (f : Shape n→ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (shapeOf (permTable π).val.1))/(n.factorial:ℝ)=avg f := by
  let e:=(tableOfPerm n).trans (byShape n)
  have hs:=e.sum_comp (fun z : Σ s : Shape n, Fiber s × Fiber s => f z.1)
  change (∑ π : Equiv.Perm (Fin n), f (shapeOf (permTable π).val.1)) = _ at hs
  rw [Fintype.sum_sigma] at hs
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  unfold avg mu
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold dim
  ring

noncomputable def meanWidth (n : ℕ) := (∑ π : Equiv.Perm (Fin n), (lis π:ℝ))/(n.factorial:ℝ)

theorem meanWidth_eq (n : ℕ) : meanWidth n=avg (fun s : Shape n => (s.val 0:ℝ)) := by
  rw [←shape_expectation]
  unfold meanWidth
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact_mod_cast (permWord_row π).symm

private theorem step_row {n} {s : Shape n} {t : Shape (n+1)} (h : Step s t) :
    t.val 0=s.val 0+(if t=top s then 1 else 0) := by
  obtain ⟨c,hc⟩:=h
  by_cases e : c=0
  · subst c
    have he : t=top s := Subtype.ext (funext fun k => (hc k).trans (top_counts s k).symm)
    simp [he,top_counts]
  · have he : t≠top s := by
      intro htop
      have h0:=hc 0
      rw [htop,top_counts] at h0
      simp [Ne.symm e] at h0
    simpa [he,Ne.symm e] using hc 0

theorem mean_increment (n : ℕ) : meanWidth (n+1)-meanWidth n=avg (@spike n) := by
  have one (s : Shape n) :
      (∑ t, kernel s t*(t.val 0:ℝ))=(s.val 0:ℝ)+spike s := by
    have term (t : Shape (n+1)) : kernel s t*(t.val 0:ℝ)=
        kernel s t*(s.val 0:ℝ)+(if t=top s then spike s else 0) := by
      by_cases h : Step s t
      · rw [step_row h]
        by_cases e : t=top s
        · subst t
          simp [spike,mul_add]
        · simp [e]
      · have ez : kernel s t=0 := by simp [kernel,h]
        have et : t≠top s := fun e => h (e ▸ step_top s)
        simp [ez,et]
    simp only [term,Finset.sum_add_distrib,←Finset.sum_mul,kernel_sum,one_mul]
    simp
  rw [meanWidth_eq,meanWidth_eq,←stationarity]
  simp only [one,avg_add,add_sub_cancel_left]


theorem pair_sum (n : ℕ) (f g : BW n→ℕ) :
    (∑ π : Equiv.Perm (Fin n), f (permTable π).val.1*g (permTable π).val.2)=
      ∑ s : Shape n, (∑ u : Fiber s, f u.val)*(∑ v : Fiber s, g v.val) := by
  let e:=(tableOfPerm n).trans (byShape n)
  have h:=e.sum_comp (fun z : Σ s : Shape n, Fiber s × Fiber s => f z.2.1.val*g z.2.2.val)
  apply h.trans
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,Finset.sum_mul_sum]

end RankWord

/-! Local symmetric growth rules for a partial permutation matrix.
Each edge is absent or carries the row of the added tableau cell.
A mark starts two first-row edges. Unmarked equal edges bump together. -/
namespace RankWord.Diagram

abbrev Board := ℕ → ℕ → Bool

def flip (A : Board) (i j : ℕ) := A j i

def cross (mark : Bool) (x y : Option ℕ) : Option ℕ × Option ℕ :=
  if mark then (some 0,some 0) else
    match x,y with
    | some a,some b => if a=b then (some (a+1),some (b+1)) else (x,y)
    | _,_ => (x,y)

theorem cross_swap (m : Bool) (a b : Option ℕ) : cross m b a=(cross m a b).swap := by
  cases m <;> cases a <;> cases b <;> simp [cross,eq_comm]
  split <;> rfl

theorem cross_none (m : Bool) (a b : Option ℕ) :
    (cross m a b).1=none ↔ m=false ∧ a=none := by
  cases m <;> cases a <;> cases b <;> simp [cross]
  split <;> simp

theorem cross_pass (a : Option ℕ) : cross false a none=(a,none) := by cases a <;> rfl

def edges (A : Board) : ℕ → ℕ → Option ℕ × Option ℕ
  | 0,_ => (none,none)
  | _+1,0 => (none,none)
  | i+1,j+1 => cross (A i j) (edges A i (j+1)).1 (edges A (i+1) j).2
termination_by i j => i+j

theorem edges_swap (A : Board) (i j : ℕ) : edges (flip A) j i=(edges A i j).swap := by
  cases i with
  | zero => cases j <;> simp [edges]
  | succ i =>
    cases j with
    | zero => simp [edges]
    | succ j =>
      rw [edges,edges,edges_swap A (i+1) j,edges_swap A i (j+1)]
      exact cross_swap _ _ _
termination_by i+j

theorem column_empty (A : Board) (i j : ℕ) :
    (edges A i (j+1)).1=none ↔ ∀ r, r < i → A r j=false := by
  induction i with
  | zero => simp [edges]
  | succ i ih =>
    rw [edges,cross_none,ih]
    constructor
    · rintro ⟨atI,before⟩ r hr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h|rfl
      · exact before _ h
      · exact atI
    · intro h
      exact ⟨h _ (by omega),fun r hr => h r (by omega)⟩

def cols (A : Board) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (edges A i (j+1)).1.toList ++ cols A i j

def rows (A : Board) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => (edges A (i+1) j).2.toList ++ rows A j i

theorem rows_swap (A : Board) (i j : ℕ) : cols (flip A) j i=rows A j i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cols,rows,edges_swap,ih];rfl

def Rooks (A : Board) : Prop :=
  (∀ i j k, A i j=true → A i k=true → j=k) ∧ (∀ i k j, A i j=true → A k j=true → i=k)

theorem clear_row (A : Board) (i j : ℕ) (h : ∀ x, x<j → A i x=false) :
    cols A (i+1) j=cols A i j ∧ (edges A (i+1) j).2=none := by
  induction j with
  | zero => exact ⟨rfl,by simp [edges]⟩
  | succ j ih =>
    have b:=ih (fun x hx => h x (by omega))
    have e : edges A (i+1) (j+1)=((edges A i (j+1)).1,none) := by
      rw [edges,h j (by omega),b.2,cross_pass]
    exact ⟨by rw [cols,cols,e,b.1],congrArg Prod.snd e⟩

theorem row_bump {A : Board} (rook : Rooks A) (i x j : ℕ) (hx : x<j) (hit : A i x=true) :
    ∃ c, Bump (cols A i j) (cols A (i+1) j) (cols A i x).length c ∧
      (edges A (i+1) j).2=some c := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hj|rfl
    · obtain ⟨c,bc,carry⟩:=ih hj
      have empty : A i j=false := by
        cases e:A i j
        · rfl
        · exact (hj.ne (rook.1 i x j hit e)).elim
      have cell : edges A (i+1) (j+1)=cross false (edges A i (j+1)).1 (some c) := by
        rw [edges,empty,carry]
      cases atCol : (edges A i (j+1)).1 with
      | none =>
        rw [atCol] at cell
        change edges A (i+1) (j+1)=(none,some c) at cell
        exact ⟨c,by simpa [cols,atCol,cell] using bc,congrArg Prod.snd cell⟩
      | some a =>
        rw [atCol] at cell
        by_cases ha : a=c
        · subst a
          simp only [cross,Bool.false_eq_true,if_false,if_true] at cell
          exact ⟨c+1,by simpa [cols,atCol,cell] using Bump.hit bc,congrArg Prod.snd cell⟩
        · simp only [cross,Bool.false_eq_true,if_false,if_neg ha] at cell
          exact ⟨c,by simpa [cols,atCol,cell] using Bump.pass bc a ha,congrArg Prod.snd cell⟩
    · have old : (edges A i (x+1)).1=none := (column_empty A i x).mpr (by
        intro r hr
        cases e:A r x
        · rfl
        · exact (hr.ne (rook.2 r i x e hit)).elim)
      have clear:=clear_row A i x (by
        intro y hy
        cases e:A i y
        · rfl
        · exact (hy.ne (rook.1 i y x e hit)).elim)
      have cell : edges A (i+1) (x+1)=(some 0,some 0) := by rw [edges,hit];rfl
      exact ⟨0,by simpa [cols,old,cell,clear.1] using Bump.start (cols A i x),congrArg Prod.snd cell⟩

end RankWord.Diagram

namespace RankWord.Diagram

def dots (f : ℕ→ℕ) : Board := fun i j => decide (f i=j)

theorem dots_rooks {f : ℕ→ℕ} (hf : Function.Injective f) : Rooks (dots f) := by
  constructor
  · intro i j k a b
    exact (of_decide_eq_true a).symm.trans (of_decide_eq_true b)
  · intro i k j a b
    exact hf ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)

/-- The points in a rectangle, read in reverse time order. Their actual
values need no standardization because the insertion ranks use comparisons. -/
def letters (f : ℕ→ℕ) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if f i<j then f i::letters f j i else letters f j i

theorem letters_below (f : ℕ→ℕ) (j a i : ℕ) (ha : a ≤ j) :
    below (letters f j i) a=(letters f a i).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hj : f i<j <;> by_cases hb : f i<a <;> simp [letters,hj,hb,below] at ih ⊢ <;> omega

theorem cols_empty (A : Board) (j : ℕ) : cols A 0 j=[] := by
  induction j with
  | zero => rfl
  | succ j ih => simp [cols,edges,ih]

theorem read_edges {f : ℕ→ℕ} (hf : Function.Injective f) (i j : ℕ) :
    cols (dots f) i j=(raw (letters f j i)).1 ∧
      rows (dots f) j i=(raw (letters f j i)).2 := by
  induction i generalizing j with
  | zero => exact ⟨cols_empty _ _,rfl⟩
  | succ i ih =>
    by_cases hx : f i<j
    · obtain ⟨c,bc,carry⟩:=row_bump (dots_rooks hf) i (f i) j hx (by simp [dots])
      have hl : (cols (dots f) i (f i)).length=below (letters f j i) (f i) := by
        rw [(ih (f i)).1,(raw_valid _).1,letters_below f j (f i) i hx.le]
      have e:=bc.forward
      rw [(ih j).1,hl] at e
      simp only [letters,if_pos hx,raw,e,rows,carry,Option.toList_some,List.cons_append,List.nil_append,(ih j).2]
      constructor <;> trivial
    · have cl:=clear_row (dots f) i j (by
        intro x h
        simp [dots,show f i≠x by omega])
      simp only [letters,if_neg hx,cl.1,rows,cl.2,Option.toList_none,List.nil_append]
      exact ih j

def extend {n} (π : Equiv.Perm (Fin n)) (i : ℕ) :=
  if h : i<n then (π ⟨i,h⟩).val else i

theorem extend_lt {n} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) : extend π i<n := by
  simp [extend,hi]

theorem extend_inverse {n} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    extend π.symm (extend π i)=i := by
  by_cases hi : i<n
  · simp only [extend,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
    simp [show (π ⟨i,hi⟩).val<n from (π ⟨i,hi⟩).isLt]
  · simp [extend,hi]

theorem extend_inj {n} (π : Equiv.Perm (Fin n)) : Function.Injective (extend π) :=
  Function.LeftInverse.injective (extend_inverse π)

theorem flip_dots {n} (π : Equiv.Perm (Fin n)) : flip (dots (extend π))=dots (extend π.symm) := by
  funext i j
  change decide (extend π j=i)=decide (extend π.symm i=j)
  congr 1
  apply propext
  constructor
  · intro h
    rw [←h,extend_inverse]
  · intro h
    rw [←h]
    exact extend_inverse π.symm i

theorem letters_full_aux {f : ℕ→ℕ} (i j : ℕ) (h : ∀ x, x < i → f x<j) :
    letters f j i=(List.range i).reverse.map f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [letters,h i (by omega),List.range_succ,ih (fun x hx => h x (by omega))]

theorem letters_perm {n} (π : Equiv.Perm (Fin n)) : letters (extend π) n n=permWord π := by
  rw [letters_full_aux _ _ (fun _ h => extend_lt π h)]
  change (List.range n).reverse.map (extend π)=(List.finRange n).reverse.map (fun i => (π i).val)
  rw [List.map_reverse,List.map_reverse]
  congr 1
  have hr : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem (by simp)
    intro x hx hy
    simp
  rw [←hr,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [extend,i.isLt]

/-- Transposing a permutation diagram exchanges the insertion and recording
words. The local crossing rule is symmetric in the two axes. -/
theorem inverse_table {n} (π : Equiv.Perm (Fin n)) :
    raw (permWord π.symm)=(raw (permWord π)).swap := by
  have a:=read_edges (extend_inj π) n n
  have b:=read_edges (extend_inj π.symm) n n
  rw [letters_perm] at a b
  have c:=rows_swap (dots (extend π)) n n
  have d:=rows_swap (dots (extend π.symm)) n n
  rw [flip_dots,b.1,a.2] at c
  rw [flip_dots,Equiv.symm_symm,a.1,b.2] at d
  exact Prod.ext c d.symm

end RankWord.Diagram

namespace RankWord

def raiseAt (r x : ℕ) := if x<r then x else x+1

theorem raiseAt_strict (r : ℕ) : StrictMono (raiseAt r) := by
  intro x y h
  dsimp [raiseAt]
  split_ifs <;> omega

theorem succAbove_val {n} (r : Fin (n+1)) (x : Fin n) : (r.succAbove x).val=raiseAt r.val x.val := by
  by_cases h : x.castSucc<r
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,raiseAt,if_pos (show x.val<r.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),raiseAt,if_neg (show ¬x.val<r.val from h)]
    rfl

theorem below_map_test (w : List ℕ) (f : ℕ→ℕ) (a b : ℕ) (he : ∀ z, f z<b ↔ z<a) :
    below (w.map f) b=below w a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x<a
    · simp [below,h,(he x).mpr h] at ih ⊢
      exact ih
    · simp [below,h,mt (he x).mp h] at ih ⊢
      exact ih

theorem raw_map_strict (w : List ℕ) {f : ℕ→ℕ} (inc : StrictMono f) : raw (w.map f)=raw w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons,raw,ih,below_map_test w f x (f x) (fun z => inc.lt_iff_lt)]

theorem below_range {r n : ℕ} (hr : r ≤ n) : below (List.range n) r=r := by
  induction n with
  | zero =>
    obtain rfl : r=0 := by omega
    rfl
  | succ n ih =>
    by_cases h : r ≤ n
    · have old:=ih h
      simp [below,List.range_succ,show ¬n<r by omega] at old ⊢
      exact old
    · have e : r=n+1 := by omega
      subst r
      unfold below
      rw [List.filter_eq_self.mpr (by intro z hz;exact decide_eq_true (List.mem_range.mp hz))]
      exact List.length_range

/-- Append a new position, with value r in the new total order. -/
noncomputable def appendRank {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1)→Fin (n+1) := Fin.lastCases r (fun i => r.succAbove (π i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [f,Fin.ne_succAbove]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [f,Fin.succAbove_ne]
      | cast j =>
        intro eqn
        have e : r.succAbove (π i)=r.succAbove (π j) := by simpa [f] using eqn
        rw [π.injective ((Fin.strictMono_succAbove r).injective e)]))

@[simp] theorem append_last {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    appendRank π r (Fin.last n)=r := by simp [appendRank]

@[simp] theorem append_cast {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    appendRank π r i.castSucc=r.succAbove (π i) := by simp [appendRank]

theorem append_inj {n} {π σ : Equiv.Perm (Fin n)} {r u : Fin (n+1)} (h : appendRank π r=appendRank σ u) :
    π=σ ∧ r=u := by
  have he:=DFunLike.congr_fun h (Fin.last n)
  simp only [append_last] at he
  subst u
  refine ⟨Equiv.ext fun i => (Fin.strictMono_succAbove r).injective ?_,rfl⟩
  simpa only [append_cast] using DFunLike.congr_fun h i.castSucc

noncomputable def appendEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n+1) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun z => appendRank z.1 z.2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Prod.ext (append_inj h).1 (append_inj h).2,by
      simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ]
      exact Nat.mul_comm _ _⟩)

theorem word_append {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    permWord (appendRank π r)=r.val::(permWord π).map (raiseAt r.val) := by
  simp only [permWord,List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.map_cons,append_last,List.map_reverse,List.map_map,Function.comp_def,
    append_cast,succAbove_val]

theorem table_append {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    permTable (appendRank π r)=addTable (permTable π) r := by
  have hlow : below ((permWord π).map (raiseAt r.val)) r.val=r.val := by
    rw [below_map_test (permWord π) (raiseAt r.val) r.val r.val (by
      intro x
      unfold raiseAt
      split_ifs <;> omega),below_perm (permWord_perm π),below_range (Nat.le_of_lt_succ r.isLt)]
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change (raw (permWord (appendRank π r))).1=_
    rw [word_append,raw,raw_map_strict _ (raiseAt_strict _),hlow]
    rfl
  · change (raw (permWord (appendRank π r))).2=_
    rw [word_append,raw,raw_map_strict _ (raiseAt_strict _),hlow]
    rfl

end RankWord

/-! The exact finite geometric cut. Its pivot is the smallest possible
ending value of a longest prefix subsequence. -/
namespace GeometricCut
open OMA.S_mo_510614

def InBox {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i∈S, i.val<a ∧ (π i).val<b

noncomputable def width {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  sSup {v : ℕ | ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=v}

private theorem bounded {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    BddAbove {v : ℕ | ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=v} :=
  ⟨n,by rintro _ ⟨S,_,_,rfl⟩;simpa using S.card_le_univ⟩

theorem attained {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    ∃ S : Finset (Fin n), IsInc π S ∧ InBox π a b S ∧ S.card=width π a b := by
  apply Nat.sSup_mem _ (bounded π a b)
  exact ⟨0,∅,by simp [IsInc],by simp [InBox],rfl⟩

theorem le_width {n} {π : Equiv.Perm (Fin n)} {a b : ℕ} {S : Finset (Fin n)}
    (inc : IsInc π S) (box : InBox π a b S) : S.card ≤ width π a b :=
  le_csSup (bounded _ _ _) ⟨S,inc,box,rfl⟩

theorem width_mono {n} (π : Equiv.Perm (Fin n)) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    width π a b ≤ width π c d := by
  obtain ⟨S,inc,box,hS⟩:=attained π a b
  rw [←hS]
  exact le_width inc (fun i hi => ⟨(box i hi).1.trans_le ha,(box i hi).2.trans_le hb⟩)

theorem width_full {n} (π : Equiv.Perm (Fin n)) : width π n n=lis π := by
  unfold width lis
  congr 1
  ext k
  exact ⟨fun ⟨S,inc,_,he⟩ => ⟨S,inc,he⟩,fun ⟨S,inc,he⟩ => ⟨S,inc,fun i _ => ⟨i.isLt,(π i).isLt⟩,he⟩⟩

theorem le_lis {n} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (inc : IsInc π S) :
    S.card ≤ lis π := (le_width inc (fun i _ => ⟨i.isLt,(π i).isLt⟩)).trans_eq (width_full π)

theorem lis_positive {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) : 0<lis π := by
  let i : Fin n:=⟨0,hn⟩
  have e:=le_lis (S:={i}) (π:=π) (by simp [IsInc])
  simp only [Finset.card_singleton] at e
  omega

theorem width_zero {n} (π : Equiv.Perm (Fin n)) (a : ℕ) : width π a 0=0 := by
  obtain ⟨S,inc,box,hS⟩:=attained π a 0
  have e:S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => Nat.not_lt_zero _ (box i hi).2)
  simpa [e] using hS.symm

theorem width_succ {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) (hb : b<n) :
    width π a (b+1) ≤ width π a b+1 := by
  let i := π.symm ⟨b,hb⟩
  obtain ⟨S,inc,box,he⟩:=attained π a (b+1)
  have part : (S.erase i).card ≤ width π a b := le_width
    (fun j hj k hk => inc j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk)) (by
      intro j hj
      obtain ⟨hne,hj'⟩:=Finset.mem_erase.mp hj
      have hval : (π j).val≠b := fun eq => hne (π.injective (by exact (Fin.ext eq).trans (π.apply_symm_apply ⟨b,hb⟩).symm))
      have h:=box j hj'
      exact ⟨h.1,by omega⟩)
  by_cases hi:i∈S
  · have eq:=Finset.card_erase_add_one hi
    omega
  · rw [Finset.erase_eq_of_notMem hi] at part
    omega

/-- Every position used by every maximum chain is in the prefix. -/
def EndsLeft {n} (π : Equiv.Perm (Fin n)) (a : ℕ) := ∀ S : Finset (Fin n),
  IsInc π S → S.card=lis π → ∀ i∈S, i.val<a

def EmptyCorner {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  ∀ i : Fin n, a ≤ i.val → (π i).val<b

def Pivot {n} (π : Equiv.Perm (Fin n)) (a b : ℕ) :=
  EmptyCorner π a b ∧ width π a (b+1)=width π a b+1 ∧
    width π a n=width π a (b+1) ∧ width π n b=width π a b

theorem pivot_ends {n} {π : Equiv.Perm (Fin n)} {a b : ℕ} (ha : a ≤ n) (P : Pivot π a b) :
    EndsLeft π a := by
  rintro S inc hS i hi
  by_contra hn
  have suf : a ≤ i.val := Nat.le_of_not_gt hn
  have low : InBox π n b S := by
    intro j hj
    refine ⟨j.isLt,?_⟩
    by_cases lt : j < i
    · exact (show (π j).val<(π i).val from inc j hj i hi lt).trans (P.1 i suf)
    · exact P.1 j (suf.trans (by exact Fin.le_iff_val_le_val.mp (le_of_not_gt lt)))
  have small:=le_width inc low
  have major:=(width_mono π ha (le_refl n)).trans_eq (width_full π)
  have h₁:=P.2.1
  have h₂:=P.2.2.1
  have h₃:=P.2.2.2
  omega

theorem pivot_unique {n} {π : Equiv.Perm (Fin n)} {a b c : ℕ}
    (p : Pivot π a b) (q : Pivot π a c) : b=c := by
  rcases lt_trichotomy b c with h|h|h
  · have z:=width_mono π (le_refl a) (show b+1 ≤ c by omega)
    have p₁:=p.2.1
    have p₂:=p.2.2.1
    have q₁:=q.2.1
    have q₂:=q.2.2.1
    omega
  · exact h
  · have z:=width_mono π (le_refl a) (show c+1 ≤ b by omega)
    have p₁:=p.2.1
    have p₂:=p.2.2.1
    have q₁:=q.2.1
    have q₂:=q.2.2.1
    omega

theorem pivot_exists {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) {a : ℕ} (ha : a ≤ n)
    (ends : EndsLeft π a) : ∃ b<n, Pivot π a b := by
  have L:=lis_positive π hn
  have below (b : ℕ) : width π a b ≤ lis π := by
    obtain ⟨S,inc,_,he⟩:=attained π a b
    exact he ▸ le_lis inc
  have full : width π a n=lis π := by
    apply le_antisymm (below _)
    obtain ⟨S,inc,_,he⟩:=attained π n n
    rw [width_full] at he
    rw [←he]
    exact le_width inc (fun i hi => ⟨ends S inc he i hi,(π i).isLt⟩)
  let good (b : ℕ) := b<n ∧ width π a (b+1)=lis π
  have ex : ∃ b, good b := ⟨n-1,by
    dsimp [good]
    rw [show n-1+1=n by omega]
    exact ⟨by omega,full⟩⟩
  classical
  let b:=Nat.find ex
  have B : good b := Nat.find_spec ex
  have before : width π a b<lis π := by
    apply lt_of_le_of_ne (below _)
    intro he
    cases z:b with
    | zero => rw [z,width_zero] at he;omega
    | succ v =>
      have f : good v := ⟨by have h:=B.1;omega,by simpa [z] using he⟩
      have hnot:=Nat.find_min' ex f
      change b ≤ v at hnot
      omega
  have step:=width_succ π a b B.1
  have atB:=B.2
  have rise : width π a (b+1)=width π a b+1 := by omega
  obtain ⟨S,inc,box,he⟩:=attained π a (b+1)
  have heL : S.card=lis π := he.trans atB
  have corner : EmptyCorner π a b := by
    intro j hj
    by_contra hlow
    have bj : b ≤ (π j).val := le_of_not_gt hlow
    have jnot : j∉S := fun h => (not_lt_of_ge hj) (box j h).1
    have jsabove (i : Fin n) (hi : i∈S) : π i<π j := by
      have hv:=box i hi
      have neq : π i≠π j := fun eq => jnot (π.injective eq ▸ hi)
      apply lt_of_le_of_ne _ neq
      change (π i).val ≤ (π j).val
      omega
    have exi : IsInc π (insert j S) := by
      intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with ei|hi'
      · subst i
        rcases Finset.mem_insert.mp hk with ek|hk'
        · subst k
          exact (lt_irrefl _ hik).elim
        · have hpos:=(box k hk').1
          have v : j.val<k.val := hik
          omega
      · rcases Finset.mem_insert.mp hk with ek|hk'
        · subst k
          exact jsabove i hi'
        · exact inc i hi' k hk' hik
    have impossible:=le_lis exi
    rw [Finset.card_insert_of_notMem jnot,heL] at impossible
    omega
  have flat : width π n b=width π a b := by
    apply le_antisymm _ (width_mono π ha (le_refl b))
    obtain ⟨T,tinc,tbox,ht⟩:=attained π n b
    by_contra hgt
    have hle:=le_lis tinc
    have hT : T.card=lis π := by omega
    have old:=le_width tinc (a:=a) (b:=b) (fun i hi => ⟨ends T tinc hT i hi,(tbox i hi).2⟩)
    omega
  exact ⟨b,B.1,corner,rise,full.trans atB.symm,flat⟩

end GeometricCut

namespace GeometricCut
open OMA.S_mo_510614
open scoped BigOperators

/-- Reflection in the antidiagonal reverses the order of every chain and
changes the lower bound on starting value to an upper bound on position. -/
def anti {n} (π : Equiv.Perm (Fin n)) := Fin.revPerm.trans (π.symm.trans Fin.revPerm)

def mirror {n} (π : Equiv.Perm (Fin n)) := π.trans Fin.revPerm

@[simp] theorem mirror_apply {n} (π : Equiv.Perm (Fin n)) (i : Fin n) : mirror π i=(π i).rev := rfl

@[simp] theorem anti_mirror {n} (π : Equiv.Perm (Fin n)) (i : Fin n) : anti π (mirror π i)=i.rev := by
  change (π.symm (π i).rev.rev).rev=i.rev
  simp

@[simp] theorem anti_anti {n} (π : Equiv.Perm (Fin n)) : anti (anti π)=π := by
  apply Equiv.ext
  intro i
  change (π i.rev.rev).rev.rev=π i
  simp

@[simp] theorem mirror_twice {n} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    mirror (anti π) (mirror π i)=i := by rw [mirror_apply,anti_mirror,Fin.rev_rev]

def flipSet {n} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) := S.map (mirror π).toEmbedding

@[simp] theorem flip_card {n} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : (flipSet π S).card=S.card :=
  Finset.card_map _

theorem mirror_mem {n} (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} {i : Fin n} (hi : i∈S) :
    mirror π i∈flipSet π S := Finset.mem_map.mpr ⟨i,hi,rfl⟩

theorem flip_increasing {n} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (inc : IsInc π S) :
    IsInc (anti π) (flipSet π S) := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
  change (π i).rev < (π j).rev at hab
  have eji:=Fin.rev_lt_rev.mp hab
  change anti π (mirror π i)<anti π (mirror π j)
  rw [anti_mirror,anti_mirror,Fin.rev_lt_rev]
  rcases lt_trichotomy i j with h|h|h
  · exact (lt_asymm (inc i hi j hj h) eji).elim
  · subst j
    exact (lt_irrefl _ eji).elim
  · exact h

theorem lis_anti {n} (π : Equiv.Perm (Fin n)) : lis (anti π)=lis π := by
  have lower (σ : Equiv.Perm (Fin n)) : lis σ ≤ lis (anti σ) := by
    obtain ⟨S,inc,_,he⟩:=attained σ n n
    rw [width_full] at he
    have z:=le_lis (flip_increasing inc)
    rwa [flip_card,he] at z
  exact le_antisymm (by simpa using lower (anti π)) (lower π)

theorem first_all {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) (k : ℕ) :
    k<firstMin π ↔ ∀ S : Finset (Fin n), IsInc π S → S.card=lis π →
      ∀ i∈S, k ≤ (π i).val := by
  let V : Set ℕ := {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
    IsInc π S ∧ S.card=lis π ∧ v=(π (S.min' h):ℕ)+1}
  change k<sInf V ↔ _
  constructor
  · intro bound S inc size i hi
    have sn:S.Nonempty:=⟨i,hi⟩
    have start : (π (S.min' sn):ℕ)+1∈V := ⟨S,sn,inc,size,rfl⟩
    have l:=Nat.sInf_le start
    have v : π (S.min' sn) ≤ π i := by
      rcases lt_or_eq_of_le (Finset.min'_le _ _ hi) with h|h
      · exact (inc _ (Finset.min'_mem _ _) _ hi h).le
      · rw [h]
    change (π (S.min' sn)).val ≤ (π i).val at v
    omega
  · intro h
    obtain ⟨S,inc,_,he⟩:=attained π n n
    rw [width_full] at he
    have sn:S.Nonempty:=Finset.card_pos.mp (he.symm ▸ lis_positive π hn)
    have ne:V.Nonempty:=⟨_,S,sn,inc,he,rfl⟩
    obtain ⟨T,tn,ti,te,val⟩:=Nat.sInf_mem ne
    have start:=h T ti te (T.min' tn) (Finset.min'_mem T tn)
    rw [val]
    omega

theorem reflected_event {n} (π : Equiv.Perm (Fin n)) (hn : 0<n) (k : ℕ) (hk : k ≤ n) :
    k<firstMin π ↔ EndsLeft (anti π) (n-k) := by
  rw [first_all π hn]
  constructor
  · intro h T inc he j hj
    have hi := flip_increasing inc
    rw [anti_anti] at hi
    have hc : (flipSet (anti π) T).card=lis π := by rw [flip_card,he,lis_anti]
    have v:=h _ hi hc _ (mirror_mem (anti π) hj)
    have e : π (mirror (anti π) j)=j.rev := by simpa only [anti_anti] using anti_mirror (anti π) j
    rw [e,Fin.val_rev] at v
    have jlt:=j.isLt
    omega
  · intro h S inc he i hi
    have hc : (flipSet π S).card=lis (anti π) := by rw [flip_card,he,lis_anti]
    have v:=h _ (flip_increasing inc) hc _ (mirror_mem π hi)
    rw [mirror_apply,Fin.val_rev] at v
    have ilt:=(π i).isLt
    omega

noncomputable def antiEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  ⟨anti,anti,anti_anti,anti_anti⟩

end GeometricCut

namespace RankWord
open OMA.S_mo_510614 LISPivot
open scoped BigOperators

/-- The integer form of the finite pivot formula. -/
def IntegerPivot : Prop := ∀ n k : ℕ, 0<n → k ≤ n →
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card =
    ∑ h∈Finset.range n, if k+h+1 ≤ n then pivotCount (n-k-h-1) k h else 0

theorem finite_witness (counted : IntegerPivot) : OMA.R_mo_510614_R1_H1_R1.H1 := by
  classical
  let c (m : ℕ) := Fintype.card (Shape m)
  let e (m : ℕ) : Shape m ≃ Fin (c m) := Fintype.equivFin _
  let w {m} (z : Fin (c m)) := mu ((e m).symm z)
  let p {m} (z : Fin (c m)) (v : Fin (c (m+1))) := kernel ((e m).symm z) ((e (m+1)).symm v)
  let u {m} (z : Fin (c m)) := e (m+1) (top ((e m).symm z))
  let q (h : ℕ) {m} (z : Fin (c m)) := avoid h ((e m).symm z)
  have move {m} (z : Fin (c m)) : p z (u z)=spike ((e m).symm z) := by simp [p,u,spike]
  have upper {m} (z : Fin (c m)) : w (u z)=mu (top ((e m).symm z)) := by simp [w,u]
  have many {m} (h : ℕ) (z : Fin (c m)) : q h (u z)=avoid h (top ((e m).symm z)) := by simp [q,u]
  refine ⟨c,@w,@p,@u,(fun h => @q h),fun {_} _ => mu_nonneg _,?_,
    fun {_} _ _ => kernel_nonneg _ _,?_,?_,?_,?_,fun {_} _ => rfl,?_,?_,?_⟩
  · intro m
    exact ((e m).symm.sum_comp mu).trans (mu_sum m)
  · intro m z
    exact ((e (m+1)).symm.sum_comp (kernel ((e m).symm z))).trans (kernel_sum _)
  · intro m v
    exact ((e m).symm.sum_comp (fun s => mu s*kernel s ((e (m+1)).symm v))).trans (transport _)
  · intro m
    exact (e (m+1)).injective.comp (top_inj.comp (e m).symm.injective)
  · intro m z
    rw [move,upper]
    exact spike_sq_point _
  · intro h m z
    change avoid (h+1) ((e m).symm z)=∑ v, if v=u z then 0 else p z v*q h v
    rw [avoid]
    symm
    apply Fintype.sum_equiv (e (m+1)).symm
    intro v
    have eqt : v=u z ↔ (e (m+1)).symm v=top ((e m).symm z) := by
      rw [←(e (m+1)).symm.injective.eq_iff]
      simp [u]
    simp only [eqt]
    rfl
  · intro m
    change (∑ z : Fin (c m), w z*p z (u z))=meanWidth (m+1)-meanWidth m
    simp only [move,mean_increment]
    exact (e m).symm.sum_comp (fun s => mu s*spike s)
  · intro n k hn hk
    have eqf (m k h : ℕ) : (∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z))=fork m k h := by
      simp only [move,many]
      exact (e m).symm.sum_comp (fun s => mu s*avoid k s*spike s*avoid h (top s))
    have finite : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card:ℝ)=
        ∑ h∈Finset.range n, (if k+h+1 ≤ n then (pivotCount (n-k-h-1) k h:ℝ) else 0) := by
      exact_mod_cast counted n k hn hk
    simp only [eqf]
    rw [finite,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    exact (mass_exact n k h).symm

end RankWord

namespace GeometricCut
open OMA.S_mo_510614 RankWord
open scoped BigOperators

theorem corner_size {n k b : ℕ} (π : Equiv.Perm (Fin n)) (hk : k ≤ n)
    (corner : EmptyCorner π (n-k) b) : k ≤ b := by
  let index (t : Fin k) : Fin n := ⟨n-k+t.val,by have h:=t.isLt;omega⟩
  let f (t : Fin k) : Fin b := ⟨(π (index t)).val,corner _ (by change n-k ≤ n-k+t.val;omega)⟩
  have inj : Function.Injective f := by
    intro x y he
    have v : π (index x)=π (index y) := Fin.ext (congrArg (fun v : Fin b => v.val) he)
    have eqn:=congrArg Fin.val (π.injective v)
    change n-k+x.val=n-k+y.val at eqn
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f inj

private lemma count_ones {α : Type*} [Fintype α] (p : α→Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1:ℕ) else 0)=(Finset.univ.filter p).card := by
  rw [←Finset.sum_filter]
  simp

theorem disjoint_counts (n k : ℕ) (hn : 0<n) (hk : k ≤ n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<firstMin π)).card =
    ∑ b : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      @decide (Pivot π (n-k) b.val) (Classical.propDecidable _))).card := by
  classical
  let e:=antiEquiv n
  let f (π : Equiv.Perm (Fin n)) := if EndsLeft π (n-k) then (1:ℕ) else 0
  have one (π : Equiv.Perm (Fin n)) :
      (if k<firstMin π then (1:ℕ) else 0)=f (e π) := by
    simp only [f]
    change _=if EndsLeft (anti π) (n-k) then 1 else 0
    by_cases h:k<firstMin π
    · simp [h,(reflected_event π hn k hk).mp h]
    · simp [h,mt (reflected_event π hn k hk).mpr h]
  have cells (π : Equiv.Perm (Fin n)) :
      f π=∑ b : Fin n, if Pivot π (n-k) b.val then (1:ℕ) else 0 := by
    by_cases event:EndsLeft π (n-k)
    · obtain ⟨b,bn,p⟩:=pivot_exists π hn (a:=n-k) (by omega) event
      let z : Fin n:=⟨b,bn⟩
      rw [Finset.sum_eq_single z]
      · simp [f,event,z,p]
      · intro v _ vn
        exact if_neg (fun h => vn (Fin.ext (pivot_unique h p)))
      · simp
    · rw [show f π=0 by simp [f,event]]
      symm
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun h => event (pivot_ends (by omega) h))
  rw [←count_ones,Finset.sum_congr rfl (fun π _ => one π),e.sum_comp f]
  simp only [cells]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [decide_eq_true_eq]
  exact count_ones _

noncomputable def cellCount (n a b : ℕ) := (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
  @decide (Pivot π a b) (Classical.propDecidable _))).card

/-- Single-cell enumerator. All ambient rectangles here have nonnegative
side lengths and contain the compulsory pivot point. -/
def cellFormula : Prop := ∀ m k h : ℕ, cellCount (m+k+(h+1)) (m+h+1) (m+k)=pivotCount m k h

theorem integer_of_cells (hyp : cellFormula) : IntegerPivot := by
  classical
  intro n k hn hk
  rw [disjoint_counts n k hn hk]
  change (∑ b : Fin n, cellCount n (n-k) b.val)=_
  rw [←Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun b : Fin n => cellCount n (n-k) b.val)]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro z _
  change cellCount n (n-k) z.rev.val=(if k+z.val+1 ≤ n then pivotCount (n-k-z.val-1) k z.val else 0)
  rw [Fin.val_rev]
  by_cases live:k+z.val+1 ≤ n
  · rw [if_pos live]
    have general (N A B m h : ℕ) (e:N=m+k+(h+1)) (a:A=m+h+1) (b:B=m+k) :
        cellCount N A B=pivotCount m k h := by subst N;subst A;subst B;exact hyp _ _ _
    exact general _ _ _ _ _ (by omega) (by omega) (by omega)
  · rw [if_neg live]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro π he
    have v:=of_decide_eq_true (Finset.mem_filter.mp he).2
    have b:=corner_size π hk v.1
    omega

end GeometricCut

namespace RankWord
open scoped BigOperators

/-- Successive ranks of k points appended to m old positions. -/
def Ranks : ℕ → ℕ → Type
  | 0,_ => Unit
  | k+1,m => Fin (m+1) × Ranks k (m+1)

instance ranksFinite : (k m : ℕ) → Fintype (Ranks k m)
  | 0,_ => inferInstanceAs (Fintype Unit)
  | k+1,m => @instFintypeProd _ _ _ (ranksFinite k (m+1))

def clearPath : (k : ℕ) → {m : ℕ} → BW m → Ranks k m → Prop
  | 0,_,_,_ => True
  | k+1,_,w,z => rowLabel w z.1≠0 ∧ clearPath k (nextWord w z.1) z.2

def firstPath (h : ℕ) {m} (w : BW m) (z : Ranks (h+1) m) :=
  rowLabel w z.1=0 ∧ clearPath h (nextWord w z.1) z.2

noncomputable def pathsFrom (k : ℕ) {m} (w : BW m) :=
  ∑ z : Ranks k m, @ite ℕ (clearPath k w z) (Classical.propDecidable _) 1 0

noncomputable def firstFrom (h : ℕ) {m} (w : BW m) :=
  ∑ z : Ranks (h+1) m, @ite ℕ (firstPath h w z) (Classical.propDecidable _) 1 0

theorem pathsFrom_next (k : ℕ) {m} (w : BW m) : pathsFrom (k+1) w=
    ∑ r : Fin (m+1), if rowLabel w r=0 then 0 else pathsFrom k (nextWord w r) := by
  classical
  change (∑ z : Fin (m+1) × Ranks k (m+1), if clearPath (k+1) w z then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  by_cases e:rowLabel w r=0 <;> simp [clearPath,e,pathsFrom]

theorem firstFrom_next (h : ℕ) {m} (w : BW m) : firstFrom h w=
    ∑ r : Fin (m+1), if rowLabel w r=0 then pathsFrom h (nextWord w r) else 0 := by
  classical
  change (∑ z : Fin (m+1) × Ranks h (m+1), if firstPath h w z then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  by_cases e:rowLabel w r=0 <;> simp [firstPath,e,pathsFrom]

private lemma sum_step_subtype {m} (s : Shape m) (f : Shape (m+1)→ℕ) :
    (∑ t : {t : Shape (m+1) // Step s t}, f t.val) =
    ∑ t : Shape (m+1), if Step s t then f t else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype _ (by intro t;simp) _).symm

theorem pathsFrom_shape (k : ℕ) {m} (s : Shape m) :
    (∑ w : Fiber s, pathsFrom k w.val)=pathCount k s := by
  classical
  induction k generalizing m with
  | zero =>
    have e (w : BW m) : pathsFrom 0 w=1 := by
      change (∑ z : Unit, if clearPath 0 w z then 1 else 0)=1
      simp [clearPath]
    simp [e,pathCount,dim]
  | succ k ih =>
    let e:=advanceEquiv s
    let f (x : Above s) := if x.1.val=top s then 0 else pathsFrom k x.2.val
    have term (p : Fiber s) (r : Fin (m+1)) :
        (if rowLabel p.val r=0 then 0 else pathsFrom k (nextWord p.val r))=f (e (p,r)) := by
      dsimp only [e,f]
      simp only [label_top,advance_next]
    have sum:=e.sum_comp f
    rw [Fintype.sum_prod_type,Fintype.sum_sigma] at sum
    simp only [pathsFrom_next,term]
    apply sum.trans
    have inner (t : {t : Shape (m+1) // Step s t}) :
        (∑ p : Fiber t.val, f ⟨t,p⟩)=(if t.val=top s then 0 else pathCount k t.val) := by
      by_cases et:t.val=top s <;> simp [f,et,ih]
    simp only [inner,pathCount]
    rw [sum_step_subtype s (fun t => if t=top s then 0 else pathCount k t)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases st:Step s t <;> by_cases et:t=top s <;> simp [st,et]

theorem firstFrom_shape (h : ℕ) {m} (s : Shape m) :
    (∑ w : Fiber s, firstFrom h w.val)=pathCount h (top s) := by
  classical
  let e:=advanceEquiv s
  let f (x : Above s) := if x.1.val=top s then pathsFrom h x.2.val else 0
  have term (p : Fiber s) (r : Fin (m+1)) :
      (if rowLabel p.val r=0 then pathsFrom h (nextWord p.val r) else 0)=f (e (p,r)) := by
    dsimp only [e,f]
    simp only [label_top,advance_next]
  have sum:=e.sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_sigma] at sum
  simp only [firstFrom_next,term]
  apply sum.trans
  have inner (t : {t : Shape (m+1) // Step s t}) :
      (∑ p : Fiber t.val, f ⟨t,p⟩)=(if t.val=top s then pathCount h t.val else 0) := by
    by_cases et:t.val=top s <;> simp [f,et,pathsFrom_shape]
  simp only [inner]
  rw [sum_step_subtype s (fun t => if t=top s then pathCount h t else 0)]
  rw [Finset.sum_eq_single (top s)]
  · simp [step_top]
  · intro t _ ht
    simp [ht]
  · simp

end RankWord

namespace RankWord
open scoped BigOperators

/-- The two strips use independent insertion ranks. Inversion sends the
prefix-by-value strip to an ordinary prefix-by-position strip. -/
theorem sum_path_product (m k h : ℕ) :
    (∑ π : Equiv.Perm (Fin m), pathsFrom k (permTable π).val.1*
      firstFrom h (permTable π.symm).val.1)=pivotCount m k h := by
  have inv (π : Equiv.Perm (Fin m)) : (permTable π.symm).val.1=(permTable π).val.2 :=
    Subtype.ext (congrArg Prod.fst (Diagram.inverse_table π))
  simp only [inv,pair_sum,pathsFrom_shape,firstFrom_shape,pivotCount]

theorem rank_triples_count (m k h : ℕ) :
    (∑ π : Equiv.Perm (Fin m), ∑ l : Ranks k m, ∑ r : Ranks (h+1) m,
      @ite ℕ (clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r)
        (Classical.propDecidable _) 1 0) = pivotCount m k h := by
  classical
  rw [←sum_path_product]
  apply Finset.sum_congr rfl
  intro π _
  unfold pathsFrom firstFrom
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  by_cases a:clearPath k (permTable π).val.1 l <;>
    by_cases b:firstPath h (permTable π.symm).val.1 r <;> simp [a,b]

end RankWord

namespace GeometricCut
open OMA.S_mo_510614 RankWord

/-- An order-preserving relabeling of both axes, covering exactly the
points of the target rectangle, preserves its longest-chain length. -/
theorem width_iso {m n : ℕ} (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (a b A B : ℕ) (p v : Fin m → Fin n) (hp : StrictMono p) (hv : StrictMono v)
    (eqn : ∀ i, σ (p i)=v (π i))
    (fits : ∀ i, (i.val<a ∧ (π i).val<b) ↔ ((p i).val<A ∧ (σ (p i)).val<B))
    (cover : ∀ j : Fin n, j.val<A → (σ j).val<B → ∃ i, p i=j) :
    width π a b=width σ A B := by
  classical
  let e : Fin m ↪ Fin n:=⟨p,hp.injective⟩
  apply le_antisymm
  · obtain ⟨S,inc,box,sz⟩:=attained π a b
    have inc' : IsInc σ (S.map e) := by
      intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hj
      change σ (p x)<σ (p y)
      rw [eqn,eqn]
      exact hv (inc _ hx _ hy (hp.lt_iff_lt.mp hij))
    have box' : InBox σ A B (S.map e) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hi
      exact (fits x).mp (box x hx)
    have h:=le_width inc' box'
    rwa [Finset.card_map,sz] at h
  · obtain ⟨T,inc,box,sz⟩:=attained σ A B
    let S:=Finset.univ.filter (fun i : Fin m => p i∈T)
    have mem (i : Fin m) : i∈S ↔ p i∈T := by simp [S]
    have img : S.map e=T := by
      ext j
      constructor
      · rintro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hj
        exact (mem i).mp hi
      · intro hj
        obtain ⟨i,he⟩:=cover j (box j hj).1 (box j hj).2
        exact Finset.mem_map.mpr ⟨i,(mem i).mpr (he.symm ▸ hj),he⟩
    have inc' : IsInc π S := by
      intro i hi j hj hij
      have h:=inc _ ((mem i).mp hi) _ ((mem j).mp hj) (hp hij)
      rw [eqn,eqn] at h
      exact hv.lt_iff_lt.mp h
    have box' : InBox π a b S := fun i hi => (fits i).mpr (box _ ((mem i).mp hi))
    have size:=congrArg Finset.card img
    rw [Finset.card_map,sz] at size
    exact size ▸ le_width inc' box'

/-- The first m positions of σ have exactly the same order as π. -/
def PrefixPattern {m n} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)) :=
  ∃ h : m ≤ n, ∃ v : Fin m→Fin n, StrictMono v ∧ ∀ i, σ (Fin.castLE h i)=v (π i)

theorem prefix_self {n} (π : Equiv.Perm (Fin n)) : PrefixPattern π π :=
  ⟨le_rfl,id,strictMono_id,fun _ => rfl⟩

theorem prefix_width {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)} (pat : PrefixPattern σ π) :
    width σ m n=lis π := by
  obtain ⟨h,v,hv,he⟩:=pat
  rw [←width_full π]
  symm
  apply width_iso π σ m m m n (Fin.castLE h) v (fun _ _ hij => hij) hv he
  · intro i
    exact ⟨fun _ => ⟨i.isLt,(σ _).isLt⟩,fun _ => ⟨i.isLt,(π i).isLt⟩⟩
  · intro j hj _
    exact ⟨⟨j.val,hj⟩,rfl⟩

/-- Existing prefix patterns survive adding a new last position. -/
theorem prefix_append {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (r : Fin (n+1)) : PrefixPattern (appendRank σ r) π := by
  obtain ⟨h,v,hv,he⟩:=pat
  let h' : m ≤ n+1 := Nat.le_succ_of_le h
  refine ⟨h',r.succAbove ∘ v,(Fin.strictMono_succAbove r).comp hv,?_⟩
  intro i
  change appendRank σ r (Fin.castLE h i).castSucc=r.succAbove (v (π i))
  rw [append_cast,he]

/-- Insert a last value at position r. -/
noncomputable def appendCol {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :=
  (appendRank π.symm r).symm

@[simp] theorem appendCol_at {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    appendCol π r r=Fin.last n := by
  apply (appendRank π.symm r).injective
  rw [append_last]
  exact (appendRank π.symm r).apply_symm_apply _

@[simp] theorem appendCol_old {n} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    appendCol π r (r.succAbove i)=(π i).castSucc := by
  apply (appendRank π.symm r).injective
  rw [append_cast,π.symm_apply_apply]
  exact (appendRank π.symm r).apply_symm_apply _

theorem lift_rank {m n} (h : m ≤ n) (r : Fin (m+1)) (i : Fin m) :
    Fin.castLE (Nat.succ_le_succ h) (r.succAbove i)=
      (Fin.castLE (Nat.succ_le_succ h) r).succAbove (Fin.castLE h i) := by
  apply Fin.ext
  change (r.succAbove i).val=_
  rw [succAbove_val,succAbove_val]
  rfl

private def extendMap {m n} (v : Fin m→Fin n) : Fin (m+1)→Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (v i).castSucc)

private theorem extendMap_mono {m n} (v : Fin m→Fin n) (hv : StrictMono v) : StrictMono (extendMap v) := by
  intro i j
  induction i using Fin.lastCases with
  | last => intro h;exact (not_lt_of_ge (Fin.le_last j) h).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => intro _;simp [extendMap,Fin.castSucc_lt_last]
    | cast j =>
      intro h
      simp only [extendMap,Fin.lastCases_castSucc,Fin.castSucc_lt_castSucc_iff]
      exact hv h

theorem prefix_col {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (r : Fin (m+1)) (h : m ≤ n) :
    PrefixPattern (appendCol σ (Fin.castLE (Nat.succ_le_succ h) r)) (appendCol π r) := by
  obtain ⟨_,v,hv,he⟩:=pat
  let H:=Nat.succ_le_succ h
  refine ⟨H,extendMap v,extendMap_mono _ hv,?_⟩
  intro i
  induction i using Fin.succAboveCases r with
  | x => simp [appendCol_at,extendMap]
  | p i =>
    rw [lift_rank h r i,appendCol_old,appendCol_old,he]
    simp [extendMap]

theorem corner_col {n a b} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (hb : b ≤ n) :
    EmptyCorner (appendCol π r) (a+1) b ↔ r.val ≤ a ∧ EmptyCorner π a b := by
  constructor
  · intro h
    have ra : r.val ≤ a := by
      by_contra hbad
      have er:=h r (by omega)
      rw [appendCol_at] at er
      change n<b at er
      omega
    refine ⟨ra,?_⟩
    intro i hi
    have e:r.succAbove i=i.succ:=Fin.succAbove_of_le_castSucc _ _ (by change r.val ≤ i.val;omega)
    have l : a+1 ≤ (r.succAbove i).val := by rw [e];exact Nat.succ_le_succ hi
    simpa only [appendCol_old,Fin.val_castSucc] using h _ l
  · rintro ⟨ra,old⟩ i hi
    induction i using Fin.succAboveCases r with
    | x => omega
    | p i =>
      rw [appendCol_old,Fin.val_castSucc]
      apply old
      rw [succAbove_val] at hi
      dsimp [raiseAt] at hi
      split at hi <;> omega

theorem box_col {n a b} (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (ra : r.val ≤ a) (hb : b ≤ n) :
    width (appendCol π r) (a+1) b=width π a b := by
  symm
  apply width_iso π (appendCol π r) a b (a+1) b r.succAbove Fin.castSucc
    (Fin.strictMono_succAbove _) (fun _ _ h => h) (appendCol_old π r)
  · intro i
    rw [appendCol_old,Fin.val_castSucc,succAbove_val]
    dsimp [raiseAt]
    split_ifs <;> omega
  · intro j hj hv
    induction j using Fin.succAboveCases r with
    | x => rw [appendCol_at] at hv;change n<b at hv;omega
    | p i => exact ⟨i,rfl⟩

end GeometricCut

namespace GeometricCut
open RankWord

/-- Number of positions after k consecutive insertions. The recursion
keeps the type of the remaining permutation unchanged at each step. -/
def total : ℕ → ℕ → ℕ
  | 0,m => m
  | k+1,m => total k (m+1)

theorem total_eq (k m : ℕ) : total k m=m+k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [total,ih];omega

theorem total_ge (k m : ℕ) : m ≤ total k m := by rw [total_eq];omega

noncomputable def rowsRun : (k : ℕ) → {m : ℕ} → Equiv.Perm (Fin m) → Ranks k m → Equiv.Perm (Fin (total k m))
  | 0,_,π,_ => π
  | k+1,_,π,z => rowsRun k (appendRank π z.1) z.2

noncomputable def colsRun : (j : ℕ) → {a n : ℕ} → a ≤ n → Equiv.Perm (Fin n) →
    Ranks j a → Equiv.Perm (Fin (total j n))
  | 0,_,_,_,π,_ => π
  | j+1,_,_,ha,π,z => colsRun j (Nat.succ_le_succ ha)
      (appendCol π (Fin.castLE (Nat.succ_le_succ ha) z.1)) z.2

theorem rows_inj (k m : ℕ) : Function.Injective
    (fun z : Equiv.Perm (Fin m) × Ranks k m => rowsRun k z.1 z.2) := by
  induction k generalizing m with
  | zero => rintro ⟨p,⟨⟩⟩ ⟨q,⟨⟩⟩ h;exact Prod.ext h rfl
  | succ k ih =>
    rintro ⟨p,⟨r,u⟩⟩ ⟨q,⟨s,v⟩⟩ h
    have e : (appendRank p r,u)=(appendRank q s,v) := ih (m+1) h
    obtain ⟨pq,rs⟩:=append_inj (congrArg Prod.fst e)
    have tail : u=v := (Prod.mk.inj e).2
    exact Prod.ext pq (Prod.ext rs tail)

theorem rows_surj (k m : ℕ) : Function.Surjective
    (fun z : Equiv.Perm (Fin m) × Ranks k m => rowsRun k z.1 z.2) := by
  induction k generalizing m with
  | zero => intro π;exact ⟨(π,()),rfl⟩
  | succ k ih =>
    intro π
    obtain ⟨⟨σ,v⟩,eqn⟩:=ih (m+1) π
    obtain ⟨⟨ρ,r⟩,he⟩:=(appendEquiv m).surjective σ
    refine ⟨(ρ,(r,v)),?_⟩
    change appendRank ρ r=σ at he
    change rowsRun k (appendRank ρ r) v=π
    rw [he]
    exact eqn

theorem col_inj {n} {π σ : Equiv.Perm (Fin n)} {r s : Fin (n+1)} (h : appendCol π r=appendCol σ s) :
    π=σ ∧ r=s := by
  have e : appendRank π.symm r=appendRank σ.symm s := congrArg Equiv.symm h
  obtain ⟨hp,hr⟩:=append_inj e
  exact ⟨congrArg Equiv.symm hp,hr⟩

theorem col_surj {n} (τ : Equiv.Perm (Fin (n+1))) :
    ∃ (π : Equiv.Perm (Fin n)) (r : Fin (n+1)), appendCol π r=τ := by
  obtain ⟨⟨p,r⟩,h⟩:=(appendEquiv n).surjective τ.symm
  exact ⟨p.symm,r,congrArg Equiv.symm h⟩

theorem cols_inj (j a n : ℕ) (ha : a ≤ n) : Function.Injective
    (fun z : Equiv.Perm (Fin n) × Ranks j a => colsRun j ha z.1 z.2) := by
  induction j generalizing a n with
  | zero => rintro ⟨p,⟨⟩⟩ ⟨q,⟨⟩⟩ h;exact Prod.ext h rfl
  | succ j ih =>
    rintro ⟨p,⟨r,u⟩⟩ ⟨q,⟨s,v⟩⟩ h
    let H:=Nat.succ_le_succ ha
    have e : (appendCol p (Fin.castLE H r),u)=(appendCol q (Fin.castLE H s),v) := ih _ _ H h
    obtain ⟨pq,rs⟩:=col_inj (congrArg Prod.fst e)
    have eqr : r=s := Fin.ext (congrArg (fun v : Fin (n+1) => v.val) rs)
    have tail : u=v := (Prod.mk.inj e).2
    exact Prod.ext pq (Prod.ext eqr tail)

theorem cols_corner (j : ℕ) {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) (π : Equiv.Perm (Fin n))
    (z : Ranks j a) (base : EmptyCorner π a b) :
    EmptyCorner (colsRun j ha π z) (total j a) b := by
  induction j generalizing a n with
  | zero => exact base
  | succ j ih =>
    apply ih (Nat.succ_le_succ ha) (Nat.le_succ_of_le hb)
    apply (corner_col _ _ hb).mpr
    exact ⟨Nat.le_of_lt_succ z.1.isLt,base⟩

theorem cols_decode (j : ℕ) {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (τ : Equiv.Perm (Fin (total j n))) (blank : EmptyCorner τ (total j a) b) :
    ∃ (π : Equiv.Perm (Fin n)) (z : Ranks j a), colsRun j ha π z=τ ∧ EmptyCorner π a b := by
  induction j generalizing a n with
  | zero => exact ⟨τ,(),rfl,blank⟩
  | succ j ih =>
    let H:=Nat.succ_le_succ ha
    obtain ⟨σ,u,he,c⟩:=ih H (Nat.le_succ_of_le hb) τ blank
    obtain ⟨π,r,eqn⟩:=col_surj σ
    rw [←eqn] at c he
    obtain ⟨hr,old⟩:=(corner_col π r hb).mp c
    let s : Fin (a+1):=⟨r.val,Nat.lt_succ_of_le hr⟩
    have same : Fin.castLE H s=r := Fin.ext rfl
    refine ⟨π,(s,u),?_,old⟩
    change colsRun j H (appendCol π (Fin.castLE H s)) u=τ
    rw [same]
    exact he

abbrev Triples (m k j : ℕ) := (Equiv.Perm (Fin m) × Ranks k m) × Ranks j m
abbrev Corners (n a b : ℕ) := {π : Equiv.Perm (Fin n) // EmptyCorner π a b}

noncomputable instance cornerFinite (n a b : ℕ) : Fintype (Corners n a b) := by
  classical
  unfold Corners
  infer_instance

noncomputable def assemble (m k j : ℕ) (z : Triples m k j) :
    Corners (total j (total k m)) (total j m) (total k m) :=
  let p:=rowsRun k z.1.1 z.1.2
  ⟨colsRun j (total_ge k m) p z.2,cols_corner j (total_ge k m) le_rfl p z.2 (fun i _ => (p i).isLt)⟩

noncomputable def assemblyEquiv (m k j : ℕ) :
    Triples m k j ≃ Corners (total j (total k m)) (total j m) (total k m) :=
  Equiv.ofBijective (assemble m k j) ⟨by
    rintro ⟨⟨p,l⟩,r⟩ ⟨⟨q,u⟩,v⟩ h
    have e : (rowsRun k p l,r)=(rowsRun k q u,v) :=
      cols_inj j m _ (total_ge k m) (congrArg Subtype.val h)
    have tail : r=v := (Prod.mk.inj e).2
    exact Prod.ext (rows_inj k m (congrArg Prod.fst e)) tail,by
    rintro ⟨τ,blank⟩
    obtain ⟨α,r,he,_⟩:=cols_decode j (total_ge k m) le_rfl τ blank
    obtain ⟨⟨π,l⟩,hl⟩:=rows_surj k m α
    refine ⟨((π,l),r),Subtype.ext ?_⟩
    change colsRun j (total_ge k m) (rowsRun k π l) r=τ
    change rowsRun k π l=α at hl
    rw [hl,he]⟩

end GeometricCut

namespace GeometricCut
open OMA.S_mo_510614 RankWord

theorem lis_inverse {n} (π : Equiv.Perm (Fin n)) : lis π.symm=lis π := by
  have eqn : (raw (permWord π.symm)).1=(raw (permWord π)).2 := congrArg Prod.fst (Diagram.inverse_table π)
  rw [←permWord_row π.symm,←permWord_row π,eqn]
  exact ((raw_valid (permWord π)).2.2.2.2 0).symm

theorem state_append {m} (π : Equiv.Perm (Fin m)) (r : Fin (m+1)) :
    (permTable (appendRank π r)).val.1=nextWord (permTable π).val.1 r := by
  rw [table_append]
  rfl

theorem lis_append {m} (π : Equiv.Perm (Fin m)) (r : Fin (m+1)) :
    lis (appendRank π r)=lis π+(if rowLabel (permTable π).val.1 r=0 then 1 else 0) := by
  let w:=(permTable π).val.1
  have e:=(insert_spec w.val r.val (w.property.1.symm ▸ Nat.le_of_lt_succ r.isLt)).counts 0
  have old : w.val.count 0=lis π := permWord_row π
  have new : (permTable (appendRank π r)).val.1.val.count 0=lis (appendRank π r) := permWord_row _
  rw [state_append] at new
  change (RankWord.insert w.val r.val).1.count 0=_ at new
  rw [←new,e,old]
  change lis π+(if 0=rowLabel w r then 1 else 0)=lis π+(if rowLabel w r=0 then 1 else 0)
  by_cases h:rowLabel w r=0
  · simp [h]
  · simp [h,Ne.symm h]

theorem rows_mono (k : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks k m) :
    lis π ≤ lis (rowsRun k π z) := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans _ (ih (appendRank π z.1) z.2)
    rw [lis_append]
    omega

theorem clear_iff (k : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks k m) :
    clearPath k (permTable π).val.1 z ↔ lis (rowsRun k π z)=lis π := by
  induction k generalizing m with
  | zero => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | succ k ih =>
    let π':=appendRank π z.1
    have low:=rows_mono k π' z.2
    have base:=lis_append π z.1
    change lis π'= _ at base
    change (rowLabel (permTable π).val.1 z.1≠0 ∧ clearPath k _ z.2) ↔ lis (rowsRun k π' z.2)=lis π
    rw [←state_append π z.1,ih π' z.2]
    by_cases he:rowLabel (permTable π).val.1 z.1=0 <;> simp only [he,if_true,if_false] at base ⊢ <;> omega

theorem first_iff (h : ℕ) {m} (π : Equiv.Perm (Fin m)) (z : Ranks (h+1) m) :
    firstPath h (permTable π).val.1 z ↔ lis (appendRank π z.1)=lis π+1 ∧
      lis (rowsRun (h+1) π z)=lis (appendRank π z.1) := by
  rw [firstPath,←state_append π z.1,clear_iff]
  have mid : rowLabel (permTable π).val.1 z.1=0 ↔ lis (appendRank π z.1)=lis π+1 := by
    rw [lis_append]
    by_cases he:rowLabel (permTable π).val.1 z.1=0 <;> simp [he]
  exact and_congr mid Iff.rfl

theorem prefix_rows (k : ℕ) {m n} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (z : Ranks k n) : PrefixPattern (rowsRun k σ z) π := by
  induction k generalizing n with
  | zero => exact pat
  | succ k ih => exact ih (prefix_append pat z.1) z.2

theorem prefix_cols (j : ℕ) {m n} (ha : m ≤ n) {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    (pat : PrefixPattern σ π) (z : Ranks j m) :
    PrefixPattern (colsRun j ha σ z) (rowsRun j π.symm z).symm := by
  induction j generalizing m n with
  | zero => exact pat
  | succ j ih => exact ih (Nat.succ_le_succ ha) (prefix_col pat z.1 ha) z.2

theorem box_cols (j : ℕ) {a n x b} (ha : a ≤ n) (ax : a ≤ x) (hb : b ≤ n)
    (π : Equiv.Perm (Fin n)) (z : Ranks j a) :
    width (colsRun j ha π z) (total j x) b=width π x b := by
  induction j generalizing a n x with
  | zero => rfl
  | succ j ih =>
    let H:=Nat.succ_le_succ ha
    let r:=Fin.castLE H z.1
    change width (colsRun j H (appendCol π r) z.2) (total j (x+1)) b=_
    rw [ih H (Nat.succ_le_succ ax) (Nat.le_succ_of_le hb)]
    exact box_col π r ((Nat.le_of_lt_succ z.1.isLt).trans ax) hb

theorem assembled_pivot (m k h : ℕ) (π : Equiv.Perm (Fin m)) (l : Ranks k m) (r : Ranks (h+1) m) :
    Pivot (assemble m k (h+1) ((π,l),r)).val (total (h+1) m) (total k m) ↔
      clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r := by
  let B:=total k m
  let H:m ≤ B:=total_ge k m
  let α:=rowsRun k π l
  let τ:=colsRun (h+1) H α r
  let A:=total (h+1) m
  let N:=total (h+1) B
  have pat : PrefixPattern α π := prefix_rows k (prefix_self π) l
  have core : width τ A B=lis π := (box_cols (h+1) H (le_refl m) (le_refl B) α r).trans (prefix_width pat)
  have low : width τ N B=lis α := (box_cols (h+1) H H (le_refl B) α r).trans (width_full α)
  have full : width τ A N=lis (rowsRun (h+1) π.symm r) :=
    (prefix_width (prefix_cols (h+1) H pat r)).trans (lis_inverse _)
  let H':=Nat.succ_le_succ H
  let α':=appendCol α (Fin.castLE H' r.1)
  have mid : width τ A (B+1)=lis (appendRank π.symm r.1) := by
    change width (colsRun h H' α' r.2) (total h (m+1)) (B+1)=_
    rw [box_cols h H' (le_refl _) (le_refl (B+1))]
    exact (prefix_width (prefix_col pat r.1 H)).trans (lis_inverse _)
  have blank : EmptyCorner τ A B := (assemble m k (h+1) ((π,l),r)).property
  change (EmptyCorner τ A B ∧ width τ A (B+1)=width τ A B+1 ∧ width τ A N=width τ A (B+1) ∧
    width τ N B=width τ A B) ↔ _
  rw [core,low,full,mid,clear_iff,first_iff,lis_inverse π]
  change (_ ∧ _ ∧ _ ∧ lis α=lis π) ↔ (lis α=lis π ∧ _ ∧ _)
  tauto

end GeometricCut

namespace GeometricCut
open RankWord
open scoped BigOperators

private theorem sum_corners (n a b : ℕ) :
    cellCount n a b=∑ τ : Corners n a b,
      @ite ℕ (Pivot τ.val a b) (Classical.propDecidable _) 1 0 := by
  classical
  let I (π : Equiv.Perm (Fin n)) := if Pivot π a b then (1:ℕ) else 0
  have start : cellCount n a b=∑ π, I π := by simp [cellCount,I,Finset.sum_boole]
  rw [start]
  have term (π : Equiv.Perm (Fin n)) : I π=(if EmptyCorner π a b then I π else 0) := by
    by_cases h:EmptyCorner π a b
    · simp [h]
    · simp [h,I,show ¬Pivot π a b from fun p => h p.1]
  calc
    _ = ∑ π, if EmptyCorner π a b then I π else 0 := Finset.sum_congr rfl (fun π _ => term π)
    _ = _ := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro π;simp) I

theorem single_pivot_count : cellFormula := by
  classical
  intro m k h
  let j:=h+1
  let n:=total j (total k m)
  let a:=total j m
  let b:=total k m
  let f (τ : Corners n a b) := if Pivot τ.val a b then (1:ℕ) else 0
  let e:=assemblyEquiv m k j
  have term (π : Equiv.Perm (Fin m)) (l : Ranks k m) (r : Ranks (h+1) m) :
      f (e ((π,l),r))=
        if clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r then 1 else 0 := by
    let P:=Pivot (assemble m k j ((π,l),r)).val a b
    let Q:=clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r
    have eqn : P ↔ Q := assembled_pivot m k h π l r
    change (if P then 1 else 0)=(if Q then 1 else 0)
    by_cases hp:P
    · simp [hp,eqn.mp hp]
    · simp [hp,mt eqn.mpr hp]
  have equality : cellCount n a b=pivotCount m k h := by
    change cellCount n a b=pivotCount m k h
    rw [sum_corners]
    change (∑ τ : Corners n a b, f τ)=_
    rw [←e.sum_comp f]
    rw [←rank_triples_count m k h]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    by_cases Q:clearPath k (permTable π).val.1 l ∧ firstPath h (permTable π.symm).val.1 r <;>
      simpa only [Q,if_true,if_false] using term π l r
  simpa only [n,a,b,j,total_eq,Nat.add_assoc] using equality

end GeometricCut

end OMA.LISFinitePivot

theorem OMA.solution : OMA.R_mo_510614_R1_H1_R1.H1 :=
  OMA.LISFinitePivot.RankWord.finite_witness
    (OMA.LISFinitePivot.GeometricCut.integer_of_cells OMA.LISFinitePivot.GeometricCut.single_pivot_count)
