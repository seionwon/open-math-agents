import OMAReductions.R_mo_510614_R1

/-!
# Finite pivot decomposition and the first-row growth mean

For the smallest possible starting value of a longest increasing subsequence,
the pointwise survival law follows from two separate inputs. The first is a
finite identity obtained by cutting a permutation at the least terminal value
of a longest prefix subsequence. The second is the one-step mean asymptotic
for the first row of Plancherel growth (Okounkov, see Proposition 2.8 of
Marciniak, Maślanka and Śniady, arXiv:2005.13824).

We construct the transition kernel on pairs of lattice words, prove both
branching rules, and bound the forward and forced-first-row second moments.
A telescoping estimate controls the probability of avoiding a first-row
increment for many steps. The bound is uniform on the required square-root
window. Finally we prove convergence of the pivot sum by dominated convergence.

The two inputs have different content: H1 is an equality of finite
permutation statistics at each size. H2 concerns a single averaged
one-step transition and does not mention the permutation statistic.
-/

namespace OMA.LISPivotLaw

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

end RankWord

/-! The probability that a permutation misses an upper-right rectangle,
and its limit when the two sides are of order sqrt(n). -/
namespace LISPivot
open Real Filter Set MeasureTheory
open scoped Topology BigOperators

noncomputable def scale (n : ℕ) := Real.sqrt n
noncomputable def cut (n : ℕ) (x : ℝ) := ⌊x*scale n⌋₊
noncomputable def gap (n k j : ℕ) : ℝ := ∏ i∈Finset.range j, (1-(k:ℝ)/((n:ℝ)-i))

theorem scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
theorem scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
theorem scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
theorem scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top

theorem cut_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => (cut n x:ℝ)/scale n) atTop (𝓝 x) := by
  have lo : Tendsto (fun n => x-(scale n)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub scale_inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs:=scale_pos (show 0<n by omega)
    have ht:=Nat.lt_floor_add_one (x*scale n)
    change x-(scale n)⁻¹ ≤ (⌊x*scale n⌋₊:ℝ)/scale n
    apply (le_div_iff₀ hs).mpr
    rw [sub_mul,inv_mul_cancel₀ hs.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs:=scale_pos (show 0<n by omega)
    exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hx hs.le))

theorem next_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => ((cut n x+1:ℕ):ℝ)/scale n) atTop (𝓝 x) := by
  simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using (cut_limit hx).add scale_inv

theorem cast_fraction {a : ℕ→ℕ} {z : ℝ}
    (ha : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 z)) :
    Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have he := ha.mul scale_inv
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [←scale_sq n]
  ring

lemma gap_nonneg {n k j : ℕ} (ha : k+j ≤ n) : 0 ≤ gap n k j := by
  apply Finset.prod_nonneg
  intro i hi
  have h := Finset.mem_range.mp hi
  have hh : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
  have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
  exact sub_nonneg.mpr ((div_le_one hp).mpr hh)

theorem gap_upper {n k j : ℕ} (hn : 0<n) (ha : k+j ≤ n) :
    gap n k j ≤ exp (-(j:ℝ)*k/n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  calc
    _ ≤ ∏ _i∈Finset.range j, exp (-(k:ℝ)/n) := by
      apply Finset.prod_le_prod
      · intro i hi
        have h:=Finset.mem_range.mp hi
        have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
        have hk : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
        exact sub_nonneg.mpr ((div_le_one hp).mpr hk)
      · intro i hi
        have h:=Finset.mem_range.mp hi
        have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
        have hh:=div_le_div_of_nonneg_left (show (0:ℝ) ≤ k by positivity) hp
          (sub_le_self (n:ℝ) (Nat.cast_nonneg i))
        calc
          _ ≤ -((k:ℝ)/n)+1 := by linarith
          _ ≤ exp (-((k:ℝ)/n)) := Real.add_one_le_exp _
          _ = _ := by rw [neg_div]
    _ = _ := by
      rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
      congr 1
      ring

theorem gap_lower {n k j : ℕ} (ha : k+j<n) :
    exp (-(j:ℝ)*k/((n:ℝ)-j-k)) ≤ gap n k j := by
  have hm : (0:ℝ)<(n:ℝ)-j-k := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-j-k by omega)
  calc
    _ = ∏ _i∈Finset.range j, exp (-(k:ℝ)/((n:ℝ)-j-k)) := by
      rw [Finset.prod_const,Finset.card_range,←Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
      intro i hi
      have h:=Finset.mem_range.mp hi
      have hle : (i:ℝ) ≤ j := by exact_mod_cast h.le
      have hp : (0:ℝ)<(n:ℝ)-i-k := by linarith
      have hk : (0:ℝ) ≤ k := by positivity
      have hd : (0:ℝ)<(n:ℝ)-i := by linarith
      have hz : 0<1-(k:ℝ)/((n:ℝ)-i) := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
      apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log hz)
      have hl:=Real.one_sub_inv_le_log_of_pos hz
      have hr : 1-(1-(k:ℝ)/((n:ℝ)-i))⁻¹ = -(k:ℝ)/((n:ℝ)-i-k) := by
        field_simp [hd.ne',hp.ne',hz.ne']
        ring
      rw [hr] at hl
      have hfrac:=div_le_div_of_nonneg_left hk hm (show (n:ℝ)-j-k ≤ (n:ℝ)-i-k by linarith)
      rw [neg_div] at hl ⊢
      exact (neg_le_neg hfrac).trans hl

theorem gap_limit {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun n => gap n (cut n t) (cut n s+1)) atTop (𝓝 (exp (-s*t))) := by
  let k := fun n => cut n t
  let j := fun n => cut n s+1
  have kt : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 t) := cut_limit ht
  have jt : Tendsto (fun n => (j n:ℝ)/scale n) atTop (𝓝 s) := next_limit hs
  have k0:=cast_fraction kt
  have j0:=cast_fraction jt
  have den : Tendsto (fun n => 1-((j n:ℝ)/(n:ℝ)+(k n:ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (j0.add k0)
  have live : ∀ᶠ n in atTop, k n+j n<n := by
    filter_upwards [eventually_ge_atTop 1,den.eventually_const_lt zero_lt_one] with n hn hden
    have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    change 0<1-((j n:ℝ)/n+(k n:ℝ)/n) at hden
    rw [←add_div] at hden
    have hsum := (div_lt_one hpos).mp (show ((j n:ℝ)+k n)/n<1 by linarith)
    exact_mod_cast (show (k n:ℝ)+j n<n by linarith)
  have up : Tendsto (fun n => -(j n:ℝ)*k n/n) atTop (𝓝 (-s*t)) := by
    apply (jt.neg.mul kt).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←scale_sq n]
    ring
  have lo : Tendsto (fun n => -(j n:ℝ)*k n/((n:ℝ)-j n-k n)) atTop (𝓝 (-s*t)) := by
    have a := up.div den one_ne_zero
    rw [div_one] at a
    apply a.congr'
    filter_upwards [eventually_ge_atTop 1,live] with n hn ha
    have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have dm : (n:ℝ)-j n-k n ≠0 := by exact_mod_cast (show (n:ℤ)-j n-k n≠0 by omega)
    change (-(j n:ℝ)*k n/n)/(1-((j n:ℝ)/n+(k n:ℝ)/n)) = _
    have hr : 1-((j n:ℝ)/n+(k n:ℝ)/n)=((n:ℝ)-j n-k n)/n := by
      field_simp [nz]
      ring
    rw [hr]
    field_simp [nz,dm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (Real.continuous_exp.continuousAt.tendsto.comp lo) (Real.continuous_exp.continuousAt.tendsto.comp up)
    (live.mono (fun _ h => gap_lower h)) (live.mono (fun _ h => gap_upper (by omega) h.le))

end LISPivot

namespace LISPivot
open Real Filter Set MeasureTheory
open scoped Topology BigOperators

noncomputable def mass (a : ℕ→ℕ→ℕ→ℝ) (n k h : ℕ) :=
  if k+h+1 ≤ n then gap n k (h+1) * a (n-k-h-1) k h else 0

noncomputable def cell (n h : ℕ) : Set ℝ := Ico ((h:ℝ)/scale n) (((h:ℝ)+1)/scale n)
noncomputable def strip (a : ℕ→ℕ→ℕ→ℝ) (n k : ℕ) (s : ℝ) :=
  ∑ h∈Finset.range n, (cell n h).indicator (fun _ => scale n*mass a n k h) s

theorem step_meas (a) (n k) : Measurable (strip a n k) :=
  Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)

theorem strip_neg (a) {n k} {s : ℝ} (hs : s<0) : strip a n k s=0 := by
  apply Finset.sum_eq_zero
  intro h _
  apply indicator_of_notMem
  intro hm
  exact (not_lt_of_ge hm.1 (hs.trans_le (div_nonneg (Nat.cast_nonneg h) (scale_nonneg n))))

theorem cell_iff {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) (h : ℕ) :
    s∈cell n h ↔ cut n s=h := by
  have hn':=scale_pos hn
  change (h:ℝ)/scale n ≤ s ∧ s<((h:ℝ)+1)/scale n ↔ ⌊s*scale n⌋₊=h
  rw [Nat.floor_eq_iff (mul_nonneg hs hn'.le),div_le_iff₀ hn',lt_div_iff₀ hn']

theorem strip_nonneg_arg (a) {n k} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) :
    strip a n k s=scale n*mass a n k (cut n s) := by
  classical
  by_cases ha : cut n s<n
  · unfold strip
    rw [Finset.sum_eq_single (cut n s)]
    · exact indicator_of_mem ((cell_iff hn hs _).mpr rfl) _
    · intro h hh hne
      exact indicator_of_notMem (fun hc => hne ((cell_iff hn hs _).mp hc).symm) _
    · simp [ha]
  · have hdead : ¬k+cut n s+1 ≤ n := by omega
    rw [mass,if_neg hdead,mul_zero]
    apply Finset.sum_eq_zero
    intro h hh
    have hlt := Finset.mem_range.mp hh
    exact indicator_of_notMem (fun hc => ha ((cell_iff hn hs _).mp hc ▸ hlt)) _

theorem integral_strip (a) {n : ℕ} (hn : 0<n) (k : ℕ) :
    (∫ s : ℝ, strip a n k s) = ∑ h∈Finset.range n, mass a n k h := by
  have hs:=scale_pos hn
  unfold strip
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro h _
    unfold cell
    rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,smul_eq_mul]
    have hdiff : ((h:ℝ)+1)/scale n-(h:ℝ)/scale n=1/scale n := by ring
    rw [hdiff,max_eq_left (by positivity)]
    field_simp
  · intro h _
    exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

theorem eventually_live {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n : ℕ in atTop, cut n t+cut n s+1 ≤ n := by
  have a := (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
  simp only [add_zero] at a
  filter_upwards [eventually_ge_atTop 1,a.eventually_lt_const zero_lt_one] with n hn hh
  change ((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)<1 at hh
  rw [←add_div] at hh
  have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he := (div_lt_one hpos).mp hh
  exact_mod_cast (show (cut n t:ℝ)+(cut n s:ℝ)+1 ≤ n by push_cast at he;linarith)

theorem pointwise {a : ℕ→ℕ→ℕ→ℝ} {t s : ℝ} (ht : 0<t) (hs : 0 ≤ s)
    (ha : Tendsto (fun n => scale n*a (n-cut n t-cut n s-1) (cut n t) (cut n s))
      atTop (𝓝 (exp (-(t+s))))) :
    Tendsto (fun n => strip a n (cut n t) s) atTop (𝓝 (exp (-t)*exp (-(1+t)*s))) := by
  have z := (gap_limit ht.le hs).mul ha
  have e : exp (-s*t)*exp (-(t+s))=exp (-t)*exp (-(1+t)*s) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  rw [e] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1,eventually_live ht.le hs] with n hn hlive
  rw [strip_nonneg_arg a (by omega) hs,mass,if_pos hlive]
  ring

theorem eventual_domination {a : ℕ→ℕ→ℕ→ℝ}
    (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/scale (m+1)) {t : ℝ} (ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
      |strip a n (cut n t) s| ≤ 2*(1+s)*exp (-(t/2)*s) := by
  have kt:=cut_limit ht.le
  filter_upwards [eventually_ge_atTop 1,kt.eventually_const_lt (show t/2<t by linarith),
    (cast_fraction kt).eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n hn hlo hhi
  intro s hs
  let k := cut n t
  let h := cut n s
  let m := n-k-h-1
  have nn : 0<n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast nn
  have sn := scale_pos nn
  have sn1 : 1 ≤ scale n := by
    have e:=scale_sq n
    have v : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have sm := scale_pos (Nat.zero_lt_succ m)
  have sm1 : 1 ≤ scale (m+1) := by
    have e:=scale_sq (m+1)
    push_cast at e
    have z : (0:ℝ) ≤ m := by positivity
    nlinarith
  have kl : (t/2)*scale n ≤ (k:ℝ) := (lt_div_iff₀ sn).mp hlo |>.le
  have kh : (k:ℝ)<(1/4)*(n:ℝ) := (div_lt_iff₀ np).mp hhi
  have below : (h:ℝ) ≤ s*scale n := Nat.floor_le (mul_nonneg hs sn.le)
  have above : s*scale n < (h:ℝ)+1 := Nat.lt_floor_add_one _
  rw [strip_nonneg_arg a nn hs]
  change |scale n * mass a n k h| ≤ _
  by_cases live : k+h+1 ≤ n
  · rw [mass,if_pos live]
    have live' : k+(h+1) ≤ n := by omega
    have wa:=gap_nonneg live'
    have av:=ha m k h
    change |scale n*(gap n k (h+1)*a m k h)| ≤ _
    rw [abs_of_nonneg (mul_nonneg sn.le (mul_nonneg wa av.1))]
    have size : (m:ℝ)+(k:ℝ)+(h:ℝ)+1=(n:ℝ) := by
      exact_mod_cast (show m+k+h+1=n by dsimp [m];omega)
    have cp : scale n*a m k h ≤ 2*(1+s) := by
      by_cases jlow : (h:ℝ)+1 ≤ (n:ℝ)/2
      · have sml : scale n ≤ 2*scale (m+1) := by
          apply (sq_le_sq₀ sn.le (by positivity)).mp
          have hsq:=scale_sq (m+1)
          push_cast at hsq
          rw [scale_sq]
          nlinarith
        calc
          _ ≤ scale n*(1/scale (m+1)) := mul_le_mul_of_nonneg_left av.2 sn.le
          _ ≤ 2 := by rw [mul_one_div];exact (div_le_iff₀ sm).mpr sml
          _ ≤ _ := by linarith
      · have sml : scale n ≤ 2*(1+s) := by
          apply (le_of_mul_le_mul_right _ sn)
          calc
            scale n*scale n = (n:ℝ) := by simpa [pow_two] using scale_sq n
            _ ≤ 2*(1+s)*scale n := by nlinarith
        have al : a m k h ≤ 1 := av.2.trans ((div_le_one sm).mpr sm1)
        exact (mul_le_of_le_one_right sn.le al).trans sml
    have wp : gap n k (h+1) ≤ exp (-(t/2)*s) := by
      apply (gap_upper nn live').trans
      apply Real.exp_le_exp.mpr
      have hz := mul_le_mul above.le kl (mul_nonneg (by linarith) sn.le) (by positivity)
      have bound : (t/2)*s ≤ ((h:ℝ)+1)*k/n := by
        apply (le_div_iff₀ np).mpr
        calc
          _ = (s*scale n)*((t/2)*scale n) := by rw [←scale_sq n];ring
          _ ≤ _ := hz
      push_cast
      simp only [neg_mul,neg_div]
      exact neg_le_neg bound
    calc
      _ = (scale n*a m k h)*gap n k (h+1) := by ring
      _ ≤ _ := mul_le_mul cp wp wa (by positivity)
  · rw [mass,if_neg live,mul_zero,abs_zero]
    positivity

theorem fork_sum_limit {a : ℕ→ℕ→ℕ→ℝ}
    (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/scale (m+1)) {t : ℝ} (ht : 0<t)
    (hlocal : ∀ s : ℝ, 0 ≤ s → Tendsto
      (fun n => scale n*a (n-cut n t-cut n s-1) (cut n t) (cut n s)) atTop (𝓝 (exp (-(t+s))))) :
    Tendsto (fun n => ∑ h∈Finset.range n, mass a n (cut n t) h) atTop (𝓝 (exp (-t)/(1+t))) := by
  let f (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => exp (-t)*exp (-(1+t)*x)) s
  let bound (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => 2*(1+x)*exp (-(t/2)*x)) s
  have ai : IntegrableOn (fun x : ℝ => exp (-(t/2)*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) _
  have bi : IntegrableOn (fun x : ℝ => x*exp (-(t/2)*x)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=t/2)
      (by norm_num) (by norm_num) (by linarith))
  have Ib : Integrable bound := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply ((ai.add bi).const_mul (2:ℝ)).congr
    apply ae_of_all
    intro x
    simp only [Pi.add_apply]
    ring
  have dct : Tendsto (fun n => ∫ x : ℝ, strip a n (cut n t) x) atTop (𝓝 (∫ x : ℝ, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ Ib ?_
    · exact Eventually.of_forall (fun n => (step_meas a n _).aestronglyMeasurable)
    · filter_upwards [eventual_domination ha ht] with n hb
      apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [Real.norm_eq_abs,bound,indicator_of_mem (show s∈Ici 0 from hs)] using hb s hs
      · simp [bound,hs,strip_neg a (lt_of_not_ge hs)]
    · apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [f,indicator_of_mem (show s∈Ici 0 from hs)] using pointwise ht hs (hlocal s hs)
      · simp [f,hs,strip_neg a (lt_of_not_ge hs)]
  have fi : (∫ x : ℝ, f x)=exp (-t)/(1+t) := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_exp_mul_Ioi (by linarith) 0]
    rw [mul_zero,Real.exp_zero,neg_div_neg_eq,mul_one_div]
  rw [fi] at dct
  exact dct.congr' ((eventually_ge_atTop 1).mono (fun n hn => integral_strip a (by omega) _))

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

theorem spike_nonneg {n} (s : Shape n) : 0 ≤ spike s := kernel_nonneg _ _

theorem avoid_bounds (h : ℕ) {n} (s : Shape n) : 0 ≤ avoid h s ∧ avoid h s ≤ 1 := by
  induction h generalizing n with
  | zero => simp [avoid]
  | succ h ih =>
    constructor
    · apply Finset.sum_nonneg
      intro t _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (kernel_nonneg _ _) (ih t).1
    · rw [←kernel_sum s]
      apply Finset.sum_le_sum
      intro t _
      split_ifs
      · exact kernel_nonneg _ _
      · exact mul_le_of_le_one_right (kernel_nonneg _ _) (ih t).2

theorem top_square_sum {n} (f : Shape (n+1)→ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ s : Shape n, f (top s)) ≤ ∑ t : Shape (n+1), f t := by
  let e : Shape n ↪ Shape (n+1) := ⟨top,top_inj⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
    (f:=f) (fun t _ _ => hf t)
  rw [Finset.sum_map] at h
  exact h

theorem spike_sq_point {n} (s : Shape n) :
    mu s*(scale (n+1)*spike s)^2=(dim (top s):ℝ)^2/((n+1).factorial:ℝ) := by
  have hd : (0:ℝ)<dim s := by exact_mod_cast dim_pos s
  rw [spike,kernel,if_pos (step_top s),mu,mul_pow,scale_sq,Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hd.ne',hn]

theorem normalized_second (n : ℕ) :
    avg (fun s : Shape n => (scale (n+1)*spike s)^2) ≤ 1 := by
  unfold avg
  simp only [spike_sq_point]
  have h:=top_square_sum (fun t : Shape (n+1) => mu t) mu_nonneg
  rw [mu_sum] at h
  exact h

theorem avg_nonneg {n} {f : Shape n→ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg f :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (mu_nonneg s) (h s))

theorem avg_mono {n} {f g : Shape n→ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (mu_nonneg s))

theorem avg_const {n} (a : ℝ) : avg (fun _ : Shape n => a)=a := by
  simp [avg,←Finset.sum_mul,mu_sum]

theorem avg_const_mul {n} (a : ℝ) (f : Shape n→ℝ) : avg (fun s => a*f s)=a*avg f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem avg_cs {n} (f g : Shape n→ℝ) :
    avg (fun s => f s*g s)^2 ≤ avg (fun s => f s^2)*avg (fun s => g s^2) := by
  let F s := sqrt (mu s)*f s
  let G s := sqrt (mu s)*g s
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  have p (s) : F s*G s=mu s*(f s*g s) := by
    dsimp [F,G]
    nlinarith only [show (sqrt (mu s))^2 * (f s*g s)=mu s*(f s*g s) by rw [Real.sq_sqrt (mu_nonneg s)]]
  have pf (s) : F s^2=mu s*f s^2 := by rw [show F s=sqrt (mu s)*f s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
  have pg (s) : G s^2=mu s*g s^2 := by rw [show G s=sqrt (mu s)*g s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
  simpa only [p,pf,pg,avg] using cs

theorem avg_sq {n} (f : Shape n→ℝ) : avg f^2 ≤ avg (fun s => f s^2) := by
  simpa only [mul_one,one_pow,avg_const] using avg_cs f (fun _ => 1)

theorem spike_cap (n : ℕ) : avg (@spike n) ≤ 1/scale (n+1) := by
  have hn:=scale_pos (Nat.zero_lt_succ n)
  have a:=(avg_sq (fun s : Shape n => scale (n+1)*spike s)).trans (normalized_second n)
  rw [avg_const_mul] at a
  apply (le_div_iff₀ hn).mpr
  nlinarith

theorem fork_cap (m k h : ℕ) : 0 ≤ fork m k h ∧ fork m k h ≤ 1/scale (m+1) := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mu_nonneg _) (avoid_bounds k s).1) (spike_nonneg _))
      (avoid_bounds h (top s)).1
  · apply le_trans _ (spike_cap m)
    apply Finset.sum_le_sum
    intro s _
    have a0:=mu_nonneg s
    have a1:=avoid_bounds k s
    have a2:=spike_nonneg s
    have a3:=avoid_bounds h (top s)
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg a0 a1.1) a2) a3.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a0 a1.2) a2)

end RankWord

namespace RankWord
open Real Filter Set LISPivot
open scoped Topology BigOperators

noncomputable def avoidKernel {n} (s : Shape n) (t : Shape (n+1)) :=
  if t=top s then 0 else kernel s t

theorem omit_bounds {n} (s : Shape n) (t : Shape (n+1)) :
    0 ≤ avoidKernel s t ∧ avoidKernel s t ≤ kernel s t := by
  by_cases h : t=top s <;> simp [avoidKernel,h,kernel_nonneg]

theorem omit_sum {n} (s : Shape n) : (∑ t, avoidKernel s t)=1-spike s := by
  have he (t : Shape (n+1)) : avoidKernel s t=kernel s t-(if t=top s then spike s else 0) := by
    by_cases ht : t=top s
    · subst t
      simp [avoidKernel,spike]
    · simp [avoidKernel,ht]
  simp only [he,Finset.sum_sub_distrib,kernel_sum]
  simp

theorem avoid_next (h : ℕ) {n} (s : Shape n) :
    avoid (h+1) s=∑ t,avoidKernel s t*avoid h t := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t=top s <;> simp [avoidKernel,ht]

theorem avg_add {n} (f g : Shape n→ℝ) : avg (fun s => f s+g s)=avg f+avg g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub {n} (f g : Shape n→ℝ) : avg (fun s => f s-g s)=avg f-avg g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

theorem abs_avg {n} (f : Shape n→ℝ) : |avg f| ≤ avg (fun s => |f s|) := by
  simpa only [avg,abs_mul,abs_of_nonneg (mu_nonneg _)] using
    (Finset.abs_sum_le_sum_abs (fun s : Shape n => mu s*f s) Finset.univ)

noncomputable def dev (m h : ℕ) (d : ℝ) :=
  avg (fun s : Shape m => |avoid h s-(1-d)^h|)

noncomputable def err (m : ℕ) (d : ℝ) := avg (fun s : Shape m => |spike s-d|)

theorem dev_nonneg (m h d) : 0 ≤ dev m h d := avg_nonneg (fun _ => abs_nonneg _)

theorem dev_next {m h : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    dev m (h+1) d ≤ dev (m+1) h d + err m d := by
  let c:=1-d
  have cp : 0 ≤ c := sub_nonneg.mpr hd'
  have c1 : c ≤ 1 := sub_le_self _ hd
  have ph : 0 ≤ c^h := pow_nonneg cp h
  have p1 : c^h ≤ 1 := pow_le_one₀ cp c1
  have one (s : Shape m) : |avoid (h+1) s-c^(h+1)| ≤
      (∑ t, kernel s t*|avoid h t-c^h|)+|spike s-d| := by
    have e : avoid (h+1) s-c^(h+1) =
        (∑ t,avoidKernel s t*(avoid h t-c^h))+(d-spike s)*c^h := by
      rw [avoid_next,pow_succ]
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,omit_sum]
      dsimp [c]
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul,abs_of_nonneg (omit_bounds s t).1]
      exact mul_le_mul_of_nonneg_right (omit_bounds s t).2 (abs_nonneg _)
    · rw [abs_mul,abs_sub_comm,abs_of_nonneg ph]
      exact mul_le_of_le_one_right (abs_nonneg _) p1
  have a:=avg_mono one
  rw [avg_add,stationarity] at a
  exact a

theorem dev_bound {m h : ℕ} {d E : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : ∀ i : ℕ, i<h → err (m+i) d ≤ E) : dev m h d ≤ (h:ℝ)*E := by
  induction h generalizing m with
  | zero => simp [dev,avoid,avg_const]
  | succ h ih =>
    have hy : dev (m+1) h d ≤ (h:ℝ)*E := ih (fun i hi => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using he (i+1) (by omega))
    have hz : err m d ≤ E := by simpa using he 0 (by omega)
    have he' := (dev_next (m:=m) (h:=h) hd hd').trans (add_le_add hy hz)
    push_cast
    linarith

noncomputable def spikeError (m : ℕ) := avg (fun s : Shape m => |scale (m+1)*spike s-1|)

def FirstMean : Prop := Tendsto (fun m => scale (m+1)*avg (@spike m)) atTop (𝓝 1)

theorem spikeError_sq (m : ℕ) :
    (spikeError m)^2 ≤ 2-2*(scale (m+1)*avg (@spike m)) := by
  have h:=avg_sq (fun s : Shape m => |scale (m+1)*spike s-1|)
  simp only [sq_abs] at h
  have id' (s : Shape m) : (scale (m+1)*spike s-1)^2 =
      (scale (m+1)*spike s)^2-2*(scale (m+1)*spike s)+1 := by ring
  simp only [id',avg_add,avg_sub,avg_const_mul,avg_const] at h
  have h2:=normalized_second m
  change spikeError m^2 ≤ _ at h
  linarith

theorem spikeError_limit (hm : FirstMean) : Tendsto spikeError atTop (𝓝 0) := by
  have hh : Tendsto (fun m => 2-2*(scale (m+1)*avg (@spike m))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (hm.const_mul 2)
  have hs : Tendsto (fun m => (spikeError m)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => sq_nonneg _) spikeError_sq
  have hroot:=Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have e (m : ℕ) : sqrt (spikeError m^2)=spikeError m := Real.sqrt_sq (avg_nonneg (fun _ => abs_nonneg _))
  simpa only [Function.comp_def,Real.sqrt_zero,e] using hroot

theorem initial_cs {m : ℕ} (b : Shape m→ℝ) :
    (scale (m+1)*avg (fun s => spike s*b s))^2 ≤ avg (fun s => b s^2) := by
  have e (s : Shape m) : (scale (m+1)*spike s)*b s=scale (m+1)*(spike s*b s) := mul_assoc ..
  have h:=avg_cs (fun s : Shape m => scale (m+1)*spike s) b
  simp only [e,avg_const_mul] at h
  exact h.trans (mul_le_of_le_one_left (avg_nonneg (fun _ => sq_nonneg _)) (normalized_second m))

theorem forced_cs {m : ℕ} (b : Shape (m+1)→ℝ) :
    (scale (m+1)*avg (fun s : Shape m => spike s*b (top s)))^2 ≤ avg (fun t => b t^2) := by
  let F (s : Shape m) := sqrt (mu s)
  let G (s : Shape m) := sqrt (mu (top s))*b (top s)
  have fac (s : Shape m) :
      sqrt (mu s)*sqrt (mu (top s))=mu s*(scale (m+1)*spike s) := by
    apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (mul_nonneg (mu_nonneg _) (mul_nonneg (scale_nonneg _) (spike_nonneg _)))).mp
    rw [mul_pow,Real.sq_sqrt (mu_nonneg _),Real.sq_sqrt (mu_nonneg _)]
    have e : mu s*(scale (m+1)*spike s)^2=mu (top s) := spike_sq_point s
    rw [←e,mul_pow]
    ring
  have hf (s : Shape m) : F s^2=mu s := Real.sq_sqrt (mu_nonneg _)
  have hg (s : Shape m) : G s^2=mu (top s)*b (top s)^2 := by
    dsimp [G]
    rw [mul_pow,Real.sq_sqrt (mu_nonneg _)]
  have hfg (s : Shape m) : F s*G s=scale (m+1)*(mu s*(spike s*b (top s))) := by
    dsimp [F,G]
    rw [←mul_assoc,fac]
    ring
  have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  simp only [hf,hg,hfg,←Finset.mul_sum,mu_sum,one_mul] at h
  exact h.trans (top_square_sum (fun t : Shape (m+1) => mu t*b t^2)
    (fun t => mul_nonneg (mu_nonneg _) (sq_nonneg _)))

end RankWord

namespace RankWord
open Real Filter Set LISPivot
open scoped Topology BigOperators

noncomputable def baseSize (n : ℕ) (t s : ℝ) := n-cut n t-cut n s-1

theorem baseSize_le (n : ℕ) (t s : ℝ) : baseSize n t s ≤ n := by unfold baseSize;omega

theorem base_fraction {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun n => (baseSize n t s:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  have a:= (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
  have b:=(tendsto_const_nhds (x:=(1:ℝ))).sub a
  simp only [add_zero,sub_zero] at b
  apply b.congr'
  filter_upwards [eventually_live ht hs,eventually_ge_atTop 1] with n hl hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have eqn : (baseSize n t s:ℝ)+(cut n t:ℝ)+((cut n s+1:ℕ):ℝ)=n := by
    exact_mod_cast (show baseSize n t s+cut n t+(cut n s+1)=n by unfold baseSize;omega)
  change 1-((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)=_
  field_simp [nz]
  linarith

theorem window_size {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {g : ℕ→ℕ}
    (hlo : ∀ n, baseSize n t s ≤ g n) (hhi : ∀ n, g n ≤ n) :
    Tendsto g atTop atTop ∧ Tendsto (fun n => scale n/scale (g n+1)) atTop (𝓝 1) := by
  have frac : Tendsto (fun n => (g n:ℝ)/(n:ℝ)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (base_fraction ht hs) tendsto_const_nhds
      (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (by exact_mod_cast hlo n) (Nat.cast_nonneg n)))
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hhi n))
  have gt : Tendsto g atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (Tendsto.pos_mul_atTop zero_lt_one frac tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast (show n≠0 by omega))
  have o : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have next : Tendsto (fun n => ((g n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using frac.add o
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div next one_ne_zero
  simp only [div_one] at inv
  have root:=Real.continuous_sqrt.continuousAt.tendsto.comp inv
  rw [Real.sqrt_one] at root
  refine ⟨gt,root.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  change sqrt (1/(((g n+1:ℕ):ℝ)/n))=sqrt n/sqrt ((g n+1:ℕ):ℝ)
  rw [one_div,inv_div,Real.sqrt_div (Nat.cast_nonneg _)]

noncomputable def scaledErr (n m : ℕ) :=
  (scale n/scale (m+1))*spikeError m+|scale n/scale (m+1)-1|

theorem scaledErr_nonneg (n m : ℕ) : 0 ≤ scaledErr n m :=
  add_nonneg (mul_nonneg (div_nonneg (scale_nonneg _) (scale_nonneg _))
    (avg_nonneg (fun _ => abs_nonneg _))) (abs_nonneg _)

theorem scaledErr_le {n : ℕ} (hn : 0<n) (m : ℕ) :
    scale n*err m (1/scale n) ≤ scaledErr n m := by
  let r:=scale n/scale (m+1)
  have hp:=scale_pos hn
  have hm:=scale_pos (Nat.zero_lt_succ m)
  have hr : 0 ≤ r := div_nonneg hp.le hm.le
  have eqr : r*scale (m+1)=scale n := div_mul_cancel₀ _ hm.ne'
  have one (s : Shape m) : scale n*|spike s-1/scale n| ≤
      r*|scale (m+1)*spike s-1|+|r-1| := by
    have e : scale n*(spike s-1/scale n)=r*(scale (m+1)*spike s-1)+(r-1) := by
      rw [mul_sub,mul_sub,←mul_assoc,eqr,mul_one_div,div_self hp.ne']
      ring
    rw [←show |scale n*(spike s-1/scale n)|=scale n*|spike s-1/scale n| by rw [abs_mul,abs_of_nonneg hp.le],e]
    simpa only [abs_mul,abs_of_nonneg hr] using (abs_add_le (r*(scale (m+1)*spike s-1)) (r-1))
  have a:=avg_mono one
  rw [avg_const_mul,avg_add,avg_const_mul,avg_const] at a
  exact a

noncomputable def worstIndex (n : ℕ) (t s : ℝ) : ℕ :=
  (Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
    (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose

theorem worst_spec (n : ℕ) (t s : ℝ) :
    (baseSize n t s ≤ worstIndex n t s ∧ worstIndex n t s ≤ n) ∧
    ∀ m, baseSize n t s ≤ m → m ≤ n → scaledErr n m ≤ scaledErr n (worstIndex n t s) := by
  have h:=(Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
    (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose_spec
  exact ⟨Finset.mem_Icc.mp h.1,fun m lo hi => h.2 _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)⟩

theorem worst_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun n => scaledErr n (worstIndex n t s)) atTop (𝓝 0) := by
  let g n:=worstIndex n t s
  have h:=window_size (g:=g) ht hs (fun n => (worst_spec n t s).1.1) (fun n => (worst_spec n t s).1.2)
  have er:=(spikeError_limit hm).comp h.1
  have b:=h.2.mul er
  have c:=(h.2.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  simpa only [scaledErr,Function.comp_def,mul_zero,sub_self,abs_zero,add_zero] using b.add c

theorem window_dev (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {g k : ℕ→ℕ} {x : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 x))
    (hwindow : ∀ᶠ n in atTop, baseSize n t s ≤ g n ∧ g n+k n ≤ n) :
    Tendsto (fun n => dev (g n) (k n) (1/scale n)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => dev_nonneg ..)) _
    (by simpa only [mul_zero] using hk.mul (worst_limit hm ht hs))
  filter_upwards [hwindow,scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hwin hn
  have hp : 0<scale n := by linarith
  have nn : 0<n := by
    by_contra hh
    obtain rfl : n=0 := by omega
    norm_num [scale] at hn
  have a:=dev_bound (m:=g n) (h:=k n) (d:=1/scale n)
    (E:=scaledErr n (worstIndex n t s)/scale n) (by positivity) ((div_le_one hp).mpr hn) (by
      intro i hi
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      exact (scaledErr_le nn _).trans ((worst_spec n t s).2 _ (by omega) (by omega)))
  calc
    _ ≤ _ := a
    _ = _ := by ring

theorem power_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (1-1/scale n)^(cut n x)) atTop (𝓝 (exp (-x))) := by
  have base:=(Real.tendsto_one_add_div_rpow_exp (-1)).comp scale_top
  have h:=base.rpow (cut_limit hx) (Or.inl (exp_pos _).ne')
  rw [←Real.exp_mul] at h
  have goalEq : (-1:ℝ)*x= -x := by ring
  rw [goalEq] at h
  apply h.congr'
  filter_upwards [scale_top.eventually (eventually_gt_atTop (1:ℝ))] with n hn
  have hp : 0<scale n := by linarith
  have hc : 0 ≤ 1+(-1:ℝ)/scale n := by
    rw [neg_div]
    linarith [(div_le_one hp).mpr hn.le]
  change ((1+(-1:ℝ)/scale n)^scale n)^((cut n x:ℝ)/scale n)=_
  have e : scale n*((cut n x:ℝ)/scale n)=(cut n x:ℝ) := by field_simp
  rw [←Real.rpow_mul hc,e,Real.rpow_natCast,neg_div,←sub_eq_add_neg]

end RankWord

namespace RankWord
open Real Filter Set LISPivot
open scoped Topology BigOperators

private theorem unit_diff {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a-b|^2 ≤ |a-b| := by
  have z : |a-b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  simpa only [sq] using mul_le_of_le_one_right (abs_nonneg (a-b)) z

private theorem product_error {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

theorem fork_error (m k h : ℕ) {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) :
    |scale (m+1)*fork m k h-(scale (m+1)*avg (@spike m))*((1-d)^k*(1-d)^h)| ≤
      sqrt (dev m k d)+sqrt (dev (m+1) h d) := by
  let a (s : Shape m) := avoid k s
  let b (u : Shape (m+1)) := avoid h u
  let c := (1-d)^k
  let e := (1-d)^h
  have ci : 0 ≤ c ∧ c ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
  have ei : 0 ≤ e ∧ e ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
  have eqavg : fork m k h-avg (@spike m)*(c*e) =
      avg (fun s => spike s*(a s*b (top s)-c*e)) := by
    unfold fork avg
    rw [Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    dsimp [a,b]
    ring
  have major (s : Shape m) : |spike s*(a s*b (top s)-c*e)| ≤
      spike s*|a s-c|+spike s*|b (top s)-e| := by
    rw [abs_mul,abs_of_nonneg (spike_nonneg s),←mul_add]
    exact mul_le_mul_of_nonneg_left (product_error (avoid_bounds h (top s)) ci) (spike_nonneg s)
  have diff:= (abs_avg (fun s : Shape m => spike s*(a s*b (top s)-c*e))).trans (avg_mono major)
  rw [←eqavg,avg_add] at diff
  have lhs:=initial_cs (fun s : Shape m => |a s-c|)
  have rhs:=forced_cs (fun u : Shape (m+1) => |b u-e|)
  have left : scale (m+1)*avg (fun s : Shape m => spike s*|a s-c|) ≤ sqrt (dev m k d) :=
    Real.le_sqrt_of_sq_le (lhs.trans (avg_mono (fun s => unit_diff (avoid_bounds k s) ci)))
  have right : scale (m+1)*avg (fun s : Shape m => spike s*|b (top s)-e|) ≤ sqrt (dev (m+1) h d) :=
    Real.le_sqrt_of_sq_le (rhs.trans (avg_mono (fun u => unit_diff (avoid_bounds h u) ei)))
  change |scale (m+1)*fork m k h-_*(c*e)| ≤ _
  rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (scale_nonneg _)]
  exact (mul_le_mul_of_nonneg_left diff (scale_nonneg _)).trans
    (by rw [mul_add];exact add_le_add left right)

theorem fork_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun n => scale n*fork (n-cut n t-cut n s-1) (cut n t) (cut n s))
      atTop (𝓝 (exp (-(t+s)))) := by
  let m n := baseSize n t s
  let k n := cut n t
  let h n := cut n s
  let S n := scale (m n+1)
  let d n := 1/scale n
  let ref n := (S n*avg (@spike (m n)))*((1-d n)^(k n)*(1-d n)^(h n))
  let bound n := sqrt (dev (m n) (k n) (d n))+sqrt (dev (m n+1) (h n) (d n))
  have wr:=window_size (g:=m) ht hs (fun _ => le_rfl) (fun n => baseSize_le n t s)
  have mr := hm.comp wr.1
  have refLim : Tendsto ref atTop (𝓝 (exp (-(t+s)))) := by
    have z:=mr.mul ((power_limit ht).mul (power_limit hs))
    simpa only [ref,S,d,k,h,Function.comp_def,one_mul,←Real.exp_add,neg_add] using z
  have e1 :=window_dev (g:=m) (k:=k) hm ht hs (cut_limit ht) (by
    filter_upwards [eventually_live ht hs] with n hn
    dsimp [m,k,baseSize]
    omega)
  have e2 :=window_dev (g:=fun n => m n+1) (k:=h) hm ht hs (cut_limit hs) (by
    filter_upwards [eventually_live ht hs] with n hn
    dsimp [m,h,baseSize]
    omega)
  have bl : Tendsto bound atTop (𝓝 0) := by
    have z:=(Real.continuous_sqrt.continuousAt.tendsto.comp e1).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp e2)
    simpa only [bound,d,Function.comp_def,Real.sqrt_zero,add_zero] using z
  have diff : ∀ᶠ n in atTop, |S n*fork (m n) (k n) (h n)-ref n| ≤ bound n := by
    filter_upwards [scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    exact fork_error _ _ _ ⟨div_nonneg zero_le_one (scale_nonneg _),
      (div_le_one (show 0<scale n by linarith)).mpr hn⟩
  have z : Tendsto (fun n => S n*fork (m n) (k n) (h n)) atTop (𝓝 (exp (-(t+s)))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using refLim.sub bl) (by simpa only [add_zero] using refLim.add bl)
    · filter_upwards [diff] with n hn
      have hlow:=(abs_sub_le_iff.mp hn).2
      linarith
    · filter_upwards [diff] with n hn
      have hhigh:=(abs_sub_le_iff.mp hn).1
      linarith
  have ret:=wr.2.mul z
  rw [one_mul] at ret
  apply ret.congr'
  apply Eventually.of_forall
  intro n
  change (scale n/S n)*(S n*fork (m n) (k n) (h n))=scale n*fork (m n) (k n) (h n)
  rw [←mul_assoc,div_mul_cancel₀ _ (scale_pos (Nat.zero_lt_succ _)).ne']

end RankWord

end OMA.LISPivotLaw

namespace OMA.LISConcretePivotSteps
open Filter Set OMA.LISPivotLaw.LISPivot OMA.LISPivotLaw.RankWord
open scoped Topology BigOperators

/-- The finite pivot identity. For each possible pivot height, a vacant
rectangle separates two paths growing from the same Plancherel shape. -/
def H1 : Prop := ∀ n k : ℕ, 0<n → k ≤ n →
  ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<S_mo_510614.firstMin π)).card:ℝ) /
    (n.factorial:ℝ) = ∑ h∈Finset.range n, mass fork n k h

/-- The first-row growth probability under Plancherel measure has
asymptotic mean 1/sqrt(m+1) (Okounkov's one-step asymptotic). -/
def H2 : Prop := FirstMean

theorem main : H1 → H2 → OMA.R_mo_510614_R1.H1 := by
  classical
  intro finite growth t ht
  have law:=fork_sum_limit fork_cap ht (fun _ hs => fork_limit growth ht.le hs)
  apply law.congr'
  filter_upwards [eventually_live ht.le (show (0:ℝ) ≤ 0 by norm_num),eventually_ge_atTop 1] with n hl hn
  have nn : 0<n := by omega
  rw [←finite n (cut n t) nn (by omega)]
  congr 1
  have eqn (π : Equiv.Perm (Fin n)) :
      (Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n)).indicator (fun _ => (1:ℝ)) t =
        (if cut n t<S_mo_510614.firstMin π then (1:ℝ) else 0) := by
    have hpos:=scale_pos nn
    have iff' : t∈Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n) ↔ cut n t<S_mo_510614.firstMin π := by
      rw [mem_Ioo,and_iff_right ht]
      change t<(S_mo_510614.firstMin π:ℝ)/scale n ↔ _
      rw [lt_div_iff₀ hpos]
      exact (Nat.floor_lt (mul_nonneg ht.le hpos.le)).symm
    by_cases event : cut n t<S_mo_510614.firstMin π
    · rw [indicator_of_mem (iff'.mpr event),if_pos event]
    · rw [indicator_of_notMem (mt iff'.mp event),if_neg event]
  simp only [eqn,←Finset.sum_filter,Finset.sum_const]
  simp

end OMA.LISConcretePivotSteps
