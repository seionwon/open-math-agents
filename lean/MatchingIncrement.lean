import Mathlib

/-!
# Detecting a second bipartite perfect matching by monotone reachability

The distinguished matching is only required to use present edges. Contract
it and orient each other edge from its row to the row paired with its column.
A different perfect matching exists exactly when a directed cycle exists.
The bounded recurrence is a polynomial-size monotone circuit when nodes for
the same pair of vertices and depth are shared.
-/
noncomputable section
namespace MatchingIncrement
open Equiv

variable {α β : Type*}

def Uses (A : α → β → Prop) (e : α ≃ β) : Prop := ∀ i, A i (e i)

def arc (A : α → β → Prop) (b : α ≃ β) (i j : α) : Prop := i ≠ j ∧ A i (b j)

def Walk (R : α → α → Prop) (k : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0=x ∧ f k=y ∧ ∀ i<k, R (f i) (f (i+1))

def Closed (R : α → α → Prop) (k : ℕ) : Prop :=
  0<k ∧ ∃ x, Walk R k x x

theorem second_walk [Fintype α] {A : α → β → Prop} {b e : α ≃ β}
    (he : Uses A e) (hb : e ≠ b) : ∃ k, Closed (arc A b) k := by
  classical
  let p : Perm α := e.trans b.symm
  have lift (i : α) : b (p i)=e i := by simp [p]
  have moves : ∃ x, p x ≠ x := by
    by_contra! fixed
    exact hb (Equiv.ext (fun i => (lift i).symm.trans (congrArg b (fixed i))))
  obtain ⟨x,hx⟩ := moves
  let f (k : ℕ) := (p^k) x
  have edge (k : ℕ) : arc A b (f k) (f (k+1)) := by
    constructor
    · change (p^k) x ≠ (p^(k+1)) x
      rw [pow_succ,Perm.mul_apply]
      exact (p^k).injective.ne hx.symm
    · rw [show f (k+1)=p (f k) by simp [f,pow_succ',Perm.mul_apply],lift]
      exact he _
  exact ⟨orderOf p,orderOf_pos p,x,f,by simp [f],by simp [f,pow_orderOf_eq_one],fun i _ => edge i⟩

/-- Minimal positive closed walks visit distinct vertices before closing. -/
theorem simple_closed {R : α → α → Prop} (existsWalk : ∃ k, Closed R k) :
    ∃ (k : ℕ) (f : ℕ → α), 0 < k ∧ f k=f 0 ∧
      (∀ i<k, R (f i) (f (i+1))) ∧ Function.Injective (fun i : Fin k => f i.val) := by
  classical
  let k := Nat.find existsWalk
  obtain ⟨hk,x,f,h₀,hk',edges⟩ := Nat.find_spec existsWalk
  have minimal {i j : ℕ} (hij : i<j) (hj : j<k) : f i≠f j := by
    intro heq
    have small : Closed R (j-i) := by
      refine ⟨by omega,f i,fun t => f (i+t),by simp,?_,?_⟩
      · change f (i+(j-i))=f i
        rw [Nat.add_sub_of_le hij.le]; exact heq.symm
      · intro t ht
        exact edges (i+t) (by omega)
    have bound : k ≤ j-i := Nat.find_min' existsWalk small
    omega
  refine ⟨k,f,hk,hk'.trans h₀.symm,edges,?_⟩
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (minimal h j.isLt eq).elim
  · exact h
  · exact (minimal h i.isLt eq.symm).elim

theorem walk_second {A : α → β → Prop} (b : α ≃ β) (hb : Uses A b)
    (H : ∃ k, Closed (arc A b) k) : ∃ e : α ≃ β, Uses A e ∧ e ≠ b := by
  classical
  obtain ⟨k,f,pos,cl,edges,inj⟩ := simple_closed H
  cases k with
  | zero => omega
  | succ n =>
    let emb : Fin (n+1) ↪ α := ⟨fun i => f i.val,inj⟩
    let rot : Perm α := (finRotate (n+1)).viaEmbedding emb
    have step (i : Fin (n+1)) : arc A b (emb i) (rot (emb i)) := by
      change arc A b (f i.val) ((finRotate (n+1)).viaEmbedding emb (emb i))
      rw [Perm.viaEmbedding_apply]
      change arc A b (f i.val) (f (finRotate (n+1) i).val)
      by_cases h : i=Fin.last n
      · subst i
        rw [finRotate_last,Fin.val_last]
        simpa [cl] using edges n (Nat.lt_succ_self _)
      · rw [coe_finRotate_of_ne_last h]
        exact edges i.val i.isLt
    refine ⟨rot.trans b,?_,?_⟩
    · intro x
      change A x (b (rot x))
      by_cases h : x ∈ Set.range emb
      · obtain ⟨i,rfl⟩ := h
        exact (step i).2
      · rw [show rot x=x from Perm.viaEmbedding_apply_of_notMem _ _ _ h]
        exact hb _
    · intro eq
      have eqx := Equiv.congr_fun eq (emb 0)
      exact (step 0).1 (b.injective eqx).symm

theorem short_closed [Fintype α] {R : α → α → Prop} (H : ∃ k, Closed R k) :
    ∃ k ≤ Fintype.card α, Closed R k := by
  obtain ⟨k,f,pos,cl,edges,inj⟩ := simple_closed H
  refine ⟨k,?_,pos,f 0,f,rfl,cl,edges⟩
  simpa using Fintype.card_le_of_injective _ inj

theorem walk_join {R : α → α → Prop} {x y z : α} {m n : ℕ}
    (h : Walk R m x y) (g : Walk R n y z) : Walk R (m+n) x z := by
  obtain ⟨a,as',ae,ar⟩ := h
  obtain ⟨b,bs,be,br⟩ := g
  let f (i : ℕ) := if i < m then a i else b (i-m)
  have left (i : ℕ) (hi : i ≤ m) : f i=a i := by
    by_cases h : i < m
    · simp [f,h]
    · obtain rfl : i=m := by omega
      simp [f,bs,ae]
  have right (i : ℕ) (hi : m ≤ i) : f i=b (i-m) := by simp [f,not_lt.mpr hi]
  refine ⟨f,(left 0 (Nat.zero_le _)).trans as',?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,be]
  · intro i hi
    by_cases h : i < m
    · rw [left i h.le,left (i+1) (by omega)]; exact ar i h
    · rw [right i (by omega),right (i+1) (by omega),show i+1-m=(i-m)+1 by omega]
      exact br (i-m) (by omega)

theorem walk_cut {R : α → α → Prop} {x z : α} {k d : ℕ} (hd : d≤k)
    (w : Walk R k x z) : ∃ y, Walk R d x y ∧ Walk R (k-d) y z := by
  obtain ⟨f,hs,he,ha⟩ := w
  refine ⟨f d,⟨f,hs,rfl,fun i hi => ha i (hi.trans_le hd)⟩,fun t => f (d+t),by simp,?_,?_⟩
  · change f (d+(k-d))=z; rwa [Nat.add_sub_of_le hd]
  · intro i hi; exact ha (d+i) (by omega)

def reach (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => R x y
  | d+1, x, y => reach R d x y ∨ ∃ z, reach R d x z ∧ reach R d z y

theorem reach_iff (R : α → α → Prop) (d : ℕ) (x y : α) :
    reach R d x y ↔ ∃ k, 0<k ∧ k≤2^d ∧ Walk R k x y := by
  induction d generalizing x y with
  | zero =>
    constructor
    · intro h
      refine ⟨1,by decide,by decide,fun i => if i=0 then x else y,by simp,by simp,?_⟩
      intro i hi
      obtain rfl : i=0 := by omega
      simpa [reach] using h
    · rintro ⟨k,hk,hm,f,hx,hy,he⟩
      obtain rfl : k=1 := by simpa using Nat.le_antisymm hm hk
      simpa [reach,hx,hy] using he 0 (by decide)
  | succ d ih =>
    constructor
    · rintro (h|⟨z,l,r⟩)
      · obtain ⟨k,hk,km,w⟩ := (ih _ _).mp h
        exact ⟨k,hk,by rw [pow_succ]; omega,w⟩
      · obtain ⟨m,hm,mb,lw⟩ := (ih _ _).mp l
        obtain ⟨n,hn,nb,rw'⟩ := (ih _ _).mp r
        exact ⟨m+n,by omega,by rw [pow_succ]; omega,walk_join lw rw'⟩
    · rintro ⟨k,hk,km,w⟩
      by_cases h : k≤2^d
      · exact Or.inl ((ih _ _).mpr ⟨k,hk,h,w⟩)
      · obtain ⟨z,lw,rw'⟩ := walk_cut (show 2^d≤k by omega) w
        rw [pow_succ] at km
        exact Or.inr ⟨z,(ih _ _).mpr ⟨2^d,by positivity,le_rfl,lw⟩,
          (ih _ _).mpr ⟨k-2^d,by omega,by omega,rw'⟩⟩

theorem second_iff_reach [Fintype α] {A : α → β → Prop} (b : α ≃ β)
    (hb : Uses A b) (d : ℕ) (hd : Fintype.card α ≤ 2^d) :
    (∃ e : α ≃ β, Uses A e ∧ e ≠ b) ↔ ∃ x,reach (arc A b) d x x := by
  constructor
  · rintro ⟨e,uses,other⟩
    obtain ⟨k,bound,pos,x,w⟩ := short_closed (second_walk uses other)
    exact ⟨x,(reach_iff _ _ _ _).mpr ⟨k,pos,bound.trans hd,w⟩⟩
  · rintro ⟨x,hit⟩
    obtain ⟨k,hk,_,w⟩ := (reach_iff _ _ _ _).mp hit
    exact walk_second b hb ⟨k,hk,x,w⟩

abbrev Perfect (A : α → β → Prop) := { e : α ≃ β // Uses A e }
def number (A : α → β → Prop) := Nat.card (Perfect A)

theorem positive_match [Fintype α] [Fintype β] (A : α → β → Prop) :
    0<number A ↔ ∃ e : α ≃ β, Uses A e := by
  rw [number,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨e,he⟩,_⟩; exact ⟨e,he⟩
  · rintro ⟨e,he⟩; exact ⟨⟨e,he⟩,inferInstance⟩

theorem two_matches [Fintype α] [Fintype β] (A : α → β → Prop) (b : α ≃ β) (hb : Uses A b) :
    1<number A ↔ ∃ e : α ≃ β, Uses A e ∧ e ≠ b := by
  classical
  let := Fintype.ofFinite (Perfect A)
  let base : Perfect A := ⟨b,hb⟩
  rw [number,Nat.card_eq_fintype_card,Fintype.one_lt_card_iff_nontrivial]
  constructor
  · intro h
    let := h
    obtain ⟨z,ne⟩ := exists_ne base
    exact ⟨z.val,z.property,fun eq => ne (Subtype.ext eq)⟩
  · rintro ⟨e,he,hneq⟩
    exact ⟨⟨⟨e,he⟩,base,fun eq => hneq (congrArg Subtype.val eq)⟩⟩

/-- A fixed wiring of the second-matching circuit decides the source
perfect-matching problem. Only the output edge signals depend on the input. -/
theorem transfer {n m : ℕ} (hn : 0<n) (d : ℕ) (hd : m≤2^d)
    (out : (Fin n → Fin n → Prop) → (Fin m → Fin m → Prop))
    (mono : ∀ A B, (∀ i j,A i j → B i j) → ∀ i j,out A i j → out B i j)
    (plus : ∀ A,number (out A)=number A+1) :
    ∃ b : Perm (Fin m), ∀ A, (∃ e : Perm (Fin n),Uses A e) ↔
      ∃ x,reach (arc (out A) b) d x x := by
  let empty : Fin n → Fin n → Prop := fun _ _ => False
  have none : number empty=0 := by
    by_contra hz
    obtain ⟨e,h⟩ := (positive_match empty).mp (Nat.pos_of_ne_zero hz)
    exact h ⟨0,hn⟩
  have p₀ := plus empty
  rw [none] at p₀
  obtain ⟨b,hb⟩ := (positive_match (out empty)).mp (by omega)
  refine ⟨b,?_⟩
  intro A
  have all : Uses (out A) b := fun i => mono empty A (fun _ _ e => e.elim) i (b i) (hb i)
  rw [← positive_match A,← second_iff_reach b all d (by simpa using hd),← two_matches (out A) b all,plus]
  omega

def border (A : α → α → Prop) (i j : α) : Option α → Option α → Prop
  | none, none => True
  | none, some v => v=j
  | some u, none => u=i
  | some u, some v => A u v

/-- A permutation completing a matching after row i and column j are removed. -/
abbrev Cofactor (A : α → α → Prop) (i j : α) :=
  {p : Perm α // p i=j ∧ ∀ u, u≠i → A u (p u)}

def which (A : α → α → Prop) (i j : α) : Option α → Perm α → Prop
  | none,p => Uses A p
  | some v,p => v=j ∧ p i=j ∧ ∀ u,u≠i → A u (p u)

theorem border_cases [DecidableEq α] (A : α → α → Prop) (i j : α) (v : Option α) (p : Perm α) :
    Uses (border A i j) (Perm.decomposeOption.symm (v,p)) ↔ which A i j v p := by
  cases v with
  | none =>
    constructor
    · intro h u
      simpa [Perm.decomposeOption_symm_of_none_apply,border] using h (some u)
    · intro h u
      cases u with
      | none => simp [border]
      | some x => simpa [Perm.decomposeOption_symm_of_none_apply,border] using h x
  | some v =>
    let e := Perm.decomposeOption.symm (some v,p)
    have head : e none=some v := by
      change (swap none (some v)) (p.optionCongr none)=some v
      simp
    have cross : e (some (p.symm v))=none := by
      change (swap none (some v)) (p.optionCongr (some (p.symm v)))=none
      simp
    have keep (x : α) (hx : p x≠v) : e (some x)=some (p x) := by
      change (swap none (some v)) (p.optionCongr (some x))=some (p x)
      simp [swap_apply_of_ne_of_ne, hx]
    change Uses (border A i j) e ↔ v=j ∧ p i=j ∧ ∀ u,u≠i → A u (p u)
    constructor
    · intro h
      have vj : v=j := by simpa [head,border] using h none
      have atI : p.symm v=i := by simpa [cross,border] using h (some (p.symm v))
      have pi : p i=v := by rw [← atI,p.apply_symm_apply]
      refine ⟨vj,pi.trans vj,?_⟩
      intro u hu
      have pv : p u≠v := fun eq => hu (p.injective (eq.trans pi.symm))
      simpa [keep u pv,border] using h (some u)
    · rintro ⟨vj,pi,others⟩ u
      have pvi : p.symm v=i := p.symm_apply_eq.mpr (vj.trans pi.symm)
      cases u with
      | none => simpa [head,border] using vj
      | some x =>
        by_cases xi : x=i
        · have eq : x=p.symm v := xi.trans pvi.symm
          rw [eq,cross]; exact pvi
        · have pv : p x≠v := fun eq => xi (p.injective (eq.trans (vj.trans pi.symm)))
          rw [keep x pv]; exact others x xi

def splitEquiv (A : α → α → Prop) (i j : α) :
    {w : Option α × Perm α // which A i j w.1 w.2} ≃ (Perfect A ⊕ Cofactor A i j) where
  toFun w := match w with
    | ⟨(none,p),h⟩ => Sum.inl ⟨p,h⟩
    | ⟨(some _,p),h⟩ => Sum.inr ⟨p,h.2⟩
  invFun z := match z with
    | Sum.inl p => ⟨(none,p.val),p.property⟩
    | Sum.inr p => ⟨(some j,p.val),rfl,p.property⟩
  left_inv := by
    rintro ⟨⟨v,p⟩,h⟩
    cases v with
    | none => rfl
    | some x =>
      obtain ⟨rfl,_,_⟩ := h
      rfl
  right_inv := by rintro (⟨p,h⟩|⟨p,h⟩) <;> rfl

theorem border_count [Fintype α] (A : α → α → Prop) (i j : α) :
    number (border A i j)=number A+Nat.card (Cofactor A i j) := by
  classical
  let d : Perm (Option α) ≃ Option α × Perm α := Perm.decomposeOption
  have eq (e : Perm (Option α)) :
      Uses (border A i j) e ↔ which A i j (d e).1 (d e).2 := by
    have H := border_cases A i j (d e).1 (d e).2
    change Uses (border A i j) (d.symm (d e)) ↔ which A i j (d e).1 (d e).2 at H
    rwa [d.symm_apply_apply] at H
  let equiv := (d.subtypeEquiv eq).trans (splitEquiv A i j)
  exact (Nat.card_congr equiv).trans Nat.card_sum

theorem increment_of_unique_minor [Fintype α] (A : α → α → Prop) (i j : α)
    (H : Nat.card (Cofactor A i j)=1) : number (border A i j)=number A+1 := by
  rw [border_count,H]

/-- Binary OR chain with a supplied starting bit. One OR per index. -/
def sweep {m : ℕ} (start : Bool) (input : Fin m → Bool) : ℕ → Bool
  | 0 => start
  | k+1 => sweep start input k || (if h : k < m then input ⟨k,h⟩ else false)

theorem sweep_spec {m : ℕ} (start : Bool) (input : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    sweep start input k=true ↔ start=true ∨ ∃ i : Fin m, i.val<k ∧ input i=true := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    have lt : k < m := by omega
    rw [sweep,Bool.or_eq_true,dif_pos lt,ih (by omega)]
    constructor
    · rintro ((h|⟨i,hi,v⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,v⟩
      · exact Or.inr ⟨⟨k,lt⟩,by simp,h⟩
    · rintro (h|⟨i,hi,v⟩)
      · exact Or.inl (Or.inl h)
      · by_cases eq : i.val=k
        · have hki : (⟨k,lt⟩ : Fin m)=i := Fin.ext eq.symm
          exact Or.inr (by simpa [hki] using v)
        · exact Or.inl (Or.inr ⟨i,by omega,v⟩)

/-- Boolean reachability by repeated squaring. Gates for each d,i,j are shared. -/
def reachBits {m : ℕ} (edges : Fin m → Fin m → Bool) : ℕ → Fin m → Fin m → Bool
  | 0,i,j => edges i j
  | d+1,i,j => sweep (reachBits edges d i j)
      (fun z => reachBits edges d i z && reachBits edges d z j) m

theorem reachBits_spec {m : ℕ} (edges : Fin m → Fin m → Bool) (d : ℕ) (i j : Fin m) :
    reachBits edges d i j=true ↔ reach (fun x y => edges x y=true) d i j := by
  induction d generalizing i j with
  | zero => rfl
  | succ d ih =>
    rw [reachBits,reach,sweep_spec _ _ _ le_rfl,ih]
    simp [Bool.and_eq_true,ih]

def detects {m : ℕ} (edges : Fin m → Fin m → Bool) (d : ℕ) : Bool :=
  sweep false (fun i => reachBits edges d i i) m

theorem detects_iff {m : ℕ} (edges : Fin m → Fin m → Bool) (d : ℕ) :
    detects edges d=true ↔ ∃ i,reach (fun x y => edges x y=true) d i i := by
  rw [detects,sweep_spec _ _ _ le_rfl]
  simp [reachBits_spec]

/-- Each layer has one AND and one OR per triple of vertices, followed
by m output OR gates for the entire circuit. -/
abbrev GateIndex (m d : ℕ) :=
  (Fin d × Fin m × Fin m × Fin m) ⊕ (Fin d × Fin m × Fin m × Fin m) ⊕ Fin m

theorem gate_count (m d : ℕ) : Fintype.card (GateIndex m d)=2*d*m^3+m := by
  simp [GateIndex]; ring

/-- The baseline permutes input wires and replaces entries on the diagonal by
a constant false signal. All gates added by detects are binary AND or OR. -/
theorem fixed_wiring {n m : ℕ} (hn : 0<n) (d : ℕ) (hd : m ≤ 2^d)
    (out : (Fin n → Fin n → Bool) → Fin m → Fin m → Bool)
    (mono : ∀ A B, (∀ i j,A i j=true → B i j=true) →
      ∀ i j, out A i j=true → out B i j=true)
    (plus : ∀ A,number (fun i j => out A i j=true) = number (fun i j => A i j=true)+1) :
    ∃ b : Perm (Fin m), ∀ A,
      (∃ e : Perm (Fin n), ∀ i,A i (e i)=true) ↔
      detects (fun i j => if i=j then false else out A i (b j)) d=true := by
  classical
  let asBits (A : Fin n → Fin n → Prop) := fun i j => decide (A i j)
  let O (A : Fin n → Fin n → Prop) := fun i j => out (asBits A) i j=true
  have om : ∀ A B, (∀ i j,A i j → B i j) → ∀ i j,O A i j → O B i j := by
    intro A B inc i j bit
    exact mono (asBits A) (asBits B) (by simpa [asBits] using inc) i j bit
  have op (A) : number (O A)=number A+1 := by
    simpa [O,asBits] using plus (asBits A)
  obtain ⟨b,H⟩ := transfer hn d hd O om op
  refine ⟨b,?_⟩
  intro A
  let E : Fin m → Fin m → Bool := fun i j => if i=j then false else out A i (b j)
  have bits : asBits (fun i j => A i j=true)=A := by funext i j; simp [asBits]
  have rel : (fun i j => E i j=true)=arc (O (fun i j => A i j=true)) b := by
    funext i j; apply propext
    by_cases h : i=j <;> simp [E,h,arc,O,bits]
  change (∃ e : Perm (Fin n),Uses (fun i j => A i j=true) e) ↔ detects E d=true
  rw [detects_iff,rel]
  exact H _

/-- Shorten a walk between fixed endpoints, retaining its initial and final
vertices after deleting any internal loop. For a positive closed walk the
shortest length can be required to stay positive. -/
theorem simple_based {R : α → α → Prop} {x : α}
    (H : ∃ k, 0<k ∧ Walk R k x x) :
    ∃ (k : ℕ) (f : ℕ → α), 0<k ∧ f 0=x ∧ f k=x ∧
      (∀ i<k, R (f i) (f (i+1))) ∧ Function.Injective (fun i : Fin k => f i.val) := by
  classical
  let k := Nat.find H
  obtain ⟨pos,f,fs,fe,arcs⟩ := Nat.find_spec H
  have norep (s t : ℕ) (st : s<t) (tk : t<k) : f s≠f t := by
    intro eq
    let gap := t-s
    have endgap : s+gap=t := Nat.add_sub_of_le st.le
    have limits : 0<gap ∧ gap<k ∧ s<k-gap := by dsimp [gap]; omega
    let g (l : ℕ) := if l<s then f l else f (l+gap)
    have left (l : ℕ) (hl : l ≤ s) : g l=f l := by
      by_cases small : l<s
      · simp [g,small]
      · have same : l=s := by omega
        subst l; simp [g,endgap,eq]
    have right (l : ℕ) (hl : s≤l) : g l=f (l+gap) := by simp [g,not_lt.mpr hl]
    have shorter : 0<k-gap ∧ Walk R (k-gap) x x := by
      refine ⟨by omega,g,(left 0 (Nat.zero_le _)).trans fs,?_,?_⟩
      · rw [right _ (by omega),Nat.sub_add_cancel (by omega)]; exact fe
      · intro l hl
        by_cases small : l<s
        · rw [left l small.le,left (l+1) (by omega)]; exact arcs l (by omega)
        · rw [right l (by omega),right (l+1) (by omega),show l+1+gap=(l+gap)+1 by omega]
          exact arcs (l+gap) (by omega)
    have impossible : k≤k-gap := Nat.find_min' H shorter
    omega
  refine ⟨k,f,pos,fs,fe,arcs,?_⟩
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (norep _ _ h j.isLt eq).elim
  · exact h
  · exact (norep _ _ h i.isLt eq.symm).elim

/-- The graph on contracted matching pairs, with a fixed row forced to
use an edge that was absent from the smaller graph. -/
def marked (A₀ A : α → β → Prop) (b : α ≃ β) (x i j : α) : Prop :=
  arc A b i j ∧ (i=x → ¬ A₀ i (b j))

theorem moved_based [Fintype α] {A₀ A : α → β → Prop} (b e : α ≃ β)
    (hb : Uses A₀ b) (he : Uses A e) (x : α) (hx : ¬ A₀ x (e x)) :
    ∃ k, 0<k ∧ Walk (marked A₀ A b x) k x x := by
  classical
  let p : Perm α := e.trans b.symm
  have lift (i : α) : b (p i)=e i := by simp [p]
  have moves : p x ≠ x := fun eq => hx (by rw [← lift,eq]; exact hb _)
  let f (k : ℕ) := (p^k) x
  have step (k : ℕ) : f (k+1)=p (f k) := by simp [f,pow_succ',Perm.mul_apply]
  have dif (k : ℕ) : f k ≠ f (k+1) := by
    change (p^k) x ≠ (p^(k+1)) x
    rw [pow_succ,Perm.mul_apply]
    exact (p^k).injective.ne moves.symm
  refine ⟨orderOf p,orderOf_pos p,f,by simp [f],by simp [f,pow_orderOf_eq_one],?_⟩
  intro k _
  refine ⟨⟨dif k,?_⟩,?_⟩
  · rw [step,lift]; exact he _
  · intro atX; rw [step,lift,atX]; exact hx

theorem marked_matching {A₀ A : α → β → Prop} (b : α ≃ β) (hb : Uses A b) (x : α)
    (H : ∃ k, 0<k ∧ Walk (marked A₀ A b x) k x x) :
    ∃ e : α ≃ β, Uses A e ∧ ¬ A₀ x (e x) := by
  classical
  obtain ⟨k,f,pos,fs,fe,edges,inj⟩ := simple_based H
  cases k with
  | zero => omega
  | succ n =>
    let emb : Fin (n+1) ↪ α := ⟨fun i => f i.val,inj⟩
    let rot : Perm α := (finRotate (n+1)).viaEmbedding emb
    have edge (i : Fin (n+1)) : marked A₀ A b x (emb i) (rot (emb i)) := by
      change marked A₀ A b x (f i.val) ((finRotate (n+1)).viaEmbedding emb (emb i))
      rw [Perm.viaEmbedding_apply]
      change marked A₀ A b x (f i.val) (f (finRotate (n+1) i).val)
      by_cases last : i=Fin.last n
      · subst i
        rw [finRotate_last,Fin.val_last]
        simpa [fs,fe] using edges n (Nat.lt_succ_self _)
      · rw [coe_finRotate_of_ne_last last]; exact edges i.val i.isLt
    have atZero : emb 0=x := fs
    refine ⟨rot.trans b,?_,?_⟩
    · intro y
      change A y (b (rot y))
      by_cases h : y ∈ Set.range emb
      · obtain ⟨i,rfl⟩ := h; exact (edge i).1.2
      · rw [show rot y=y from Perm.viaEmbedding_apply_of_notMem _ _ _ h]; exact hb _
    · simpa only [Equiv.trans_apply,← atZero] using (edge 0).2 atZero

theorem growth_iff_new [Fintype α] [Fintype β] (A₀ A : α → β → Prop)
    (inc : ∀ i j,A₀ i j → A i j) :
    number A₀<number A ↔ ∃ (e : α ≃ β) (x : α),Uses A e ∧ ¬ A₀ x (e x) := by
  classical
  let := Fintype.ofFinite (Perfect A₀)
  let := Fintype.ofFinite (Perfect A)
  let lift (p : Perfect A₀) : Perfect A := ⟨p.val,fun i => inc _ _ (p.property i)⟩
  have inj : Function.Injective lift := fun _ _ eq => Subtype.ext (congrArg (fun z : Perfect A => z.val) eq)
  rw [number,number,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  constructor
  · intro lt
    by_contra! none
    have onto : Function.Surjective lift := by
      intro p
      exact ⟨⟨p.val,fun x => none p.val x p.property⟩,Subtype.ext rfl⟩
    exact (not_lt_of_ge (Fintype.card_le_of_surjective lift onto)) lt
  · rintro ⟨e,x,he,hx⟩
    apply Fintype.card_lt_of_injective_not_surjective lift inj
    intro surj
    obtain ⟨p,eq⟩ := surj ⟨e,he⟩
    have pe : p.val=e := congrArg Subtype.val eq
    exact hx (pe ▸ p.property x)

/-- Detect growth relative to an arbitrary nonempty fixed baseline, whatever
its matching count, using only positive input wires and constant masks. -/
theorem growth_marked [Fintype α] [Fintype β] (A₀ A : α → β → Prop)
    (inc : ∀ i j,A₀ i j → A i j) (b : α ≃ β) (base : Uses A₀ b)
    (d : ℕ) (size : Fintype.card α ≤ 2^d) :
    number A₀<number A ↔ ∃ x,reach (marked A₀ A b x) d x x := by
  rw [growth_iff_new A₀ A inc]
  constructor
  · rintro ⟨e,x,he,hx⟩
    obtain ⟨k,f,pos,fs,fe,arcs,inj⟩ := simple_based (moved_based b e base he x hx)
    have bound : k≤Fintype.card α := by simpa using Fintype.card_le_of_injective _ inj
    exact ⟨x,(reach_iff _ _ _ _).mpr ⟨k,pos,bound.trans size,f,fs,fe,arcs⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨k,pos,_,w⟩ := (reach_iff _ _ _ _).mp h
    obtain ⟨e,he,hx⟩ := marked_matching b (fun i => inc _ _ (base i)) x ⟨k,pos,w⟩
    exact ⟨e,x,he,hx⟩

/-- Truncate a path at its first visit to the specified end vertex, so
every edge now leaves a vertex different from the end. -/
theorem first_hit {R : α → α → Prop} {k : ℕ} {y x : α} (h : Walk R k y x) :
    ∃ l, Walk (fun a b => R a b ∧ a≠x) l y x := by
  classical
  obtain ⟨f,fs,fe,arcs⟩ := h
  have hit : ∃ l,f l=x := ⟨k,fe⟩
  let l := Nat.find hit
  have bound : l≤k := Nat.find_min' hit fe
  exact ⟨l,f,fs,Nat.find_spec hit,fun t ht =>
    ⟨arcs t (ht.trans_le bound),Nat.find_min hit ht⟩⟩

theorem growth_shared [Fintype α] [Fintype β] (A₀ A : α → β → Prop)
    (inc : ∀ i j,A₀ i j → A i j) (b : α ≃ β) (base : Uses A₀ b)
    (d : ℕ) (size : Fintype.card α ≤ 2^d) :
    number A₀<number A ↔ ∃ i j, arc A b i j ∧ ¬ A₀ i (b j) ∧ reach (arc A b) d j i := by
  rw [growth_marked A₀ A inc b base d size]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,pos,bound,f,fs,fe,arcs⟩ := (reach_iff _ _ _ _).mp hi
    have edge := arcs 0 pos
    simp only [fs,Nat.zero_add] at edge
    have big : 1<k := by
      by_contra! small
      obtain rfl : k=1 := by omega
      exact edge.1.1 fe.symm
    refine ⟨i,f 1,edge.1,edge.2 rfl,(reach_iff _ _ _ _).mpr ?_⟩
    refine ⟨k-1,by omega,by omega,fun t => f (1+t),by simp,?_,?_⟩
    · change f (1+(k-1))=i
      rwa [show 1+(k-1)=k by omega]
    · intro t ht; exact (arcs (1+t) (by omega)).1
  · rintro ⟨i,j,edge,fresh,back⟩
    obtain ⟨k,_,_,walk⟩ := (reach_iff _ _ _ _).mp back
    obtain ⟨l,f,fs,fe,arcs⟩ := first_hit walk
    have firstStep : Walk (marked A₀ A b i) 1 i j := by
      refine ⟨fun t => if t=0 then i else j,by simp,by simp,?_⟩
      intro t tlt
      obtain rfl : t=0 := by omega
      simpa using (show marked A₀ A b i i j from ⟨edge,fun _ => fresh⟩)
    have rest : Walk (marked A₀ A b i) l j i :=
      ⟨f,fs,fe,fun t ht => ⟨(arcs t ht).1,fun eq => ((arcs t ht).2 eq).elim⟩⟩
    obtain ⟨k',g,pos,gs,ge,edges,inj⟩ :=
      simple_based (show ∃ k,0<k ∧ Walk (marked A₀ A b i) k i i from
        ⟨1+l,by omega,walk_join firstStep rest⟩)
    have bound : k'≤Fintype.card α := by simpa using Fintype.card_le_of_injective _ inj
    exact ⟨i,(reach_iff _ _ _ _).mpr ⟨k',pos,bound.trans size,g,gs,ge,edges⟩⟩

/-- Static masks select entries outside the smaller graph. The common
reachability table is computed only once for all candidate new edges. -/
def gainBits {m : ℕ} (edges mask : Fin m → Fin m → Bool) (d : ℕ) : Bool :=
  sweep false (fun i => sweep false (fun j => if mask i j then
    edges i j && reachBits edges d j i else false) m) m

theorem gainBits_spec {m : ℕ} (edges mask : Fin m → Fin m → Bool) (d : ℕ) :
    gainBits edges mask d=true ↔ ∃ i j, edges i j=true ∧ mask i j=true ∧
      reach (fun x y => edges x y=true) d j i := by
  simp only [gainBits,sweep_spec _ _ _ le_rfl,Bool.false_eq_true,false_or,
    Fin.is_lt,true_and]
  apply exists_congr; intro i
  apply exists_congr; intro j
  cases mask i j <;> simp [Bool.and_eq_true,reachBits_spec]

abbrev GainGateIndex (m d : ℕ) :=
  (Fin d × Fin m × Fin m × Fin m) ⊕ (Fin d × Fin m × Fin m × Fin m) ⊕
  (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Fin m

theorem gain_gate_count (m d : ℕ) : Fintype.card (GainGateIndex m d)=2*d*m^3+2*m^2+m := by
  simp [GainGateIndex]; ring

/-- Any positive offset, even one depending on the input dimension. The
size of the extra monotone wiring is independent of this number. -/
theorem offset_wiring {n m : ℕ} (hn : 0<n) (d : ℕ) (hd : m ≤ 2^d) (c : ℕ) (hc : 0<c)
    (out : (Fin n → Fin n → Bool) → Fin m → Fin m → Bool)
    (mono : ∀ A B, (∀ i j,A i j=true → B i j=true) →
      ∀ i j, out A i j=true → out B i j=true)
    (plus : ∀ A,number (fun i j => out A i j=true) = number (fun i j => A i j=true)+c) :
    ∃ (b : Perm (Fin m)) (mask : Fin m → Fin m → Bool), ∀ A,
      (∃ e : Perm (Fin n), ∀ i,A i (e i)=true) ↔
      gainBits (fun i j => if i=j then false else out A i (b j)) mask d=true := by
  classical
  let empty : Fin n → Fin n → Bool := fun _ _ => false
  let A₀ : Fin m → Fin m → Prop := fun i j => out empty i j=true
  have noBase : number (fun i j => empty i j=true)=0 := by
    by_contra hz
    obtain ⟨e,h⟩ := (positive_match _).mp (Nat.pos_of_ne_zero hz)
    simpa [empty] using h ⟨0,hn⟩
  have countBase : number A₀=c := by simpa only [A₀,noBase,Nat.zero_add] using plus empty
  obtain ⟨b,hb⟩ := (positive_match A₀).mp (countBase ▸ hc)
  let mask := fun i j => !(out empty i (b j))
  refine ⟨b,mask,?_⟩
  intro A
  let A' := fun i j => out A i j=true
  let E : Fin m → Fin m → Bool := fun i j => if i=j then false else out A i (b j)
  have inc : ∀ i j,A₀ i j → A' i j := mono empty A (by simp [empty])
  have rel : (fun i j => E i j=true)=arc A' b := by
    funext i j; apply propext; by_cases h : i=j <;> simp [E,A',h,arc]
  have em (i j) : E i j=true ↔ arc A' b i j := by
    change (fun i j => E i j=true) i j ↔ _
    rw [rel]
  have staticMask (i j) : mask i j=true ↔ ¬ A₀ i (b j) := by simp [mask,A₀]
  have decision := growth_shared A₀ A' inc b hb d (by simpa using hd)
  rw [countBase,show number A'=number (fun i j => A i j=true)+c from plus A] at decision
  change (∃ e : Perm (Fin n),Uses (fun i j => A i j=true) e) ↔ gainBits E mask d=true
  rw [← positive_match _,gainBits_spec,rel]
  simp only [em,staticMask]
  exact (show 0<number (fun i j => A i j=true) ↔ c<number (fun i j => A i j=true)+c by omega).trans decision

/-- The cofactor count is the ordinary perfect-matching count on the
two vertex sets with the indicated row and column removed. -/
abbrev Delete (i : α) := {u : α // u≠i}

def restrictPermutation {i j : α} (p : Perm α) (h : p i=j) : Delete i ≃ Delete j :=
  p.subtypeEquiv (fun u => by change (u≠i) ↔ (p u≠j); rw [← h]; exact p.injective.ne_iff.symm)

def extendPermutation [DecidableEq α] {i j : α} (p : Delete i ≃ Delete j) : Perm α :=
  (optionSubtypeNe i).symm.trans (p.optionCongr.trans (optionSubtypeNe j))

@[simp] theorem extend_at [DecidableEq α] {i j : α} (p : Delete i ≃ Delete j) :
    extendPermutation p i=j := by simp [extendPermutation]

theorem extend_away [DecidableEq α] {i j : α} (p : Delete i ≃ Delete j) (u : α) (hu : u≠i) :
    extendPermutation p u=(p ⟨u,hu⟩).val := by
  simp [extendPermutation,optionSubtypeNe_symm_of_ne hu]

def cofactorEquiv (A : α → α → Prop) (i j : α) : Cofactor A i j ≃
    Perfect (fun (u : Delete i) (v : Delete j) => A u.val v.val) := by
  classical
  refine ⟨fun p => ⟨restrictPermutation p.val p.property.1,fun u =>
    p.property.2 u.val u.property⟩,fun e => ⟨extendPermutation e.val,extend_at _,?_⟩,?_,?_⟩
  · intro u hu
    rw [extend_away _ u hu]; exact e.property ⟨u,hu⟩
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro u
    by_cases hu : u=i
    · subst u; exact (extend_at _).trans p.property.1.symm
    · exact extend_away _ u hu
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro u
    apply Subtype.ext
    exact extend_away e.val u.val u.property

theorem border_minor [Fintype α] (A : α → α → Prop) (i j : α) :
    number (border A i j) = number A +
      number (fun (u : Delete i) (v : Delete j) => A u.val v.val) := by
  rw [border_count]
  exact congrArg (number A + ·) (Nat.card_congr (cofactorEquiv A i j))

#print axioms MatchingIncrement.offset_wiring
#print axioms MatchingIncrement.fixed_wiring
#print axioms MatchingIncrement.border_minor
#print axioms MatchingIncrement.gain_gate_count
end MatchingIncrement
