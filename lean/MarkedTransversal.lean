import Mathlib

/-! A linear-size 3SAT reduction for mandatory elements of a transversal and a partition matroid. -/

namespace MarkedTransversal

structure Formula (V C O : Type*) where
  variableOf : O → V
  clauseOf : O → C
  required : O → Bool

variable {V C O : Type*}

def Satisfiable (F : Formula V C O) : Prop :=
  ∃ a : V → Bool, ∀ c : C, ∃ o : O, F.clauseOf o = c ∧ a (F.variableOf o) = F.required o

inductive Token (V O : Type*) where
  | mark
  | truth (i : V) (a : Bool)
  | ticket (o : O)
  | blocker (o : O)
  deriving DecidableEq, Fintype

inductive Seat (V C O : Type*) where
  | variableSeat (i : V)
  | clauseSeat (c : C)
  | leaf (o : O)
  deriving DecidableEq, Fintype

inductive Color (V O : Type*) where
  | mark
  | variableColor (i : V)
  | literalColor (o : O)
  deriving DecidableEq, Fintype

def color : Token V O → Color V O
  | .mark => .mark
  | .truth i _ => .variableColor i
  | .ticket o | .blocker o => .literalColor o

/-- `none` denotes an unassigned token and is never an allowable seat. -/
def allowed (F : Formula V C O) : Token V O → Option (Seat V C O) → Prop
  | .mark, some (.variableSeat _) | .mark, some (.clauseSeat _) => True
  | .truth i _, some (.variableSeat j) => i = j
  | .truth i a, some (.leaf o) => F.variableOf o = i ∧ F.required o ≠ a
  | .ticket o, some (.clauseSeat c) => F.clauseOf o = c
  | .blocker o, some (.leaf p) => o = p
  | _, _ => False

def Valid {E R : Type*} (edge : E → R → Prop) (S : Set E) (m : E → R) : Prop :=
  Set.InjOn m S ∧ ∀ e ∈ S, edge e (m e)

def First (F : Formula V C O) (S : Set (Token V O)) : Prop := ∃ m, Valid (allowed F) S m

def Common (F : Formula V C O) (S : Set (Token V O)) : Prop := First F S ∧ Set.InjOn color S

def OmittingMaximal (F : Formula V C O) : Prop :=
  ∃ S : Set (Token V O), Token.mark ∉ S ∧ Common F S ∧ ∀ T, S ⊆ T → Common F T → T = S

lemma valid_mono {E R : Type*} {edge : E → R → Prop} {S T : Set E} {m : E → R}
    (h : Valid edge T m) (incl : S ⊆ T) : Valid edge S m := ⟨h.1.mono incl,fun e he => h.2 e (incl he)⟩

lemma first_mono {F : Formula V C O} {S T : Set (Token V O)} (h : First F T) (incl : S ⊆ T) : First F S :=
  h.imp (fun _ hg => valid_mono hg incl)

lemma mark_color_unique {e : Token V O} (h : color e = color (Token.mark : Token V O)) : e = .mark := by
  cases e <;> simp_all [color]

lemma add_mark_color {S : Set (Token V O)} (hc : Set.InjOn color S) : Set.InjOn color (insert .mark S) := by
  intro e he t ht eq
  rcases he with h|h <;> rcases ht with k|k
  · exact h.trans k.symm
  · subst e; exact (mark_color_unique eq.symm).symm
  · subst t; exact mark_color_unique eq
  · exact hc h k eq

section Matching
variable {E R : Type*} {edge : E → R → Prop} {S : Set E} {m : E → R}

lemma valid_insert_at [DecidableEq E] (h : Valid edge S m) {v : E} (outside : v ∉ S)
    {q : R} (free : ∀ e ∈ S, m e ≠ q) (ok : edge v q) :
    Valid edge (insert v S) (Function.update m v q) := by
  constructor
  · intro e he t ht eq
    rcases he with hv|he <;> rcases ht with kv|ht
    · exact hv.trans kv.symm
    · subst e
      have ne : t ≠ v := fun z => outside (z ▸ ht)
      simp [Function.update_of_ne ne] at eq
      exact (free t ht eq.symm).elim
    · subst t
      have ne : e ≠ v := fun z => outside (z ▸ he)
      simp [Function.update_of_ne ne] at eq
      exact (free e he eq).elim
    · have en : e ≠ v := fun z => outside (z ▸ he)
      have tn : t ≠ v := fun z => outside (z ▸ ht)
      exact h.1 he ht (by simpa [Function.update_of_ne en,Function.update_of_ne tn] using eq)
  · intro e he
    rcases he with rfl|he
    · simpa using ok
    · have ne : e ≠ v := fun z => outside (z ▸ he)
      simpa [Function.update_of_ne ne] using h.2 e he

lemma valid_move [DecidableEq E] (h : Valid edge S m) {v : E} {q : R} (free : ∀ e ∈ S, m e ≠ q)
    (ok : edge v q) : Valid edge S (Function.update m v q) := by
  constructor
  · intro e he t ht eq
    by_cases en : e = v <;> by_cases tn : t = v
    · exact en.trans tn.symm
    · subst e
      simp [Function.update_of_ne tn] at eq
      exact (free t ht eq.symm).elim
    · subst t
      simp [Function.update_of_ne en] at eq
      exact (free e he eq).elim
    · exact h.1 he ht (by simpa [Function.update_of_ne en,Function.update_of_ne tn] using eq)
  · intro e he
    by_cases en : e = v
    · subst e; simpa using ok
    · simpa [Function.update_of_ne en] using h.2 e he

lemma blocked_occupied (h : Valid edge S m) {v : E} (outside : v ∉ S)
    (blocked : ¬ ∃ g, Valid edge (insert v S) g) (q : R) (ok : edge v q) : ∃ e ∈ S, m e = q := by
  classical
  by_contra! free
  exact blocked ⟨_,valid_insert_at h outside free ok⟩

end Matching

section Positive
variable (F : Formula V C O) (a : V → Bool) (p : C → O)

def chosen (o : O) : Prop := p (F.clauseOf o) = o

def canonical : Set (Token V O)
  | .mark => False
  | .truth i b => b = a i
  | .ticket o => chosen F p o
  | .blocker o => ¬ chosen F p o

lemma chosen_unique {o q : O} (ho : chosen F p o) (hq : chosen F p q) (eq : F.clauseOf o = F.clauseOf q) : o = q :=
  ho.symm.trans ((congrArg p eq).trans hq)

lemma chosen_pick (where_p : ∀ c, F.clauseOf (p c) = c) (c : C) : chosen F p (p c) := by
  simp [chosen,where_p]

lemma canonical_color : Set.InjOn color (canonical F a p) := by
  rintro e he t ht eq
  change canonical F a p e at he
  change canonical F a p t at ht
  cases e <;> cases t <;> simp_all [color,canonical]

lemma canonical_saturated (e : Token V O) (ne : e ≠ .mark) : ∃ t ∈ canonical F a p, color t = color e := by
  cases e with
  | mark => exact (ne rfl).elim
  | truth i b => exact ⟨.truth i (a i),rfl,rfl⟩
  | ticket o | blocker o =>
    by_cases h : chosen F p o
    · exact ⟨.ticket o,h,rfl⟩
    · exact ⟨.blocker o,h,rfl⟩

def initialSeats : Token V O → Option (Seat V C O)
  | .mark => none
  | .truth i _ => some (.variableSeat i)
  | .ticket o => some (.clauseSeat (F.clauseOf o))
  | .blocker o => some (.leaf o)

lemma canonical_matching : Valid (allowed F) (canonical F a p) (initialSeats F) := by
  constructor
  · rintro e he t ht eq
    change canonical F a p e at he
    change canonical F a p t at ht
    cases e <;> cases t <;> simp_all [canonical,initialSeats]
    exact chosen_unique F p he ht eq
  · rintro e he
    change canonical F a p e at he
    cases e <;> simp_all [canonical,initialSeats,allowed]

end Positive

section ForcedSeats
variable {F : Formula V C O} {S : Set (Token V O)} {m : Token V O → Option (Seat V C O)}

lemma blocker_seat (h : Valid (allowed F) S m) {o : O} (mem : .blocker o ∈ S) : m (.blocker o) = some (.leaf o) := by
  have ok := h.2 _ mem
  cases eq : m (.blocker o) with
  | none => simp [eq,allowed] at ok
  | some z => cases z <;> simp_all [allowed]

lemma ticket_seat (h : Valid (allowed F) S m) {o : O} (mem : .ticket o ∈ S) : m (.ticket o) = some (.clauseSeat (F.clauseOf o)) := by
  have ok := h.2 _ mem
  cases eq : m (.ticket o) with
  | none => simp [eq,allowed] at ok
  | some z => cases z <;> simp_all [allowed]

lemma truth_options (h : Valid (allowed F) S m) {i : V} {b : Bool} (mem : .truth i b ∈ S) :
    m (.truth i b) = some (.variableSeat i) ∨
      ∃ o, m (.truth i b) = some (.leaf o) ∧ F.variableOf o = i ∧ F.required o ≠ b := by
  have ok := h.2 _ mem
  cases eq : m (.truth i b) with
  | none => simp [eq,allowed] at ok
  | some z => cases z <;> simp_all [allowed]

lemma mark_options (h : Valid (allowed F) S m) (mem : .mark ∈ S) :
    (∃ i, m .mark = some (.variableSeat i)) ∨ ∃ c, m .mark = some (.clauseSeat c) := by
  have ok := h.2 _ mem
  cases eq : m .mark with
  | none => simp [eq,allowed] at ok
  | some z => cases z <;> simp_all [allowed]

end ForcedSeats

lemma canonical_blocks (F : Formula V C O) (a : V → Bool) (p : C → O)
    (where_p : ∀ c, F.clauseOf (p c) = c) (true_p : ∀ c, a (F.variableOf (p c)) = F.required (p c)) :
    ¬ First F (insert .mark (canonical F a p)) := by
  rintro ⟨m,hm⟩
  have root : (Token.mark : Token V O) ∈ insert .mark (canonical F a p) := Set.mem_insert _ _
  rcases mark_options hm root with ⟨i,seat⟩ | ⟨c,seat⟩
  · have mem : Token.truth i (a i) ∈ insert .mark (canonical F a p) := Set.mem_insert_of_mem _ rfl
    rcases truth_options hm mem with fixed | ⟨o,leaf,var,bad⟩
    · have eq := hm.1 root mem (seat.trans fixed.symm)
      cases eq
    · have other : ¬ chosen F p o := by
        intro hp
        have yes := true_p (F.clauseOf o)
        rw [show p (F.clauseOf o) = o from hp,var] at yes
        exact bad yes.symm
      have inside : Token.blocker o ∈ insert .mark (canonical F a p) := Set.mem_insert_of_mem _ other
      have eq := hm.1 mem inside (leaf.trans (blocker_seat hm inside).symm)
      cases eq
  · have mem : Token.ticket (p c) ∈ insert .mark (canonical F a p) := Set.mem_insert_of_mem _ (chosen_pick F p where_p c)
    have fixed := ticket_seat hm mem
    rw [where_p] at fixed
    have eq := hm.1 root mem (seat.trans fixed.symm)
    cases eq

lemma omitting_of_sat (F : Formula V C O) (h : Satisfiable F) : OmittingMaximal F := by
  classical
  obtain ⟨a,clauses⟩ := h
  choose p where_p true_p using clauses
  refine ⟨canonical F a p,fun h => h,⟨⟨_,canonical_matching F a p⟩,canonical_color F a p⟩,?_⟩
  intro T incl hT
  have no : (Token.mark : Token V O) ∉ T := fun hm => canonical_blocks F a p where_p true_p
    (first_mono hT.1 (Set.insert_subset hm incl))
  apply Set.Subset.antisymm _ incl
  intro e he
  have ne : e ≠ .mark := fun eq => no (eq ▸ he)
  obtain ⟨t,ht,col⟩ := canonical_saturated F a p e ne
  exact hT.2 (incl ht) he col ▸ ht

section ReadMatching
variable {F : Formula V C O} {S : Set (Token V O)} {m : Token V O → Option (Seat V C O)}

lemma variable_occupant (h : Valid (allowed F) S m) (outside : .mark ∉ S) (blocked : ¬ First F (insert .mark S)) (i : V) :
    ∃ b : Bool, Token.truth i b ∈ S ∧ m (.truth i b) = some (.variableSeat i) := by
  obtain ⟨e,he,eq⟩ := blocked_occupied h outside blocked (some (.variableSeat i)) trivial
  have ok := h.2 e he
  rw [eq] at ok
  cases e with
  | mark => exact (outside he).elim
  | truth j b =>
    change j = i at ok
    subst j
    exact ⟨b,he,eq⟩
  | ticket o | blocker o => exact ok.elim

lemma clause_occupant (h : Valid (allowed F) S m) (outside : .mark ∉ S) (blocked : ¬ First F (insert .mark S)) (c : C) :
    ∃ o : O, F.clauseOf o = c ∧ Token.ticket o ∈ S ∧ m (.ticket o) = some (.clauseSeat c) := by
  obtain ⟨e,he,eq⟩ := blocked_occupied h outside blocked (some (.clauseSeat c)) trivial
  have ok := h.2 e he
  rw [eq] at ok
  cases e with
  | mark => exact (outside he).elim
  | ticket o => exact ⟨o,ok,he,eq⟩
  | truth i b | blocker o => exact ok.elim

lemma ticket_leaf_unused (h : Valid (allowed F) S m) (colors : Set.InjOn color S) {o : O}
    (ticket : Token.ticket o ∈ S) {a : Bool} (tm : Token.truth (F.variableOf o) a ∈ S)
    (fixed : m (.truth (F.variableOf o) a) = some (.variableSeat (F.variableOf o))) :
    ∀ e ∈ S, m e ≠ some (.leaf o) := by
  intro e he eq
  have ok := h.2 e he
  rw [eq] at ok
  cases e with
  | mark | ticket q => exact ok.elim
  | blocker q =>
    change q = o at ok
    subst q
    have bad := colors he ticket (by rfl)
    cases bad
  | truth j b =>
    obtain ⟨var,_⟩ := ok
    subst j
    have same := colors he tm (by rfl)
    rw [same,fixed] at eq
    cases eq

lemma sat_of_omitting (F : Formula V C O) (h : OmittingMaximal F) : Satisfiable F := by
  classical
  obtain ⟨S,out,⟨⟨m,hm⟩,colors⟩,maximal⟩ := h
  have blocked : ¬ First F (insert .mark S) := by
    intro fm
    have eq := maximal (insert .mark S) (Set.subset_insert _ _) ⟨fm,add_mark_color colors⟩
    exact out (eq ▸ Set.mem_insert Token.mark S)
  choose a assigned fixed using variable_occupant hm out blocked
  refine ⟨a,?_⟩
  intro c
  obtain ⟨o,hc,ticket,_⟩ := clause_occupant hm out blocked c
  refine ⟨o,hc,?_⟩
  by_contra bad
  let v : Token V O := Token.truth (F.variableOf o) (a (F.variableOf o))
  let q : Option (Seat V C O) := some (.leaf o)
  have free := ticket_leaf_unused hm colors ticket (assigned (F.variableOf o)) (fixed (F.variableOf o))
  have ok : allowed F v q := ⟨rfl,Ne.symm bad⟩
  have moved : Valid (allowed F) S (Function.update m v q) := valid_move hm free ok
  have formerly : m v = some (.variableSeat (F.variableOf o)) := fixed _
  have vacated : ∀ e ∈ S, (Function.update m v q) e ≠ some (.variableSeat (F.variableOf o)) := by
    intro e he eq
    by_cases z : e = v
    · subst e; simp [q] at eq
    · rw [Function.update_of_ne z] at eq
      exact z (hm.1 he (assigned _) (eq.trans formerly.symm))
  exact blocked ⟨_,valid_insert_at moved out vacated trivial⟩

end ReadMatching

/-- This explicit construction reduces satisfiability to the existence of an
inclusion-wise maximal common independent set omitting the marked element. -/
theorem sat_iff_omitting_maximal (F : Formula V C O) : Satisfiable F ↔ OmittingMaximal F :=
  ⟨omitting_of_sat F,sat_of_omitting F⟩

section UniqueMatching
variable {F : Formula V C O} {S : Set (Token V O)} {m k : Token V O → Option (Seat V C O)}

lemma other_bool_unique : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

lemma frozen_leaf (hm : Valid (allowed F) S m) (hk : Valid (allowed F) S k)
    (images : ∀ e ∈ S, ∃ t ∈ S, k t = m e) {i : V} {b : Bool} (inside : Token.truth i b ∈ S) {o : O}
    (leaf : m (.truth i b) = some (.leaf o)) : k (.truth i b) = m (.truth i b) := by
  obtain ⟨t,ht,eq⟩ := images _ inside
  have th := hm.2 _ inside
  rw [leaf] at th
  obtain ⟨vi,bi⟩ := th
  have tk := hk.2 _ ht
  rw [eq,leaf] at tk
  cases t with
  | mark | ticket p => exact tk.elim
  | blocker p =>
    change p = o at tk
    subst p
    have same := hm.1 ht inside ((blocker_seat hm ht).trans leaf.symm)
    cases same
  | truth j c =>
    obtain ⟨vj,bj⟩ := tk
    obtain rfl : j = i := vj.symm.trans vi
    obtain rfl : c = b := other_bool_unique _ _ _ bj bi
    exact eq

lemma matching_unique_same_image (hm : Valid (allowed F) S m) (hk : Valid (allowed F) S k)
    (forward : ∀ e ∈ S, ∃ t ∈ S, k t = m e) (backward : ∀ e ∈ S, ∃ t ∈ S, m t = k e) : Set.EqOn k m S := by
  have nonroot (e : Token V O) (he : e ∈ S) (hne : e ≠ .mark) : k e = m e := by
    cases e with
    | mark => exact (hne rfl).elim
    | ticket o => exact (ticket_seat hk he).trans (ticket_seat hm he).symm
    | blocker o => exact (blocker_seat hk he).trans (blocker_seat hm he).symm
    | truth i b =>
      rcases truth_options hm he with f | ⟨o,leaf,_⟩
      · rcases truth_options hk he with g | ⟨o,leaf,_⟩
        · exact g.trans f.symm
        · exact (frozen_leaf hk hm backward he leaf).symm
      · exact frozen_leaf hm hk forward he leaf
  intro e he
  by_cases h : e = .mark
  · subst e
    obtain ⟨t,ht,eq⟩ := forward _ he
    by_cases z : t = .mark
    · simpa [z] using eq
    · have impossible := hm.1 ht he ((nonroot t ht z).symm.trans eq)
      exact (z impossible).elim
  · exact nonroot e he h

end UniqueMatching

section Minors
variable {I : Type*}

def Supports (F : Formula V C O) (row : I → Seat V C O) (col : I → Token V O) (σ : Equiv.Perm I) : Prop :=
  ∀ j, allowed F (col j) (some (row (σ j)))

lemma supported_unique (F : Formula V C O) (row : I → Seat V C O) (col : I → Token V O)
    (hr : Function.Injective row) (hc : Function.Injective col) {σ τ : Equiv.Perm I}
    (hσ : Supports F row col σ) (hτ : Supports F row col τ) : σ = τ := by
  classical
  let m (π : Equiv.Perm I) := Function.extend col (fun j => some (row (π j))) (fun _ => none)
  have ev (π : Equiv.Perm I) (j : I) : m π (col j) = some (row (π j)) := hc.extend_apply _ _ _
  have valid (π : Equiv.Perm I) (good : Supports F row col π) : Valid (allowed F) (Set.range col) (m π) := by
    constructor
    · rintro e ⟨i,rfl⟩ t ⟨j,rfl⟩ eq
      rw [ev,ev] at eq
      exact congrArg col (π.injective (hr (Option.some.inj eq)))
    · rintro e ⟨j,rfl⟩
      rw [ev]; exact good j
  have same (π ρ : Equiv.Perm I) : ∀ e ∈ Set.range col, ∃ t ∈ Set.range col, m ρ t = m π e := by
    rintro e ⟨j,rfl⟩
    refine ⟨col (ρ.symm (π j)),Set.mem_range_self _,?_⟩
    simp [ev]
  have agree := matching_unique_same_image (valid σ hσ) (valid τ hτ) (same σ τ) (same τ σ)
  ext j
  have h := agree (Set.mem_range_self j)
  rw [ev,ev] at h
  exact (hr (Option.some.inj h)).symm

noncomputable def matrix (F : Formula V C O) (K : Type*) [Zero K] [One K] : Matrix (Seat V C O) (Token V O) K := by
  classical
  exact fun r t => if allowed F t (some r) then 1 else 0

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
open scoped Classical in
lemma det_term (F : Formula V C O) (K : Type*) [CommRing K] (row : I → Seat V C O) (col : I → Token V O)
    (σ : Equiv.Perm I) : (∏ j, matrix F K (row (σ j)) (col j)) =
      if Supports F row col σ then 1 else 0 := by
  classical
  by_cases h : Supports F row col σ
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun j _ => by simp [matrix,h j])
  · rw [if_neg h]
    obtain ⟨j,bad⟩ : ∃ j, ¬ allowed F (col j) (some (row (σ j))) := by simpa [Supports] using h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [matrix,bad])

lemma det_if_supported (F : Formula V C O) (K : Type*) [CommRing K]
    (row : I → Seat V C O) (col : I → Token V O) (hr : Function.Injective row) (hc : Function.Injective col)
    (σ : Equiv.Perm I) (hσ : Supports F row col σ) :
    ((matrix F K).submatrix row col).det = ((Equiv.Perm.sign σ : ℤ) : K) := by
  classical
  rw [Matrix.det_apply',Fintype.sum_eq_single σ]
  · simp [Matrix.submatrix_apply,det_term,hσ]
  · intro τ ne
    have no : ¬ Supports F row col τ := fun hτ => ne (supported_unique F row col hr hc hτ hσ)
    simp [Matrix.submatrix_apply,det_term,no]

lemma det_without_support (F : Formula V C O) (K : Type*) [CommRing K]
    (row : I → Seat V C O) (col : I → Token V O) (h : ¬ ∃ σ, Supports F row col σ) :
    ((matrix F K).submatrix row col).det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  simp [Matrix.submatrix_apply,det_term,show ¬ Supports F row col σ from fun z => h ⟨σ,z⟩]

theorem sparse_matrix_totally_unimodular (F : Formula V C O) (K : Type*) [CommRing K] :
    (matrix F K).IsTotallyUnimodular := by
  classical
  intro d row col hr hc
  by_cases h : ∃ σ, Supports F row col σ
  · obtain ⟨σ,hσ⟩ := h
    rw [det_if_supported F K row col hr hc σ hσ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq|eq
    · exact ⟨1,by simp [eq]⟩
    · exact ⟨-1,by simp [eq]⟩
  · exact ⟨0,by simp [det_without_support F K row col h]⟩

end Minors

section Representation

/-- Independent columns in a matrix admit distinct representatives among their
nonzero entries. This half of the correspondence holds for any finite matrix. -/
lemma nonzero_matching_of_independent {K I R : Type*} [Field K] [Fintype I] [Fintype R]
    (A : Matrix R I K) (ind : LinearIndependent K A.col) :
    ∃ r : I → R, Function.Injective r ∧ ∀ j, A (r j) j ≠ 0 := by
  classical
  let neigh (j : I) := Finset.univ.filter (fun i : R => A i j ≠ 0)
  suffices h : ∀ s : Finset I, s.card ≤ (s.biUnion neigh).card by
    simpa [neigh] using (Finset.all_card_le_biUnion_card_iff_existsInjective' neigh).mp h
  intro s
  let rows := s.biUnion neigh
  have small := ind.comp (fun j : s => j.val) Subtype.val_injective
  have onrows : LinearIndependent K (fun j : s => fun r : rows => A r.val j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g zero j
    apply Fintype.linearIndependent_iff.mp small g _ j
    ext i
    by_cases hi : i ∈ rows
    · have zi := congrFun zero (⟨i,hi⟩ : rows)
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,Matrix.col_apply] using zi
    · simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro t _
      change g t * A i t.val = 0
      apply mul_eq_zero_of_right
      by_contra nz
      exact hi (Finset.mem_biUnion.mpr ⟨t.val,t.property,by simp [neigh,nz]⟩)
  have bound := onrows.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at bound
  exact bound

variable [Fintype V] [Fintype C] [Fintype O]

theorem matrix_represents_first (F : Formula V C O) (K : Type*) [Field K] (S : Set (Token V O)) :
    First F S ↔ LinearIndependent K (fun e : S => (matrix F K).col e.val) := by
  classical
  let _ := Fintype.ofFinite S
  constructor
  · rintro ⟨m,hm⟩
    have seated (e : S) : ∃ r, m e.val = some r := by
      cases eq : m e.val with
      | none =>
        have bad := hm.2 e.val e.property
        rw [eq] at bad
        have none_allowed (v : Token V O) : ¬ allowed F v none := by cases v <;> simp [allowed]
        exact (none_allowed _ bad).elim
      | some r => exact ⟨r,rfl⟩
    choose row ev using seated
    have hr : Function.Injective row := by
      intro i j eq
      apply Subtype.ext
      exact hm.1 i.property j.property ((ev i).trans ((congrArg some eq).trans (ev j).symm))
    have hσ : Supports F row (fun e : S => e.val) (Equiv.refl S) := by
      intro j
      exact ev j ▸ hm.2 j.val j.property
    have det := det_if_supported F K row (fun e : S => e.val) hr Subtype.val_injective (Equiv.refl S) hσ
    have nonzero : ((matrix F K).submatrix row (fun e : S => e.val)).det ≠ 0 := by rw [det]; simp
    let restrict : (Seat V C O → K) →ₗ[K] (S → K) := LinearMap.funLeft K K row
    exact LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero nonzero)
  · intro ind
    let A : Matrix (Seat V C O) S K := fun r e => matrix F K r e.val
    obtain ⟨row,hr,good⟩ := nonzero_matching_of_independent A ind
    let m := Function.extend ((↑) : S → Token V O) (fun e => some (row e)) (fun _ => none)
    have ev (e : S) : m e.val = some (row e) := Subtype.val_injective.extend_apply _ _ _
    refine ⟨m,?_,?_⟩
    · intro i hi j hj eq
      rw [ev ⟨i,hi⟩,ev ⟨j,hj⟩] at eq
      exact congrArg Subtype.val (hr (Option.some.inj eq))
    · intro e he
      let j : S := ⟨e,he⟩
      rw [ev j]
      have nz := good j
      by_contra bad
      exact nz (by simp [A,matrix,j,bad])

end Representation

noncomputable def colorColumn (K : Type*) [Zero K] [One K] (e : Token V O) : Color V O → K := by
  classical
  exact Pi.single (color e) 1

lemma matrix_represents_color (K : Type*) [Field K] (S : Set (Token V O)) :
    Set.InjOn color S ↔ LinearIndependent K (fun e : S => colorColumn K e.val) := by
  classical
  constructor
  · intro h
    apply (Pi.linearIndependent_single_one (Color V O) K).comp (fun e : S => color e.val)
    exact Set.injOn_iff_injective.mp h
  · intro h e he t ht eq
    have same : colorColumn K e = colorColumn K t := by simp [colorColumn,eq]
    exact congrArg Subtype.val (h.injective (a₁ := ⟨e,he⟩) (a₂ := ⟨t,ht⟩) same)

noncomputable def CommonColumns (F : Formula V C O) (K : Type*) [Field K] (S : Set (Token V O)) : Prop :=
  LinearIndependent K (fun e : S => (matrix F K).col e.val) ∧ LinearIndependent K (fun e : S => colorColumn K e.val)

/-- The very same sparse zero-one incidence matrices encode the marked-element
problem over any field, including the two-element field. -/
theorem sat_iff_omitting_columns [Fintype V] [Fintype C] [Fintype O]
    (F : Formula V C O) (K : Type*) [Field K] : Satisfiable F ↔
    ∃ S : Set (Token V O), Token.mark ∉ S ∧ CommonColumns F K S ∧
      ∀ T, S ⊆ T → CommonColumns F K T → T = S := by
  have equival (S : Set (Token V O)) : Common F S ↔ CommonColumns F K S :=
    and_congr (matrix_represents_first F K S) (matrix_represents_color K S)
  rw [sat_iff_omitting_maximal]
  unfold OmittingMaximal
  simp_rw [equival]

abbrev Vertex (V C O : Type*) := Token V O ⊕ Seat V C O

def root : Vertex V C O := .inl .mark

def parent (F : Formula V C O) : Vertex V C O → Vertex V C O
  | .inl .mark => root
  | .inl (.truth i _) => .inr (.variableSeat i)
  | .inl (.ticket o) => .inr (.clauseSeat (F.clauseOf o))
  | .inl (.blocker o) => .inr (.leaf o)
  | .inr (.variableSeat _) | .inr (.clauseSeat _) => root
  | .inr (.leaf o) => .inl (.truth (F.variableOf o) (!F.required o))

def depth : Vertex V C O → ℕ
  | .inl .mark => 0
  | .inr (.variableSeat _) | .inr (.clauseSeat _) => 1
  | .inl (.truth _ _) | .inl (.ticket _) => 2
  | .inr (.leaf _) => 3
  | .inl (.blocker _) => 4

lemma parent_depth (F : Formula V C O) (v : Vertex V C O) (h : v ≠ root) : depth (parent F v) < depth v := by
  rcases v with t|s
  · cases t <;> simp_all [parent,depth,root]
  · cases s <;> simp [parent,depth,root]

def incidenceGraph (F : Formula V C O) : SimpleGraph (Vertex V C O) where
  Adj u v := (u ≠ root ∧ parent F u = v) ∨ (v ≠ root ∧ parent F v = u)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨ne,eq⟩|⟨ne,eq⟩ <;> simpa [eq] using parent_depth F v ne⟩

lemma incidence_edges (F : Formula V C O) (e : Token V O) (s : Seat V C O) :
    (incidenceGraph F).Adj (.inl e) (.inr s) ↔ allowed F e (some s) := by
  change ((_ ≠ _ ∧ _ = _) ∨ (_ ≠ _ ∧ _ = _)) ↔ _
  cases e <;> cases s <;> simp [parent,root,allowed,eq_comm, Bool.eq_not]

lemma reachable_root (F : Formula V C O) (v : Vertex V C O) : (incidenceGraph F).Reachable root v := by
  by_cases h : v = root
  · subst v; exact .rfl
  · have step : (incidenceGraph F).Adj (parent F v) v := Or.inr ⟨h,rfl⟩
    exact (reachable_root F (parent F v)).trans step.reachable
termination_by depth v
decreasing_by exact parent_depth F v h

open Sym2

theorem incidence_isTree [Fintype V] [Fintype C] [Fintype O] (F : Formula V C O) : (incidenceGraph F).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root,reachable_root F⟩,?_⟩
  let edge (v : {v : Vertex V C O // v ≠ root}) : (incidenceGraph F).edgeSet :=
    ⟨s(v.val,parent F v.val),(SimpleGraph.mem_edgeSet _).mpr (Or.inl ⟨v.property,rfl⟩)⟩
  have inj : Function.Injective edge := by
    intro u v eq
    have eq' : s(u.val,parent F u.val) = s(v.val,parent F v.val) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp eq' with ⟨same,_⟩|⟨sym,rev⟩
    · exact Subtype.ext same
    · have hu := parent_depth F u.val u.property
      have hv := parent_depth F v.val v.property
      rw [rev] at hu
      rw [← sym] at hv
      omega
  have onto : Function.Surjective edge := by
    rintro ⟨p,hp⟩
    induction p using Sym2.inductionOn with
    | _ u v =>
      rcases (SimpleGraph.mem_edgeSet _).mp hp with ⟨ne,eq⟩|⟨ne,eq⟩
      · exact ⟨⟨u,ne⟩,Subtype.ext (Sym2.eq_iff.mpr <| Or.inl ⟨rfl,eq⟩)⟩
      · exact ⟨⟨v,ne⟩,Subtype.ext (Sym2.eq_iff.mpr <| Or.inr ⟨rfl,eq⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective edge ⟨inj,onto⟩)]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have one : Fintype.card {v : Vertex V C O // v = root} = 1 := by simp
  have nz : 0 < Fintype.card (Vertex V C O) := @Fintype.card_pos _ _ ⟨root⟩
  omega

/-- Each partition class contains at most two tokens. -/
lemma pair_color_class (c : Color V O) : ∃ e f : Token V O, ∀ v, color v = c → v = e ∨ v = f := by
  cases c with
  | mark => exact ⟨.mark,.mark,fun v h => Or.inl (mark_color_unique h)⟩
  | variableColor i =>
    refine ⟨.truth i false,.truth i true,?_⟩
    intro v h
    cases v <;> simp_all [color]
  | literalColor o =>
    refine ⟨.ticket o,.blocker o,?_⟩
    intro v h
    cases v <;> simp_all [color]

end MarkedTransversal
