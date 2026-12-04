import OMAStatements.S_mo_281138
import Mathlib

namespace ArithmeticFormulaCore

open OMA.S_mo_281138

/-- Every non-singleton valid formula is a terminal (1+1), a one-sided
addition of 1, or a signed fork with two non-singleton operands. -/
inductive Body where
  | cherry
  | bump (left : Bool) (child : Body)
  | fork (times : Bool) (left right : Body)
  deriving DecidableEq

def write : Body → Formula
  | .cherry => .add .one .one
  | .bump true a => .add .one (write a)
  | .bump false a => .add (write a) .one
  | .fork false a b => .add (write a) (write b)
  | .fork true a b => .mul (write a) (write b)

def combine : Bool → Option Body → Option Body → Option (Option Body)
  | false,none,none => some (some .cherry)
  | false,none,some b => some (some (.bump true b))
  | false,some a,none => some (some (.bump false a))
  | c,some a,some b => some (some (.fork c a b))
  | true,_,_ => none

def read : Formula → Option (Option Body)
  | .one => some none
  | .add a b => do combine false (← read a) (← read b)
  | .mul a b => do combine true (← read a) (← read b)

theorem read_write (b : Body) : read (write b)=some (some b) := by
  induction b with
  | cherry => rfl
  | bump c a ih => cases c <;> simp [read,write,combine,ih]
  | fork c a b l r => cases c <;> simp [read,write,combine,l,r]

theorem write_injective : Function.Injective write := by
  intro a b eq
  simpa [read_write] using congrArg read eq

theorem body_value (b : Body) : 2 ≤ value (write b) := by
  induction b with
  | cherry => decide
  | bump c a ih => cases c <;> simp [write,value] <;> omega
  | fork c a b l r =>
    cases c
    · simp [write,value]; omega
    · change 2≤value (write a)*value (write b)
      nlinarith

theorem body_legal (b : Body) : legal (write b)=true := by
  induction b with
  | cherry => rfl
  | bump c a ih => cases c <;> simp [write,legal,ih]
  | fork c a b l r =>
    cases c
    · simp [write,legal,l,r]
    · simp [write,legal,l,r,show 1<value (write a) from body_value a,show 1<value (write b) from body_value b]

def expand : Option Body → Formula
  | none => .one
  | some b => write b

theorem expand_legal (x : Option Body) : legal (expand x)=true := by
  cases x with
  | none => rfl
  | some b => exact body_legal b

theorem legal_representation (f : Formula) :
    legal f=true ↔ ∃ x : Option Body, expand x=f := by
  constructor
  · induction f with
    | one => exact fun _ => ⟨none,rfl⟩
    | add a b l r =>
      intro h
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨s,hs⟩ := l ha
      obtain ⟨t,ht⟩ := r hb
      subst a; subst b
      cases s with
      | none =>
        cases t with
        | none => exact ⟨some .cherry,rfl⟩
        | some v => exact ⟨some (.bump true v),rfl⟩
      | some u =>
        cases t with
        | none => exact ⟨some (.bump false u),rfl⟩
        | some v => exact ⟨some (.fork false u v),rfl⟩
    | mul a b l r =>
      intro h
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨s,hs⟩ := l h.1.1.1
      obtain ⟨t,ht⟩ := r h.1.1.2
      subst a; subst b
      cases s with
      | none => simp [expand,value] at h
      | some u =>
        cases t with
        | none => simp [expand,value] at h
        | some v => exact ⟨some (.fork true u v),rfl⟩
  · rintro ⟨s,rfl⟩; exact expand_legal s

/-- One list of unary orientations per vertex of a signed full binary tree. -/
inductive Decorated where
  | tip (chain : List Bool)
  | fork (chain : List Bool) (times : Bool) (left right : Decorated)
  deriving DecidableEq

def prepend (c : Bool) : Decorated → Decorated
  | .tip s => .tip (c::s)
  | .fork s t a b => .fork (c::s) t a b

def deflate : Body → Decorated
  | .cherry => .tip []
  | .bump c a => prepend c (deflate a)
  | .fork t a b => .fork [] t (deflate a) (deflate b)

def inflate : Decorated → Body
  | .tip s => s.foldr Body.bump .cherry
  | .fork s t a b => s.foldr Body.bump (.fork t (inflate a) (inflate b))

theorem inflate_prepend (c : Bool) (v : Decorated) : inflate (prepend c v)=.bump c (inflate v) := by
  cases v <;> rfl

theorem inflate_deflate (b : Body) : inflate (deflate b)=b := by
  induction b with
  | cherry => rfl
  | bump c a l => simp [deflate,inflate_prepend,l]
  | fork t a b l r => simp [deflate,inflate,l,r]

theorem deflate_inflate (v : Decorated) : deflate (inflate v)=v := by
  induction v with
  | tip s =>
    induction s with
    | nil => rfl
    | cons c s ih =>
      change prepend c (deflate (inflate (.tip s)))=_
      rw [ih]; rfl
  | fork s t a b l r =>
    induction s with
    | nil => simp [inflate,deflate,l,r]
    | cons c s ih =>
      change prepend c (deflate (inflate (.fork s t a b)))=_
      rw [ih]; rfl

def decoratedEquiv : Body ≃ Decorated := ⟨deflate,inflate,inflate_deflate,deflate_inflate⟩

def terminals : Decorated → ℕ
  | .tip _ => 1
  | .fork _ _ a b => terminals a + terminals b

def additions : Decorated → ℕ
  | .tip s => s.length
  | .fork s _ a b => s.length + additions a + additions b

def lis : Decorated → ℕ
  | .tip _ => 1
  | .fork _ true a b => lis a + lis b
  | .fork _ false a b => max (lis a) (lis b)

def cliqueNumber : Formula → ℕ
  | .one => 1
  | .add a b => max (cliqueNumber a) (cliqueNumber b)
  | .mul a b => cliqueNumber a + cliqueNumber b

theorem cliqueNumber_pos (v : Formula) : 1≤cliqueNumber v := by
  induction v with
  | one => rfl
  | add a b l r => exact l.trans (le_max_left _ _)
  | mul a b l r => dsimp [cliqueNumber]; omega

theorem leaves_pos (v : Formula) : 1≤leaves v := by
  induction v with
  | one => rfl
  | add a b l r | mul a b l r => dsimp [leaves]; omega

theorem count_leaves (b : Body) : leaves (write b)=
    2*terminals (deflate b)+additions (deflate b) := by
  induction b with
  | cherry => rfl
  | bump c a ih =>
    have ht : terminals (prepend c (deflate a))=terminals (deflate a) := by cases deflate a <;> rfl
    have hu : additions (prepend c (deflate a))=additions (deflate a)+1 := by
      cases deflate a with
      | tip s => simp [prepend,additions]
      | fork s t l r => simp [prepend,additions]; omega
    cases c <;> simp [write,leaves,deflate,ht,hu] at * <;> omega
  | fork c a b l r => cases c <;> simp [write,leaves,deflate,terminals,additions,l,r] <;> omega

theorem cliqueNumber_lis (b : Body) : cliqueNumber (write b)=lis (deflate b) := by
  induction b with
  | cherry => rfl
  | bump c a ih =>
    have same : lis (prepend c (deflate a))=lis (deflate a) := by
      cases deflate a with
      | tip _ => rfl
      | fork s op x y => cases op <;> rfl
    rw [deflate,same,← ih]
    cases c <;> simp [write,cliqueNumber,cliqueNumber_pos]
  | fork c a b l r => cases c <;> simp [write,cliqueNumber,deflate,lis,l,r]

theorem lower (b : Body) : 2^cliqueNumber (write b) ≤ value (write b) := by
  induction b with
  | cherry => decide
  | bump c a l =>
    cases c <;> simp [write,cliqueNumber,value,cliqueNumber_pos] <;> omega
  | fork c a b l r =>
    cases c
    · change 2^max _ _≤value (write a)+value (write b)
      rcases le_total (cliqueNumber (write a)) (cliqueNumber (write b)) with h|h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · change 2^(cliqueNumber (write a)+cliqueNumber (write b))≤_
      rw [pow_add]; exact Nat.mul_le_mul l r

theorem upper (f : Formula) : value f ≤ leaves f ^ cliqueNumber f := by
  induction f with
  | one => decide
  | add a b l r =>
    let M := max (cliqueNumber a) (cliqueNumber b)
    have la : leaves a ^ cliqueNumber a ≤ leaves a ^ M :=
      pow_le_pow_right₀ (leaves_pos a) (le_max_left _ _)
    have lb : leaves b ^ cliqueNumber b ≤ leaves b ^ M :=
      pow_le_pow_right₀ (leaves_pos b) (le_max_right _ _)
    exact (Nat.add_le_add (l.trans la) (r.trans lb)).trans
      (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (Nat.ne_of_gt (cliqueNumber_pos (.add a b))))
  | mul a b l r =>
    change value a*value b ≤ (leaves a+leaves b)^(cliqueNumber a+cliqueNumber b)
    rw [pow_add]
    exact Nat.mul_le_mul (l.trans (Nat.pow_le_pow_left (by omega) _))
      (r.trans (Nat.pow_le_pow_left (by omega) _))

end ArithmeticFormulaCore

namespace ArithmeticFormulaCore

open OMA.S_mo_281138

/-- Occurrences of 1 are distinguished by their position in the syntax tree. -/
def Leaf : Formula → Type
  | .one => Unit
  | .add a b | .mul a b => Leaf a ⊕ Leaf b

/-- At a sum a value-counting witness selects one child; at a product it
selects one witness in each of the two children. -/
def Witness : Formula → Type
  | .one => Unit
  | .add a b => Witness a ⊕ Witness b
  | .mul a b => Witness a × Witness b

instance witnessFinite (f : Formula) : Finite (Witness f) := by
  induction f with
  | one => exact inferInstanceAs (Finite Unit)
  | add a b l r => let := l; let := r; exact inferInstanceAs (Finite (Witness a ⊕ Witness b))
  | mul a b l r => let := l; let := r; exact inferInstanceAs (Finite (Witness a × Witness b))

theorem witness_count (f : Formula) : Nat.card (Witness f)=value f := by
  induction f with
  | one => simp [Witness,value]
  | add a b l r => change Nat.card (Witness a ⊕ Witness b)=_; rw [Nat.card_sum,l,r]; rfl
  | mul a b l r => change Nat.card (Witness a × Witness b)=_; rw [Nat.card_prod,l,r]; rfl

def chosen : (f : Formula) → Witness f → Leaf f → Prop
  | .one,_,_ => True
  | .add a _,.inl s,.inl i => chosen a s i
  | .add _ b,.inr t,.inr j => chosen b t j
  | .add _ _,.inl _,.inr _ | .add _ _,.inr _,.inl _ => False
  | .mul a _,(s,_),.inl i => chosen a s i
  | .mul _ b,(_,t),.inr j => chosen b t j

theorem chosen_nonempty (f : Formula) (w : Witness f) : ∃ i,chosen f w i := by
  induction f with
  | one => exact ⟨(),trivial⟩
  | add a b l r =>
    cases w with
    | inl x => obtain ⟨i,hi⟩ := l x; exact ⟨Sum.inl i,hi⟩
    | inr x => obtain ⟨i,hi⟩ := r x; exact ⟨Sum.inr i,hi⟩
  | mul a b l r =>
    obtain ⟨i,hi⟩ := l w.1
    exact ⟨Sum.inl i,hi⟩

theorem chosen_ext (f : Formula) (s t : Witness f) (agree : ∀ i, chosen f s i ↔ chosen f t i) :
    s=t := by
  induction f with
  | one => exact Subsingleton.elim (α:=Unit) _ _
  | add a b l r =>
    cases s with
    | inl s =>
      cases t with
      | inl t => exact congrArg Sum.inl (l s t (fun i => agree (.inl i)))
      | inr t =>
        obtain ⟨i,hi⟩ := chosen_nonempty a s
        exact ((agree (.inl i)).mp hi).elim
    | inr s =>
      cases t with
      | inl t =>
        obtain ⟨i,hi⟩ := chosen_nonempty b s
        exact ((agree (.inr i)).mp hi).elim
      | inr t => exact congrArg Sum.inr (r s t (fun i => agree (.inr i)))
  | mul a b l r => exact Prod.ext (l _ _ (fun i => agree (.inl i))) (r _ _ (fun j => agree (.inr j)))

def witnesses (f : Formula) : Set (Set (Leaf f)) := Set.range fun w : Witness f => {i | chosen f w i}

theorem witness_family_count (f : Formula) : Nat.card (witnesses f)=value f := by
  have inj : Function.Injective (fun w : Witness f => {i | chosen f w i}) := by
    intro s t eq
    exact chosen_ext f s t (fun i => Set.ext_iff.mp eq i)
  exact (Nat.card_congr (Equiv.ofInjective _ inj)).symm.trans (witness_count f)

def compatible : (f : Formula) → Leaf f → Leaf f → Prop
  | .one,_,_ => True
  | .add a _,.inl x,.inl y | .mul a _,.inl x,.inl y => compatible a x y
  | .add _ b,.inr x,.inr y | .mul _ b,.inr x,.inr y => compatible b x y
  | .add _ _,.inl _,.inr _ | .add _ _,.inr _,.inl _ => False
  | .mul _ _,.inl _,.inr _ | .mul _ _,.inr _,.inl _ => True

theorem witness_clique (f : Formula) (w : Witness f) (i j : Leaf f) :
    chosen f w i → chosen f w j → compatible f i j := by
  induction f with
  | one => intros; trivial
  | add a b l r =>
    cases w <;> cases i <;> cases j <;> simp [chosen,compatible] <;> first | exact l _ _ _ | exact r _ _ _
  | mul a b l r =>
    cases i <;> cases j <;> simp [compatible] <;> first | exact l _ _ _ | exact r _ _ _

theorem clique_bound (f : Formula) (S : Finset (Leaf f))
    (all : ∀ i ∈ S,∀ j ∈ S,compatible f i j) : S.card ≤ cliqueNumber f := by
  classical
  induction f with
  | one => exact (Finset.card_le_univ (α:=Unit) S).trans_eq (by simp [cliqueNumber])
  | add a b l r =>
    let T : Finset (Leaf a ⊕ Leaf b) := S
    have left := l T.toLeft (fun i hi j hj => all _ (Finset.mem_toLeft.mp hi) _ (Finset.mem_toLeft.mp hj))
    have right := r T.toRight (fun i hi j hj => all _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj))
    change T.card ≤ max _ _
    by_cases h : T.toLeft.Nonempty
    · obtain ⟨i,hi⟩ := h
      have empty : T.toRight=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj; exact all _ (Finset.mem_toLeft.mp hi) _ (Finset.mem_toRight.mp hj)
      rw [← Finset.card_toLeft_add_card_toRight (u:=T),empty,Finset.card_empty,Nat.add_zero]
      exact left.trans (le_max_left _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [← Finset.card_toLeft_add_card_toRight (u:=T),h,Finset.card_empty,Nat.zero_add]
      exact right.trans (le_max_right _ _)
  | mul a b l r =>
    let T : Finset (Leaf a ⊕ Leaf b) := S
    have left := l T.toLeft (fun i hi j hj => all _ (Finset.mem_toLeft.mp hi) _ (Finset.mem_toLeft.mp hj))
    have right := r T.toRight (fun i hi j hj => all _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj))
    change T.card≤cliqueNumber a+cliqueNumber b
    rw [← Finset.card_toLeft_add_card_toRight (u:=T)]
    exact Nat.add_le_add left right

end ArithmeticFormulaCore

#print axioms ArithmeticFormulaCore.legal_representation
#print axioms ArithmeticFormulaCore.decoratedEquiv
#print axioms ArithmeticFormulaCore.count_leaves
#print axioms ArithmeticFormulaCore.cliqueNumber_lis
#print axioms ArithmeticFormulaCore.lower
#print axioms ArithmeticFormulaCore.upper
#print axioms ArithmeticFormulaCore.witness_family_count
#print axioms ArithmeticFormulaCore.witness_clique
#print axioms ArithmeticFormulaCore.clique_bound
