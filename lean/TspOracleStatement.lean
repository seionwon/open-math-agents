import Mathlib

/-!
# Recovering an optimal Hamiltonian tour from a partial optimum

Source: https://mathoverflow.net/questions/515627
Credit: @seionwon

The two reconstruction questions use different oracles. On a complete undirected
weighted graph, the cycle oracle gives one unordered edge of some minimum tour.
The path oracle gives the two endpoints of the same minimum path. Either oracle
may break ties adversarially and can be queried on new graphs.

Weights in the question are arbitrary reals. Polynomial time is interpreted
in the ordered real-RAM model with exact arithmetic and comparison, constants
0 and 1, and random access. The program is uniform in the order and weights.
Natural-number registers support addressing, increments, and decrements. An
oracle call on m vertices is charged 1+m² units for its weight matrix. A
polynomial-time implementation of either partial oracle would therefore give
the corresponding full optimization algorithm under the asserted reduction.
-/

namespace OMA.S_mo_515627

inductive Task where
  | cycle | path
deriving DecidableEq

/-- Only entries strictly above the diagonal and within the order are read. -/
structure Graph where
  order : ℕ
  table : ℕ → ℕ → ℝ

noncomputable def Graph.weight (g : Graph) (i j : ℕ) : ℝ :=
  if max i j < g.order ∧ i ≠ j then g.table (min i j) (max i j) else 0

def edges (task : Task) (vs : List ℕ) : List (ℕ × ℕ) :=
  match task with
  | .cycle => vs.zip (vs.rotate 1)
  | .path  => vs.zip vs.tail

noncomputable def cost (task : Task) (g : Graph) (vs : List ℕ) : ℝ :=
  ((edges task vs).map (fun e => g.weight e.1 e.2)).sum

def optimal (task : Task) (g : Graph) (vs : List ℕ) : Prop :=
  vs.Perm (List.range g.order) ∧
    ∀ ws, ws.Perm (List.range g.order) → cost task g vs ≤ cost task g ws

def validOrder (task : Task) (n : ℕ) : Bool :=
  match task with
  | .cycle => decide (3 ≤ n)
  | .path  => decide (2 ≤ n)

def returns (task : Task) (g : Graph) (x y : ℕ) : Prop :=
  ∃ vs, optimal task g vs ∧
    match task with
    | .cycle => (x,y) ∈ edges task vs ∨ (y,x) ∈ edges task vs
    | .path => (vs.head? = some x ∧ vs.getLast? = some y) ∨
               (vs.head? = some y ∧ vs.getLast? = some x)

/-- The call counter permits different valid answers even on repeated queries. -/
abbrev Oracle := ℕ → Graph → ℕ × ℕ

def honest (task : Task) (answer : Oracle) : Prop :=
  ∀ t g, validOrder task g.order = true → returns task g (answer t g).1 (answer t g).2

inductive Slot where
  | direct (i : ℕ)
  | indirect (i : ℕ)

def Slot.addr (r : ℕ → ℕ) : Slot → ℕ
  | .direct i => i
  | .indirect i => r i

inductive Arithmetic where
  | add | sub | mul | div

noncomputable def Arithmetic.eval : Arithmetic → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

inductive Instr where
  | setNat (out : Slot) (n : ℕ)
  | copyNat (out src : Slot)
  | succNat (out src : Slot)
  | predNat (out src : Slot)
  | realBit (out : Slot) (one : Bool)
  | copyReal (out src : Slot)
  | arithmetic (op : Arithmetic) (out left right : Slot)
  | readInput (out row col : Slot)
  | writeQuery (row col value : Slot)
  | jump (pc : ℕ)
  | natLt (left right : Slot) (yes no : ℕ)
  | realLt (left right : Slot) (yes no : ℕ)
  | ask (size first second : Slot)
  | halt

structure State where
  pc : ℕ
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ
  query : ℕ → ℕ → ℝ
  calls : ℕ
  work : ℕ

def State.initial (n : ℕ) : State where
  pc := 0
  natReg := Function.update (fun _ => 0) 0 n
  realReg := fun _ => 0
  query := fun _ _ => 0
  calls := 0
  work := 0

/-- Reading uninitialized registers and matrix entries gives zero. Invalid
small-order queries also return (0,0). Division by zero is totalized to zero. -/
noncomputable def step (code : List Instr) (task : Task) (g : Graph) (answer : Oracle)
    (s : State) : State := by
  classical
  let addr := Slot.addr s.natReg
  let nat (a : Slot) := s.natReg (addr a)
  let real (a : Slot) := s.realReg (addr a)
  let next := { s with pc := s.pc+1, work := s.work+1 }
  let putNat (a : Slot) (v : ℕ) := { next with natReg := Function.update s.natReg (addr a) v }
  let putReal (a : Slot) (v : ℝ) := { next with realReg := Function.update s.realReg (addr a) v }
  exact match code[s.pc]? with
  | none | some .halt => s
  | some (.setNat a v) => putNat a v
  | some (.copyNat a b) => putNat a (nat b)
  | some (.succNat a b) => putNat a (nat b+1)
  | some (.predNat a b) => putNat a (nat b-1)
  | some (.realBit a b) => putReal a (if b then 1 else 0)
  | some (.copyReal a b) => putReal a (real b)
  | some (.arithmetic op a b c) => putReal a (op.eval (real b) (real c))
  | some (.readInput a i j) => putReal a (g.weight (nat i) (nat j))
  | some (.writeQuery i j a) =>
    let u := min (nat i) (nat j)
    let v := max (nat i) (nat j)
    { next with query := Function.update s.query u (Function.update (s.query u) v (real a)) }
  | some (.jump k) => { next with pc := k }
  | some (.natLt a b yes no) => { next with pc := if nat a < nat b then yes else no }
  | some (.realLt a b yes no) => { next with pc := if real a < real b then yes else no }
  | some (.ask size a b) =>
    let m := nat size
    let pair := if validOrder task m then answer s.calls ⟨m,s.query⟩ else (0,0)
    { next with natReg := Function.update (Function.update s.natReg (addr a) pair.1) (addr b) pair.2,
                calls := s.calls+1, work := s.work+1+m*m }

/-- The output is the list in natural cells 0 through n-1 at halt. Halting is
absorbing. The bound covers both instructions and total sizes of oracle queries. -/
def reconstructible (task : Task) : Prop :=
  ∃ (code : List Instr) (c e : ℕ), ∀ (g : Graph) (answer : Oracle),
    validOrder task g.order = true → honest task answer →
    let budget := c*(g.order+1)^e
    let last := (step code task g answer)^[budget] (State.initial g.order)
    code[last.pc]? = some .halt ∧ last.work ≤ budget ∧
      optimal task g ((List.range g.order).map last.natReg)

theorem main : reconstructible .cycle ∧ reconstructible .path := by
  sorry

end OMA.S_mo_515627
