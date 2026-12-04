import Mathlib

/-!
# Deciding whether a multiaffine complex polynomial has a zero in a polydisk

Source: https://mathoverflow.net/questions/401492
Credit: @seionwon

The question concerns every dimension, every coefficient and every disk. The
author describes having all of the coefficients and wants a yes/no answer.
We use the full coefficient table in subset order, and the usual open disk.
The word "efficient" is made precise as uniform polynomial time in the
length of that table. Exact ordered-real arithmetic is used so that arbitrary
complex coefficients, centers and positive real radii are supported.

The machine below has natural addresses and a separate real memory. A finite
program may copy, compare, jump, read coefficient components, and perform
the four field operations. Each instruction costs one step. Its real
constants are zero and one. Natural registers use increment and truncated
decrement. Reading out of bounds returns zero. The disk parameters are in
real registers 0, 1 and 2 and the dimension is in natural register 0.
-/

namespace OMA.S_mo_401492

structure Instance where
  dimension : ℕ
  coefficient : Fin (2^dimension) → ℂ
  center : ℂ
  radius : ℝ

/-- Bit i of j indicates that variable i occurs in the monomial of mask j. -/
noncomputable def Instance.eval (p : Instance) (z : Fin p.dimension → ℂ) : ℂ :=
  ∑ j : Fin (2^p.dimension), p.coefficient j *
    ∏ i : Fin p.dimension, if j.val.testBit i.val then z i else 1

def Instance.zeroInDisk (p : Instance) : Prop :=
  ∃ z : Fin p.dimension → ℂ, (∀ i, ‖z i-p.center‖ < p.radius) ∧ p.eval z = 0

noncomputable def Instance.input (p : Instance) (i : ℕ) (imag : Bool) : ℝ :=
  if h : i < 2^p.dimension then
    if imag then (p.coefficient ⟨i,h⟩).im else (p.coefficient ⟨i,h⟩).re
  else 0

inductive Slot where
  | direct (i : ℕ)
  | indirect (i : ℕ)

def Slot.addr (reg : ℕ → ℕ) : Slot → ℕ
  | .direct i => i
  | .indirect i => reg i

inductive Arithmetic where
  | add | sub | mul | div

noncomputable def Arithmetic.eval : Arithmetic → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

inductive Instr where
  | setNat (out : Slot) (v : ℕ)
  | copyNat (out src : Slot)
  | inc (out src : Slot)
  | dec (out src : Slot)
  | setReal (out : Slot) (one : Bool)
  | copyReal (out src : Slot)
  | fieldOp (op : Arithmetic) (out left right : Slot)
  | readCoeff (out index : Slot) (imag : Bool)
  | jump (pc : ℕ)
  | natLt (left right : Slot) (yes no : ℕ)
  | realLt (left right : Slot) (yes no : ℕ)
  | halt (answer : Bool)

structure State where
  pc : ℕ
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ

def State.initial (p : Instance) : State where
  pc := 0
  natReg := Function.update (fun _ => 0) 0 p.dimension
  realReg
    | 0 => p.center.re
    | 1 => p.center.im
    | 2 => p.radius
    | _ => 0

noncomputable def step (code : List Instr) (p : Instance) (s : State) : State := by
  classical
  let addr := Slot.addr s.natReg
  let nat (a : Slot) := s.natReg (addr a)
  let real (a : Slot) := s.realReg (addr a)
  let next := { s with pc := s.pc+1 }
  let putNat (a : Slot) (v : ℕ) := { next with natReg := Function.update s.natReg (addr a) v }
  let putReal (a : Slot) (v : ℝ) := { next with realReg := Function.update s.realReg (addr a) v }
  exact match code[s.pc]? with
  | none | some (.halt _) => s
  | some (.setNat a v) => putNat a v
  | some (.copyNat a b) => putNat a (nat b)
  | some (.inc a b) => putNat a (nat b+1)
  | some (.dec a b) => putNat a (nat b-1)
  | some (.setReal a b) => putReal a (if b then 1 else 0)
  | some (.copyReal a b) => putReal a (real b)
  | some (.fieldOp op a b c) => putReal a (op.eval (real b) (real c))
  | some (.readCoeff a i imag) => putReal a (p.input (nat i) imag)
  | some (.jump k) => { next with pc := k }
  | some (.natLt a b yes no) => { next with pc := if nat a < nat b then yes else no }
  | some (.realLt a b yes no) => { next with pc := if real a < real b then yes else no }

/-- The number of stored real input components, plus one addressable
natural number for the dimension. The input is supplied without a tolerance. -/
def size (p : Instance) : ℕ := 2 * 2^p.dimension + 4

def efficientlyDecidable : Prop :=
  ∃ (code : List Instr) (C d : ℕ), ∀ p : Instance, 0 < p.radius →
    let last := (step code p)^[C*(size p)^d] (State.initial p)
    ∃ output : Bool, code[last.pc]? = some (.halt output) ∧
      (output = true ↔ p.zeroInDisk)

theorem main : efficientlyDecidable := by
  sorry

end OMA.S_mo_401492
