import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R5

-- Step ComplexityTheory.NP_ne_coNP.R5.H1: hypothesis H1 of reduction ComplexityTheory.NP_ne_coNP.R5
-- Credit: @seionwon

/-!
Negating a Boolean-valued verifier preserves polynomial-time computability.
Since `Bool` encodes as a singleton bitstring, composing the output alphabet
equivalence with `Equiv.boolNot` leaves the underlying `FinTM2` machine,
input alphabet, and time polynomial unchanged.
-/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R5.H1 :=
  fun _ ⟨⟨⟨m, i, o⟩, t, h⟩⟩ =>
    ⟨⟨⟨m, i, o.trans .boolNot⟩, t, fun a => by
      simpa [BitstringEncoding.toEncoding] using h a⟩⟩
