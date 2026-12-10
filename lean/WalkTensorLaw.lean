import WalkBoundarySystem

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix Equiv
open scoped BigOperators ENNReal
open Companion

section Cayley
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Vanishing of a scalar observation on a full dimension's worth of iterates propagates. -/
theorem linear_sequence_zero (L : E →ₗ[ℝ] E) (obs : E →ₗ[ℝ] ℝ) (v : ℕ → E)
    (hstep : ∀ k, v (k+1)=L (v k))
    (hinit : ∀ k<Module.finrank ℝ E, obs (v k)=0) : ∀ n, obs (v n)=0 := by
  let D := Module.finrank ℝ E
  let P := L.charpoly
  have hc : (∑ i ∈ Finset.range (D+1),P.coeff i • (L^i))=0 := by
    calc
      _ = Polynomial.aeval L P := by
        rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
        simp only [P,LinearMap.charpoly_natDegree,D,Algebra.smul_def]
      _ = 0 := L.aeval_self_charpoly
  have htop : P.coeff D=1 := by
    simpa only [P,D,LinearMap.charpoly_natDegree] using L.charpoly_monic.coeff_natDegree
  have iter (t i : ℕ) : (L^i) (v t)=v (t+i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,←hstep]; rfl
  have hrec (t : ℕ) : (∑ i ∈ Finset.range D,P.coeff i*obs (v (t+i)))+obs (v (t+D))=0 := by
    have he := congrArg (fun A : Module.End ℝ E => obs (A (v t))) hc
    simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sum,map_smul,one_smul,smul_eq_mul,
      LinearMap.zero_apply,map_zero,iter,Finset.sum_range_succ,htop] at he
    exact he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<D
    · exact hinit n hn
    · let t := n-D
      have htn : t+D=n := by dsimp [t]; omega
      have h := hrec t
      have hz : ∑ i ∈ Finset.range D,P.coeff i*obs (v (t+i))=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hil := Finset.mem_range.mp hi
        rw [ih _ (by omega),mul_zero]
      simpa only [hz,zero_add,htn] using h

end Cayley

section Product
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
noncomputable def packedRows (r : I → K → ℝ) (k : I → K) : ℝ := ∏ i, r i (k i)

noncomputable def tensorAdvance (A : I → Matrix K K ℝ) : ((I → K) → ℝ) →ₗ[ℝ] ((I → K) → ℝ) :=
  Matrix.toLin' (fun f g : I → K => ∏ i, A i (f i) (g i))

theorem packed_step (A : I → Matrix K K ℝ) (old new : I → K → ℝ)
    (hr : ∀ i k, new i k=∑ j : K, A i k j*old i j) :
    packedRows new=tensorAdvance A (packedRows old) := by
  classical
  funext f
  change (∏ i : I, new i (f i))=∑ g : I → K, (∏ i, A i (f i) (g i))*(∏ i, old i (g i))
  simp_rw [hr]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact Finset.prod_mul_distrib

end Product

section Rows
variable {d : ℕ} [NeZero d]

noncomputable def detObserve (u : Aug d → ℝ) : ((Fin d → Aug d) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ σ : Perm (Aug d), (((Perm.sign σ : ℤ) : ℝ)*u (σ none)) •
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d → Aug d => ℝ) (fun i => σ (some i))

omit [NeZero d] in
theorem det_observe_apply (M : Matrix (Aug d) (Aug d) ℝ) :
    M.det=detObserve (M none) (packedRows (fun i => M (some i))) := by
  classical
  rw [←Matrix.det_transpose,Matrix.det_apply']
  simp only [detObserve,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    packedRows,Matrix.transpose_apply,Fintype.prod_option,mul_assoc]

noncomputable def rowAdvance (c : V d) (hc : c 0≠0) (dir : ℤ) : Matrix (Aug d) (Aug d) ℝ :=
  fun k j => match k,j with
    | none,none => 1
    | none,some _ => 0
    | some _,none => 0
    | some k,some j => ((transfer c hc)^dir) (Pi.single k 1) j

def heading (a : ℕ) (i : Fin d) (s : ℤ) : ℤ := if i.val<a then -s else s

omit [NeZero d] in
theorem boundary_move (a : ℕ) (i : Fin d) (n s : ℤ) :
    boundarySite a (n+s) i=boundarySite a n i+heading a i s := by
  unfold boundarySite heading
  split_ifs <;> ring

noncomputable def orbitRows (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) : (Fin d → Aug d) → ℝ :=
  packedRows (fun i => augMatrix a c hc n (some i))

theorem orbit_step (a : ℕ) (c : V d) (hc : c 0≠0) (n s : ℤ) :
    orbitRows a c hc (n+s)=tensorAdvance (fun i => rowAdvance c hc (heading a i s)) (orbitRows a c hc n) := by
  classical
  apply packed_step
  intro i k
  rw [Fintype.sum_option]
  cases k with
  | none => simp [augMatrix,rowAdvance]
  | some k =>
    simp only [augMatrix,rowAdvance,zero_mul,zero_add]
    rw [boundary_move,eval_translate,←linear_coords]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem det_observe_fixed (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) :
    (augMatrix a c hc n).det=detObserve (augMatrix a c hc 0 none) (orbitRows a c hc n) := by
  have hrow : augMatrix a c hc n none=augMatrix a c hc 0 none := by
    funext k; cases k <;> rfl
  rw [det_observe_apply,hrow]
  rfl

theorem det_propagates (a : ℕ) (c : V d) (hc : c 0≠0) (start s : ℤ)
    (h : ∀ j : ℕ, j<(d+1)^d → (augMatrix a c hc (start+(j : ℤ)*s)).det=0) :
    ∀ j : ℕ, (augMatrix a c hc (start+(j : ℤ)*s)).det=0 := by
  classical
  let L := tensorAdvance (fun i : Fin d => rowAdvance c hc (heading a i s))
  let obs := detObserve (augMatrix a c hc 0 none)
  let v (j : ℕ) := orbitRows a c hc (start+(j : ℤ)*s)
  have dim : Module.finrank ℝ ((Fin d → Aug d) → ℝ)=(d+1)^d := by
    simp [Aug]
  have hv (j : ℕ) : v (j+1)=L (v j) := by
    dsimp [v,L]
    convert orbit_step a c hc (start+(j : ℤ)*s) s using 2
    ring
  have hz (j : ℕ) (hj : j<Module.finrank ℝ ((Fin d → Aug d) → ℝ)) : obs (v j)=0 := by
    exact (det_observe_fixed a c hc _).symm.trans (h _ (dim ▸ hj))
  intro j
  exact (det_observe_fixed a c hc _).trans (linear_sequence_zero L obs v hv hz j)

end Rows
end OMA.IntervalWalk
