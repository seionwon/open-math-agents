import Mathlib

/-! # Exact finite optimization of fractional edge connectivity -/

namespace FractionalCuts

open Matrix
open scoped Matrix

variable {I E : Type*} [Fintype I] [Fintype E]

noncomputable def total (x : E → ℝ) : ℝ := ∑ j, x j
noncomputable def energy (x : E → ℝ) : ℝ := ∑ j, (x j)^2
noncomputable def step (x d : E → ℝ) (t : ℝ) : E → ℝ := fun j => x j+t*d j
def feasible (A : Matrix I E ℝ) (b : I → ℝ) : Set (E → ℝ) := {x | ∀ i, b i ≤ (A *ᵥ x) i}

omit [Fintype I] in
lemma step_row (A : Matrix I E ℝ) (x d : E → ℝ) (t : ℝ) (i : I) :
    (A *ᵥ step x d t) i = (A *ᵥ x) i+t*(A *ᵥ d) i := by
  classical
  simp only [Matrix.mulVec,dotProduct,step,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma step_total (x d : E → ℝ) (t : ℝ) : total (step x d t) = total x + t*total d := by
  simp [total,step,Finset.sum_add_distrib,Finset.mul_sum]

lemma step_energy (x d : E → ℝ) (t : ℝ) :
    energy (step x d t) + energy (step x d (-t)) = 2*energy x+2*t^2*energy d := by
  simp only [energy,step,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma positive_energy (d : E → ℝ) (hn : d ≠ 0) : 0 < energy d := by
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  exact (sq_pos_of_ne_zero hj).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ j))

lemma common_step (s g : I → ℝ) (h : ∀ i, 0 ≤ s i) (hz : ∀ i, s i = 0 → g i = 0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ i, ε*|g i| ≤ s i := by
  classical
  have localBound (i : I) : ∃ e : ℝ, 0<e ∧ e*|g i| ≤ s i := by
    by_cases zero : s i = 0
    · exact ⟨1,zero_lt_one,by simp [zero,hz i zero]⟩
    · have pos := lt_of_le_of_ne (h i) (Ne.symm zero)
      have denom : 0 < |g i| + 1 := by positivity
      refine ⟨s i/(|g i|+1),div_pos pos denom,?_⟩
      calc
        _ ≤ (s i/(|g i|+1))*(|g i|+1) := by gcongr; linarith
        _ = _ := div_mul_cancel₀ _ denom.ne'
  have finite (t : Finset I) : ∃ e : ℝ, 0<e ∧ ∀ i∈t, e*|g i| ≤ s i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨e,he,hs⟩ := ih
      obtain ⟨f,hf,hi⟩ := localBound i
      refine ⟨min e f,lt_min he hf,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans hi
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hs j hj)
  obtain ⟨e,he,hall⟩ := finite Finset.univ
  exact ⟨e,he,fun i => hall i (Finset.mem_univ _)⟩

omit [Fintype I] in
lemma feasible_step {A : Matrix I E ℝ} {b : I → ℝ} {x d : E → ℝ} {t : ℝ}
    (h : ∀ i, |t| * |(A *ᵥ d) i| ≤ (A *ᵥ x) i-b i) : step x d t ∈ feasible A b := by
  intro i
  rw [step_row]
  have z := neg_abs_le (t*(A *ᵥ d) i)
  rw [abs_mul] at z
  linarith [h i]

lemma minimizing_vertex {A : Matrix I E ℝ} {b : I → ℝ}
    (compact : IsCompact (feasible A b)) (existsFeasible : (feasible A b).Nonempty) :
    ∃ x ∈ feasible A b, (∀ y ∈ feasible A b, total x ≤ total y) ∧
      (∀ d : E → ℝ, (∀ i, (A *ᵥ x) i=b i → (A *ᵥ d) i=0) → d=0) := by
  classical
  have ct : Continuous (total : (E → ℝ) → ℝ) := by unfold total; fun_prop
  have ce : Continuous (energy : (E → ℝ) → ℝ) := by unfold energy; fun_prop
  obtain ⟨x₀,h₀,hmin⟩ := compact.exists_isMinOn existsFeasible ct.continuousOn
  let F := feasible A b ∩ {z | total z = total x₀}
  have fc : IsCompact F := compact.inter_right (isClosed_eq ct continuous_const)
  obtain ⟨x,hx,hmax⟩ := fc.exists_isMaxOn ⟨x₀,h₀,rfl⟩ ce.continuousOn
  have xm (y) (hy : y ∈ feasible A b) : total x ≤ total y := hx.2.trans_le (hmin hy)
  refine ⟨x,hx.1,xm,?_⟩
  intro d hd
  by_contra nz
  obtain ⟨e,he,hs⟩ := common_step (fun i => (A *ᵥ x) i-b i) (A *ᵥ d)
    (fun i => sub_nonneg.mpr (hx.1 i)) (fun i h => hd i (sub_eq_zero.mp h))
  have fp : step x d e ∈ feasible A b := feasible_step (by simpa [abs_of_pos he] using hs)
  have fm : step x d (-e) ∈ feasible A b := feasible_step (by simpa [abs_of_pos he] using hs)
  have plus := xm _ fp
  have minus := xm _ fm
  rw [step_total] at plus minus
  have along : e*total d=0 := by linarith
  have pF : step x d e ∈ F := ⟨fp,by change total (step x d e) = total x₀; rw [step_total,along,add_zero,hx.2]⟩
  have mF : step x d (-e) ∈ F := ⟨fm,by change total (step x d (-e)) = total x₀; rw [step_total,neg_mul,along,neg_zero,add_zero,hx.2]⟩
  have strict := mul_pos (sq_pos_of_pos he) (positive_energy d nz)
  have ep : energy (step x d e) ≤ energy x := hmax pF
  have em : energy (step x d (-e)) ≤ energy x := hmax mF
  nlinarith [step_energy x d e]

variable [DecidableEq E]

def masked [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) : Matrix I E ℤ :=
  fun i j => if i ∈ T then A i j else 0

def maskValues [DecidableEq I] {K : Type*} [Zero K] (T : Finset I) (b : I → K) : I → K :=
  fun i => if i ∈ T then b i else 0

abbrev realMatrix {J K : Type*} (A : Matrix J K ℤ) : Matrix J K ℝ := A.map (Int.castRingHom ℝ)

def gram [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) : Matrix E E ℤ :=
  (masked A T)ᵀ * masked A T

noncomputable def denom [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) : ℤ := (gram A T).det
noncomputable def numer [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) : Matrix E I ℤ :=
  (gram A T).adjugate * (masked A T)ᵀ

noncomputable def candidate [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) (b : I → ℝ) : E → ℝ :=
  fun j => (realMatrix (numer A T) *ᵥ maskValues T b) j/(denom A T:ℝ)

omit [Fintype I] [DecidableEq E] in
lemma masked_row [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) (x : E → ℝ) (i : I) :
    (realMatrix (masked A T) *ᵥ x) i = if i ∈ T then (realMatrix A *ᵥ x) i else 0 := by
  by_cases h : i ∈ T <;> simp [realMatrix,masked,h,Matrix.mulVec,dotProduct]

omit [Fintype E] [DecidableEq E] in
lemma gram_real [DecidableEq I] (A : Matrix I E ℤ) (T : Finset I) :
    realMatrix (gram A T) = (realMatrix (masked A T))ᵀ * realMatrix (masked A T) :=
  (Matrix.map_mul).trans (by rw [Matrix.transpose_map])

lemma adjugate_real (G : Matrix E E ℤ) :
    realMatrix G.adjugate = (realMatrix G).adjugate := (Int.castRingHom ℝ).map_adjugate G

lemma certificate_from_vertex [DecidableEq I] (A : Matrix I E ℤ) (b : I → ℝ) (x : E → ℝ)
    (hv : ∀ d : E → ℝ, (∀ i, (realMatrix A *ᵥ x) i=b i → (realMatrix A *ᵥ d) i=0) → d=0) :
    ∃ T : Finset I, denom A T ≠ 0 ∧ candidate A T b=x := by
  classical
  let T := Finset.univ.filter (fun i => (realMatrix A *ᵥ x) i = b i)
  let R := realMatrix (masked A T)
  let G := realMatrix (gram A T)
  have tight (i) : i ∈ T ↔ (realMatrix A *ᵥ x) i=b i := by simp [T]
  have rowker : R.mulVecLin.ker = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.2
    intro d hd
    apply hv d
    intro i hi
    have eq := congrFun hd i
    change (realMatrix (masked A T) *ᵥ d) i=0 at eq
    simpa only [masked_row,if_pos ((tight i).mpr hi)] using eq
  have gramEq : G=Rᵀ*R := gram_real A T
  have ker : G.mulVecLin.ker = ⊥ := by rw [gramEq,Matrix.ker_mulVecLin_transpose_mul_self]; exact rowker
  have inv : IsUnit G := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp ker)
  have detG : G.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp inv)
  have realDet : (denom A T:ℝ)=G.det := (Int.castRingHom ℝ).map_det (gram A T)
  have q : (denom A T:ℝ) ≠ 0 := realDet.trans_ne detG
  have rhs : R *ᵥ x = maskValues T b := by
    funext i
    change (realMatrix (masked A T) *ᵥ x) i=_
    rw [masked_row]
    by_cases h : i ∈ T <;> simp [maskValues,h,((tight i).mp ·)]
  have nm : realMatrix (numer A T)=G.adjugate*Rᵀ := by
    unfold numer
    rw [realMatrix,Matrix.map_mul,Matrix.transpose_map]
    exact congrArg (· * Rᵀ) (adjugate_real _)
  have mult : realMatrix (numer A T) *ᵥ maskValues T b = G.det • x := by
    rw [nm,← rhs,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec x Rᵀ R,← gramEq,Matrix.mulVec_mulVec,G.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  refine ⟨T,by exact_mod_cast q,?_⟩
  funext j
  rw [candidate,div_eq_iff q]
  have eq := congrFun mult j
  simpa [realDet,mul_comm] using eq

lemma optimal_finite_candidate [DecidableEq I] (A : Matrix I E ℤ) (b : I → ℝ)
    (hc : IsCompact (feasible (realMatrix A) b)) (hne : (feasible (realMatrix A) b).Nonempty) :
    ∃ T : Finset I, denom A T ≠ 0 ∧ candidate A T b ∈ feasible (realMatrix A) b ∧
      ∀ y ∈ feasible (realMatrix A) b, total (candidate A T b) ≤ total y := by
  obtain ⟨x,hx,hm,hv⟩ := minimizing_vertex hc hne
  obtain ⟨T,hT,e⟩ := certificate_from_vertex A b x hv
  exact ⟨T,hT,e ▸ hx,e ▸ hm⟩

lemma integer_grid [DecidableEq I] (A : Matrix I E ℤ) (b : I → ℝ) {L : ℝ} (hL : 0<L)
    (z : I → ℤ) (hz : ∀ i, (z i:ℝ) = L*b i) (T : Finset I) (hT : denom A T ≠ 0) :
    ∃ u : E → ℤ, ∀ j, (u j:ℝ) = L*(denom A T:ℝ)*candidate A T b j := by
  let M := numer A T
  refine ⟨M *ᵥ maskValues T z,?_⟩
  intro j
  have scaled : (Int.castRingHom ℝ) ∘ maskValues T z = L • maskValues T b := by
    funext i
    by_cases hi : i ∈ T <;> simp [maskValues,hi,hz,smul_eq_mul]
  have eq := (Int.castRingHom ℝ).map_mulVec M (maskValues T z) j
  rw [scaled,Matrix.mulVec_smul] at eq
  have realNonzero : (denom A T:ℝ) ≠ 0 := by exact_mod_cast hT
  change ((M *ᵥ maskValues T z) j:ℝ) = _
  calc
    _ = L*(realMatrix M *ᵥ maskValues T b) j := eq
    _ = _ := by unfold candidate; dsimp [M]; field_simp

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Cut (V : Type*) [Fintype V] := {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ}
abbrev Constraint (V E : Type*) [Fintype V] := E ⊕ (E ⊕ Cut V)

def crosses (l r : E → V) (S : Finset V) (j : E) : Prop :=
  ¬(l j ∈ S ↔ r j ∈ S)

instance (l r : E → V) (S : Finset V) (j : E) : Decidable (crosses l r S j) := by unfold crosses; infer_instance

def netRows (l r : E → V) : Matrix (Constraint V E) E ℤ
  | Sum.inl i,j => if j=i then 1 else 0
  | Sum.inr (Sum.inl i),j => if j=i then -1 else 0
  | Sum.inr (Sum.inr S),j => if crosses l r S.val j then 1 else 0

def netRhs {K : Type*} [Zero K] [Neg K] (cap : E → K) (k : K) : Constraint V E → K
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl j) => -(cap j)
  | Sum.inr (Sum.inr _) => k

noncomputable def cutValue (l r : E → V) (S : Finset V) (x : E → ℝ) : ℝ :=
  ∑ j, if crosses l r S j then x j else 0

def admissible (l r : E → V) (cap : E → ℝ) (k : ℝ) : Set (E → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧ ∀ S : Cut V, k ≤ cutValue l r S.val x}

lemma net_low (l r : E → V) (j : E) (x : E → ℝ) :
    (realMatrix (netRows l r) *ᵥ x) (.inl j) = x j := by
  simp [realMatrix,Matrix.mulVec,dotProduct,netRows,ite_mul]

lemma net_high (l r : E → V) (j : E) (x : E → ℝ) :
    (realMatrix (netRows l r) *ᵥ x) (.inr (.inl j)) = -x j := by
  simp [realMatrix,Matrix.mulVec,dotProduct,netRows,ite_mul]

lemma net_cross (l r : E → V) (S : Cut V) (x : E → ℝ) :
    (realMatrix (netRows l r) *ᵥ x) (.inr (.inr S)) = cutValue l r S.val x := by
  simp [realMatrix,Matrix.mulVec,dotProduct,netRows,ite_mul,cutValue]

lemma encode_cuts (l r : E → V) (cap : E → ℝ) (k : ℝ) :
    feasible (realMatrix (netRows l r)) (netRhs cap k) = admissible l r cap k := by
  ext x
  constructor
  · intro h
    refine ⟨fun j => ⟨?_,?_⟩,fun S => ?_⟩
    · simpa only [netRhs,net_low] using h (.inl j)
    · simpa only [netRhs,net_high,neg_le_neg_iff] using h (.inr (.inl j))
    · simpa only [netRhs,net_cross] using h (.inr (.inr S))
  · rintro ⟨h,c⟩ (j | (j | S))
    · simpa only [netRhs,net_low] using (h j).1
    · simpa only [netRhs,net_high,neg_le_neg_iff] using (h j).2
    · simpa only [netRhs,net_cross] using c S

omit [Fintype I] [DecidableEq E] in
lemma feasible_closed (A : Matrix I E ℝ) (b : I → ℝ) : IsClosed (feasible A b) := by
  have eq : feasible A b = ⋂ i, {x | b i ≤ (A *ᵥ x) i} := by ext; simp [feasible]
  rw [eq]
  apply isClosed_iInter
  intro i
  apply isClosed_le continuous_const
  unfold Matrix.mulVec dotProduct
  fun_prop

lemma compact_cuts (l r : E → V) (cap : E → ℝ) (k : ℝ) : IsCompact (admissible l r cap k) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0:E→ℝ) cap)).of_isClosed_subset
  · rw [← encode_cuts]; exact feasible_closed _ _
  · intro x h
    exact ⟨fun j => (h.1 j).1,fun j => (h.1 j).2⟩

omit [DecidableEq E] in
lemma feasible_iff_capacity (l r : E → V) (cap : E → ℝ) (k : ℝ) (hc : ∀ j, 0 ≤ cap j) :
    (admissible l r cap k).Nonempty ↔ ∀ S : Cut V, k ≤ cutValue l r S.val cap := by
  constructor
  · rintro ⟨x,hx⟩ S
    apply (hx.2 S).trans
    apply Finset.sum_le_sum
    intro j _
    by_cases h : crosses l r S.val j <;> simp [h,(hx.1 j).2]
  · intro hs
    exact ⟨cap,fun j => ⟨hc j,le_rfl⟩,hs⟩

theorem exact_cut_installation (l r : E → V) (cap : E → ℝ) (k : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (hs : ∀ S : Cut V, k ≤ cutValue l r S.val cap) :
    ∃ T : Finset (Constraint V E), denom (netRows l r) T ≠ 0 ∧
      candidate (netRows l r) T (netRhs cap k) ∈ admissible l r cap k ∧
      ∀ x ∈ admissible l r cap k, total (candidate (netRows l r) T (netRhs cap k)) ≤ total x := by
  classical
  have compact := compact_cuts l r cap k
  have nonempty := (feasible_iff_capacity l r cap k hc).mpr hs
  rw [← encode_cuts] at compact nonempty
  simpa only [encode_cuts] using optimal_finite_candidate _ _ compact nonempty

theorem optimal_grid_installation (l r : E → V) (cap : E → ℝ) (k L : ℝ) (hL : 0<L)
    (c : E → ℤ) (z : ℤ) (hcInt : ∀ j, (c j:ℝ)=L*cap j) (hkInt : (z:ℝ)=L*k)
    (hc : ∀ j, 0 ≤ cap j) (hs : ∀ S : Cut V, k ≤ cutValue l r S.val cap) :
    ∃ (T : Finset (Constraint V E)) (u : E → ℤ) (x : E → ℝ),
      denom (netRows l r) T ≠ 0 ∧ (∀ j, (u j:ℝ)=L*(denom (netRows l r) T:ℝ)*x j) ∧
      x ∈ admissible l r cap k ∧ ∀ y ∈ admissible l r cap k, total x ≤ total y := by
  classical
  obtain ⟨T,ht,hx,hm⟩ := exact_cut_installation l r cap k hc hs
  have integralRhs (i : Constraint V E) : ((netRhs c z i:ℤ):ℝ)=L*netRhs cap k i := by
    rcases i with j | (j | S) <;> simp [netRhs,hcInt,hkInt]
  obtain ⟨u,hu⟩ := integer_grid _ _ hL _ integralRhs T ht
  exact ⟨T,u,_,ht,hu,hx,hm⟩

lemma unit_abs (z : ℤˣ) : |(z:ℤ)|=1 := by
  rcases Int.units_eq_one_or z with rfl|rfl <;> norm_num

lemma determinant_bound (B : Matrix E E ℤ) (hB : ∀ i j, |B i j| ≤ 1) :
    |B.det| ≤ (Fintype.card E).factorial := by
  classical
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm E, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,Int.cast_id,unit_abs,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _ : E, (1:ℤ) := Finset.prod_le_prod (by intros; positivity) (fun i _ => hB _ _)
        _ = 1 := by simp
    _ = _ := by simp [Fintype.card_perm]

lemma square_active_basis (A : Matrix I E ℤ) (b : I → ℝ) (x : E → ℝ)
    (hv : ∀ d : E → ℝ, (∀ i, (realMatrix A *ᵥ x) i=b i → (realMatrix A *ᵥ d) i=0) → d=0) :
    ∃ f : E → I, (A.submatrix f id).det ≠ 0 ∧ realMatrix (A.submatrix f id) *ᵥ x = b ∘ f := by
  classical
  let Tight := {i : I // (realMatrix A *ᵥ x) i=b i}
  let _ : Fintype Tight := Fintype.ofFinite _
  let M : Matrix Tight E ℝ := (realMatrix A).submatrix Subtype.val id
  have hk : M.mulVecLin.ker = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.2
    intro d hd
    exact hv d (fun i h => congrFun hd (⟨i,h⟩ : Tight))
  have rk : M.rank=Fintype.card E := (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)).trans (Module.finrank_pi ℝ)
  obtain ⟨K,a,ha,hspan,hli⟩ := exists_linearIndependent' ℝ M.row
  let _ : Finite K := Finite.of_injective a ha
  let _ : Fintype K := Fintype.ofFinite K
  have cards : Fintype.card E = Fintype.card K := calc
    _ = M.rank := rk.symm
    _ = _ := by rw [Matrix.rank_eq_finrank_span_row,← hspan,finrank_span_eq_card hli]
  let e : E ≃ K := Fintype.equivOfCardEq cards
  let f : E → I := fun j => (a (e j)).val
  let B := A.submatrix f id
  have independent : LinearIndependent ℝ (realMatrix B).row := hli.comp e e.injective
  have nonzero := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp independent))
  have eq : (B.det:ℝ)=(realMatrix B).det := (Int.castRingHom ℝ).map_det B
  refine ⟨f,by intro h; apply nonzero; rw [← eq]; exact_mod_cast h,?_⟩
  funext j
  exact (a (e j)).property

lemma small_grid {A : Matrix I E ℤ} (b : I → ℝ) (x : E → ℝ) (L : ℝ)
    (z : I → ℤ) (hz : ∀ i, (z i:ℝ)=L*b i) (hA : ∀ i j, |A i j| ≤ 1)
    (hv : ∀ d : E → ℝ, (∀ i, (realMatrix A *ᵥ x) i=b i → (realMatrix A *ᵥ d) i=0) → d=0) :
    ∃ q : ℤ, 0<q ∧ q ≤ (Fintype.card E).factorial ∧ ∃ u : E → ℤ, ∀ j, (u j:ℝ)=L*(q:ℝ)*x j := by
  classical
  obtain ⟨f,nonzero,h⟩ := square_active_basis A b x hv
  let B := A.submatrix f id
  let G := realMatrix B
  have realDet : (B.det:ℝ)=G.det := (Int.castRingHom ℝ).map_det B
  have grd (j : E) : ((B.adjugate *ᵥ (z ∘ f)) j:ℝ)=L*(B.det:ℝ)*x j := by
    have hz' : (Int.castRingHom ℝ) ∘ (z ∘ f) = L • (b ∘ f) := by ext i; exact hz _
    have eq := (Int.castRingHom ℝ).map_mulVec B.adjugate (z ∘ f) j
    change ((B.adjugate *ᵥ (z ∘ f)) j:ℝ) = (realMatrix B.adjugate *ᵥ ((Int.castRingHom ℝ) ∘ (z ∘ f))) j at eq
    rw [eq,hz',Matrix.mulVec_smul,← h,adjugate_real,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    change L*(G.det*x j) = _
    rw [realDet,mul_assoc]
  have bound := determinant_bound B (fun i j => hA (f i) j)
  refine ⟨|B.det|,abs_pos.mpr nonzero,bound,?_⟩
  by_cases hpos : 0 ≤ B.det
  · rw [abs_of_nonneg hpos]
    exact ⟨_,grd⟩
  · rw [abs_of_neg (lt_of_not_ge hpos)]
    refine ⟨-(B.adjugate *ᵥ (z ∘ f)),fun j => ?_⟩
    simp only [Pi.neg_apply,Int.cast_neg,grd]
    ring

omit [Fintype E] in
lemma coefficients_unit (l r : E → V) (i : Constraint V E) (j : E) : |netRows l r i j| ≤ 1 := by
  rcases i with a | (a | S) <;> simp only [netRows] <;> split_ifs <;> norm_num

theorem optimal_factorial_grid (l r : E → V) (cap : E → ℝ) (k L : ℝ)
    (c : E → ℤ) (z : ℤ) (hcInt : ∀ j, (c j:ℝ)=L*cap j) (hkInt : (z:ℝ)=L*k)
    (hc : ∀ j, 0 ≤ cap j) (hs : ∀ S : Cut V, k ≤ cutValue l r S.val cap) :
    ∃ (q : ℤ) (u : E → ℤ) (x : E → ℝ), 0<q ∧ q ≤ (Fintype.card E).factorial ∧
      (∀ j, (u j:ℝ)=L*(q:ℝ)*x j) ∧ x ∈ admissible l r cap k ∧
      ∀ y ∈ admissible l r cap k, total x ≤ total y := by
  classical
  have compact := compact_cuts l r cap k
  have nonempty := (feasible_iff_capacity l r cap k hc).mpr hs
  rw [← encode_cuts] at compact nonempty
  obtain ⟨x,hx,hm,hv⟩ := minimizing_vertex compact nonempty
  have integralRhs (i : Constraint V E) : ((netRhs c z i:ℤ):ℝ)=L*netRhs cap k i := by
    rcases i with j | (j | S) <;> simp [netRhs,hcInt,hkInt]
  obtain ⟨q,pos,bound,u,hu⟩ := small_grid _ _ _ _ integralRhs (coefficients_unit l r) hv
  rw [encode_cuts] at hx hm
  exact ⟨q,u,x,pos,bound,hu,hx,hm⟩

lemma adjugate_bound (B : Matrix E E ℤ) (hB : ∀ i j, |B i j| ≤ 1) (i j : E) :
    |B.adjugate i j| ≤ (Fintype.card E).factorial := by
  rw [Matrix.adjugate_apply]
  apply determinant_bound
  intro a b
  by_cases equal : a=j
  · subst a
    by_cases hb : b=i <;> simp [Matrix.updateRow_self,hb]
  · rw [Matrix.updateRow_ne equal]
    exact hB _ _

theorem real_arithmetic_catalog (l r : E → V) (cap : E → ℝ) (k : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (hs : ∀ S : Cut V, k ≤ cutValue l r S.val cap) :
    ∃ (q : ℤ) (f : E → Constraint V E) (C : Matrix E E ℤ) (x : E → ℝ),
      0<q ∧ q ≤ (Fintype.card E).factorial ∧ (∀ i j, |C i j| ≤ (Fintype.card E).factorial) ∧
      (∀ j, x j=(∑ h, (C j h:ℝ)*netRhs cap k (f h))/(q:ℝ)) ∧ x ∈ admissible l r cap k ∧
      ∀ y ∈ admissible l r cap k, total x ≤ total y := by
  classical
  have compact := compact_cuts l r cap k
  have nonempty := (feasible_iff_capacity l r cap k hc).mpr hs
  rw [← encode_cuts] at compact nonempty
  obtain ⟨x,hx,hm,hv⟩ := minimizing_vertex compact nonempty
  obtain ⟨f,nonzero,eq⟩ := square_active_basis _ _ _ hv
  let B := (netRows l r).submatrix f id
  let G := realMatrix B
  let q := B.det
  have nz : (q:ℝ) ≠ 0 := by exact_mod_cast nonzero
  have db : |q| ≤ (Fintype.card E).factorial := determinant_bound B (fun i j => coefficients_unit _ _ (f i) j)
  have cb : ∀ i j, |B.adjugate i j| ≤ (Fintype.card E).factorial :=
    adjugate_bound B (fun i j => coefficients_unit _ _ (f i) j)
  have realDet : (q:ℝ)=G.det := (Int.castRingHom ℝ).map_det B
  have scaled : realMatrix B.adjugate *ᵥ (netRhs cap k ∘ f) = (q:ℝ) • x := by
    rw [← eq,adjugate_real,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,realDet]
  rw [encode_cuts] at hx hm
  by_cases pos : 0<q
  · refine ⟨q,f,B.adjugate,x,pos,(abs_of_pos pos) ▸ db,cb,fun j => ?_,hx,hm⟩
    apply (eq_div_iff nz).mpr
    have entry : (q:ℝ)*x j = ∑ i, (B.adjugate j i:ℝ)*netRhs cap k (f i) := (congrFun scaled j).symm
    exact (mul_comm _ _).trans entry
  · have neg : q<0 := lt_of_le_of_ne (le_of_not_gt pos) nonzero
    refine ⟨-q,f,-B.adjugate,x,neg_pos.mpr neg,(abs_of_neg neg) ▸ db,by simpa only [Matrix.neg_apply,abs_neg] using cb,fun j => ?_,hx,hm⟩
    rw [Int.cast_neg,eq_div_iff (neg_ne_zero.mpr nz)]
    have h : (∑ i, (B.adjugate j i:ℝ)*netRhs cap k (f i))=(q:ℝ)*x j := congrFun scaled j
    simp only [Matrix.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,h]; ring

end FractionalCuts
