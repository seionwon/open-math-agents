import OMAStatements.S_mo_359966
import Mathlib

-- Credit: @seionwon
namespace OMA.R_mo_359966_R1
open OMA.S_mo_359966 Filter Set
open scoped Topology
noncomputable section

/-- Termwise differential equation and endpoint tail continuity for the
regular power series. This concerns one explicitly specified matrix series. -/
def H1 : Prop := ∀ (n : ℕ) (A : Operator n), ContinuousAt (tailR A) 0 ∧
  ∀ (v : V n) (r : ℝ), 0 < r → HasDerivAt (fun t => jet (regular A) t v)
    (field A r (jet (regular A) r v)) r

/-- The corresponding termwise identities for the concrete logarithmic column. -/
def H2 : Prop := ∀ (n : ℕ) (A : Operator n), ContinuousAt (tailS A) 0 ∧
  ∀ (v : V n) (r : ℝ), 0 < r → HasDerivAt (fun t => jet (singular A) t v)
    (field A r (jet (singular A) r v)) r

theorem family_solves (h1 : H1) (h2 : H2) {n} (A : Operator n) (p : Phase n) (R : ℝ) :
    Solves A R (fun t => family A t p) := by
  intro r hr
  convert ((h2 n A).2 p.1 r hr.1).add ((h1 n A).2 p.2 r hr.1) using 1 <;>
    first | rfl' | simp [family]

private theorem logScale :
    Tendsto (fun r : ℝ => r^2 * Real.log r / 2) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_comm, Real.rpow_ofNat] using
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<2)).div_const 2

private theorem err_lim (h1 : H1) (h2 : H2) {n} (A : Operator n) (p : Phase n) :
    Tendsto (err A p) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow 2
  have hR (v : V n) : Tendsto (fun t => tailR A t v) (𝓝[>] 0) (𝓝 (tailR A 0 v)) := (((h1 n A).1.clm_apply continuousAt_const).tendsto :
    Tendsto (fun t => tailR A t v) (𝓝 0) (𝓝 _)).mono_left nhdsWithin_le_nhds
  have hS (v : V n) : Tendsto (fun t => tailS A t v) (𝓝[>] 0) (𝓝 (tailS A 0 v)) := (((h2 n A).1.clm_apply continuousAt_const).tendsto :
    Tendsto (fun t => tailS A t v) (𝓝 0) (𝓝 _)).mono_left nhdsWithin_le_nhds
  unfold err
  simpa only [zero_smul,add_zero] using
    (ht.smul ((hR p.2).add (hS p.1))).add (logScale.smul (hR (A p.1)))

private theorem value (n) (A : Operator n) (r : ℝ) (p : Phase n) :
    (family A r p).1 = r⁻¹ • p.1 + r • ((Real.log r/2) • A p.1 + p.2 + err A p r) := by
  ext i
  simp [family,jet,singular,regular,err,Pi.smul_apply,smul_eq_mul]
  ring

private theorem family_expands (h1 : H1) (h2 : H2) {n} (A : Operator n) (p : Phase n) :
    Expansion A (fun t => family A t p) p := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow 2
  have hE := err_lim h1 h2 A p
  have hb := (tendsto_const_nhds (x := p.2) (f := 𝓝[>] (0:ℝ))).add hE
  constructor
  · have hv := ((tendsto_const_nhds (x := p.1)).add
        (logScale.smul (tendsto_const_nhds (x := A p.1)))).add (ht.smul hb)
    apply (show Tendsto _ _ (𝓝 p.1) by simpa using hv).congr'
    filter_upwards [hp] with r hr
    rw [value]
    ext i
    simp [Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · apply (show Tendsto _ _ (𝓝 p.2) by simpa using hb).congr'
    filter_upwards [hp] with r hr
    rw [value]
    ext i
    simp [Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

private theorem unique_params {n} {A : Operator n} {Y Z : ℝ → Phase n} {p q : Phase n}
    (eq : Y =ᶠ[𝓝[>] 0] Z) (hp : Expansion A Y p) (hq : Expansion A Z q) : p = q := by
  have h : p.1 = q.1 := tendsto_nhds_unique (hp.1.congr' (eq.mono fun r hr => by rw [hr])) hq.1
  apply Prod.ext h
  exact tendsto_nhds_unique (hp.2.congr' (eq.mono fun r hr => by rw [hr,h])) hq.2

private theorem cauchy_unique {n} (A : Operator n) {R t₀ : ℝ} (h₀ : t₀ ∈ Ioo 0 R)
    {Y Z : ℝ → Phase n} (hY : Solves A R Y) (hZ : Solves A R Z)
    (h : Y t₀ = Z t₀) : EqOn Y Z (Ioo 0 R) := by
  intro x hx
  let a := min t₀ x / 2
  let b := (max t₀ x + R) / 2
  have ha : 0 < a := half_pos (lt_min h₀.1 hx.1)
  have hb : b < R := by dsimp [b]; have := max_lt h₀.2 hx.2; linarith
  have ht₀ : t₀ ∈ Ioo a b := by
    constructor
    · have := min_le_left t₀ x; dsimp [a]; linarith [h₀.1]
    · have := le_max_left t₀ x; dsimp [b]; linarith [h₀.2]
  have htx : x ∈ Ioo a b := by
    constructor
    · have := min_le_right t₀ x; dsimp [a]; linarith [hx.1]
    · have := le_max_right t₀ x; dsimp [b]; linarith [hx.2]
  have inside : Ioo a b ⊆ Ioo 0 R := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hc : ContinuousOn (fun t => ‖field A t‖) (Icc a b) := by
    intro t ht
    have hn : t ≠ 0 := (ha.trans_le ht.1).ne'
    apply ContinuousAt.continuousWithinAt
    simp only [field,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    fun_prop (disch := positivity)
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hc
  apply ODE_solution_unique_of_mem_Ioo (v := fun t u => field A t u)
    (s := fun _ => Set.univ) (K := K.toNNReal) ?_ ht₀
    (fun t ht => ⟨hY _ (inside ht),Set.mem_univ _⟩)
    (fun t ht => ⟨hZ _ (inside ht),Set.mem_univ _⟩) h htx
  intro t ht
  apply (field A t).lipschitz.lipschitzOnWith.weaken
  have hn := hK (Set.mem_image_of_mem (fun t => ‖field A t‖) (show t ∈ Icc a b from ⟨ht.1.le,ht.2.le⟩))
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, Real.coe_toNNReal _ ((norm_nonneg _).trans hn)] using hn

theorem main : H1 → H2 → type_of% @OMA.S_mo_359966.main := by
  intro h1 h2 n A R hR
  let t₀ := R/2
  have ht : t₀ ∈ Ioo 0 R := by constructor <;> dsimp [t₀] <;> linarith
  have eventual {Y Z : ℝ → Phase n} (h : EqOn Y Z (Ioo 0 R)) : Y =ᶠ[𝓝[>] 0] Z := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t hx
    exact h hx
  have hi : Function.Injective (family A t₀) := by
    intro p q h
    exact unique_params (eventual (cauchy_unique A ht (family_solves h1 h2 A p R)
      (family_solves h1 h2 A q R) h)) (family_expands h1 h2 A p) (family_expands h1 h2 A q)
  have onto := (family A t₀).toLinearMap.surjective_of_injective hi
  constructor
  · intro Y hy
    obtain ⟨p,hp⟩ := onto (Y t₀)
    have he := eventual (cauchy_unique A ht (family_solves h1 h2 A p R) hy hp)
    have hf := family_expands h1 h2 A p
    have e : Expansion A Y p :=
      ⟨hf.1.congr' (he.mono fun t h => by rw [h]),hf.2.congr' (he.mono fun t h => by rw [h])⟩
    exact ⟨p,e,fun q hq => unique_params Filter.EventuallyEq.rfl hq e⟩
  · exact fun p => ⟨_,family_solves h1 h2 A p R,family_expands h1 h2 A p⟩

end
end OMA.R_mo_359966_R1
