import OMAStatements.S_mo_408158

/-! Canonical diffusion laws under initial-law mixtures. Credit: @seionwon. -/

namespace CanonicalDiffusion
open OMA.S_mo_408158 Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Interval

private theorem past_mono {s t : Time} (hst : s ≤ t) : past s ≤ past t := by
  apply iSup_le
  intro u
  exact le_iSup_of_le (⟨u.val,u.property.trans hst⟩ : {v : Time // v ≤ t}) le_rfl

private theorem past_le (t : Time) : past t ≤ (inferInstance : MeasurableSpace Path) := by
  apply iSup_le
  intro s
  exact (continuous_eval_const (F:=Path) s.val).measurable.comap_le

/-- A bounded change of mass between an initial event and its complement. -/
private noncomputable def reweight (μ : Measure Path) (E : Set Path) (a b : ℝ≥0) : Measure Path :=
  a • μ.restrict E + b • μ.restrict Eᶜ

private theorem reweight_ac (μ : Measure Path) (E : Set Path) (a b : ℝ≥0) :
    reweight μ E a b ≪ μ :=
  (Measure.restrict_le_self.absolutelyContinuous.smul_left a).add_left
    (Measure.restrict_le_self.absolutelyContinuous.smul_left b)

private theorem reweight_int {μ : Measure Path} {g : Path → ℝ} (h : Integrable g μ)
    (E : Set Path) (a b : ℝ≥0) : Integrable g (reweight μ E a b) :=
  (h.integrableOn.smul_measure_nnreal).add_measure (h.integrableOn.smul_measure_nnreal)

private theorem reweight_mart {μ : Measure Path} {X : Time → Path → ℝ} (h : mart μ X)
    {E : Set Path} (hE : MeasurableSet[past 0] E) (a b : ℝ≥0) :
    mart (reweight μ E a b) X := by
  constructor
  · intro t
    exact ⟨(h.1 t).1.mono_ac (reweight_ac _ _ _ _), reweight_int (h.1 t).2 _ _ _⟩
  · intro s t hst F hF
    have hEs : MeasurableSet[past s] E := past_mono (show (0:Time) ≤ s from s.property.1) _ hE
    have hF' : MeasurableSet F := past_le s _ hF
    have hg : Integrable (fun w => X t w - X s w) μ := (h.1 t).2.sub (h.1 s).2
    rw [reweight,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul,
      Measure.restrict_restrict hF',Measure.restrict_restrict hF',
      integral_add_measure hg.integrableOn.smul_measure_nnreal hg.integrableOn.smul_measure_nnreal,
      integral_smul_nnreal_measure,integral_smul_nnreal_measure,
      h.2 s t hst _ (hF.inter hEs),h.2 s t hst _ (hF.inter hEs.compl)]
    simp

private theorem diffusion_reweight {P Q : Law} (hP : diffusion P) {E : Set Path}
    (hE : MeasurableSet[past 0] E) {a b : ℝ≥0}
    (eq : (Q : Measure Path) = reweight (P : Measure Path) E a b) : diffusion Q := by
  obtain ⟨square, coord, σ, hσ, W, zero, variation, hw, hw2, hs2, hsw⟩ := hP
  unfold diffusion
  dsimp only
  rw [eq]
  have ac := (reweight_ac (P:Measure Path) E a b).ae_le
  exact ⟨fun t => reweight_int (square t) _ _ _, reweight_mart coord hE _ _, σ, hσ, W,
    ac zero, ac variation, reweight_mart hw hE _ _, reweight_mart hw2 hE _ _,
    reweight_mart hs2 hE _ _, reweight_mart hsw hE _ _⟩

private theorem mixture_reweight {P Q : Law} {E : Set Path}
    (hP : ∀ᵐ w ∂(P : Measure Path), w ∈ E) (hQ : ∀ᵐ w ∂(Q : Measure Path), w ∉ E)
    (u v : Weight) : (mix P Q v : Measure Path) =
    reweight (mix P Q u : Measure Path) E (leftWeight v / leftWeight u)
      (rightWeight v / rightWeight u) := by
  have left_full := Measure.restrict_eq_self_of_ae_mem hP
  have right_full := Measure.restrict_eq_self_of_ae_mem (s:=Eᶜ) hQ
  have left_zero : (P : Measure Path).restrict Eᶜ = 0 :=
    Measure.restrict_eq_zero.mpr (mem_ae_iff.mp hP)
  have right_zero : (Q : Measure Path).restrict E = 0 :=
    Measure.restrict_eq_zero.mpr (compl_mem_ae_iff.mp hQ)
  have l : leftWeight u ≠ 0 := fun h => u.property.1.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
  have r : rightWeight u ≠ 0 := by
    have h : (1:ℝ)-u.val ≠ 0 := (sub_pos.mpr u.property.2).ne'
    exact fun eq => h (congrArg (fun z : ℝ≥0 => (z : ℝ)) eq)
  let μ := (P : Measure Path)
  let ν := (Q : Measure Path)
  change leftWeight v • μ + rightWeight v • ν =
    (leftWeight v / leftWeight u) • (leftWeight u • μ + rightWeight u • ν).restrict E +
    (rightWeight v / rightWeight u) • (leftWeight u • μ + rightWeight u • ν).restrict Eᶜ
  dsimp only [μ, ν]
  simp only [Measure.restrict_add,Measure.restrict_smul,left_full,right_full,
    left_zero,right_zero,smul_zero,add_zero,zero_add,smul_smul,div_mul_cancel₀ _ l,div_mul_cancel₀ _ r]

private theorem mixture_transfer {P Q : Law} (hs : separated P Q) (u v : Weight) :
    diffusion (mix P Q u) → diffusion (mix P Q v) := by
  obtain ⟨E,he,hp,hq⟩ := hs
  intro h
  exact diffusion_reweight h he (mixture_reweight hp hq u v)

end CanonicalDiffusion

namespace CanonicalDiffusion
open OMA.S_mo_408158 Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Interval BoundedContinuousFunction

private theorem weak_mix (P Q : Law) : Continuous (mix P Q) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have identity (x : Weight) : (∫ w, f w ∂(mix P Q x : Measure Path)) =
      x.val * (∫ w, f w ∂(P : Measure Path)) + (1-x.val) * (∫ w, f w ∂(Q : Measure Path)) := by
    change (∫ w, f w ∂(leftWeight x • (P : Measure Path) + rightWeight x • (Q : Measure Path))) = _
    rw [integral_add_measure (f.integrable (P : Measure Path)).smul_measure_nnreal (f.integrable (Q : Measure Path)).smul_measure_nnreal,
      integral_smul_nnreal_measure,integral_smul_nnreal_measure]
    rfl
  simp_rw [identity]
  fun_prop

private theorem finer : mixtureTopology ≤ (inferInstance : TopologicalSpace Law) := by
  intro U hU P Q _
  exact hU.preimage (weak_mix P Q)

private def zeroPath : Path := ContinuousMap.const _ 0
private def onePath : Path := ContinuousMap.const _ 1
private noncomputable def atom (x : Path) : Law := ⟨Measure.dirac x, inferInstance⟩
private def initialZero : Set Path := {w | w 0 = 0}

private theorem initial_meas : MeasurableSet[past 0] initialZero := by
  let i : {s : Time // s ≤ 0} := ⟨0,le_rfl⟩
  apply (le_iSup (fun s : {u : Time // u ≤ 0} => MeasurableSpace.comap (fun w : Path => w s.val) (borel ℝ)) i)
  exact ⟨{0}, measurableSet_singleton _, rfl⟩

private theorem atom_separated : separated (atom zeroPath) (atom onePath) := by
  refine ⟨initialZero, initial_meas, ?_, ?_⟩
  · change ∀ᵐ w ∂(Measure.dirac zeroPath), w ∈ initialZero
    simp [ae_dirac_eq,initialZero,zeroPath]
  · change ∀ᵐ w ∂(Measure.dirac onePath), w ∉ initialZero
    simp [ae_dirac_eq,initialZero,onePath]

private theorem weight_arc : ∃ f : Weight → Law, Function.Injective f ∧
    @Continuous Weight Law _ mixtureTopology f := by
  refine ⟨mix (atom zeroPath) (atom onePath), ?_, ?_⟩
  · have mass (x : Weight) : (mix (atom zeroPath) (atom onePath) x : Measure Path) initialZero =
        ((leftWeight x : ℝ≥0) : ℝ≥0∞) := by
      simp [mix,atom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,initialZero,
        Set.indicator,zeroPath,onePath]
    intro x y h
    have hh := congrArg (fun P : Law => (P : Measure Path) initialZero) h
    rw [mass,mass] at hh
    have hh' := ENNReal.coe_injective hh
    exact Subtype.ext (congrArg (fun n : ℝ≥0 => (n : ℝ)) hh')
  · let : TopologicalSpace Law := mixtureTopology
    exact ⟨fun U hU => hU _ _ atom_separated⟩

private theorem law_closed : @IsClosed Law mixtureTopology {P | diffusion P} := by
  let : TopologicalSpace Law := mixtureTopology
  constructor
  intro P Q hPQ
  classical
  by_cases ex : ∃ x, diffusion (mix P Q x)
  · obtain ⟨x,hx⟩ := ex
    have eq : mix P Q ⁻¹' {P | diffusion P}ᶜ = ∅ := by
      ext v
      simp [mixture_transfer hPQ x v hx]
    rw [eq]
    exact isOpen_empty
  · have eq : mix P Q ⁻¹' {P | diffusion P}ᶜ = univ := by
      ext v
      simp [show ¬diffusion (mix P Q v) from fun h => ex ⟨v,h⟩]
    rw [eq]
    exact isOpen_univ

end CanonicalDiffusion

open OMA.S_mo_408158 in
theorem OMA.solution : type_of% @OMA.S_mo_408158.main :=
  ⟨CanonicalDiffusion.finer, CanonicalDiffusion.weight_arc, CanonicalDiffusion.law_closed⟩
