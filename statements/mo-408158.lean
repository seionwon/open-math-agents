import Mathlib

/-!
# Closedness of one-dimensional diffusion laws on canonical path space

Source: https://mathoverflow.net/questions/408158
Credit: @seionwon

The question asks for a topology. Use the finest topology in which varying the
mixing weight between two laws distinguished by an initial observation is
continuous. This is a topology on all laws, determined without using the SDE.
The theorem also requires an injective continuous arc, so the answer has
nontrivial convergence. We use the weak topology for the comparison in the
first conjunct. No initial value or uniform bound on volatility is prescribed.

The canonical Wiener driver is encoded by the continuous martingale and bracket
characterization of the Itô equation. W begins at zero, W and W²−t are
martingales, and hence W is Brownian in the coordinate filtration by Lévy's
characterization. The martingale identities for S²−∫σ² and SW−∫σ give the
brackets of S and (S,W). The difference S−S₀−∫σ dW then has zero bracket.
Conversely Itô's product rule yields all the displayed martingales for a
square integrable solution. W is a random continuous path on this very space.
-/

namespace OMA.S_mo_408158
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Interval

abbrev Time := unitInterval
abbrev Path := C(Time, ℝ)
instance pathMeasurableSpace : MeasurableSpace Path := borel Path
instance pathBorelSpace : BorelSpace Path := ⟨rfl⟩

abbrev Law := ProbabilityMeasure Path
abbrev Weight := Set.Ioo (0:ℝ) 1

abbrev past (t : Time) : MeasurableSpace Path :=
  ⨆ s : {u : Time // u ≤ t}, MeasurableSpace.comap (fun w : Path => w s.val) (borel ℝ)

def mart (μ : Measure Path) (X : Time → Path → ℝ) : Prop :=
  (∀ t, AEStronglyMeasurable[past t] (X t) μ ∧ Integrable (X t) μ) ∧
  ∀ s t, s ≤ t → ∀ E, MeasurableSet[past s] E → (∫ w in E, X t w-X s w ∂μ) = 0

noncomputable def clock (f : Time × ℝ → ℝ) (t : Time) (w : Path) : ℝ :=
  ∫ u in (0:ℝ)..(t:ℝ), f (projIcc 0 1 zero_le_one u, w (projIcc 0 1 zero_le_one u))

def diffusion (P : Law) : Prop :=
  let μ := (P : Measure Path)
  (∀ t : Time, Integrable (fun w : Path => (w t)^2) μ) ∧
  mart μ (fun t w => w t) ∧
  ∃ σ : Time × ℝ → ℝ, Measurable σ ∧ ∃ W : Path → Path,
    (∀ᵐ w ∂μ, W w 0 = 0) ∧
    (∀ᵐ w ∂μ, IntervalIntegrable (fun u : ℝ =>
      (σ (projIcc 0 1 zero_le_one u, w (projIcc 0 1 zero_le_one u)))^2) volume 0 1) ∧
    mart μ (fun t w => W w t) ∧
    mart μ (fun t w => (W w t)^2-(t:ℝ)) ∧
    mart μ (fun t w => (w t)^2-clock (fun z => (σ z)^2) t w) ∧
    mart μ (fun t w => w t * W w t-clock σ t w)

def leftWeight (x : Weight) : ℝ≥0 := ⟨x.val,x.property.1.le⟩
def rightWeight (x : Weight) : ℝ≥0 := ⟨1-x.val,sub_nonneg.mpr x.property.2.le⟩

noncomputable def mix (P Q : Law) (x : Weight) : Law :=
  ⟨leftWeight x • (P : Measure Path) + rightWeight x • (Q : Measure Path), by
    constructor
    have h : leftWeight x + rightWeight x = 1 := by
      apply Subtype.ext
      change x.val + (1-x.val) = (1:ℝ)
      ring
    simpa [Measure.add_apply,Measure.smul_apply, ← ENNReal.coe_add] using
      congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) h⟩

def separated (P Q : Law) : Prop := ∃ E : Set Path, MeasurableSet[past 0] E ∧
  (∀ᵐ w ∂(P : Measure Path), w ∈ E) ∧ (∀ᵐ w ∂(Q : Measure Path), w ∉ E)

abbrev mixtureTopology : TopologicalSpace Law where
  IsOpen U := ∀ P Q, separated P Q → IsOpen (mix P Q ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter := fun U V hU hV P Q h => (hU P Q h).inter (hV P Q h)
  isOpen_sUnion := by
    intro S h P Q hs
    rw [preimage_sUnion]
    exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => h U hU P Q hs))

theorem main : mixtureTopology ≤ (inferInstance : TopologicalSpace Law) ∧
    (∃ f : Weight → Law, Function.Injective f ∧ @Continuous Weight Law _ mixtureTopology f) ∧
    @IsClosed Law mixtureTopology {P | diffusion P} := by
  sorry

end OMA.S_mo_408158
